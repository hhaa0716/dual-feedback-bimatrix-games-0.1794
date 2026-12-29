// Independent check of the full cube for (3)-(5). Only mesh.txt and
// simplex.h (untrusted multiplier search) are shared with the first checker.
// Compile with g++ -std=c++17 -O3 -ftrapv -fopenmp cross.cpp -o cross
// Run ./cross [mesh.txt [leaves.txt]]   (OpenMP optional)
#include "simplex.h"
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif

using Int = int64_t;
using Big = __int128;
constexpr Int q=10000000, D=100000000;
constexpr Int H=3000000000000000LL, S=12*H; // slope sample and control scales
constexpr Int T=3060, K=12*T*D;             // time control and multiplier scale
constexpr Big den=3*Big(S)*K;              // final scale, including time integral
constexpr Int knot[]={0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060};
constexpr Int bx[]={220,450,650,800,900,1000,1150,1400,1700,2000,2500,3500,4600};
constexpr Int by[]={260,205,140,115,95,86,78,68,61,55,50,41,31};
using Coord=array<Int,3>;
using Mass=array<Int,44>;
struct Box { Coord lo,hi; };
constexpr int n[]={29,35,36};
vector<Int> grid[3];
Mass source[n[0]][n[1]][n[2]];

string decimal(Big x){
    if(x<0)return "-"+decimal(-x);
    if(x<10)return string(1,char('0'+int(x)));
    return decimal(x/10)+decimal(x%10);
}
void show(ostream &out,const Box &b){
    for(int k=0;k<3;++k)out<<(k?" ":"")<<b.lo[k]<<' '<<b.hi[k];
    out<<'\n';
}
void check_mass(const Mass &m){
    Int sum=0;
    for(auto v:m){assert(0<=v && v<=D); sum+=v;}
    assert(sum==D);
}
void read_mesh(const char* path){
    ifstream f(path);
    if(!f){cerr<<"Cannot read "<<path<<'\n';exit(1);}
    for(int j=0;j<3;++j){
        auto &v=grid[j];v.resize(n[j]);
        for(auto &x:v)f>>x;
        assert(f && v.front()==2180000 && v.back()==46000000);
        assert(v.front()*4103<=897*q && v.back()*897>=4103*q);
        for(int i=1;i<n[j];++i)assert(v[i]>v[i-1]);
    }
    for(auto &a:source)for(auto &b:a)for(auto &m:b){
        for(auto &v:m)f>>v;
        assert(f);check_mass(m);
    }
    string extra;
    assert(!(f>>extra) && f.eof());
    for(int i=0;i<11;++i){
        assert(knot[i]<knot[i+1]);
        assert(knot[i+1]*12<=7*T || knot[i]*12>=7*T);
    }
    assert(knot[0]==0 && knot[11]==T);
}

// Exact trilinear interpolation at the midpoint. The resulting mass vector
// is checked on the entire subbox. Interpolation itself needs no guarantee.
Mass propose(const Box &b,Coord index){
    Int weight[3][2];
    Big denom=1;
    for(int t=0;t<3;++t){
        Int lo=grid[t][index[t]], hi=grid[t][index[t]+1];
        assert(lo<=b.lo[t] && b.lo[t]<b.hi[t] && b.hi[t]<=hi);
        weight[t][0]=2*hi-b.lo[t]-b.hi[t];
        weight[t][1]=b.lo[t]+b.hi[t]-2*lo;
        denom*=2*(hi-lo);
    }
    Big num[44]={};
    for(int i=0;i<2;++i)for(int j=0;j<2;++j)for(int k=0;k<2;++k){
        Big w=Big(weight[0][i])*weight[1][j]*weight[2][k];
        const auto &m=source[index[0]+i][index[1]+j][index[2]+k];
        for(int l=0;l<44;++l)num[l]+=m[l]*w;
    }
    Mass out{};
    for(int i=0;i<44;++i)out[i]=Int((num[i]+denom/2)/denom);
    *max_element(out.begin(),out.end())+=D-accumulate(out.begin(),out.end(),Int(0));
    check_mass(out);
    return out;
}

// Intervals represent real values multiplied by the current scale.
// All interval products below have one exact scalar factor.
struct Range{Int l,u;};
Range point(Int x){return {x,x};}
Int floor_H(Big x){return Int(x/H-(x%H<0));}
Range product(Range x,Int y){
    if(y<0)swap(x.l,x.u);
    return {floor_H(Big(x.l)*y),-floor_H(-Big(x.u)*y)};
}
Int gamma0(Int a,Int b){
    Big v=Big(162)*(a-H)+Big(21)*(min(b,18*(H/10))-H);
    assert(v%1000==0);
    return H/4+Int(v/1000);
}
Range theta_base(Int b){
    constexpr Int h=H/1000;
    if(b<=bx[0]*h)return point(by[0]*h);
    for(int j=1;j<=12;++j)if(b<=bx[j]*h){
        Int w=bx[j]-bx[j-1];
        Int v=(bx[j]*h-b)*by[j-1]+(b-bx[j-1]*h)*by[j];
        return {v/w,(v+w-1)/w};
    }
    abort();
}
// The six components multiply time terms or are independent of time.
// They are m, A*m, m*theta, A*m*theta, A*gamma*cap and -r*(1+gamma+A).
using Factors=array<Range,6>;
Factors sample(Int a,Int b,int mode,Int cap){
    Int gamma=mode==0 ? gamma0(a,b) : (mode==1?160:405)*(H/1000);
    Int m=H-gamma;
    assert(0<m && m<H);
    Range th=product(theta_base(b),max(H/5,min(a+H/20,13*(H/10))));
    Range mt=product(th,m);
    assert((H+gamma+a)%5000==0);
    return {point(m),product(point(a),m),mt,product(mt,a),
            product(product(point(gamma),a),cap),point(-897*((H+gamma+a)/5000))};
}

// Inverse of evaluation on 0,1/2,1 and 0,1/3,2/3,1, times 2 and 6.
constexpr int I2[3][3]={{2,0,0},{-1,4,-1},{0,0,2}};
constexpr int I3[4][4]={{6,0,0,0},{-5,18,-9,2},{2,-9,18,-5},{0,0,0,6}};
void check_inversion(){
    for(int i=0;i<=2;++i)for(int j=0;j<=2;++j){
        int sum=0;
        for(int x=0;x<=2;++x){
            int y=2-x,row[]={y*y,2*y*x,x*x};
            sum+=I2[i][x]*row[j];
        }
        assert(sum==8*(i==j));
    }
    for(int i=0;i<=3;++i)for(int j=0;j<=3;++j){
        int sum=0;
        for(int x=0;x<=3;++x){
            int y=3-x,row[]={y*y*y,3*y*y*x,3*y*x*x,x*x*x};
            sum+=I3[i][x]*row[j];
        }
        assert(sum==162*(i==j));
    }
}
struct Samples{
    Factors value[4][3];
    Factors control(int i,int j)const{
        Factors ans{};
        for(int x=0;x<=3;++x)for(int y=0;y<=2;++y){
            Int w=I3[i][x]*I2[j][y];
            if(!w)continue;
            for(int k=0;k<6;++k){
                auto [l,u]=value[x][y][k];
                if(w<0)swap(l,u);
                ans[k].l+=w*l;
                ans[k].u+=w*u;
            }
        }
        // The factor 6*2 from inversion is included in S.
        for(auto v:ans)assert(v.l<=v.u && -10*S<=v.l && v.u<=10*S);
        return ans;
    }
};

// At each time sample compute h times the five expressions appearing in (3):
// g, -(t*g+G), iota-G-t*g, -(1_fast*G+g*min(t,f)),
// 1_fast*(iota-G)-g*min(t,f). Here h=dt/T and f=7/12.
// Values are exact at scale K. Time controls use quadratic interpolation.
using Terms=array<Int,5>;
struct Time {
    Terms blocks[33][2];
    Int dmass=0;
    explicit Time(const Mass &g){
        for(int e=0;e<2;++e){
            Int past=0;
            for(int i=0;i<11;++i){
                Int dt=knot[i+1]-knot[i], left=g[e*22+i],right=g[e*22+i+11];
                bool fast=knot[i+1]*12<=7*T;
                Terms val[3];
                for(int x=0;x<=2;++x){
                    Int t2=2*knot[i]+dt*x;                  // 2*T*t
                    Int w=(2-x)*left+x*right;               // D*h*g
                    Int g4=4*past+x*(2*left+w);             // 4*D*G by trapezoids
                    Int neg=-6*t2*w-3*dt*g4;
                    Int mix=-6*min(t2,7*T/6)*w-(fast?3*dt*g4:0);
                    Int add=e?0:12*dt*D;
                    val[x]={12*T*w,neg,add+neg,mix,(fast?add:0)+mix};
                }
                for(int o=0;o<3;++o)for(int k=0;k<5;++k){
                    Int v=0;
                    for(int x=0;x<3;++x)v+=I2[o][x]*val[x][k];
                    assert(v%2==0);
                    blocks[3*i+o][e][k]=v/2;
                }
                past+=left+right;
            }
            if(e)dmass=past;
        }
        Int sum=0;
        for(auto &pair:blocks)for(auto &v:pair)sum+=v[0];
        assert(sum==3*K);
    }
};

// The six inequalities (C) are stored explicitly, all at scale S.
// Only the proposal to simplex.h may replace a negative RHS by zero.
struct Domain {
    Int row[6][8];
    Int rhs[6];
    double input[10];
    Int cap; // scale H
    explicit Domain(const Box &b){
        static_assert(S%(5000*q)==0 && H%(5000*q)==0);
        constexpr Int v=S/(5000*q);
        Int B=(4103*b.hi[1]+897*b.lo[1])*v;
        Int Z=(4103*b.hi[2]+897*b.lo[2])*v;
        Int Rb=(4103*b.hi[1]-897*q)*v;
        Int Rz=(4103*b.hi[2]-897*q)*v;
        Int bound=1782*(S/1000);
        cap=min(H,(3206*b.hi[2]-897*q)*(H/(5000*q)));
        Int matrix[6][8]={
            {S,B,-S,0, 0,0,0,0},
            {0,0,0,0, S,B,-S,0},
            {Z,S,0,0, 0,-S,0,0},
            {0,0,Z,S, 0,0,0,-S},
            {0,0,S,S, 0,0,0,0},
            {0,0,0,0, 0,0,S,S}
        };
        Int data[6]={Rb,Rb,Rz,Rz,bound,bound};
        for(int l=0;l<6;++l){
            rhs[l]=data[l];
            for(int k=0;k<8;++k)row[l][k]=matrix[l][k];
        }
        Int hints[10]={B,max(Int(0),Rb),Z,max(Int(0),Rz),0,S,S,bound,0,0};
        for(int l=0;l<10;++l)input[l]=double(hints[l])/S;
    }
};
Big upper(Range x,Int y){
    return Big(y>=0?x.u:x.l)*y;
}
Big certificate(const Domain &domain,const Time &time,const Factors &f,Int &maxCost){
    // Anchor and constant terms at scale 3*S*K.
    Big bound=3*(Big(f[4].u)*time.dmass*(K/D)+Big(f[5].u)*K);
    Int cost=0;
    for(int i=0;i<33;++i){
        Big obj[8];
        for(int e=0;e<2;++e){
            auto [w,neg,resp,mix,mresp]=time.blocks[i][e];
            obj[4*e]=Big(w)*S+upper(f[0],neg)+upper(f[2],-mix);
            obj[4*e+1]=upper(f[1],resp)+upper(f[3],-mresp);
            obj[4*e+2]=upper(f[2],mix);
            obj[4*e+3]=upper(f[3],mresp);
        }
        double c[8],ans[17];
        for(int j=0;j<8;++j)c[j]=double(obj[j])/double(Big(S)*K);
        if(supports(1,c,domain.input,ans))return den;
        Int lam[6];
        for(int l=0;l<6;++l){
            assert(isfinite(ans[8+l]) && abs(ans[8+l])<100);
            lam[l]=max(Int(0),Int(llround(K*ans[8+l])));
            assert(0<=lam[l] && lam[l]<=100*K);
        }
        // Recompute lambda^T rhs + sum_k max(0,obj_k-(M^T lambda)_k).
        for(int l=0;l<6;++l){
            bound+=Big(lam[l])*domain.rhs[l];
            for(int j=0;j<8;++j)obj[j]-=Big(lam[l])*domain.row[l][j];
        }
        for(auto x:obj)if(x>0)bound+=x;
        cost+=lam[0]+lam[1];
    }
    // Integrate the *actual* total multiplier on the two relaxed constraints.
    assert(0<=cost && cost<=1000*3*K);
    maxCost=max(maxCost,cost);
    return bound;
}
struct Log {
    Big worst=-100*den;
    Box place{};
    Int nodes=0,leaves=0,regimes=0,gaps=0,maxCost=0;
    int depth=0;
    vector<Box> passed;
    void record(Big value,const Box &b){
        if(value>worst){worst=value;place=b;}
    }
};
constexpr Big target=-den/200000;
bool verify(const Box &b,const Mass &g,Log &stats){
    // Grid breakpoints guarantee piecewise polynomial degrees (3,2).
    auto cut=[&](int j,Int value){return !(b.lo[j]<value && value<b.hi[j]);};
    assert(cut(0,12500000) && cut(1,18000000) && b.lo[0]>=1500000);
    for(Int x:bx)assert(cut(1,x*(q/1000)));
    Domain domain(b);
    Time time(g);
    Int amin=b.lo[0]*(H/q),amax=b.hi[0]*(H/q);
    Int bmin=b.lo[1]*(H/q),bmax=b.hi[1]*(H/q);
    Int lo=gamma0(amin,bmin),hi=gamma0(amax,bmax);
    const Int lb=160*(H/1000),ub=405*(H/1000);
    bool active[3]={hi>=lb && lo<=ub,lo<=lb,hi>=ub};
    Int regimes=0,cost=0;
    Big worst=-100*den;
    for(int mode=0;mode<3;++mode){
        if(!active[mode])continue;
        ++regimes;
        Samples samples;
        for(int x=0;x<=3;++x)for(int y=0;y<=2;++y){
            Int a=amin+x*((amax-amin)/3),beta=bmin+y*((bmax-bmin)/2);
            samples.value[x][y]=sample(a,beta,mode,domain.cap);
        }
        for(int x=0;x<=3;++x)for(int y=0;y<=2;++y){
            Big value=certificate(domain,time,samples.control(x,y),cost);
            if(value>=target)return false;
            worst=max(worst,value);
        }
    }
    assert(regimes>=1 && worst>-100*den);
    stats.regimes+=regimes;
    stats.maxCost=max(stats.maxCost,cost);
    stats.record(worst,b);
    return true;
}
bool list_boxes=false;
void visit(const Box &b,Coord cell,Log &stats,int depth=0){
    ++stats.nodes;
    stats.depth=max(stats.depth,depth);
    if(verify(b,propose(b,cell),stats)){
        ++stats.leaves;
        if(list_boxes)stats.passed.push_back(b);
        return;
    }
    if(depth>=17){++stats.gaps;return;}
    // Split heuristics influence work only. Check both closed children.
    double scale[3]={0.9,min(1.25,1.05*q/b.lo[1]),min(1.4,1.35*q/b.lo[2])};
    for(int j=0;j<3;++j)scale[j]*=b.hi[j]-b.lo[j];
    if(b.lo[1]>=18000000)scale[1]*=.7;
    if(b.lo[2]>=18437500)scale[2]*=.35;
    int axis=int(max_element(scale,scale+3)-scale);
    Int mid=(b.hi[axis]+b.lo[axis])/2;
    assert(b.lo[axis]<mid && mid<b.hi[axis]);
    Box lower=b,upper=b;
    lower.hi[axis]=upper.lo[axis]=mid;
    visit(lower,cell,stats,depth+1);
    visit(upper,cell,stats,depth+1);
}
int main(int argc,char **argv){
    if(argc>3){cerr<<"Usage: cross [mesh.txt [leaves.txt]]\n";return 2;}
    check_inversion();
    read_mesh(argc>1?argv[1]:"mesh.txt");
    list_boxes=argc==3;
    constexpr int roots=(n[0]-1)*(n[1]-1)*(n[2]-1);
    vector<Log> runs(roots);
    #pragma omp parallel for schedule(dynamic,12)
    for(int t=0;t<roots;++t){
        int k=t%(n[2]-1),j=t/(n[2]-1)%(n[1]-1),i=t/((n[2]-1)*(n[1]-1));
        Box b{{grid[0][i],grid[1][j],grid[2][k]},
              {grid[0][i+1],grid[1][j+1],grid[2][k+1]}};
        visit(b,{i,j,k},runs[t]);
    }
    Log all;
    ofstream out;
    if(list_boxes){out.open(argv[2]);assert(out);}
    for(auto &v:runs){
        assert(v.nodes==2*(v.leaves+v.gaps)-1);
        all.nodes+=v.nodes;
        all.leaves+=v.leaves;
        all.gaps+=v.gaps;
        all.regimes+=v.regimes;
        all.record(v.worst,v.place);
        all.maxCost=max(v.maxCost,all.maxCost);
        all.depth=max(all.depth,v.depth);
        if(list_boxes)for(auto &b:v.passed)show(out,b);
    }
    if(list_boxes){out.close();assert(out);}
    cout<<"roots "<<roots<<" nodes "<<all.nodes<<" leaves "<<all.leaves
        <<" gaps "<<all.gaps<<" depth "<<all.depth<<'\n'
        <<"regimes "<<all.regimes<<" slope controls "<<12*all.regimes
        <<" support bounds "<<12*33*all.regimes<<'\n'
        <<"largest integrated relaxation cost "<<all.maxCost<<"/"<<3*K<<'\n'
        <<"largest upper bound "<<decimal(all.worst)<<"/"<<decimal(den)
        <<" = "<<setprecision(16)<<double(all.worst)/double(den)<<'\n'
        <<"box (units of 1e-7) ";
    show(cout,all.place);
    if(all.gaps || !all.leaves || all.worst>=target){cout<<"FAIL\n";return 1;}
    cout<<"PASS\n";
    return 0;
}
