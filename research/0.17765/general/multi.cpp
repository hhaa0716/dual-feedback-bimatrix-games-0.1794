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
constexpr Int H=3000000000000000LL, S=2*H; // slope sample and control scales
constexpr Int T=3060, K=12*T*D;             // time control and multiplier scale
constexpr Big den=3*Big(S)*K;              // final scale, including time integral
constexpr Int knot[]={0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060};
using Coord=array<Int,3>;
using Mass=array<Int,44>;
struct Box { Coord lo,hi; };
constexpr int n[]={21,25,26};
#ifndef TESTR
#define TESTR 17765
#endif
constexpr Int Rnum=TESTR, Snum=100000-Rnum;
static_assert(Rnum==17765);
Coord policy[21][25];
vector<Int> grid[3];
Mass source[6][n[0]][n[1]][n[2]];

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
    for(int j=0;j<3;j++){Int dim;f>>dim;assert(f&&dim==n[j]);}
    for(int j=0;j<3;++j){
        auto &v=grid[j];v.resize(n[j]);
        for(auto &x:v)f>>x;
        assert(f && v.front()==2100000 && v.back()==47300000);
        assert(v.front()*Snum<=Rnum*q && v.back()*Rnum>=Snum*q);
        for(int i=1;i<n[j];++i)assert(v[i]>v[i-1]);
    }
    for(auto &a:policy)for(auto &x:a){
        for(auto &e:x)f>>e;
        assert(f && q/2<=x[0]&&x[0]<=q && 0<=x[1]&&x[1]<=x[0] && 0<=x[2]&&x[2]<=x[0]);
    }
    for(auto &a:source[0])for(auto &b:a)for(auto &m:b){
        for(auto &v:m)f>>v;
        assert(f);check_mass(m);
    }
    string extra;
    assert(!(f>>extra) && f.eof());
    ifstream e("extra.txt");assert(e);
    for(int t=1;t<=5;t++)for(auto &a:source[t])for(auto &b:a)for(auto &m:b){
        for(auto &v:m)e>>v;
        assert(e);check_mass(m);
    }
    assert(!(e>>extra) && e.eof());
    for(int i=0;i<11;++i){
        assert(knot[i]<knot[i+1]);
        assert(knot[i+1]*12<=7*T || knot[i]*12>=7*T);
    }
    assert(knot[0]==0 && knot[11]==T);
}

// Exact trilinear interpolation at the midpoint. The resulting mass vector
// is checked on the entire subbox. Interpolation itself needs no guarantee.
Mass guess(const Box &b,Coord index,int t){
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
        const auto &m=source[t][index[0]+i][index[1]+j][index[2]+k];
        for(int l=0;l<44;++l)num[l]+=m[l]*w;
    }
    Mass out{};
    for(int i=0;i<44;++i)out[i]=Int((num[i]+denom/2)/denom);
    *max_element(out.begin(),out.end())+=D-accumulate(out.begin(),out.end(),Int(0));
    check_mass(out);
    return out;
}

// Weight interpolation only suggests multipliers.
Mass propose(const Box &b,Coord cell,Int lo,Int hi){
    const Int mid=(hi+lo)/2;
    const Int y=(b.lo[1]+b.hi[1])/2;
    Int nodes[]={58*q/100, q,119*q/100,154*q/100,245*q/100,473*y/100};
    int ids[]={1,0,2,3,4,5};
    if(lo==2100000 && hi==47300000)return guess(b,cell,0);
    Int key=mid*y/q;
    if(key<=nodes[0])return guess(b,cell,1);
    for(int j=1;j<=5;j++)if(key<=nodes[j]){
        auto l=guess(b,cell,ids[j-1]),h=guess(b,cell,ids[j]);
        Int a=nodes[j]-key,d=key-nodes[j-1];
        assert(a>=0&&d>0);
        for(int k=0;k<44;k++)l[k]=(l[k]*a+h[k]*d+(a+d)/2)/(a+d);
        *max_element(l.begin(),l.end())+=D-accumulate(l.begin(),l.end(),Int(0));
        check_mass(l);
        return l;
    }
    return guess(b,cell,5);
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

// Compute outward enclosures by direct evaluations, all arguments scaled by H.
// Factors: m, am, c0, ac0, c1, ac1, a*(1-m)*cap, -r*(2-m+a).
using Factors=array<Range,8>;
Factors sample(Coord cell,Int a,Int b,Int cap){
    Int u=cell[0],v=cell[1];
    Int ax=grid[0][u],ay=grid[0][u+1],bx=grid[1][v],by=grid[1][v+1];
    assert(a%(H/(2*q))==0 && b%(H/q)==0);
    Int xa=a/(H/(2*q)),yb=b/(H/q);
    assert(2*ax<=xa&&xa<=2*ay&&bx<=yb&&yb<=by);
    Range w[3];
    for(int k=0;k<3;k++){
        Big s0=Big(2*ay-xa)*policy[u][v][k]+Big(xa-2*ax)*policy[u+1][v][k];
        Big s1=Big(2*ay-xa)*policy[u][v+1][k]+Big(xa-2*ax)*policy[u+1][v+1][k];
        Big top=(s0*(by-yb)+s1*(yb-bx))*(H/q);
        Big bot=Big(2)*(ay-ax)*(by-bx);
        w[k]={Int(top/bot),Int((top+bot-1)/bot)};
        assert(0<=w[k].l && w[k].l<=w[k].u && w[k].u<=H);
    }
    Range anchor{H-w[0].u,H-w[0].l};
    Range con{2*H+a-w[0].u,2*H+a-w[0].l};
    return {w[0], product(w[0],a), w[1], product(w[1],a),w[2],product(w[2],a),
            product(product(anchor,a),cap),product(con,-Rnum*(H/100000))};
}
constexpr int I2[3][3]={{2,0,0},{-1,4,-1},{0,0,2}};
void check_inversion(){
    for(int i=0;i<=2;++i)for(int j=0;j<=2;++j){
        int sum=0;
        for(int x=0;x<=2;++x){
            int y=2-x,row[]={y*y,2*y*x,x*x};
            sum+=I2[i][x]*row[j];
        }
        assert(sum==8*(i==j));
    }
}
struct Samples{
    Factors value[3][2];
    Factors control(int i,int j)const{
        Factors ans{};
        for(int x=0;x<=2;++x){
            Int w=I2[i][x];
            for(int k=0;k<8;++k){
                auto [l,u]=value[x][j][k];
                if(w<0)swap(l,u);
                ans[k].l+=w*l;
                ans[k].u+=w*u;
            }
        }
        for(auto v:ans)assert(v.l<=v.u && -10*S<=v.l && v.u<=10*S);
        return ans;
    }
};

// h*g, -h*(tG)', h*iota-h*(tG)', plus the two versions for the first and next bands.
using Terms=array<Int,7>;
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
                    Int shortmix=-6*min(t2,2*knot[1])*w-(i==0?3*dt*g4:0);
                    Int midmix=mix-shortmix;
                    val[x]={12*T*w,neg,add+neg,shortmix,(i==0?add:0)+shortmix,
                            midmix,((fast && i>0)?add:0)+midmix};
                }
                for(int o=0;o<3;++o)for(int k=0;k<7;++k){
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

// The eight inequalities (C) are stored explicitly, all at scale S.
// Only the proposal to simplex.h may replace a negative RHS by zero.
struct Domain {
    Int row[8][8];
    Int rhs[8];
    double input[10];
    Int cap,add; // cap at scale H, extra coefficient at S
    explicit Domain(const Box &b,Int lo,Int hi){
        static_assert(S%(100000*q)==0 && H%(100000*q)==0);
        constexpr Int v=S/(100000*q);
        Int B=(Snum*b.hi[1]+Rnum*b.lo[1])*v;
        Int Z=(Snum*b.hi[2]+Rnum*b.lo[2])*v;
        Int Rb=(Snum*b.hi[1]-Rnum*q)*v;
        Int Rz=(Snum*b.hi[2]-Rnum*q)*v;
        Int bound=(2*q-q*Rnum/Snum)*(S/q);
        cap=min(H,((Snum-Rnum)*b.hi[2]-Rnum*q)*(H/(100000*q)));
        // When y=p_* C j > .799 the switched row v satisfies v A j >= r+.06.
        // With d-mass w, extra cost <= gamma*((r+.06+a*excess)w-.06)_+.
        // gamma <= 1/2; a*excess rounded upwards to scale S.
        Int excess=max(Int(0),cap-H*4/5);
        cap=min(cap,H*4/5);
        add=(Rnum+6000)*(S/100000)+Int((Big(b.hi[0])*excess*2+q-1)/q);
        // The switch is zero for z <= 1.2 and fully enabled for z >= 1.4.
        if(b.hi[2]<=12*q/10)add=0;
        // Re-query of the same comparison column d on all histories.
        // Y_d + tau X_d <= R*(1+tau). Use the shared interval [lo,hi]/q.
        Int W=(Snum*hi+Rnum*lo)*v;
        Int W0=Snum*(q+hi)*v;
        Int matrix[8][8]={
            {S,B,-S,0, 0,0,0,0},
            {0,0,0,0, S,B,-S,0},
            {Z,S,0,0, 0,-S,0,0},
            {0,0,Z,S, 0,0,0,-S},
            {0,0,S,S, 0,0,0,0},
            {0,0,0,0, 0,0,S,S},
            {0,0,0,0, W,S,0,0},
            {0,0,0,0, 0,0,W,S}
        };
        Int data[8]={Rb,Rb,Rz,Rz,bound,bound,W0,W0};
        for(int l=0;l<8;++l){
            rhs[l]=data[l];
            for(int k=0;k<8;++k)row[l][k]=matrix[l][k];
        }
        Int hints[10]={B,max(Int(0),Rb),Z,max(Int(0),Rz),W,W0,S,bound,0,0};
        for(int l=0;l<10;++l)input[l]=double(hints[l])/S;
    }
};
Big upper(Range x,Int y){
    return Big(y>=0?x.u:x.l)*y;
}
Big certificate(const Domain &domain,const Time &time,const Factors &f,Int &maxCost){
    // Anchor and constant terms at scale 3*S*K.
    Big bound=3*(Big(f[6].u)*time.dmass*(K/D)+Big(f[7].u)*K);
    Big loss=Big(domain.add)*time.dmass-Big(S/100*6)*D;
    if(loss>0)bound+=3*loss*(K/D/2);
    Int cost=0;
    for(int i=0;i<33;++i){
        Big obj[8];
        for(int e=0;e<2;++e){
            auto [w,neg,resp,mix,mresp,aux,aresp]=time.blocks[i][e];
            obj[4*e]=Big(w)*S+upper(f[0],neg)+upper(f[2],-mix)+upper(f[4],-aux);
            obj[4*e+1]=upper(f[1],resp)+upper(f[3],-mresp)+upper(f[5],-aresp);
            obj[4*e+2]=upper(f[2],mix)+upper(f[4],aux);
            obj[4*e+3]=upper(f[3],mresp)+upper(f[5],aresp);
        }
        double c[8],ans[17];
        for(int j=0;j<8;++j)c[j]=double(obj[j])/double(Big(S)*K);
        if(supports(1,c,domain.input,ans))return den;
        Int lam[8];
        for(int l=0;l<8;++l){
            assert(isfinite(ans[8+l]) && abs(ans[8+l])<100);
            lam[l]=max(Int(0),Int(llround(K*ans[8+l])));
            assert(0<=lam[l] && lam[l]<=100*K);
        }
        // Recompute lambda^T rhs + sum_k max(0,obj_k-(M^T lambda)_k).
        for(int l=0;l<8;++l){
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
    Int wl=0,wr=0;
    void record(Big value,const Box &b,Int lo,Int hi){
        if(value>worst){worst=value;place=b;wl=lo;wr=hi;}
    }
};

constexpr Big target=-den/500000;
bool verify(const Box &b,Coord cell,const Mass &g,Log &stats,Int lo,Int hi){
    Domain domain(b,lo,hi);
    Time time(g);
    Int amin=b.lo[0]*(H/q),amax=b.hi[0]*(H/q);
    Int bmin=b.lo[1]*(H/q),bmax=b.hi[1]*(H/q);
    Int cost=0;
    Big worst=-100*den;
    Samples samples;
    for(int x=0;x<=2;++x)for(int y=0;y<=1;++y){
        Int a=amin+x*((amax-amin)/2),beta=y?bmax:bmin;
        samples.value[x][y]=sample(cell,a,beta,domain.cap);
    }
    for(int x=0;x<=2;++x)for(int y=0;y<=1;++y){
        Big value=certificate(domain,time,samples.control(x,y),cost);
        if(value>=target)return false;
        worst=max(worst,value);
    }
    assert(worst>-100*den);
    stats.regimes++;
    stats.maxCost=max(stats.maxCost,cost);
    stats.record(worst,b,lo,hi);
    return true;
}
constexpr Int loW=2100000,hiW=47300000;
void visit(const Box &b,Coord cell,Log &stats,Int lo=loW,Int hi=hiW,int depth=0){
    if(stats.gaps)return;
    ++stats.nodes;
    stats.depth=max(stats.depth,depth);
    if(verify(b,cell,propose(b,cell,lo,hi),stats,lo,hi)){
        ++stats.leaves;
        return;
    }
    if(depth>=31){
        #pragma omp critical
        {cerr<<"gap "<<lo<<" "<<hi<<" ";show(cerr,b);}
        ++stats.gaps;return;
    }
    // Work heuristics only. Both closed children must be accepted.
    double scale[4]={0.9,min(1.25,1.05*q/b.lo[1]),min(1.4,1.35*q/b.lo[2]),0};
    for(int j=0;j<3;++j)scale[j]*=b.hi[j]-b.lo[j];
    if(b.lo[1]>=18000000)scale[1]*=.7;
    if(b.lo[2]>=15160000)scale[2]*=.35;
    const Int pivot=2*q*q/(b.lo[1]+b.hi[1]);
    scale[3]=.085*min(double(q),double(hi-lo))*min(1.,double(pivot)/lo);
    if(hi<pivot)scale[3]*=1.8;
    if(hi>3*pivot&&lo>pivot)scale[3]*=2.;
    int axis=int(max_element(scale,scale+4)-scale);
    if(axis==3){
        Int mid=lo==loW && hi==hiW && lo+10000<pivot && pivot<hi-10000 ? pivot : Int(sqrt(double(lo)*hi));
        if(mid<=lo||mid>=hi)mid=(lo+hi)/2;
        assert(lo<mid&&mid<hi);
        visit(b,cell,stats,lo,mid,depth+1);
        visit(b,cell,stats,mid,hi,depth+1);
    }else{
        Int mid=(b.hi[axis]+b.lo[axis])/2;
        assert(b.lo[axis]<mid&&mid<b.hi[axis]);
        Box lower=b,upper=b;
        lower.hi[axis]=upper.lo[axis]=mid;
        visit(lower,cell,stats,lo,hi,depth+1);
        visit(upper,cell,stats,lo,hi,depth+1);
    }
}
int main(int argc,char **argv){
    if(argc>2){cerr<<"Usage: multi [mesh.txt]\n";return 2;}
    check_inversion();
    read_mesh(argc>1?argv[1]:"mesh.txt");
    assert(loW*Snum<=Rnum*q && hiW*Rnum>=Snum*q);
    constexpr int roots=(n[0]-1)*(n[1]-1)*(n[2]-1);
    vector<Log> runs(roots);
    #pragma omp parallel for schedule(dynamic,1) num_threads(6)
    for(int t=0;t<roots;++t){
        int k=t%(n[2]-1),j=t/(n[2]-1)%(n[1]-1),i=t/((n[2]-1)*(n[1]-1));
        Box b{{grid[0][i],grid[1][j],grid[2][k]},
              {grid[0][i+1],grid[1][j+1],grid[2][k+1]}};
        visit(b,{i,j,k},runs[t],loW,hiW);
        #ifdef PROGRESS
        if(t%300==0){
            #pragma omp critical
            cerr<<"pos "<<t<<" "<<runs[t].nodes<<endl;
        }
        #endif
    }
    Log all;
    for(auto &v:runs){
        if(!v.gaps)assert(v.nodes==2*(v.leaves+v.gaps)-1);
        all.nodes+=v.nodes;
        all.leaves+=v.leaves;
        all.gaps+=v.gaps;
        all.regimes+=v.regimes;
        all.record(v.worst,v.place,v.wl,v.wr);
        all.maxCost=max(v.maxCost,all.maxCost);
        all.depth=max(all.depth,v.depth);
    }
    cout<<"target "<<Rnum<<"/100000 roots "<<roots<<" nodes "<<all.nodes<<" leaves "<<all.leaves
        <<" gaps "<<all.gaps<<" depth "<<all.depth<<'\n'
        <<"regimes "<<all.regimes<<" slope controls "<<6*all.regimes
        <<" support bounds "<<6*33*all.regimes<<'\n'
        <<"largest integrated relaxation cost "<<all.maxCost<<"/"<<3*K<<'\n'
        <<"largest upper bound "<<decimal(all.worst)<<"/"<<decimal(den)
        <<" = "<<setprecision(16)<<double(all.worst)/double(den)<<'\n'
        <<"box (units of 1e-7) ";
    show(cout,all.place);
    cout<<"sigma (units of 1e-7) "<<all.wl<<" "<<all.wr<<endl;
    if(all.gaps || !all.leaves || all.worst>=target){cout<<"FAIL\n";return 1;}
    cout<<"PASS\n";
    return 0;
}

