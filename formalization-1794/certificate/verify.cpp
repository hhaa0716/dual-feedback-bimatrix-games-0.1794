#include "simplex.h"
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <chrono>
#include <vector>
#include <numeric>
#include <iomanip>
#include <cstdlib>
#include <string>
#ifdef _OPENMP
#include <omp.h>
#endif
#ifdef NDEBUG
#error Enable assertions
#endif
using I=int64_t;
using W=__int128;
constexpr int U=29,V=35,Z=36;
constexpr I Q=10000000,D=100000000;
constexpr int T[12]={0,960,1520,1664,1785,1900,2060,2284,2528,2720,2900,3060};
using Mass=array<int,44>;
Mass M[U][V][Z];
I A[U],B[V],C[Z];
struct Part {I a,b,z;};
struct Box {Part l,h;};
struct Cell {int i,j,k;};
struct Info {
    I tests=0,passed=0,gaps=0;
    W worst=-W(100000000000000LL)*10000000000000LL;
    int depth=0;
    Box where{};
    Cell cell{};
};
string wide(W n){
    if(n<0)return "-"+wide(-n);
    if(n<10)return string(1,char('0'+int(n)));
    return wide(n/10)+wide(n%10);
}
// Only proposes an integer mass vector. All acceptance tests are exact.
Mass candidate(const Box &u,Cell c){
 double a=(.5*(u.l.a+u.h.a)-A[c.i])/(A[c.i+1]-A[c.i]);
 double b=(.5*(u.l.b+u.h.b)-B[c.j])/(B[c.j+1]-B[c.j]);
 double z=(.5*(u.l.z+u.h.z)-C[c.k])/(C[c.k+1]-C[c.k]);
 double w[44]={};
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<2;k++){
    double rate=(i?a:1-a)*(j?b:1-b)*(k?z:1-z);
    auto &x=M[c.i+i][c.j+j][c.k+k];
    for(int l=0;l<44;l++)w[l]+=rate*x[l];
 }
 Mass out;
 for(int l=0;l<44;l++)out[l]=lround(w[l]);
 *max_element(out.begin(),out.end())+=D-accumulate(out.begin(),out.end(),I(0));
 assert(accumulate(out.begin(),out.end(),I(0))==D&&*min_element(out.begin(),out.end())>=0);
 return out;
}
// Three scale factors. Endpoints a,b,z use Q, mass uses D.
// Parameters before polarization and all support constraints use P.
constexpr I P=1000000000000LL, RD=17940, SD=82060;
constexpr I WIDTH=3060, K0=WIDTH*D, LAM=12*K0;
constexpr W UNIT=W(P)*LAM;
constexpr I ONE=100000;
constexpr int X[]={220,450,650,800,900,1000,1150,1400,1700,2000,2500,3500,4600};
constexpr int Y[]={260,205,140,115,95,86,78,68,61,55,50,41,31};
I base(I b){
 if(b<=220*(Q/1000))return 260*(P/1000);
 for(int k=1;k<=12;k++){
   I hi=X[k]*(Q/1000),lo=X[k-1]*(Q/1000);
   if(b<=hi)return (P/1000)*((hi-b)*Y[k-1]+(b-lo)*Y[k])/(hi-lo);
 }
 abort();
}
I mul(I a,I b){return I(W(a)*b/P);}
I raw(I a,I b){
 return P/4+162*(a-Q)*(P/Q/1000)+21*(min(b,18*Q/10)-Q)*(P/Q/1000);
}
struct Param{I a,m,c,am,ac;};
Param blossom(Box u,int i,int j,int clip){
 Param p={0,0,0,0,0};
 for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(x!=y)for(int o=0;o<2;o++){
    I a=(x<i?u.h.a:u.l.a)*(P/Q);
    I am=y<i?u.h.a:u.l.a;
    I at=((3-x-y)<i?u.h.a:u.l.a)*(P/Q);
    I bm=o<j?u.h.b:u.l.b,bt=1-o<j?u.h.b:u.l.b;
    I m=P-(clip==1?160*(P/1000):clip==2?405*(P/1000):raw(am,bm));
    I c=mul(m,mul(min(at+P/20,13*P/10),base(bt)));
    assert(0<m&&m<P&&0<=c&&c<=m);
    p.a+=a;p.m+=m;p.c+=c;p.am+=mul(a,m);p.ac+=mul(a,c);
 }
 return p;
}
struct Cost{I w,S,U,J,F;};
using Kernel=array<array<Cost,2>,33>;
Kernel kernel(const Mass&g){
 Kernel out;
 for(int j=0;j<2;j++){
   I cum=0;
   for(int i=0;i<11;i++){
     I h=T[i+1]-T[i],t=T[i];
     I l=g[j*22+i],u=g[j*22+11+i];
     for(int o=0;o<3;o++){
       I w=o==0?2*l:o==1?l+u:2*u;
       I s=t*w+h*(cum+(o==0?0:o==1?2*l:l+3*u));
       out[3*i+o][j]={WIDTH*w,s,i<4?s:T[4]*w,j?0:h*D,j||i>=4?0:h*D};
     }
     cum+=l+u;
   }
 }
 return out;
}
struct Constraints {I b,bp,z,zp,cap,cost;};
W calc(const Param&p,const Kernel&F,const Constraints&s,I dp,ostream* trace){
 // sum in units of 3*UNIT. Round the anchor upwards.
 W num=W(p.a-p.am)*s.cost*dp*WIDTH;
 W sum=3*((num>=0?(num+P-1)/P:num/P)-W(RD)*(24*P-p.m+p.a)*(K0/ONE));
 double data[10]={double(s.b)/P,max(0.,double(s.bp)/P),double(s.z)/P,max(0.,double(s.zp)/P),0,1,1,double(s.cap)/P,0,0};
 for(auto &seg:F){
    double coeff[8],res[17];W c[8];
    for(int j=0;j<2;j++){
       auto &x=seg[j]; auto d=c+4*j;
       d[2]=-W(p.c)*x.U; d[3]=W(p.ac)*(x.F-x.U);
       d[0]=W(12*P)*x.w-W(p.m)*x.S-d[2];
       d[1]=W(p.am)*(x.J-x.S)-d[3];
    }
    for(int k=0;k<8;k++)coeff[k]=double(c[k])/double(UNIT);
    if(supports(1,coeff,data,res))return 30*UNIT;
    I d[6];
    for(int k=0;k<6;k++){
       assert(isfinite(res[k+8])&&fabs(res[k+8])<10);
       d[k]=max(I(0),I(llround(res[k+8]*LAM)));
       assert(d[k]>=0&&d[k]<=10*LAM);
    }
    if(trace)for(I lam:d)*trace<<lam<<' ';
    assert((d[0]+d[1])*WIDTH<=1000*LAM*115);
    c[0]-=W(d[0])*P+W(d[2])*s.z;
    c[1]-=W(d[0])*s.b+W(d[2])*P;
    c[2]+=W(d[0]-d[4])*P-W(d[3])*s.z;
    c[3]-=W(d[3]+d[4])*P;
    c[4]-=W(d[1])*P;
    c[5]+=W(d[2])*P-W(d[1])*s.b;
    c[6]+=W(d[1]-d[5])*P;
    c[7]+=W(d[3]-d[5])*P;
    sum+=W(d[0]+d[1])*s.bp+W(d[2]+d[3])*s.zp+W(d[4]+d[5])*s.cap;
    for(auto x:c)sum+=max(W(0),x);
 }
 return sum;
}
constexpr W threshold=-3*(UNIT/1000000)*5;
W eval(const Box&u,Cell c,ostream*trace=nullptr){
 auto mass=candidate(u,c);
 if(trace){
   auto [l,h]=u;
   *trace<<l.a<<' '<<h.a<<' '<<l.b<<' '<<h.b<<' '<<l.z<<' '<<h.z<<'\n';
   for(auto x:mass)*trace<<x<<' ';
   *trace<<'\n';
 }
 auto F=kernel(mass);
 I dp=accumulate(mass.begin()+22,mass.end(),I(0));
 auto [l,h]=u;
 Constraints s={SD*h.b+RD*l.b,SD*h.b-RD*Q,SD*h.z+RD*l.z,SD*h.z-RD*Q,
     2*P-2180000*(P/Q),min(P,(SD-RD)*h.z-RD*Q)};
 W best=-50*UNIT;
 for(int clip=0;clip<3;clip++){
   if(clip==0&&(raw(l.a,l.b)>405*(P/1000)||raw(h.a,h.b)<160*(P/1000)))continue;
   if(clip==1&&raw(l.a,l.b)>160*(P/1000))continue;
   if(clip==2&&raw(h.a,h.b)<405*(P/1000))continue;
   for(int i:{0,3,1,2})for(int j:{0,2,1}){
     Param p=blossom(u,i,j,clip);
     if(trace)*trace<<clip<<' '<<i<<' '<<j<<' ';
     best=max(best,calc(p,F,s,dp,trace));
     if(trace)*trace<<'\n';
     if(best>=threshold)return best;
   }
 }
 assert(best>-20*UNIT);return best;
}
template<int n>void check_axis(I(&a)[n]){
 assert(a[0]==2180000&&a[n-1]==46000000);
 assert(a[0]*SD<=Q*RD&&a[n-1]*RD>=Q*SD);
 for(int i=1;i<n;i++)assert(a[i]>a[i-1]);
}
void check_data(){
 check_axis(A);check_axis(B);check_axis(C);
 assert(binary_search(A,A+U,12500000)&&binary_search(B,B+V,18000000));
 for(int x:X)assert(binary_search(B,B+V,x*(Q/1000)));
 for(int i=0;i<11;i++)assert(T[i+1]-T[i]>=115);
 for(auto &a:M)for(auto &b:a)for(auto &g:b){
    assert(accumulate(g.begin(),g.end(),I(0))==D&&*min_element(g.begin(),g.end())>=0);
 }
}
void solve(Box x,Cell c,Info &v,int dep=0){
 v.tests++;v.depth=max(v.depth,dep);
 auto [l,h]=x;
 W exact=eval(x,c); double val=double(exact)/double(3*UNIT);
 if(exact<threshold){v.passed++;if(exact>v.worst){v.worst=exact;v.where=x;v.cell=c;}return;}
 if(dep>=17){
   if(v.gaps++==0){
    #pragma omp critical
    cerr<<"gap "<<c.i<<" "<<c.j<<" "<<c.k<<" "<<l.a<<" "<<l.b<<" "<<l.z<<" "<<val<<endl;
   }
   return;
 }
 Box p=x,q=x;
 double a=(h.a-l.a)*.9,b=(h.b-l.b)*min(1.25,1.05*Q/l.b),z=(h.z-l.z)*min(1.4,1.35*Q/l.z);
 if(l.z>=18437500)z*=.35;
 if(l.b>=18000000)b*=.7;
 if(a>=b&&a>=z)p.h.a=q.l.a=(h.a+l.a)/2;
 else if(b>=z)p.h.b=q.l.b=(h.b+l.b)/2;
 else p.h.z=q.l.z=(h.z+l.z)/2;
 solve(p,c,v,dep+1);solve(q,c,v,dep+1);
}
int main(){
 ifstream in("mesh.txt");
 for(auto &x:A)in>>x;
 for(auto &x:B)in>>x;
 for(auto &x:C)in>>x;
 for(auto &a:M)for(auto &b:a)for(auto &g:b)for(auto &d:g)in>>d;
 assert(in);
 check_data();
 int lo=0,hi=U-1;
 
 Info all;
 #pragma omp parallel for schedule(dynamic,1) num_threads(7)
 for(int i=lo;i<hi;i++){
   Info v;
   for(int j=0;j<V-1;j++)for(int k=0;k<Z-1;k++)solve({{A[i],B[j],C[k]},{A[i+1],B[j+1],C[k+1]}},{i,j,k},v);
   #pragma omp critical
   {
    cout<<"a "<<i<<" nodes "<<v.tests<<" leaves "<<v.passed<<" gaps "<<v.gaps<<" depth "<<v.depth<<" worst "<<setprecision(12)<<(double(v.worst)/double(3*UNIT))<<endl;
    all.tests+=v.tests;all.passed+=v.passed;all.gaps+=v.gaps;if(v.worst>all.worst){all.worst=v.worst;all.where=v.where;all.cell=v.cell;}
   }
 }
 cout<<"all "<<all.tests<<" leaves "<<all.passed<<" gaps "<<all.gaps<<" worst "<<(double(all.worst)/double(3*UNIT))<<endl;
 assert(!all.gaps && all.passed>0 && all.worst<threshold);
 cout<<"upper numerator "<<wide(all.worst)<<" denominator "<<wide(3*UNIT)<<endl;
 ofstream tr("tight.txt");
 W actual=eval(all.where,all.cell,&tr);
 tr.flush();assert(tr && actual==all.worst);
 cout<<"PASS"<<endl; return all.gaps?2:0;
}

