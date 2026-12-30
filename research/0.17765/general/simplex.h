
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <array>
using namespace std;

int supports(int N, const double *c, const double *p, double *q){
    // c=(N,8), p=(N,10) B,bR,Z,zR,W,wR,C,cR,L, H
    for (int k=0;k<N;k++,c+=8,p+=10,q+=17){
        // rows constraints indexed 0..15, cols variables 0..7, rhs col8, objective row16
        double T[17][9]={}; int a[16],d[8];
        for(int i=0;i<8;i++){T[i][i]=1;T[i][8]=1;T[16][i]=-c[i]; d[i]=i;}
        for(int i=0;i<16;i++)a[i]=8+i;
        for(int i=0;i<=4;i+=4){
            auto &r=T[8+i/4]; r[i]=1;r[i+1]=p[0];r[i+2]=-1;r[8]=p[1];
            auto &u=T[12+i/4]; u[i+2]=1;u[i+3]=p[6]; u[8]=p[7];
        }
        for(int i=0;i<=2;i+=2){
            auto &z=T[10+i/2]; z[i+1]=1;z[i]=p[2]; z[i+5]=-1;z[8]=p[3];
            auto &w=T[14+i/2]; w[i+5]=1;w[i+4]=p[4];w[8]=p[5];
        }
        int it=0;
        while(true){
            int j=-1;double mj=-1.e-11;
            for(int i=0;i<8;i++) if(T[16][i]<mj){j=i;mj=T[16][i];}
            if(j<0)break;
            if(++it>300)return 1;
            int l=-1;double ml=1.e80;
            for(int i=0;i<16;i++) if(T[i][j]>1.e-11){
                double rt=T[i][8]/T[i][j];
                if(l<0||rt<ml-1.e-11||(fabs(rt-ml)<1.e-11&&a[i]<a[l])){ml=rt;l=i;}
            }
            if(l<0)return 2;
            swap(d[j],a[l]);double k=1./T[l][j];T[l][j]=1.;
            for(int e=0;e<=8;e++)T[l][e]*=k;
            for(int i=0;i<=16;i++)if(i!=l){
                double h=T[i][j];if(h==0)continue;T[i][j]=0;
                for(int e=0;e<=8;e++)T[i][e]-=h*T[l][e];
            }
        }
        fill(q,q+17,0.);
        for(int i=0;i<16;i++)if(a[i]<8)q[a[i]]=T[i][8];
        for(int j=0;j<8;j++)if(d[j]>=16)q[8+d[j]-16]=T[16][j];
        q[16]=T[16][8];
    } return 0;
}

