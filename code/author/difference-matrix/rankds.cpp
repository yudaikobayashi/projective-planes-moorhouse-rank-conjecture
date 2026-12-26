// Brute force (d,s) for the nets listed by enum4/enum4b: rank mod p of the p^2 x kp point-line incidence matrix (no theory used).
// output line: d s | 4 rows
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <windows.h>
int p, inv[64]; static int M[1024][256];
int rk(int D[][64], int* rows, int k){
    int nc=k*p, nr=0;
    for(int l=0;l<p;l++) for(int m=0;m<p;m++){ int* r=M[nr++]; memset(r,0,sizeof(int)*nc); for(int j=0;j<k;j++) r[j*p+(m+D[rows[j]][l])%p]=1; }
    int r=0;
    for(int c=0;c<nc&&r<nr;c++){ int pv=-1; for(int i=r;i<nr;i++) if(M[i][c]){pv=i;break;} if(pv<0) continue;
        if(pv!=r) for(int x=c;x<nc;x++){int t=M[r][x];M[r][x]=M[pv][x];M[pv][x]=t;}
        int iv=inv[M[r][c]]; for(int x=c;x<nc;x++) M[r][x]=M[r][x]*iv%p;
        for(int i=r+1;i<nr;i++) if(M[i][c]){ int f=p-M[i][c]; for(int x=c;x<nc;x++) M[i][x]=(M[i][x]+f*M[r][x])%p; }
        r++; }
    return r;
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS); time_t t0=time(0);
    FILE* fi=fopen(argv[1],"r"); FILE* fo=fopen(argv[2],"w"); char buf[4096]; long long n=0; int D[4][64];
    while(fgets(buf,4096,fi)){ if(buf[0]<'0'||buf[0]>'9'){ fprintf(fo,"# %s",buf); continue; }
        char* s=buf; p=strtol(s,&s,10); if(!inv[1]) for(int a=1;a<p;a++) for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b;
        for(int l=0;l<p;l++){ D[0][l]=0; D[1][l]=l; D[2][l]=strtol(s,&s,10); }
        int g2=strtol(s,&s,10), g3=strtol(s,&s,10); for(int l=0;l<p;l++) D[3][l]=(g2*l+g3*D[2][l])%p;
        int all[4]={0,1,2,3}; int d=4*p-rk(D,all,4)-3, sc=0;
        for(int o=0;o<4;o++){ int sub[3],c=0; for(int j=0;j<4;j++) if(j!=o) sub[c++]=j; if(3*p-rk(D,sub,3)-2>0) sc++; }
        fprintf(fo,"%d %d |",d,sc); for(int j=2;j<4;j++){ for(int l=0;l<p;l++) fprintf(fo," %d",D[j][l]); fprintf(fo," |"); } fprintf(fo,"\n"); n++;
        if(time(0)-t0>1700){ fprintf(fo,"# TIMEOUT\n"); fclose(fo); ExitProcess(3);} }
    fprintf(fo,"# RANKDONE %lld sec %ld\n",n,(long)(time(0)-t0)); fclose(fo); return 0;
}
