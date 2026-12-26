// Same enumeration as enum4.cpp but (g2,g3) chosen first and sigma built by backtracking with all five
// injectivity constraints (sigma, sigma-l, r4, r4-l, r4-sigma;  r4 = g2*l+g3*sigma).  Much faster.
// usage: enum4b p out.txt [tlim] [g2lo g2hi]
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <windows.h>
int p,g2,g3; int sg[64]; bool u[5][64]; long long nodes=0,nout=0; time_t t0; int tl; FILE* fo;
void rec(int l){
    if(l==p){ nout++; fprintf(fo,"%d",p); for(int x=0;x<p;x++) fprintf(fo," %d",sg[x]); fprintf(fo," %d %d\n",g2,g3); return; }
    if(((++nodes)&0xFFFFFF)==0 && time(0)-t0>tl){ fprintf(fo,"TIMEOUT g2 %d g3 %d\n",g2,g3); fclose(fo); ExitProcess(3); }
    for(int v=1;v<p;v++){ if(u[0][v]) continue; int a=(v-l+p)%p; if(u[1][a]) continue;
        int r=(g2*l+g3*v)%p; if(u[2][r]) continue; int b=(r-l+p)%p; if(u[3][b]) continue; int c=(r-v+p)%p; if(u[4][c]) continue;
        u[0][v]=u[1][a]=u[2][r]=u[3][b]=u[4][c]=true; sg[l]=v; rec(l+1); u[0][v]=u[1][a]=u[2][r]=u[3][b]=u[4][c]=false; }
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); fo=fopen(argv[2],"w"); tl=argc>3?atoi(argv[3]):1700; t0=time(0);
    int lo=argc>4?atoi(argv[4]):1, hi=argc>5?atoi(argv[5]):p;
    for(g2=lo;g2<hi;g2++){ for(g3=1;g3<p;g3++){ if((g2+g3)%p==1) continue;
        for(int i=0;i<5;i++) u[i][0]=true; sg[0]=0; rec(1); }
        fprintf(fo,"G2DONE %d\n",g2); fflush(fo); }
    fprintf(fo,"DONE p %d g2 range %d %d nout %lld nodes %lld sec %ld\n",p,lo,hi,nout,nodes,(long)(time(0)-t0)); fclose(fo);
    printf("p %d nout %lld nodes %lld sec %ld\n",p,nout,nodes,(long)(time(0)-t0)); return 0;
}
