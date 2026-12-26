// Enumerate ALL normalised 4 x p difference matrices over Z_p whose 4 rows have an affine dependency with full support:
// rows: 0, l, sigma(l) (sigma(0)=0, orthomorphism), g2*l+g3*sigma(l), with g2,g3,1-g2-g3 != 0.
// (Elementary fact: s=0 and d>=1  <=>  such a dependency exists and no other.)  Output: p sigma... g2 g3
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <windows.h>
int p; int sg[64]; bool usedv[64], usedd[64]; long long nsig=0, nout=0; time_t t0; int tl;
FILE* fo;
void test(){
    nsig++;
    if((nsig&0xFFFFF)==0 && time(0)-t0>tl){ fprintf(stderr,"TIMEOUT\n"); fprintf(fo,"TIMEOUT\n"); fclose(fo); ExitProcess(3);}
    for(int g2=1;g2<p;g2++) for(int g3=1;g3<p;g3++){
        if((g2+g3)%p==1) continue;
        unsigned long long m1=0,m2=0,m3=0; bool ok=true;
        for(int l=0;l<p;l++){
            int v=(g2*l+g3*sg[l])%p; int a=(v-l+p)%p, b=(v-sg[l]+p)%p;
            if((m1>>v)&1 || (m2>>a)&1 || (m3>>b)&1){ok=false;break;}
            m1|=1ULL<<v; m2|=1ULL<<a; m3|=1ULL<<b;
        }
        if(ok){ nout++; fprintf(fo,"%d",p); for(int l=0;l<p;l++) fprintf(fo," %d",sg[l]); fprintf(fo," %d %d\n",g2,g3); }
    }
}
void rec(int l){
    if(l==p){ test(); return; }
    for(int v=1;v<p;v++){ if(usedv[v]) continue; int d=(v-l+p)%p; if(usedd[d]) continue;
        usedv[v]=usedd[d]=true; sg[l]=v; rec(l+1); usedv[v]=usedd[d]=false; }
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); tl=argc>3?atoi(argv[3]):1700; t0=time(0); fo=fopen(argv[2],"w");
    sg[0]=0; usedv[0]=usedd[0]=true; rec(1);
    fprintf(fo,"DONE nsig %lld nout %lld sec %ld\n",nsig,nout,(long)(time(0)-t0)); fclose(fo);
    printf("p %d nsig %lld nout %lld sec %ld\n",p,nsig,nout,(long)(time(0)-t0)); return 0;
}
