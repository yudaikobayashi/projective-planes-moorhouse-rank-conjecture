// bf5: brute force over ALL 5 x p difference matrices (normal form rows 0, l, s3<s4<s5, s(0)=0), independent of k5srch.
// For each: (a) is there a relation of degree <= 3 whose X^3-coefficient vector has full support?  (printed as F3 ...)
//           (b) is there a relation of max degree exactly 4?  (printed as VIOL4 ...)
// usage: bf5 p out.txt [tlim]
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <cstring>
#include <windows.h>
using namespace std;
int p,tl; time_t t0; vector<vector<unsigned char>> O; int sg[64]; bool usedv[64],usedd[64];
long long cnt5, nf3, nv4; FILE* fo; int inv[64], binom[64][64];
void rec(int l){ if(l==p){ O.push_back(vector<unsigned char>(sg,sg+p)); return; }
    for(int v=1;v<p;v++){ if(usedv[v]) continue; int d=(v-l+p)%p; if(usedd[d]) continue;
        usedv[v]=usedd[d]=true; sg[l]=v; rec(l+1); usedv[v]=usedd[d]=false; } }
bool orth(const vector<unsigned char>&a,const vector<unsigned char>&b){ unsigned long long m=0;
    for(int l=0;l<p;l++){ int d=(a[l]-b[l]+p)%p; if((m>>d)&1) return false; m|=1ULL<<d; } return true; }
static int M[64*8][64];
// unknown a[j][r], r=0..n (coefficient of X^r); equation (l,i): sum_j sum_{r>=i} a[j][r] C(r,i) D_j(l)^{r-i} = 0.  excl = unknown index forced 0 (or -1)
int soldim(const unsigned char** D,int k,int n,int excl){
    int nc=k*(n+1), nr=0;
    for(int l=0;l<p;l++) for(int i=0;i<=n;i++){ int* row=M[nr++]; memset(row,0,sizeof(int)*nc);
        for(int j=0;j<k;j++){ int pw=1; for(int r=i;r<=n;r++){ row[j*(n+1)+r]=binom[r][i]*pw%p; pw=pw*D[j][l]%p; } }
        if(excl>=0) row[excl]=0; }
    int rk=0;
    for(int c=0;c<nc && rk<nr;c++){ int pv=-1; for(int i=rk;i<nr;i++) if(M[i][c]){pv=i;break;} if(pv<0) continue;
        if(pv!=rk) for(int x=0;x<nc;x++){int t=M[rk][x];M[rk][x]=M[pv][x];M[pv][x]=t;}
        int iv=inv[M[rk][c]]; for(int x=c;x<nc;x++) M[rk][x]=M[rk][x]*iv%p;
        for(int i=rk+1;i<nr;i++) if(M[i][c]){ int f=M[i][c]; for(int x=c;x<nc;x++) M[i][x]=(M[i][x]+(p-f)*M[rk][x])%p; }
        rk++; }
    return nc-rk - (excl>=0?1:0);
}
const unsigned char* D[8];
void check(){
    cnt5++;
    int d4=soldim(D,5,4,-1), d3=soldim(D,5,3,-1);
    if(d4!=d3){ nv4++; fprintf(fo,"VIOL4 :"); for(int j=0;j<5;j++){ for(int l=0;l<p;l++) fprintf(fo," %d",D[j][l]); fprintf(fo," |"); } fprintf(fo,"\n"); }
    bool full=true; for(int j=0;j<5 && full;j++) if(soldim(D,5,3,j*4+3)==d3) full=false;
    if(full){ nf3++; fprintf(fo,"F3 :"); for(int j=0;j<5;j++){ for(int l=0;l<p;l++) fprintf(fo," %d",D[j][l]); fprintf(fo," |"); } fprintf(fo,"\n"); }
    if((cnt5&0xFF)==0 && time(0)-t0>tl){ fprintf(fo,"TIMEOUT\n"); fclose(fo); ExitProcess(3); }
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); fo=fopen(argv[2],"w"); tl=argc>3?atoi(argv[3]):1700; t0=time(0);
    for(int a=1;a<p;a++) for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b;
    for(int r=0;r<64;r++){ binom[r][0]=1; for(int i=1;i<=r;i++) binom[r][i]=(binom[r-1][i-1]+(i<=r-1?binom[r-1][i]:0))%p; }
    sg[0]=0; usedv[0]=usedd[0]=true; rec(1);
    vector<unsigned char> row0(p,0),row1(p); for(int l=0;l<p;l++) row1[l]=l; D[0]=row0.data(); D[1]=row1.data();
    int N=O.size();
    for(int i=0;i<N;i++){ D[2]=O[i].data(); vector<int> c1; for(int j=i+1;j<N;j++) if(orth(O[i],O[j])) c1.push_back(j);
        for(size_t a=0;a<c1.size();a++){ D[3]=O[c1[a]].data();
            for(size_t b=a+1;b<c1.size();b++) if(orth(O[c1[a]],O[c1[b]])){ D[4]=O[c1[b]].data(); check(); } } }
    fprintf(fo,"DONE p %d north %d matrices5 %lld F3 %lld VIOL4 %lld sec %ld\n",p,N,cnt5,nf3,nv4,(long)(time(0)-t0));
    fclose(fo); return 0;
}
