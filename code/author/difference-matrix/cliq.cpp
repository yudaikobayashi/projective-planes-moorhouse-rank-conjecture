// All k x p difference matrices over Z_p (k>=4), normalised: rows 0, l, sigma_3 < sigma_4 < ... (orthomorphisms fixing 0, pairwise
// "orthogonal" = difference is a permutation).  For each, test the Moorhouse conjecture in the polynomial form:
//   no relation sum_j f_j(m + D_j(l)) = 0 with max deg f_j = k-1   (i.e. dim Sol(deg<=k-1) == dim Sol(deg<=k-2)).
// usage: cliq p kmax out.txt [tlim] [first_lo first_hi]   (optional range of the index of sigma_3, for splitting/resume)
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <cstring>
#include <windows.h>
using namespace std;
int p,kmax,tl; time_t t0; vector<vector<unsigned char>> O; int sg[64]; bool usedv[64],usedd[64];
long long cnt[64], viol[64]; FILE* fo; int inv[64], binom[64][64];
void rec(int l){ if(l==p){ O.push_back(vector<unsigned char>(sg,sg+p)); return; }
    for(int v=1;v<p;v++){ if(usedv[v]) continue; int d=(v-l+p)%p; if(usedd[d]) continue;
        usedv[v]=usedd[d]=true; sg[l]=v; rec(l+1); usedv[v]=usedd[d]=false; } }
bool orth(const vector<unsigned char>&a,const vector<unsigned char>&b){ unsigned long long m=0;
    for(int l=0;l<p;l++){ int d=(a[l]-b[l]+p)%p; if((m>>d)&1) return false; m|=1ULL<<d; } return true; }
static int M[64*20][20*20];
int soldim(const unsigned char** D,int k,int n){ // unknown a[j][r], r=0..n ; eq (l,i): sum_j sum_{r>=i} a[j][r] C(r,i) D_j(l)^{r-i} = 0
    int nc=k*(n+1), nr=0;
    for(int l=0;l<p;l++) for(int i=0;i<=n;i++){ int* row=M[nr++]; memset(row,0,sizeof(int)*nc);
        for(int j=0;j<k;j++){ int pw=1; for(int r=i;r<=n;r++){ row[j*(n+1)+r]=binom[r][i]*pw%p; pw=pw*D[j][l]%p; } } }
    int rk=0;
    for(int c=0;c<nc && rk<nr;c++){ int pv=-1; for(int i=rk;i<nr;i++) if(M[i][c]){pv=i;break;} if(pv<0) continue;
        if(pv!=rk) for(int x=0;x<nc;x++){int t=M[rk][x];M[rk][x]=M[pv][x];M[pv][x]=t;}
        int iv=inv[M[rk][c]]; for(int x=c;x<nc;x++) M[rk][x]=M[rk][x]*iv%p;
        for(int i=rk+1;i<nr;i++) if(M[i][c]){ int f=M[i][c]; for(int x=c;x<nc;x++) M[i][x]=(M[i][x]+(p-f)*M[rk][x])%p; }
        rk++; }
    return nc-rk;
}
vector<unsigned char> row0,row1; const unsigned char* D[64]; int idx[64];
void check(int k){
    cnt[k]++;
    int a=soldim(D,k,k-1), b=soldim(D,k,k-2);
    if(a!=b){ viol[k]++; fprintf(fo,"VIOLATION k %d p %d dims %d %d :",k,p,a,b);
        for(int j=0;j<k;j++){ for(int l=0;l<p;l++) fprintf(fo," %d",D[j][l]); fprintf(fo," |"); } fprintf(fo,"\n"); fflush(fo); }
    if((cnt[k]&0xFFF)==0 && time(0)-t0>tl){ fprintf(fo,"TIMEOUT at first index %d\n",idx[2]); fclose(fo); ExitProcess(3); }
}
void ext(int k,const vector<int>& cand){ // D[0..k-1] chosen; cand = indices > last orthogonal to all chosen
    if(k>=4) check(k);
    if(k==kmax) return;
    for(size_t a=0;a<cand.size();a++){ int i=cand[a]; D[k]=O[i].data(); idx[k]=i; vector<int> nc;
        if(k+1<kmax) for(size_t b=a+1;b<cand.size();b++) if(orth(O[i],O[cand[b]])) nc.push_back(cand[b]);
        ext(k+1,nc); }
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); kmax=atoi(argv[2]); fo=fopen(argv[3],"w"); tl=argc>4?atoi(argv[4]):1700; t0=time(0);
    for(int a=1;a<p;a++) for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b;
    for(int r=0;r<64;r++){ binom[r][0]=1; for(int i=1;i<=r;i++) binom[r][i]=(binom[r-1][i-1]+(i<=r-1?binom[r-1][i]:0))%p; }
    sg[0]=0; usedv[0]=usedd[0]=true; rec(1);
    int lo=argc>5?atoi(argv[5]):0, hi=argc>6?atoi(argv[6]):(int)O.size();
    row0.assign(p,0); row1.resize(p); for(int l=0;l<p;l++) row1[l]=l; D[0]=row0.data(); D[1]=row1.data();
    for(int i=lo;i<hi && i<(int)O.size();i++){ D[2]=O[i].data(); idx[2]=i; vector<int> nc;
        for(int j=i+1;j<(int)O.size();j++) if(orth(O[i],O[j])) nc.push_back(j);
        ext(3,nc); }
    fprintf(fo,"DONE p %d kmax %d north %d range %d %d sec %ld\n",p,kmax,(int)O.size(),lo,hi,(long)(time(0)-t0));
    for(int k=4;k<=kmax;k++) fprintf(fo," k %d matrices %lld violations %lld\n",k,cnt[k],viol[k]);
    fclose(fo); return 0;
}
