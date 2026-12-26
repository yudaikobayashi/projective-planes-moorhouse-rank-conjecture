// Cyclotomic difference matrices: D_j(l) = b_j[coset(l)] * l, b_j in F_p^e constant on cosets of the index-e subgroup.
// Normalisation: b_1 = 0, b_2[0] = 1, rows 3.. in increasing order.  For every k x p matrix (4<=k<=kmax) test
//   "no relation with max degree k-1"  (<=> Moorhouse's inequality for all (k-1)-subnets; see NOTES.md Lemma A).
// usage: cyc p e kmax out.txt [tlim]
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <cstring>
#include <map>
#include <windows.h>
using namespace std;
int p,e,kmax,tl; time_t t0; int lg[64],cosv[64],inv[64],binom[64][64]; FILE* fo;
vector<vector<int>> C; vector<vector<unsigned char>> R; long long cnt[64],viol[64]; map<int,long long> hist[64];
bool okpair(const vector<int>&a,const vector<int>&b){ int seen=0;
    for(int c=0;c<e;c++){ int g=(a[c]-b[c]+p)%p; if(!g) return false; int t=(lg[g]+c)%e; if((seen>>t)&1) return false; seen|=1<<t; } return true; }
static int M[64*20][20*20];
int soldim(const unsigned char** D,int k,int n){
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
const unsigned char* D[64]; int idx[64];
void check(int k){
    cnt[k]++; int a=soldim(D,k,k-1), b=soldim(D,k,k-2); hist[k][b-(k-1)]++;
    if(a!=b){ viol[k]++; fprintf(fo,"VIOLATION k %d p %d e %d dims %d %d :",k,p,e,a,b);
        for(int j=0;j<k;j++){ for(int l=0;l<p;l++) fprintf(fo," %d",D[j][l]); fprintf(fo," |"); } fprintf(fo,"\n"); fflush(fo); }
    if((cnt[k]&0x3FF)==0 && time(0)-t0>tl){ fprintf(fo,"TIMEOUT (row2 index %d) counts so far:",idx[1]);
        for(int q=4;q<=kmax;q++) fprintf(fo," k%d:%lld/%lld",q,cnt[q],viol[q]); fprintf(fo,"\n"); fclose(fo); ExitProcess(3); }
}
void ext(int k,const vector<int>& cand){
    if(k>=4) check(k);
    if(k==kmax) return;
    for(size_t a=0;a<cand.size();a++){ int i=cand[a]; D[k]=R[i].data(); idx[k]=i; vector<int> nc;
        if(k+1<kmax) for(size_t b=a+1;b<cand.size();b++) if(okpair(C[i],C[cand[b]])) nc.push_back(cand[b]);
        ext(k+1,nc); }
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); e=atoi(argv[2]); kmax=atoi(argv[3]); fo=fopen(argv[4],"w"); tl=argc>5?atoi(argv[5]):1700; t0=time(0);
    for(int a=1;a<p;a++) for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b;
    for(int r=0;r<64;r++){ binom[r][0]=1; for(int i=1;i<=r;i++) binom[r][i]=(binom[r-1][i-1]+(i<=r-1?binom[r-1][i]:0))%p; }
    int g=2; for(;;g++){ int x=1,o=0; do{ x=x*g%p; o++; }while(x!=1); if(o==p-1) break; }
    { int x=1; for(int k=0;k<p-1;k++){ lg[x]=k; cosv[x]=k%e; x=x*g%p; } }
    vector<int> zero(e,0), b(e,0);
    long long tot=1; for(int i=0;i<e;i++) tot*=p;
    for(long long t=0;t<tot;t++){ long long x=t; for(int i=0;i<e;i++){ b[i]=x%p; x/=p; }
        if(okpair(zero,b)){ C.push_back(b); vector<unsigned char> r(p); r[0]=0; for(int l=1;l<p;l++) r[l]=b[cosv[l]]*l%p; R.push_back(r); } }
    vector<unsigned char> row0(p,0); D[0]=row0.data();
    for(int i=0;i<(int)C.size();i++){ if(C[i][0]!=1) continue; D[1]=R[i].data(); idx[1]=i; vector<int> nc;
        for(int j=0;j<(int)C.size();j++) if(j!=i && okpair(C[i],C[j])) nc.push_back(j);
        ext(2,nc); }
    fprintf(fo,"DONE p %d e %d kmax %d cands %d sec %ld\n",p,e,kmax,(int)C.size(),(long)(time(0)-t0));
    for(int k=4;k<=kmax;k++){ fprintf(fo," k %d matrices %lld violations %lld  d-histogram:",k,cnt[k],viol[k]);
        for(auto&h:hist[k]) fprintf(fo," d=%d:%lld",h.first,h.second); fprintf(fo,"\n"); }
    fclose(fo); return 0;
}
