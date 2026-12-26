// Independent search (verification).  5 x p difference matrices over Z_p carrying a relation of
// maximal degree exactly n (n = 4, or n = 3 as positive control).
// usage: vsrch p type n from to tlim_sec     type 2: supp c = 5 rows;  type 1: supp c = rows 1..4, b_5 = 1;
// type 0: supp c = rows 1..4, b_5 = 0;  type 3: supp c = rows 1..3, b_4 = 1, b_5 = par
// Relation f_j(X) = sum_d u_{j,d} X^d/d!,  u_{j,n} = c_j, u_{j,n-1} = b_j (fixed), u_{j,d} (d<=n-2) unknown.
// Conditions for a column x:  E_i(x) = sum_j f_j^{(i)}(x_j) = 0, i = 0..n.
// Columns are taken in the order t = x_1 - x_2 = 0,1,2,...; x_1 = 0.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <algorithm>
#include <array>
#include <windows.h>
using namespace std;
typedef long long ll;
int p, type_, n, NU;
int inv_[64], ifact[8];
int c[5], b[5], Aval;
struct Sys { int piv[12]; int row[12][13]; int nr; };
vector<array<int,5>> cand[64];
ll acc[70]; ll found, tested;
int col[64][5];
int maxdepth;
static inline int md(ll a){ a%=p; if(a<0)a+=p; return (int)a; }
int pw(int a,int e){ ll r=1,x=a; while(e){ if(e&1) r=r*x%p; x=x*x%p; e>>=1;} return (int)r; }
bool addrow(Sys&S, int*r){ // r has NU+1 entries; returns false if inconsistent
    for(int k=0;k<NU;k++) if(r[k]){
        if(S.piv[k]>=0){ int f=r[k]; int*q=S.row[S.piv[k]]; for(int m=k;m<=NU;m++) r[m]=md(r[m]-(ll)f*q[m]); }
        else { int iv=inv_[r[k]]; for(int m=k;m<=NU;m++) r[m]=(int)((ll)r[m]*iv%p); memcpy(S.row[S.nr],r,sizeof(int)*13); S.piv[k]=S.nr++; return true; }
    }
    return r[NU]==0;
}
// build equation E_i for column x into r
void eqn(const int*x,int i,int*r){
    for(int k=0;k<=NU;k++) r[k]=0;
    ll rhs=0;
    for(int j=0;j<5;j++){
        rhs += (ll)c[j]*pw(x[j],n-i)%p*ifact[n-i];
        rhs += (ll)b[j]*pw(x[j],n-1-i)%p*ifact[n-1-i];
        rhs%=p;
        for(int d=max(i,1); d<=n-2; d++) r[(d-1)*5+j]=(int)((ll)pw(x[j],d-i)*ifact[d-i]%p);
    }
    if(i==0) r[NU-1]=1;
    r[NU]=(int)rhs;
}
unsigned long long usedm[10];
void dfs(int d, const Sys&S){
    if(d>maxdepth) maxdepth=d;
    if(d==p){ found++; printf("FOUND c %d %d %d %d %d b5 %d A %d :",c[0],c[1],c[2],c[3],c[4],b[4],Aval);
        for(int j=0;j<5;j++){ for(int l=0;l<p;l++) printf(" %d",col[l][j]); printf(" |"); } printf("\n"); fflush(stdout); return; }
    for(auto&x:cand[d]){
        tested++;
        int df[10]; int q=0; bool ok=true;
        for(int i=0;i<5&&ok;i++) for(int j=i+1;j<5;j++){ int v=x[i]-x[j]; if(v<0)v+=p; df[q]=v; if(usedm[q]>>v&1){ok=false;break;} q++; }
        if(!ok) continue;
        Sys T=S; int r[13]; bool cons=true;
        for(int i=0;i<=n-3&&cons;i++){ eqn(x.data(),i,r); cons=addrow(T,r); }
        if(!cons) continue;
        acc[d]++;
        for(int k=0;k<10;k++) usedm[k]|=1ULL<<df[k];
        memcpy(col[d],x.data(),sizeof(int)*5);
        dfs(d+1,T);
        for(int k=0;k<10;k++) usedm[k]&=~(1ULL<<df[k]);
    }
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); type_=atoi(argv[2]); n=atoi(argv[3]); int from=atoi(argv[4]), to=atoi(argv[5]); double tlim=atof(argv[6]);
    NU=5*(n-2)+1;
    for(int a=1;a<p;a++) inv_[a]=pw(a,p-2);
    ifact[0]=1; for(int k=1;k<8;k++) ifact[k]=(int)((ll)ifact[k-1]*inv_[k%p]%p);
    int nonsq=2; while(pw(nonsq,(p-1)/2)==1) nonsq++;
    int m = (type_==2)?5:(type_==3?3:4);
    // classes of c: nonzero entries, sum 0, modulo scalars and permutations
    vector<vector<int>> cls;
    { vector<int> v(m,1);
      while(true){
        int s=0; for(int x:v) s+=x;
        if(s%p==0){
            vector<int> best;
            for(int lam=1;lam<p;lam++){ vector<int> w(m); for(int i=0;i<m;i++) w[i]=v[i]*lam%p; sort(w.begin(),w.end()); if(best.empty()||w<best) best=w; }
            vector<int> sv=v; // v itself canonical?
            if(sv==best) cls.push_back(v);
        }
        int i=m-1; while(i>=0 && v[i]==p-1){ i--; }
        if(i<0) break; v[i]++; for(int k=i+1;k<m;k++) v[k]=1;
      } }
    vector<int> pars; // second parameter: kappa class (type 2) or just one (type 1)
    if(type_==2||type_==0){ pars={0,1,nonsq}; } else if(type_==3){ for(int v=0;v<p;v++) pars.push_back(v); } else pars={0};
    int ncases=cls.size()*pars.size();
    printf("START p %d type %d n %d classes %d ncases %d nonsq %d\n",p,type_,n,(int)cls.size(),ncases,nonsq); fflush(stdout);
    clock_t t0=clock(); double w0=GetTickCount64()/1000.0;
    ll totacc[70]; memset(totacc,0,sizeof totacc); ll totfound=0;
    int ci=0;
    for(auto&cv:cls) for(int par:pars){
        int idx=ci++; if(idx<from||idx>=to) continue;
        if(GetTickCount64()/1000.0-w0>tlim){ printf("TIMEUP before case %d\n",idx); fflush(stdout); return 0; }
        for(int j=0;j<5;j++){ c[j]=(j<m)?cv[j]:0; b[j]=0; }
        int kappa=0;
        if(type_==2||type_==0){ kappa=par; Aval=md(-(ll)kappa*inv_[2]); } else if(type_==3){ b[3]=1; b[4]=par; Aval=0; } else { b[4]=1; Aval=0; }
        // candidates per t: x1=0, x2=-t, hard eq E_{n-1}, and E_{n-2} with sum u_{j,n-2} = Aval
        for(int t=0;t<p;t++){ cand[t].clear();
            for(int x3=0;x3<p;x3++)for(int x4=0;x4<p;x4++)for(int x5=0;x5<p;x5++){
                int x[5]={0,md(-t),x3,x4,x5};
                ll e1=0,e2=Aval; for(int j=0;j<5;j++){ e1+= (ll)c[j]*x[j]+b[j]; e2+= (ll)c[j]*x[j]%p*x[j]%p*inv_[2] + (ll)b[j]*x[j]; }
                if(e1%p==0 && e2%p==0) cand[t].push_back({x[0],x[1],x[2],x[3],x[4]});
            } }
        Sys S; S.nr=0; for(int k=0;k<12;k++) S.piv[k]=-1;
        int r[13]; for(int k=0;k<=NU;k++) r[k]=0; for(int j=0;j<5;j++) r[(n-3)*5+j]=1; r[NU]=md(-Aval); addrow(S,r); // sum_j u_{j,n-2} - Aval = 0
        memset(acc,0,sizeof acc); found=0; tested=0; maxdepth=0; memset(usedm,0,sizeof usedm);
        dfs(0,S);
        ll tot=0; for(int d=0;d<p;d++){ tot+=acc[d]; totacc[d]+=acc[d]; } totfound+=found;
        printf("CASE %d c %d %d %d %d %d par %d accepted %lld tested %lld found %lld maxdepth %d cpu %.0f\n",idx,c[0],c[1],c[2],c[3],c[4],par,tot,tested,found,maxdepth,(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);
    }
    printf("ACCEPTED_BY_DEPTH"); for(int d=0;d<p&&totacc[d];d++) printf(" %lld",totacc[d]); printf("\n");
    printf("DONE p %d type %d n %d cases [%d,%d) totalfound %lld cpu %.0f wall %.0f\n",p,type_,n,from,min(to,ncases),totfound,(double)(clock()-t0)/CLOCKS_PER_SEC,GetTickCount64()/1000.0-w0);
    return 0;
}
