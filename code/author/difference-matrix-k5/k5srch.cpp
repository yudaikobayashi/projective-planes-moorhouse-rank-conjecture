// k5srch: exhaustive search for 5 x p difference matrices over Z_p having a relation
//   sum_j f_j(m + D_j(l)) = 0  of degree n with prescribed leading vector c, organised by (c, kappa).
// type 2: supp c = 5 points (gauge: X^{n-1}-coefficients 0, sum a_j = -kappa/2, kappa in {0,1,nonsquare})
// type 1: supp c = {1,2,3,4}, f_5 of degree exactly 3 (n = 4 only; gauge b_j=0 (j<=4), b_5 = 1, sum a_j = 0)
// type 0: supp c = {1,2,3,4}, f_5 of degree <= 2 (n = 4; b = 0, sum a_j = -kappa/2)
// type 3: supp c = {1,2,3} (n = 4; b_4 = 1, b_5 = 0..p-1, sum a_j = 0; the case b_4 = b_5 = 0 is trivial and not searched)
// Columns are x = D(l) mod 1 with x_1 = 0, x_2 = -t; they lie on the known surface (m^{n-1}, m^{n-2} equations);
// the remaining coefficients are unknowns of a linear system (2 equations per column for n=4, 1 for n=3).
// DFS over t = 0..p-1 with (i) all 10 differences distinct, (ii) linear system consistent.
// usage: k5srch p type n out.txt [tlim_sec]     (resumable: finished cases are logged in out.txt and skipped)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <set>
#include <array>
#include <algorithm>
#include <windows.h>
using namespace std;
typedef long long ll;
int p, type_, n_, NU, tl; time_t t0; int inv_[128];
int c[5], b[5], Aval; // Aval = prescribed value of sum a_j
struct Cand { int x[5]; int r1[13], r2[13]; };
vector<Cand> cand[128];
bool used[10][128]; int pi_[10], pj_[10];
int colx[128][5];
ll nodes, found, maxdepth; FILE* fo; ll acc[130]; // acc[d] = number of accepted partial matrices with d columns (all cases)
struct Sys { int row[12][13]; int piv[12]; int nr; }; // piv[col] = row index or -1
static Sys st[130];
inline int md(ll a){ a%=p; if(a<0) a+=p; return (int)a; }
// returns false if inconsistent
bool addrow(Sys& S, const int* r0){
    int r[13]; memcpy(r, r0, sizeof(int)*(NU+1));
    for(int col=0; col<NU; col++){ if(!r[col]) continue; int pr=S.piv[col];
        if(pr>=0){ int f=r[col]; const int* e=S.row[pr]; for(int x=col;x<=NU;x++) r[x]=md(r[x]-(ll)f*e[x]); }
        else { int iv=inv_[r[col]]; for(int x=col;x<=NU;x++) r[x]=md((ll)r[x]*iv); memcpy(S.row[S.nr], r, sizeof(int)*(NU+1)); S.piv[col]=S.nr++; return true; } }
    return r[NU]==0;
}
void dfs(int t){
    if(t>maxdepth) maxdepth=t;
    acc[t]++;
    if(t==p){ found++; fprintf(fo,"FOUND p %d type %d n %d c %d %d %d %d %d b5 %d A %d :",p,type_,n_,c[0],c[1],c[2],c[3],c[4],b[4],Aval);
        for(int j=0;j<5;j++){ for(int l=0;l<p;l++) fprintf(fo," %d",colx[l][j]); fprintf(fo," |"); } fprintf(fo,"\n"); fflush(fo); return; }
    for(const Cand& cd : cand[t]){
        nodes++;
        bool ok=true; int v[10];
        for(int q=0;q<10;q++){ v[q]=md(cd.x[pi_[q]]-cd.x[pj_[q]]); if(used[q][v[q]]){ ok=false; break; } }
        if(!ok) continue;
        st[t+1]=st[t];
        if(!addrow(st[t+1], cd.r1)) continue;
        if(n_==4 && !addrow(st[t+1], cd.r2)) continue;
        for(int q=0;q<10;q++) used[q][v[q]]=true;
        memcpy(colx[t], cd.x, sizeof(int)*5);
        dfs(t+1);
        for(int q=0;q<10;q++) used[q][v[q]]=false;
    }
}
void run_case(){
    int i2=inv_[2], i6=inv_[6], i24=inv_[24%p];
    for(int t=0;t<p;t++){ cand[t].clear();
        for(int x3=0;x3<p;x3++) for(int x4=0;x4<p;x4++) for(int x5=0;x5<p;x5++){
            int x[5]={0,md(-t),x3,x4,x5};
            ll e1=0,e2=Aval; for(int j=0;j<5;j++){ e1+=c[j]*x[j]+b[j]; e2+=(ll)c[j]*x[j]%p*x[j]%p*i2 + b[j]*x[j]; }
            if(md(e1)||md(e2)) continue;
            Cand cd; memcpy(cd.x,x,sizeof x); memset(cd.r1,0,sizeof cd.r1); memset(cd.r2,0,sizeof cd.r2);
            ll rh1=0, rh2=0;
            for(int j=0;j<5;j++){ ll x2=(ll)x[j]*x[j]%p, x3_=x2*x[j]%p, x4_=x3_*x[j]%p;
                rh1 += (ll)c[j]*x3_%p*i6 + (ll)b[j]*x2%p*i2;
                rh2 += (ll)c[j]*x4_%p*i24 + (ll)b[j]*x3_%p*i6; }
            if(n_==4){
                for(int j=0;j<5;j++){ cd.r1[j]=x[j]; cd.r1[5+j]=1; cd.r2[j]=md((ll)x[j]*x[j]%p*i2); cd.r2[5+j]=x[j]; }
                cd.r2[10]=1; cd.r1[11]=md(-rh1); cd.r2[11]=md(-rh2);
            } else { // n==3 : here c is the X^3/3! coefficient; b must be 0
                for(int j=0;j<5;j++) cd.r1[j]=x[j]; cd.r1[5]=1; cd.r1[6]=md(-rh1);
            }
            cand[t].push_back(cd); } }
    memset(used,0,sizeof used);
    Sys& S=st[0]; S.nr=0; for(int i=0;i<12;i++) S.piv[i]=-1;
    int r[13]; memset(r,0,sizeof r); for(int j=0;j<5;j++) r[j]=1; r[NU]=Aval; addrow(S,r);
    dfs(0);
}
int main(int argc,char**argv){
    SetPriorityClass(GetCurrentProcess(), IDLE_PRIORITY_CLASS);
    p=atoi(argv[1]); type_=atoi(argv[2]); n_=atoi(argv[3]); const char* outn=argv[4]; tl=argc>5?atoi(argv[5]):1700; t0=time(0);
    NU = n_==4 ? 11 : 6;
    for(int a=1;a<p;a++) for(int bb=1;bb<p;bb++) if(a*bb%p==1) inv_[a]=bb;
    { int q=0; for(int i=0;i<5;i++) for(int j=i+1;j<5;j++){ pi_[q]=i; pj_[q]=j; q++; } }
    int ns=2; { bool sq[128]={0}; for(int x=1;x<p;x++) sq[x*x%p]=true; while(sq[ns]) ns++; }
    // canonical classes of c (up to scalar and permutations of the support), and the list of cases (c, b, A = sum a_j)
    int m = type_==2 ? 5 : (type_==3 ? 3 : 4);
    set<array<int,5>> cls;
    { int lim = m==5 ? p*p*p : (m==4 ? p*p : p);
      for(int code=0; code<lim; code++){ int cc[5]={1,code%p,(code/p)%p,(code/p/p)%p,0};
        for(int j=m-1;j<5;j++) cc[j]=0;
        int s=0; for(int j=0;j<m-1;j++) s+=cc[j]; cc[m-1]=md(-s);
        bool nz=true; for(int j=0;j<m;j++) if(!cc[j]) nz=false; if(!nz) continue;
        array<int,5> best; bool first=true;
        for(int mu=1;mu<p;mu++){ array<int,5> a={0,0,0,0,0}; for(int j=0;j<m;j++) a[j]=cc[j]*mu%p; sort(a.begin(),a.begin()+m);
            if(first||a<best){ best=a; first=false; } }
        cls.insert(best); } }
    vector<array<int,11>> cases; // c[5], b[5], Aval
    for(auto& a : cls){
        if(type_==2 || type_==0){ int ks[3]={0,1,ns}; for(int k=0;k<3;k++) cases.push_back({a[0],a[1],a[2],a[3],a[4],0,0,0,0,0,md(-(ll)ks[k]*inv_[2])}); }
        else if(type_==1) cases.push_back({a[0],a[1],a[2],a[3],a[4],0,0,0,0,1,0});
        else for(int b5=0;b5<p;b5++) cases.push_back({a[0],a[1],a[2],a[3],a[4],0,0,0,1,b5,0}); }
    // resume
    vector<char> done(cases.size(),0); ll totfound=0, totnodes=0;
    { FILE* fi=fopen(outn,"r"); if(fi){ char line[1<<16]; while(fgets(line,sizeof line,fi)){ int idx; ll nd,fd; if(sscanf(line,"CASE %d nodes %lld found %lld",&idx,&nd,&fd)==3 && idx<(int)cases.size()){ done[idx]=1; totfound+=fd; totnodes+=nd; } } fclose(fi); } }
    fo=fopen(outn,"a");
    fprintf(fo,"START p %d type %d n %d ncases %d nonsquare %d\n",p,type_,n_,(int)cases.size(),ns); fflush(fo);
    for(int idx=0; idx<(int)cases.size(); idx++){ if(done[idx]) continue;
        if(time(0)-t0>tl){ fprintf(fo,"TIMEOUT before case %d (rerun to resume)\n",idx); fclose(fo); return 3; }
        for(int j=0;j<5;j++){ c[j]=cases[idx][j]; b[j]=cases[idx][5+j]; }
        Aval=cases[idx][10];
        nodes=0; found=0; maxdepth=0; run_case();
        fprintf(fo,"CASE %d nodes %lld found %lld maxdepth %lld c %d %d %d %d %d b4 %d b5 %d kappa %d sec %ld\n",idx,nodes,found,maxdepth,c[0],c[1],c[2],c[3],c[4],b[3],b[4],md(-2*Aval),(long)(time(0)-t0)); fflush(fo);
        totfound+=found; totnodes+=nodes; }
    fprintf(fo,"ACCEPTED (this run only) by depth:"); for(int d=0;d<=p;d++) fprintf(fo," %lld",acc[d]); fprintf(fo,"\n");
    fprintf(fo,"DONE p %d type %d n %d ncases %d totalnodes %lld totalfound %lld\n",p,type_,n_,(int)cases.size(),totnodes,totfound);
    fclose(fo); return 0;
}
