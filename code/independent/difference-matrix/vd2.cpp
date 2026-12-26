// resumable k=4 full enumeration with direct 4-net rank; 3-subnet ranks are direct ranks cached per normalized triple (0,l,s).
// usage: vd2 p seconds   (state in state_p<p>.txt, (2,0) list appended to d2s0_p<p>.txt)
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
using namespace std;
int p; int inv[64];
typedef vector<int> Fn;
int rankOf(const vector<const int*>& cls){
    int k=cls.size(), n=p*p, R=k*p;
    static vector<int> M; M.assign((size_t)R*n,0);
    for(int j=0;j<k;j++) for(int pt=0;pt<n;pt++) M[(size_t)(j*p+cls[j][pt])*n+pt]=1;
    int r=0;
    for(int c=0;c<n && r<R;c++){
        int piv=-1; for(int i=r;i<R;i++) if(M[(size_t)i*n+c]){piv=i;break;}
        if(piv<0) continue;
        if(piv!=r) for(int x=c;x<n;x++) swap(M[(size_t)piv*n+x],M[(size_t)r*n+x]);
        int iv=inv[M[(size_t)r*n+c]];
        for(int i=r+1;i<R;i++){ int f=M[(size_t)i*n+c]; if(!f) continue; f=(p-(f*iv)%p)%p;
            int*a=&M[(size_t)i*n]; int*b=&M[(size_t)r*n];
            for(int x=c;x<n;x++) a[x]=(a[x]+f*b[x])%p; }
        r++;
    }
    return r;
}
vector<int> mkclass(const Fn& D){ vector<int> c(p*p); for(int l=0;l<p;l++)for(int m=0;m<p;m++) c[l*p+m]=(m+D[l])%p; return c; }
vector<Fn> orth;
void gen(Fn& s,int pos,unsigned usedv,unsigned usedd){
    if(pos==p){orth.push_back(s);return;}
    for(int v=1;v<p;v++){ if(usedv>>v&1) continue; int d=((v-pos)%p+p)%p; if(d==0||(usedd>>d&1)) continue;
        s[pos]=v; gen(s,pos+1,usedv|1u<<v,usedd|1u<<d);} }
bool compat(const Fn&a,const Fn&b){ unsigned u=1; for(int l=1;l<p;l++){int d=a[l]-b[l]; if(d<0)d+=p; if(u>>d&1) return false; u|=1u<<d;} return true; }
int main(int argc,char**argv){
    p=atoi(argv[1]); double budget=atof(argv[2]); time_t t0=time(0);
    for(int a=1;a<p;a++)for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b;
    Fn s(p,0); gen(s,1,1,1); int n=orth.size();
    map<Fn,int> idx; for(int i=0;i<n;i++) idx[orth[i]]=i;
    Fn zero(p,0), id(p); for(int l=0;l<p;l++) id[l]=l;
    vector<int> c0=mkclass(zero), c1=mkclass(id);
    vector<signed char> r3(n,-1); // -1 unknown, else 3p-2 - rank (0 or 1)
    auto get3=[&](int i)->int{ if(r3[i]<0){ auto c=mkclass(orth[i]); vector<const int*> v={c0.data(),c1.data(),c.data()}; int R=rankOf(v); if(R!=3*p-3&&R!=3*p-2){printf("UNEXPECTED 3-rank %d\n",R);exit(1);} r3[i]=3*p-2-R; } return r3[i]; };
    auto tri=[&](const Fn&a,const Fn&b)->int{ // 3-net (a,b) + third row: returns index of normalized orthomorphism of rows (0, a, b): l'=a(l)
        Fn t(p); for(int l=0;l<p;l++) t[a[l]]=b[l]; auto it=idx.find(t); if(it==idx.end()){printf("LOOKUP FAIL\n");exit(1);} return it->second; };
    char nm[64]; sprintf(nm,"state_p%d.txt",p);
    int istart=0; map<array<int,3>,long> tally; long cnt=0;
    if(FILE*f=fopen(nm,"r")){ int m; fscanf(f,"%d %ld %d",&istart,&cnt,&m); for(int q=0;q<m;q++){int a,b,c;long v; fscanf(f,"%d %d %d %ld",&a,&b,&c,&v); tally[{a,b,c}]=v;} fclose(f);} 
    char nm2[64]; sprintf(nm2,"d2s0_p%d.txt",p); FILE* f20=fopen(nm2, istart?"a":"w");
    int i=istart;
    for(;i<n;i++){
        if(difftime(time(0),t0)>budget) break;
        auto ci=mkclass(orth[i]); Fn ai(p),bi(p); 
        for(int j=i+1;j<n;j++) if(compat(orth[i],orth[j])){ cnt++;
            auto cj=mkclass(orth[j]);
            vector<const int*> all={c0.data(),c1.data(),ci.data(),cj.data()};
            int R=rankOf(all);
            Fn a(p),b(p); for(int l=0;l<p;l++){a[l]=(orth[i][l]-l+p)%p; b[l]=(orth[j][l]-l+p)%p;}
            int cyc[4]={ get3(tri(a,b)) /*omit row0: rows l,si,sj -> 0,si-l,sj-l*/, get3(tri(orth[i],orth[j])) /*omit row1*/, get3(j), get3(i)};
            int sN=0, mn=1000; for(int o=0;o<4;o++){ sN+=cyc[o]; mn=min(mn,R-(3*p-2-cyc[o])); }
            int d=4*p-3-R; tally[{d,sN,mn}]++;
            if(d==2&&sN==0){ for(int l=0;l<p;l++) fprintf(f20,"%d ",orth[i][l]); for(int l=0;l<p;l++) fprintf(f20,"%d ",orth[j][l]); fprintf(f20,"\n"); }
        }
    }
    fclose(f20);
    FILE*f=fopen(nm,"w"); fprintf(f,"%d %ld %d\n",i,cnt,(int)tally.size()); for(auto&e:tally) fprintf(f,"%d %d %d %ld\n",e.first[0],e.first[1],e.first[2],e.second); fclose(f);
    printf("p=%d orth=%d processed i<%d (%s) count=%ld\n",p,n,i,i==n?"COMPLETE":"partial",cnt);
    long v1=0,v2=0; for(auto&e:tally){ printf(" (d,s)=(%d,%d) min rankdiff=%d (p-3=%d): %ld\n",e.first[0],e.first[1],e.first[2],p-3,e.second); if(e.first[2]<p-3) v1+=e.second; if(e.first[1]==0&&e.first[0]>2) v2+=e.second; }
    printf(" violations rankdiff<p-3: %ld ; s=0&&d>=3: %ld\n",v1,v2);
}
