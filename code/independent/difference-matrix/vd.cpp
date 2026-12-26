// independent verification: enumerate all normalized k x p difference matrices over Z_p
// (rows 0, l, s3 < s4 < ..., s(0)=0), compute p-ranks of point-line incidence matrices directly.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
using namespace std;
int p; int inv[64];
typedef vector<int> Fn; // function on l
// classes: each a vector<int> of length p*p giving line index of point (l,m) -> l*p+m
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
        for(int i=r+1;i<R;i++){ int f=M[(size_t)i*n+c]; if(!f) continue; f=(f*iv)%p;
            int*a=&M[(size_t)i*n]; int*b=&M[(size_t)r*n];
            for(int x=c;x<n;x++){ a[x]=(a[x]+ (p-f)*b[x])%p; } }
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
bool compat(const Fn&a,const Fn&b){ unsigned u=1; for(int l=1;l<p;l++){int d=((a[l]-b[l])%p+p)%p; if(u>>d&1) return false; u|=1u<<d;} return true; }
int main(int argc,char**argv){
    p=atoi(argv[1]); int mode=atoi(argv[2]); // 4: k=4 ; 5: k=5 ; 45: corollary2 ; 3: Moorhouse Thm2 check
    for(int a=1;a<p;a++)for(int b=1;b<p;b++) if(a*b%p==1) inv[a]=b;
    Fn s(p,0); gen(s,1,1,1);
    int n=orth.size(); fprintf(stderr,"orthomorphisms %d\n",n);
    Fn zero(p,0), id(p); for(int l=0;l<p;l++) id[l]=l;
    vector<int> c0=mkclass(zero), c1=mkclass(id), cl(p*p); for(int l=0;l<p;l++)for(int m=0;m<p;m++) cl[l*p+m]=l;
    if(mode==3){ long viol=0; map<int,long> t;
        for(int i=0;i<n;i++){ auto c2=mkclass(orth[i]); vector<const int*> all={cl.data(),c0.data(),c1.data(),c2.data()};
            int R=rankOf(all); int mn=1000; for(int j=0;j<4;j++){ vector<const int*> sub; for(int q=0;q<4;q++) if(q!=j) sub.push_back(all[q]); mn=min(mn,R-rankOf(sub)); }
            if(mn<p-3) viol++; t[R*100+mn]++; }
        for(auto&e:t) printf("central4 p=%d rank=%d mindiff=%d count=%ld\n",p,e.first/100,e.first%100,e.second); printf("violations %ld\n",viol); return 0; }
    FILE* f20=NULL; if(mode==4){ char nm[64]; sprintf(nm,"d2s0_p%d.txt",p); f20=fopen(nm,"w"); }
    map<array<int,3>,long> tally; long cnt=0, viol=0, viol2=0; map<int,long> t5;
    vector<vector<int>> cls(n); 
    for(int i=0;i<n;i++) cls[i]=mkclass(orth[i]);
    vector<int> r3(n,-1); // rank of (0,l,s_i)
    for(int i=0;i<n;i++){
        vector<int> nb; for(int j=i+1;j<n;j++) if(compat(orth[i],orth[j])) nb.push_back(j);
        if(mode==4||mode==45){
            for(int j:nb){ cnt++;
                vector<const int*> all={c0.data(),c1.data(),cls[i].data(),cls[j].data()};
                int R=rankOf(all); int sub[4]; int s=0, mn=1000;
                for(int o=0;o<4;o++){ vector<const int*> sb; for(int q=0;q<4;q++) if(q!=o) sb.push_back(all[q]); sub[o]=rankOf(sb); if(sub[o]==3*p-3) s++; else if(sub[o]!=3*p-2){printf("UNEXPECTED 3-rank %d\n",sub[o]);} mn=min(mn,R-sub[o]); }
                int d=4*p-3-R;
                if(mode==4){ tally[{d,s,mn}]++; if(mn<p-3) viol++; if(s==0&&d>2) viol2++;
                    if(d==2&&s==0){ for(int l=0;l<p;l++) fprintf(f20,"%d ",orth[i][l]); for(int l=0;l<p;l++) fprintf(f20,"%d ",orth[j][l]); fprintf(f20,"\n"); } }
                else { vector<const int*> a5={cl.data(),c0.data(),c1.data(),cls[i].data(),cls[j].data()};
                    int R5=rankOf(a5); int m5=R5-R; 
                    for(int o=1;o<5;o++){ vector<const int*> sb; for(int q=0;q<5;q++) if(q!=o) sb.push_back(a5[q]); m5=min(m5,R5-rankOf(sb)); }
                    if(m5<p-4) viol++; if(R5!=R+p-4) viol2++; t5[(R5-R)*100+m5]++; }
            }
        } else if(mode==5){
            for(size_t a=0;a<nb.size();a++) for(size_t b=a+1;b<nb.size();b++) if(compat(orth[nb[a]],orth[nb[b]])){ cnt++;
                vector<const int*> all={c0.data(),c1.data(),cls[i].data(),cls[nb[a]].data(),cls[nb[b]].data()};
                int R=rankOf(all), mn=1000; for(int o=0;o<5;o++){ vector<const int*> sb; for(int q=0;q<5;q++) if(q!=o) sb.push_back(all[q]); mn=min(mn,R-rankOf(sb)); }
                if(mn<p-4) viol++; t5[R*100+mn]++; }
        }
    }
    if(f20) fclose(f20);
    if(mode==4){ printf("k=4 p=%d count=%ld\n",p,cnt); for(auto&e:tally) printf(" (d,s)=(%d,%d) min rankdiff=%d (p-3=%d): %ld\n",e.first[0],e.first[1],e.first[2],p-3,e.second);
        printf(" violations of rankdiff>=p-3: %ld ; s=0&&d>2: %ld\n",viol,viol2); }
    if(mode==45){ printf("cor2 p=%d count=%ld\n",p,cnt); for(auto&e:t5) printf(" R5-R4=%d mindiff=%d (p-4=%d): %ld\n",e.first/100,e.first%100,p-4,e.second); printf(" violations: %ld ; R5!=R4+p-4: %ld\n",viol,viol2); }
    if(mode==5){ printf("k=5 p=%d count=%ld\n",p,cnt); for(auto&e:t5) printf(" rank=%d mindiff=%d (p-4=%d): %ld\n",e.first/100,e.first%100,p-4,e.second); printf(" violations: %ld\n",viol); }
}
