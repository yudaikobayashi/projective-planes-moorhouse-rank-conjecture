// Vertex-by-vertex exhaustive search (no solver): max number of special triples on 8 points under
// (D) links diamond-free, (B') no complete 6-set. If >=32 on 8 points, some 7-subset has >=20, some 6-subset of it >=12.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; int id[8][8][8];
struct C{U need,no;}; vector<C> con[9];
int main(){int c=0;for(int k=0;k<8;k++)for(int j=0;j<k;j++)for(int i=0;i<j;i++){int a[3]={i,j,k};sort(a,a+3);do id[a[0]][a[1]][a[2]]=c;while(next_permutation(a,a+3));c++;}
 auto b=[&](int i,int j,int k){return 1ULL<<id[i][j][k];};
 for(int u=0;u<8;u++)for(int y=0;y<8;y++)for(int w=y+1;w<8;w++)for(int x=0;x<8;x++)for(int z=x+1;z<8;z++){set<int>s{u,y,w,x,z};if(s.size()<5)continue;
  con[*s.rbegin()+1].push_back({b(u,y,w)|b(u,y,x)|b(u,y,z)|b(u,w,x)|b(u,w,z),b(u,x,z)});}
 for(int m=0;m<256;m++)if(__builtin_popcount(m)==6){U f=0;int top=0;for(int i=0;i<8;i++)if(m>>i&1){top=i;for(int j=0;j<i;j++)if(m>>j&1)for(int k=0;k<j;k++)if(m>>k&1)f|=b(i,j,k);}con[top+1].push_back({f,0});}
 auto good=[&](U t,int n){for(auto&q:con[n])if((t&q.need)==q.need&&(q.no==0||!(t&q.no)))return false;return true;};
 auto canon=[&](U t,int n){vector<int>p(n);iota(p.begin(),p.end(),0);U best=~0ULL;vector<array<int,3>>T;for(int k=0;k<n;k++)for(int j=0;j<k;j++)for(int i=0;i<j;i++)if(t&b(i,j,k))T.push_back({i,j,k});
  do{U s=0;for(auto&a:T)s|=b(p[a[0]],p[a[1]],p[a[2]]);best=min(best,s);}while(next_permutation(p.begin(),p.end()));return best;};
 int C3[9]={0,0,0,1,4,10,20,35,56};
 map<int,set<U>> S6;int max6=0;vector<U> five; for(U t=0;t<1024;t++)if(good(t,5))five.push_back(t);
 for(U t:five)for(U g=0;g<1024;g++){U s=t|g<<10;if(good(s,6)){int q=__builtin_popcountll(s);max6=max(max6,q);if(q>=12)S6[q].insert(s);}}
 set<U> r6;for(auto&kv:S6)for(U s:kv.second)r6.insert(canon(s,6)); printf("max on 6 points %d; classes with >=12: %zu\n",max6,r6.size());
 set<U> r7;int max7=0;for(U s:r6){int q=__builtin_popcountll(s);for(U g=0;g<(1<<15);g++){int e=q+__builtin_popcountll(g);if(e<20)continue;U t=s|g<<20;if(good(t,7)){max7=max(max7,e);r7.insert(canon(t,7));}}}
 printf("max on 7 points %d; classes with >=20: %zu\n",max7,r7.size());fflush(stdout);
 int max8=0;long n8=0;for(U s:r7){int q=__builtin_popcountll(s);for(U g=0;g<(1<<21);g++){int e=q+__builtin_popcountll(g);if(e<31)continue;U t=s|g<<35;if(good(t,8)){max8=max(max8,e);n8++;}}}
 printf("extensions of these to 8 points with >=31: %ld, max %d\n",n8,max8);}
