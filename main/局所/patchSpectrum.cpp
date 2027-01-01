// Estimate the residual number of low neighbourhoods for the
// colour-degree test. The sum is a necessary invariant only.
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <map>
using namespace std;
using W=uint64_t;
W mix(W x){
    x=x*0x5851f42d4c957f2dULL+0x14057b7ef767814fULL;
    x=x^(x>>21);
    return (x|1)*x;
}
struct Block {
    int N=14;
    int g[16][16];
    void read(const string&s){
        int i=0;
        for(int a=1;a<N;a++)for(int b=0;b<a;b++){
            int v=s.at(i++)-'0';assert(v>=0&&v<3);g[a][b]=g[b][a]=v;
        }
        assert(i==int(s.size()));
    }
    pair<W,W> sig(unsigned V){
        W d[16]{},e[16]{},u=0,v=0;
        int a[16],n=0;
        for(;V;V&=V-1)a[n++]=__builtin_ctz(V);
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            W w=W(1)<<(4*g[a[i]][a[j]]);
            d[i]+=w;d[j]+=w;
        }
        for(int i=0;i<n;i++)u+=(d[i]=mix(d[i]));
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            W w=W(1)<<(4*g[a[i]][a[j]]);
            e[i]+=w*d[j];e[j]+=w*d[i];
        }
        for(int i=0;i<n;i++)v+=mix(e[i]+d[i]*4096);
        return {u,v};
    }
};
struct Group{
    unordered_set<W> one,two;
    map<pair<W,W>,unsigned> wanted;
    int count=0;
    void take(string s){
        int n=1;while(n*(n-1)/2<int(s.size()))n++;
        Block b;b.N=n;b.read(s);count++;
        auto [u,v]=b.sig((1<<n)-1);
        one.insert(u);two.insert(v);wanted[{u,v}]++;
    }
    long long probes=0,first=0,second=0,matched=0,tried=0;
    unordered_set<W> all,maybe;
    void scan(Block&b,int V){
        probes++;
        auto [u,v]=b.sig(V);
        if(one.count(u)){
            first++;all.insert(u);
            if(two.count(v)){
                second++;maybe.insert(v);
                auto it=wanted.find({u,v});
                if(it!=wanted.end()){matched++;tried+=it->second;}
            }
        }
    }
} G[15];
int main(int argc,char**argv){
    for(int i=1;i<argc;i++){
        ifstream r(argv[i]);assert(r);
        string s;while(getline(r,s))if(s.size()&&s[0]=='L'){
            int n=2;while(n*(n-1)/2<int(s.size()-1))n++;
            if(n>14||n*(n-1)/2!=int(s.size()-1))continue;
            G[n].take(s.substr(1));
        }
    }
    ifstream f("検査記録/14色名固定.txt");
    for(int k=0;k<651;k++){
        int a,b,c,d;string s;
        assert(f>>a>>b>>c>>d>>s);Block u;u.read(s);
        for(int m=0;m<16384;m++)if(G[__builtin_popcount(m)].count)
            G[__builtin_popcount(m)].scan(u,m);
    }
    for(int i=0;i<=14;i++){
        auto&g=G[i];if(!g.count)continue;
        printf("%d count %d sig %zu %zu seen %zu %zu charts %lld first %lld second %lld codes %zu matches %lld tests %lld\n",
            i,g.count,g.one.size(),g.two.size(),g.all.size(),g.maybe.size(),g.probes,g.first,g.second,
            g.wanted.size(),g.matched,g.tried);
    }
}
