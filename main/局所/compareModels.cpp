// Compare each graph of free sites from Lean with a state that occurs
// in the actual search. The isomorphism tests the symbols and every
// off-diagonal edge. No group computation is used to find this map.
#include <iostream>
#define AS_COMMON_LIB
#include "commonRows.cpp"
using Shape=pair<int,int>;
using Block=array<int,16>;
Shape shapeFor(const vector<int>&w){
    int v=0,b=1;
    for(int i:w)for(int j:w){
        if(i==j)break;
        int c=Y.a[i][j];
        assert(c==2||c==3);v+=(c-2)*b;b*=2;
    }
    return {w.size(),v};
}
bool matches(const Modelled&x,const Modelled&y,int a,int used,Block&f){
    if(a==x.n)return true;
    for(int i=0;i<y.n;i++)if(!(used>>i&1)&&x.words[a]==y.words[i]){
        int j=0;
        while(j<a&&x.colors[a][j]==y.colors[i][f[j]]&&x.colors[j][a]==y.colors[f[j]][i])j++;
        if(j!=a)continue;
        f[a]=i;
        if(matches(x,y,a+1,used|(1<<i),f))return true;
    }
    return false;
}
bool same(const Modelled&x,const Modelled&y){
    Block f{};return x.n==y.n&&matches(x,y,0,0,f);
}
int main(){
    read_tables();
    for(int h=0;h<2;++h){Perm p{};groups(h,p,0,0);}
    map<Shape,const State*> used;
    int columns=0;
    for(int i=0;i<655;i++){
        Y=Ys[i];prepare();setStates();
        for(int y=0;y<Y.n;y++){
            Shape k=shapeFor(W[y]);
            assert(k.first>=3&&k.first<=5);
            assert(used.emplace(k,state_[y]).first->second==state_[y]);
            columns++;
        }
    }
    int diagrams=0,nonempty=0,placements=0,small=0,maxSites=0;
    long long singlesN=0,pairsN=0;
    for(int n=3;n<=5;n++)for(int v=0;v<(1<<(n*(n-1)/2));v++){
        int i,j,h;assert(cin>>i>>j>>h);
        assert(i==n&&j==v&&0<=h&&h<=2*16*15*14*13*12);
        ++diagrams;
        if(!h){assert(!used.count({n,v}));continue;}
        ++nonempty;placements+=h;
        const State&st=*used.at({n,v});
        int size=int(st.M.size());assert(size>0&&size<=8);
        small+=size;maxSites=max(maxSites,size);
        for(int a=0;a<size;a++)for(int b=0;b<a;b++)assert(!same(st.M[a],st.M[b]));
        auto test=make_unique<State>();
        vector<int> mult(size);
        for(int z=0;z<h;z++){
            Modelled m{};assert(cin>>m.n);assert(m.n==16-n);
            for(int a=0;a<m.n;a++){
                assert(cin>>m.words[a]);assert(0<=m.words[a]&&m.words[a]<243);
            }
            for(int a=0;a<m.n;a++)for(int b=0;b<m.n;b++)if(a!=b){
                int&c=m.colors[a][b];assert(cin>>c);assert(c>=1&&c<=3);
                if(b<a)assert(c==m.colors[b][a]);
            }
            int pos=-1;
            for(int a=0;a<size;a++)if(same(m,st.M[a])){assert(pos<0);pos=a;}
            assert(pos>=0);
            if(mult[pos]++)continue;
            for(int a=0;a<m.n;a++){
                test->single[m.words[a]]|=1<<pos;
                for(int b=0;b<m.n;b++)if(a!=b)
                    test->pairs[m.colors[a][b]][m.words[a]][m.words[b]]|=1<<pos;
            }
        }
        for(int m:mult)assert(m>0);
        for(int a=0;a<243;a++){
            assert(st.single[a]==test->single[a]);singlesN+=__builtin_popcount(st.single[a]);
            for(int c=1;c<=3;c++)for(int b=0;b<243;b++){
                assert(st.pairs[c][a][b]==test->pairs[c][a][b]);
                pairsN+=__builtin_popcount(st.pairs[c][a][b]);
            }
        }
        printf("shape %d %d placements %d representatives %d multiplicity",n,v,h,size);
        for(int m:mult)printf(" %d",m);
        puts("");fflush(stdout);
    }
    string extra;assert(!(cin>>extra)&&cin.eof()&&!cin.bad());
    assert(nonempty==int(used.size())&&columns==9176);
    printf("PASS %d diagrams %d active %d columns %d placements %d representatives max %d\n",diagrams,nonempty,columns,placements,small,maxSites);
    printf("state bits singles %lld pairs %lld\n",singlesN,pairsN);
}
