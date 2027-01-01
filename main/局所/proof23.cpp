// Build an untrusted refutation of a K_{2,3} with fixed colours to 0 and 1.
// A trail step claims that two colours of an edge are blocked by triangles.
// Split nodes may have up to three children. The independent Lean checker
// looks for blocked colours itself.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <set>
#include <vector>
#include <string>
#include <array>
#include <bitset>
using namespace std;
constexpr int n=15;
using Bits=bitset<256>;
struct S{
    unsigned short A[3][n]{};
    int used[n][n]{};
    void put(int a,int b,int c){
        assert(a<b&&0<=c&&c<3&&!used[a][b]&&!(A[c][a]&A[c][b]));
        A[c][a]|=1<<b;A[c][b]|=1<<a;
        used[a][b]=used[b][a]=c+1;
    }
    int mask(int a,int b)const{
        return (!(A[0][a]&A[0][b])) | ((!(A[1][a]&A[1][b]))<<1) | ((!(A[2][a]&A[2][b]))<<2);
    }
};
int mode=0;
int edge(int a,int b){return min(a,b)*16+max(a,b);}
struct Record{
    int code;
    Bits reasons;
};
struct T{
    vector<int> trail;
    int e;
    array<T*,3> sub{};
    Bits need;
    int cnt=1,forced=0;
    ~T(){for(auto b:sub)delete b;}
};
void reason(Bits&need,const S&s,int a,int b,int c){
    unsigned z=s.A[c][a]&s.A[c][b];
    assert(z);
    int id=-1,val=-999;
    for(;z;z&=z-1){
        int x=__builtin_ctz(z);
        int v=x<2?100:3*(need[edge(a,x)]+need[edge(b,x)])-x/5;
        if(v>val){val=v;id=x;}
    }
    need.set(edge(a,id));need.set(edge(b,id));
}
struct Var {int a,b,m;};
long long calls;
int pc(int m){return __builtin_popcount(m);}
T* search(S s){
    ++calls;
    Record recs[90];int nr=0;
    int a=0,b=0,m=0;
    while(true){
        int nv=0;
        Var vv[90];
        int choice=-1;
        int A[n][n]{};
        for(int x=2;x<n;x++)for(int y=x+1;y<n;y++){
            if(s.used[x][y]){
                A[x][y]=A[y][x]=1<<(s.used[x][y]-1);
                continue;
            }
            int mask=s.mask(x,y);
            vv[nv]={x,y,mask};A[x][y]=A[y][x]=mask;
            if(!mask||(pc(mask)==1&&choice<0))choice=nv;
            ++nv;
        }
        if(!nv){fprintf(stderr,"counterexample\n");abort();}
        if(choice<0){
            int val=-1;
            for(int i=0;i<nv;i++){
                auto [x,y,mask]=vv[i];
                int score=1000*(3-pc(mask));
                for(int z=2;z<n;z++)if(x!=z&&y!=z){
                    int u=A[x][z],w=A[y][z],k=mask&u&w;
                    if(!k)continue;
                    int r=pc(u),t=pc(w);
                    score+=mode==0?(r==1||t==1?20-r-t:8-r-t):
                           mode==1?(r==1||t==1?100-20*(r+t):0):
                           mode==2?(r==1||t==1?1:0):
                           mode==3?(r==1||t==1?100-20*(r+t):8-r-t):0;
                }
                if(score>val){val=score;choice=i;}
            }
        }
        auto p=vv[choice];a=p.a;b=p.b;m=p.m;
        if(pc(m)!=1)break;
        auto &r=recs[nr++];
        r.code=edge(a,b)+256*__builtin_ctz(m);
        for(int c=0;c<3;c++)if(!(m>>c&1))reason(r.reasons,s,a,b,c);
        s.put(a,b,__builtin_ctz(m));
    }
    T*t=new T;t->e=edge(a,b);
    for(int c=0;c<3;c++){
        if(m>>c&1){
            S w=s;w.put(a,b,c);T*u=search(w);
            if(!u->need[t->e]){delete t;t=u;break;}
            t->sub[c]=u;t->need|=u->need;t->need.reset(t->e);
            t->cnt+=u->cnt;t->forced+=u->forced;
        }else reason(t->need,s,a,b,c);
    }
    while(nr>0){
        auto&r=recs[--nr];int q=r.code%256;
        if(!t->need[q])continue;
        t->need.reset(q);t->need|=r.reasons;t->trail.push_back(r.code);++t->forced;
    }
    return t;
}
void emit(FILE*f,T*t){
    if(!t){fputs("-\n",f);return;}
    fprintf(f,"%d",t->e);for(auto c:t->trail)fprintf(f," %d",c);fputc('\n',f);
    for(auto p:t->sub)emit(f,p);
}
int main(int argc,char**argv){
    assert(argc==2||argc==3);mode=atoi(argv[1]);
    char buf[32];
    while(scanf("%9s",buf)==1){
        int x=2;S s;
        s.put(0,1,0);
        for(int i=0;i<9;i++)for(int j=0;j<buf[i]-'0';j++){
            s.put(0,x,i/3);s.put(1,x,i%3);++x;
        }
        assert(x==15);calls=0;
        T*t=search(s);for(int i=32;i<256;i++)assert(!t->need[i]);
        printf("%s %lld %d %d\n",buf,calls,t->cnt,t->forced);fflush(stdout);
        if(argc>2){FILE*f=fopen((string(argv[2])+"/"+buf+".tree").c_str(),"w");assert(f);emit(f,t);fclose(f);}
        delete t;
    }
}
