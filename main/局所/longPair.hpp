// Optional bound when colour 1 has degree >= 14 at every row.
// For five 1s, pull the two extra points back from a K14 or a K16.
// A K15 embeds in a K16 by the separate three-colour classification.
// Signatures refer to the given order of the five points from Y.
#include <unordered_set>
struct FivePatterns {
#ifdef FIVE_MORE
    unordered_set<uint64_t> more[3];
    // Sorted row signatures with the labels within Q. If signatures
    // coincide, erase internal edges so that tie breaking cannot matter.
    static uint64_t shape(const Model&K,const int*w,const int*u,int n){
        int h[5];bool same=false;
        for(int i=0;i<n;i++){
            int j=i;
            while(j&&w[h[j-1]]>w[u[i]]){h[j]=h[j-1];--j;}
            h[j]=u[i];
            if(j&&w[h[j-1]]==w[h[j]])same=true;
        }
        uint64_t r=0;
        for(int i=0;i<n;i++)r=(r<<8)|w[h[i]];
        if(same)return r;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            int c=K.e[h[i]][h[j]];
            assert(c==2||c==3);
            r=(r<<1)|(c==3);
        }
        return r;
    }
    void extend(const Model&K,const int*w,int*p,int len,unsigned open){
        if(len>=3)more[len-3].insert(shape(K,w,p,len));
        if(len==5)return;
        while(open){
            int i=__builtin_ctz(open);open&=open-1;
            unsigned rest=0;
            for(unsigned q=open;q;q&=q-1){
                int j=__builtin_ctz(q);
                if(K.e[i][j]!=0)rest|=1u<<j;
            }
            p[len]=i;
            extend(K,w,p,len+1,rest);
        }
    }
#endif
    unsigned char both[243][243]{};
    int U[5],m[5][5];
    void read(const Model&K,int n,int depth,int taken) {
        if(depth<5){
            for(unsigned s=((1u<<n)-1)^taken;s;s&=s-1){
                int x=__builtin_ctz(s),j=0;
                while(j<depth&&K.e[x][U[j]]==m[depth][j])j++;
                if(j==depth){
                    U[depth]=x;
                    read(K,n,depth+1,taken|(1<<x));
                }
            }
        }else{
            int lab[16];
            for(int i=0;i<n;i++)if(!(taken>>i&1)){
                int a=0;
                for(int j=0;j<5;j++){
                    int c=K.e[i][U[j]];assert(c==0||c==2||c==3);
                    a=a*3+c-(c>1);
                }
                lab[i]=a;
                for(int j=0;j<i;j++)if(!(taken>>j&1)){
                    int b=lab[j],bit=1<<K.e[i][j];
                    both[a][b]|=bit;both[b][a]|=bit;
                }
            }
#ifdef FIVE_MORE
            int P[5];
            extend(K,lab,P,0,((1u<<n)-1)^taken);
#endif
        }
    }
    void prepare(){
        Model K;
        ifstream in("検査記録/14色名固定.txt");
        int i,j,k,p,cnt=0;string a;
        while(in>>i>>j>>k>>p>>a){
            assert(a.size()==91);
            int z=0;
            for(int u=0;u<14;u++)for(int v=0;v<u;v++){
                int b=a[z++]-'0';assert(0<=b&&b<3);
                K.e[u][v]=K.e[v][u]=b+(b>=1);
            }
            read(K,14,0,0);cnt++;
        }
        assert(cnt==651);
        for(int k=0;k<2;k++){K.set(k,1);read(K,16,0,0);}
    }
};
struct SmallPair {
    vector<FivePatterns> pattern;
    vector<int> which;
    vector<array<int,5>> seq;
    bool matches(const FivePatterns&proof,const Model&Y,int*p){
        for(int i=0;i<5;i++)for(int j=0;j<i;j++)
            if(proof.m[i][j]!=Y.e[p[i]][p[j]])return false;
        return true;
    }
    void init(const Atlas&A){
        which.assign(A.n,-1);
        seq.resize(A.n);
        for(int i=0;i<A.n;i++){
            unsigned S=A.w[i].domain[1];
            if(__builtin_popcount(S)!=5||__builtin_popcount(A.w[i].domain[0])!=5)continue;
            int n=0;int*p=seq[i].data();
            for(;S;S&=S-1)p[n++]=__builtin_ctz(S);
            for(int k=0;k<(int)pattern.size();k++){
                do{if(matches(pattern[k],A.Y,p)){which[i]=k;break;}}
                while(next_permutation(p,p+5));
                if(which[i]>=0)break;
            }
            if(which[i]<0){
                which[i]=pattern.size();pattern.emplace_back();
                auto&B=pattern.back();
                for(int j=0;j<5;j++)for(int k=0;k<j;k++)
                    B.m[j][k]=A.Y.e[p[j]][p[k]];
                B.prepare();
#ifdef FIVE_MORE
                printf("type %d sizes %zu %zu %zu\n",which[i],B.more[0].size(),B.more[1].size(),B.more[2].size());fflush(stdout);
#endif
            }
        }
        printf("types of 5 ones %zu\n",pattern.size());fflush(stdout);
    }
    bool possible(const Atlas&X,const Atlas&Y,const int*val,int x,int placed)const{
        int r=val[x],h=which[r];
        if(h<0)return true;
        int old[5],point[5],n=0;
        for(int t=placed;t;t&=t-1){
            int z=__builtin_ctz(t);
            if(X.X.e[x][z]!=1)continue;
            int a=0;
            for(int p:seq[r]){
                int c=Y.w[val[z]].v[p];assert(c!=1);
                a=a*3+c-(c>1);
            }
            for(int j=0;j<n;j++)
                if(!(pattern[h].both[old[j]][a]>>X.X.e[z][point[j]]&1))return false;
            assert(n<5);
            point[n]=z;old[n++]=a;
        }
#ifdef FIVE_MORE
        if(n>=3){
            int v[16];
            for(int j=0;j<n;j++)v[point[j]]=old[j];
            if(!pattern[h].more[n-3].count(FivePatterns::shape(X.X,v,point,n)))return false;
        }
#endif
        return true;
    }
} pairLow;
