// The five c-neighbours in X form a labelled cycle in either of
// the two other colours. If x is solo then this cycle and any 1,2,3
// additional c-neighbours must simultaneously embed in a ternary K14.
// Compile all choices, including projections when some rows remain free.
int badLimit;
unsigned rowBad[17],rowUniverse;
struct Alphabet{
    int m,sz;
    vector<unsigned> data[32];
    void init(int b){
        m=b;sz=1;for(int i=0;i<5;i++)sz*=b;
        data[31].assign(sz,0);
    }
    void project(){
        for(int I=30;I>=0;I--){
            int J=I+1;J=I|(J&-J);
            int n=data[J].size()/m;
            assert(n>0);
            data[I].assign(n,0);
            int low=1;for(int d=0;d<__builtin_ctz(J^I);d++)low*=m;
            for(int a=0;a<n;a++){
                int s=a%low+(a/low)*low*m,mask=0;
                for(int t=0;t<m;t++)mask|=data[J][s+t*low];
                data[I][a]=mask;
            }
        }
    }
} singles,pairs_,triples;
int num14(int a){assert(a==0||a==2||a==3);return a-(a>0);}
long long placed=0;
void placeK(const Col&K,int d,int used,int*b){
    if(d<5){
        for(unsigned t=16383^used;t;t&=t-1){
            int u=__builtin_ctz(t);
            int j=0;
            while(j<d&&K.a[u][b[j]]==((d-j==1||d-j==4)?2:3))++j;
            if(j==d){
                b[d]=u;
                placeK(K,d+1,used|(1<<u),b);
            }
        }
        return;
    }
    ++placed;
    int v[9],a[9],p[9],r[9],n=0;
    for(int u=0;u<14;u++)if(!(used>>u&1)){
        v[n]=u;a[n]=p[n]=r[n]=0;
        for(int j=4;j>=0;--j){
            int c=num14(K.a[u][b[j]]);
            a[n]=a[n]*3+c;
            p[n]=p[n]*9+c;
            r[n]=r[n]*27+c;
        }
        singles.data[31][a[n]]=1;n++;
    }
    assert(n==9);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
        int e=num14(K.a[v[i]][v[j]]);
        pairs_.data[31][3*p[i]+p[j]]|=1u<<e;
        for(int t=0;t<n;t++)if(t!=i&&t!=j){
            int f=3*(3*e+num14(K.a[v[i]][v[t]]))+num14(K.a[v[j]][v[t]]);
            triples.data[31][9*r[i]+3*r[j]+r[t]]|=1u<<f;
        }
    }
}
void precompute(){
    singles.init(3);pairs_.init(9);triples.init(27);
    int a[5];
    for(int t=0;t<651;++t)placeK(Ys[t],0,0,a);
    assert(placed==83360);
    singles.project();pairs_.project();triples.project();
    fprintf(stderr,"compiled %lld oriented placements\n",placed);
}
int ringX[16][4][5],atX[16][4],subC[4][4],yc[4][16][16];
const Col*activeX;
void initRowChecks(const Col&K,int height){
    rowUniverse=(1u<<height)-1;
    activeX=&K;
    rowBad[0]=0;
    for(int c=1;c<=3;++c){
        subC[c][c]=-1;
        int h=1;
        for(int j=1;j<=3;++j)if(j!=c)subC[c][j]=h++;
        for(int x=0;x<16;x++){
            int *p=ringX[x][c],n=0;
            atX[x][c]=0;
            for(int u=0;u<16;++u)if(K.a[x][u]==c){
                p[n++]=u;
                atX[x][c]|=1<<u;
            }
            assert(n==5);
            auto good=[&](){
                for(int j=0;j<5;++j)if(subC[c][K.a[p[j]][p[(j+1)%5]]]!=1)return false;
                return true;
            };
            while(!good()){bool ok=next_permutation(p,p+5);assert(ok);}
        }
        for(int a=0;a<Y.n;a++)for(int b=0;b<Y.n;b++)if(a!=b)yc[c][a][b]=subC[c][Y.a[a][b]];
    }
}
inline int colorY(int row,int y){
    return (R[row].mask[0]>>y&1)?0:(R[row].mask[1]>>y&1)?1:2+((R[row].mask[3]>>y)&1);
}
bool supports14(int x,int c,unsigned used,int*ass){
    int B=atX[x][c]&used;
    unsigned Q=R[ass[x]].mask[c];
    int n=__builtin_popcount(Q);
    #ifdef JOINT_END
    // Only test an induced part on at most 5+3 points. If d_c is
    // 15, ten neighbours may be present in Y, even on a short row.
    if(n>11)return false;
#else
    if(n>9)return false;
#endif
    if(!n||__builtin_popcount(B)<2)return true;
    int mask=0;int a[5],d=0;
    for(int j=0;j<5;j++){
        int v=ringX[x][c][j];
        if(B>>v&1){mask|=1<<j;a[d++]=ass[v];}
    }
    if(d<3 && n<3)return true;
    int vertex[11],p[11],r[11],m=0;
    for(unsigned b=Q;b;b&=b-1){
        int t=__builtin_ctz(b);vertex[m]=t;
        int l=0,w=0,z=0;
        for(int j=d-1;j>=0;--j){
            int v=subC[c][colorY(a[j],t)];assert(v>=0);
            l=l*3+v;w=w*9+v;z=z*27+v;
        }
        if(!singles.data[mask][l])return false;
        p[m]=w;r[m]=z;
        for(int i=0;i<m;i++){
            int e=yc[c][vertex[i]][t];assert(e!=-1);
            if(!((pairs_.data[mask][3*p[i]+w]>>e)&1))return false;
            for(int j=0;j<i;j++){
                int f=(3*yc[c][vertex[j]][vertex[i]]+yc[c][vertex[j]][t])*3+e;
                if(!((triples.data[mask][9*r[j]+3*r[i]+z]>>f)&1))return false;
            }
        }
        m++;
    }
    return true;
}
bool trial(int d,int x,unsigned rest,int*ass){
    unsigned bad=rowBad[d],used=rowUniverse^rest;
    if(d>=2){
        for(int c=1;c<=3;c++)if(!supports14(x,c,used,ass)){bad|=1<<x;break;}
        for(unsigned s=used&~bad&~(1u<<x);s;s&=s-1){
            int j=__builtin_ctz(s);
            if(!supports14(j,activeX->a[j][x],used,ass))bad|=1<<j;
        }
    }
    rowBad[d+1]=bad;
    return __builtin_popcount(bad)<=badLimit;
}
