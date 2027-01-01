// For a short row t, any two neighbours a and b in colour 1
// belong to an oriented 5-cycle.  The two corresponding restrictions
// to S(t) must occur in the same image. Compact the labels by hashing
// to 64 buckets. A collision can only allow an additional pair.
struct ArcTable {
    u64 partner[2][64]{};
    Mask am=0;
    static inline int hashOf(Mask w){ return (w*0x9e3779b9u)>>26; }
    explicit ArcTable(const Profile&f): am(f.am){
        for(const Label&v:f.allowed)for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(a!=b){
            int j=hashOf(v[a]),k=hashOf(v[b]);
            int h=(abs(a-b)==1||abs(a-b)==4)?0:1;
            partner[h][j]|=u64(1)<<k;
        }
    }
    inline bool works(int c,Mask i,Mask j)const{
        return partner[c-2][hashOf(i&am)]>>hashOf(j&am)&1;
    }
};
unordered_map<const Profile*,ArcTable> arcTable;
struct ArcRow { const ArcTable *p;Mask code; };
vector<ArcRow> rd;
void prepareArc(){
    arcTable.clear();rd.clear();
    for(int i=0;i<n;i++){
        const ArcTable*f=nullptr;
        if(!isLong(R[i]))f=&arcTable.try_emplace(pcs[i].f,*pcs[i].f).first->second;
        rd.push_back({f,pcs[i].code});
    }
}
struct ArcRule {
    Mask m,ca,cb;
    int ab,nr;
    struct Item {Mask mask;u64 allow;};
    Item r[2];
    void init(const Col&K,int h,Mask used){
        Mask neighbors=atX[h][1]&used;
        int a=first(neighbors),b=first(neighbors&(neighbors-1));
        ab=K.a[a][b];assert(ab==2||ab==3);
        ca=rd[put[a]].code;cb=rd[put[b]].code;
        nr=0;
        for(int t:{a,b}){
            auto f=rd[put[t]].p;
            if(!f)continue;
            Mask other=atX[t][1]&used;
            if(!other)continue;
            int z=first(other),c=K.a[z][h];assert(c==2||c==3);
            r[nr++]={f->am,f->partner[c-2][ArcTable::hashOf(rd[put[z]].code&f->am)]};
        }
    }
    inline bool pass(int i)const{
        auto&e=rd[i];
        for(int d=0;d<nr;d++)if(!(r[d].allow>>ArcTable::hashOf(e.code&r[d].mask)&1))return false;
        return !e.p||e.p->works(ab,ca,cb);
    }
};
