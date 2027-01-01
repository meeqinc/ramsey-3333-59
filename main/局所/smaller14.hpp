// Automorphisms of Y determine which row can be smallest anywhere in X.
// Restrict the domain at the first position only, before any assignments.
vector<Perm> symY;
void getY(int d,Perm &p,int used){
    if(d==Y.n){symY.push_back(p);return;}
    for(unsigned t=((1u<<Y.n)-1)^used;t;t&=t-1){
        int j=__builtin_ctz(t);
        int k=0;
        while(k<d&&Y.a[d][k]==Y.a[j][p[k]])++k;
        if(k==d){p[d]=j;getY(d+1,p,used|(1u<<j));}
    }
}
void cheapFirst(){
    assert(Y.n>=14&&Y.n<=16);
    symY.clear();Perm p{};getY(0,p,0);
    assert(symY.size()>=1);
    map<unsigned,int> id;
    for(int i=0;i<n;i++){
        unsigned w=0;
        for(int y=0;y<Y.n;y++)w=w*4+colorY(i,y);
        assert(id.emplace(w,i).second);
    }
    Opt& domain=opt[0][chain[0]];
    for(int i=0;i<n;i++){
        bool keep=true;
        for(auto&h:symY){
            unsigned w=0;
            for(int y=0;y<Y.n;y++)w=w*4+colorY(i,h[y]);
            auto it=id.find(w);
            assert(it!=id.end());
            if(it->second<i){keep=false;break;}
        }
        if(!keep)domain.t[i>>6]&=~(u64(1)<<(i&63));
    }
}
// Scan only the suffix above the first row selected. Share the count
// for any domains which arise by applying identical intersections.
inline bool tailCut(Opt&dest,const Opt&source,const u64*mask,int low,int begin){
    int first=low>>6;
    for(int j=begin;j<first;j++)dest.t[j]=0;
    u64 v=source.t[first]&mask[first]&(~u64(0)<<(low&63));
    dest.t[first]=v;
    int count=__builtin_popcountll(v);
    for(int j=first+1;j<banks;j++){
        u64 a=source.t[j]&mask[j];
        dest.t[j]=a;
        count+=__builtin_popcountll(a);
    }
    dest.count=count;
    return count>0;
}
inline bool testNonempty(const Opt&source,const u64*mask,int begin){
    for(int j=begin;j<banks;j++)if(source.t[j]&mask[j])return true;
    return false;
}
