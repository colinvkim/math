// Exact eight-position census. No graph library or database is needed.
// Compile via census.py. The driver checks labeled totals separately.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Mask = uint32_t;
using Integer = __int128_t;
using std::vector;
using std::array;
constexpr unsigned L(int k) { return k*(k-1)/2; }
constexpr Mask lo(int b) { return (Mask(1)<<b)-1; }
constexpr Mask edge(int i,int j) { return Mask(1)<<(i<j ? L(j)+i : L(i)+j); }
int factorial(int n) { int p=1; while(n>1) p*=n--; return p; }

static void check(bool s,const char* err) {
    if(!s) { std::cerr << "census failure: " << err << '\n'; std::exit(1); }
}
static Integer add(Integer x,Integer y) {
    Integer z;
    check(!__builtin_add_overflow(x,y,&z),"signed sum overflow");
    return z;
}
static Integer mul(Integer x,Integer y) {
    Integer z;
    check(!__builtin_mul_overflow(x,y,&z),"signed product overflow");
    return z;
}
static std::string decimal(Integer x) {
    if(x==0) return "0";
    std::string out;
    bool neg=x<0;
    while(x!=0) {
        int b=static_cast<int>(x%10);
        out.push_back(static_cast<char>('0'+std::abs(b)));
        x/=10;
    }
    if(neg) out.push_back('-');
    std::reverse(out.begin(),out.end());
    return out;
}
struct Bits {
    vector<uint64_t> v;
    explicit Bits(int n): v((1u<<L(n))/64) {}
    bool get(Mask x) const { return (v[x>>6]>>(x&63))&1; }
    bool insert(Mask x) {
        uint64_t b=uint64_t(1)<<(x&63);
        uint64_t &s=v[x>>6];
        bool fresh=!(s&b);
        s|=b;
        return fresh;
    }
};

// Insert n-1 on the right, then walk it back and forth between successive
// orderings of the other n-1 elements. Verify all permutations explicitly.
vector<int> gray(int n) {
    if(n==1) return {};
    vector<int> small=gray(n-1), moves;
    for(size_t i=0;i<=small.size();++i) {
        for(int j=0;j<n-1;++j) moves.push_back(i&1 ? j : n-2-j);
        if(i<small.size()) moves.push_back(small[i]+(i&1 ? 0:1));
    }
    return moves;
}

struct Step {
    Mask l=0,h=0;
    unsigned j=0;
    Step(int i,int n): j(i) {
        for(int a=0;a<i;++a) l|=edge(a,i);
        for(int a=i+2;a<n;++a) h|=edge(i,a);
    }
    inline Mask operator()(Mask g) const {
        // Swapping i,i+1 shifts bits for earlier vertices by i places,
        // and bits for later vertices by one place.
        Mask a=((g>>j)^g)&l, b=((g>>1)^g)&h;
        return g^a^(a<<j)^b^(b<<1);
    }
};
static vector<Step> ordering(int n) {
    vector<Step> steps;
    vector<int> ids(n),code;
    std::iota(ids.begin(),ids.end(),0);
    auto visit=[&](){
        int x=0;
        for(int i:ids) x=8*x+i;
        code.push_back(x);
    };
    visit();
    for(int i:gray(n)) {
        check(i>=0 && i+1<n,"bad transposition");
        Step r(i,n);
        for(int u=0;u<n;++u) for(int v=0;v<u;++v) {
            auto pi=[&](int j) {return j==i ? j+1 : (j==i+1 ? j-1:j);};
            check(r(edge(u,v))==edge(pi(u),pi(v)),"incorrect moved bit");
        }
        std::swap(ids[i],ids[i+1]);
        visit();
        steps.push_back(r);
    }
    std::sort(code.begin(),code.end());
    check(static_cast<int>(code.size())==factorial(n) &&
          std::adjacent_find(code.begin(),code.end())==code.end(),"permutation coverage");
    return steps;
}

struct Row {
    vector<Integer> gram;
    Mask query=0;
    int plus=1,minus=1;
};

struct Family {
    int n=0,t=0,u=0,d=0;
    unsigned left_shift=0,right_shift=0;
    Mask roots=0,left_mask=0,right_mask=0;
    vector<int> left,right;
    vector<vector<Row>> terms;

    void setup(int order,int roots_count) {
        n=order;t=roots_count;u=(n-t)/2;
        check(t>=1 && t<n && u>=0,"impossible roots");
        roots=lo(L(t));
        terms.resize(roots+1);
        left_shift=L(t);
        left_mask=lo(L(t+u)-L(t));
        right_shift=L(t+u);
        right_mask=lo(L(t+2*u)-L(t+u));
        vector<Mask> rep;
        vector<int> p(u);
        for(Mask m=0;m<=left_mask;++m) {
            Mask best=left_mask;
            std::iota(p.begin(),p.end(),0);
            do {
                auto new_id=[&](int i) {return i<t ? i : t+p[i-t];};
                Mask val=0;
                for(int j=t;j<t+u;++j) for(int i=0;i<j;++i)
                    if((m<<left_shift)&edge(i,j))
                        val|=edge(new_id(i),new_id(j));
                best=std::min(best,val>>left_shift);
            } while(std::next_permutation(p.begin(),p.end()));
            rep.push_back(best);
        }
        vector<Mask> ranks=rep;
        std::sort(ranks.begin(),ranks.end());
        ranks.erase(std::unique(ranks.begin(),ranks.end()),ranks.end());
        d=static_cast<int>(ranks.size());
        for(Mask z:rep) left.push_back(static_cast<int>(
            std::lower_bound(ranks.begin(),ranks.end(),z)-ranks.begin()));
        for(Mask m=0;m<=right_mask;++m) {
            Mask val=0;
            for(int j=t;j<t+u;++j) for(int i=0;i<j;++i)
                if((m<<right_shift)&edge(i<t?i:i+u,j+u)) val|=edge(i,j);
            right.push_back(left[val>>left_shift]);
        }
    }
    Integer input(Mask a,int number,int i,int j,int rows,int cols,int64_t multiplier) {
        check(a<=roots && cols==d && rows>0,"bad matrix dimensions");
        check(number>=0 && number<=2 && ((n-t)&1)==(number>0),"wrong marks");
        Row r;
        if(number) {
            check(0<=i && i<t,"first endpoint");
            r.query=edge(i,n-1);
            r.plus=-11;r.minus=10;
            if(number==2) {
                check(0<=j && j<t && j!=i,"second endpoint");
                r.query|=edge(j,n-1);
                r.minus=(a&edge(i,j)) ? -2 : -6;
                r.plus=21+r.minus;
            }
        }
        if(t==7) {
            int64_t weight;
            std::cin>>weight;
            check(std::cin && rows==1 && d==1 && weight>=0,"invalid scalar");
            r.gram.push_back(weight);
            terms[a].push_back(std::move(r));
            return weight;
        }
        Integer cost=0;
        r.gram.resize(d*d);
        vector<int64_t> b(d);
        for(int j0=0;j0<rows;++j0) {
            for(auto& x:b) std::cin>>x;
            check(bool(std::cin),"invalid integer factor");
            Integer mx=0;
            for(auto x:b) mx=std::max(mx,static_cast<Integer>(x)*x);
            cost=add(cost,mx);
            for(int y=0;y<d;++y) for(int z=0;z<=y;++z) {
                // 64 by 64 signed products fit signed 128.
                auto& v=r.gram[y*d+z];
                v=add(v,static_cast<Integer>(b[y])*b[z]);
            }
        }
        for(int y=0;y<d;++y) for(int z=0;z<y;++z)
            r.gram[z*d+y]=r.gram[y*d+z];
        for(auto& v:r.gram) v=mul(multiplier,v);
        terms[a].push_back(std::move(r));
        return mul(cost,multiplier);
    }
    inline Integer score(Mask g) const {
        const vector<Row>& act=terms[g&roots];
        if(act.empty()) return 0;
        int id=left[(g>>left_shift)&left_mask]*d+right[(g>>right_shift)&right_mask];
        Integer s=0;
        for(const Row& row:act) {
            int mult=(g&row.query)==row.query ? row.plus : row.minus;
            s=add(s,mul(row.gram[id],mult));
        }
        return s;
    }
};

bool triangle_and_isolate(int n,Mask g) {
    for(int i=0;i<n;++i) for(int j=0;j<i;++j) for(int k=0;k<j;++k) {
        if(!(g&edge(i,j)) || !(g&edge(i,k)) || !(g&edge(j,k))) continue;
        for(int l=0;l<n;++l) if(l!=i && l!=j && l!=k
            && !(g&edge(l,i)) && !(g&edge(l,j)) && !(g&edge(l,k))) return true;
    }
    return false;
}

void kneser(Bits& support,int n) {
    vector<Mask> labels;
    for(int i=0;i<7;++i) for(int j=0;j<i;++j)
        labels.push_back((1u<<i)|(1u<<j));
    int count=0;
    array<Mask,8> used{};
    auto visit=[&](auto&& self,int pos,int start,Mask g)->void {
        if(pos==n) {
            support.insert(g);
            ++count;
            return;
        }
        for(int i=start;i<21;++i) {
            used[pos]=labels[i];
            Mask h=g;
            for(int j=0;j<pos;++j)
                if(!(used[pos]&used[j])) h|=edge(pos,j);
            self(self,pos+1,i,h);
        }
    };
    visit(visit,0,0,0);
    int expected=1;
    for(int k=1;k<=n;++k) expected=expected*(20+k)/k;
    check(count==expected,"multiset enumeration");
}

// Exhaust every ordering of one representative of each supported prefix.
// A positive mark pulled back along that ordering is a witness.
void test_marks(const Family& scalar) {
    Bits supported(7), seen(7);
    kneser(supported,7);
    int classes=0,singles=0,pairs=0;
    for(Mask g=0; g<(1u<<L(7)); ++g) {
        if(!supported.get(g) || seen.get(g)) continue;
        ++classes;
        array<bool,128> ok{};
        array<int,7> p{0,1,2,3,4,5,6};
        do {
            Mask h=0;
            for(int j=0;j<7;++j) for(int i=0;i<j;++i)
                if(g&edge(p[i],p[j])) h|=edge(i,j);
            seen.insert(h);
            for(const Row& r:scalar.terms[h]) {
                Mask a=0;
                for(int i=0;i<7;++i) if(r.query&edge(i,7)) a|=1u<<p[i];
                if(r.gram[0]>0) ok[a]=true;
            }
        } while(std::next_permutation(p.begin(),p.end()));
        for(int j=0;j<7;++j) {
            check(ok[1u<<j],"missing degree witness");
            ++singles;
            for(int i=0;i<j;++i) if(!(g&edge(i,j))) {
                for(int z=0;z<7;++z) {
                    if(z==i || z==j) continue;
                    if(bool(g&edge(i,z))==bool(g&edge(j,z))) continue;
                    check(ok[(1u<<i)|(1u<<j)],"missing nonedge witness");
                    ++pairs;
                    break;
                }
            }
        }
    }
    check(classes==199 && singles==1393 && pairs==1842,"mark counts");
    std::cerr<<"supported prefixes "<<classes<<", marks "<<singles<<" and "<<pairs<<"\n";
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    constexpr int k=8;
    auto steps=ordering(k);
    int rows;
    int64_t multiplier;
    std::cin>>rows>>multiplier;
    check(std::cin && rows>0 && multiplier>0,"header");
    Family four,five,seven;
    four.setup(k,4); five.setup(k,5); seven.setup(k,7);
    Integer cost=0, min_weight=0;
    for(int z=0;z<rows;++z) {
        int t,m,i,j,h,d;
        Mask a;
        std::cin>>t>>a>>m>>i>>j>>h>>d;
        check(std::cin && (t==4 || t==5 || t==7),"root mismatch");
        Family& f=t==4 ? four : (t==5 ? five : seven);
        Integer v=f.input(a,m,i,j,h,d,multiplier);
        if(m>0) cost=add(cost,v);
        if(t==7 && v>0 && (!min_weight || v<min_weight)) min_weight=v;
    }
    check(cost>0 && cost<=mul(1000000000,min_weight),"scalar bound");
    test_marks(seven);
    Bits seen(k), support(k);
    kneser(support,k);
    int norbits=0,n_kg=0;
    uint64_t total=0;
    for(Mask g=0;g<(1u<<L(k));++g) {
        if(seen.get(g)) continue;
        ++norbits;
        Integer sum=0;
        int aut=0,fresh=0;
        bool kg=false;
        auto score=[&](Mask m) {
            if(seen.insert(m)) {
                ++fresh;
                if(support.get(m)) kg=true;
            }
            aut+=(m==g);
            sum=add(sum,add(four.score(m),add(five.score(m),seven.score(m))));
        };
        Mask m=g;
        score(m);
        for(const auto& step:steps) {m=step(m);score(m);}
        check(fresh*aut==factorial(k),"inconsistent stabilizer");
        check(kg ? sum==0 : sum<0,"permutation signs");
        if(!kg) check(mul(40320,cost)<=mul(-1000000000,sum),"gap bound");
        total+=fresh;n_kg+=kg;
        std::cout<<g<<' '<<aut<<' '<<triangle_and_isolate(k,g)
                 <<' '<<kg<<' '<<decimal(sum)<<'\n';
    }
    check(total==(1u<<L(k)),"mask census");
    check(norbits==12346 && n_kg==612,"orbit count");
    std::cerr<<"order "<<k<<", "<<total<<" masks, "<<norbits
             <<" orbits, "<<n_kg<<" Kneser classes\n";
}
