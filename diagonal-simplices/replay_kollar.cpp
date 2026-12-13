// Second chamber proof for the appendix of diagonal_simplices.
// C++14. Compile e.g. g++ -std=c++14 -O3 replay_kollar.cpp -o replay_kollar
// Run ./replay_kollar 7 for dimensions 5 to 7 or ./replay_kollar 8 for all.
// Unlike verify_kollar.py the last circular gap is *smallest*. The initial
// slice is a simplex. Edge tests use ranks of active integral hyperplanes.
// Every successful leaf is justified by an integer lower bound.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

using namespace std;
using Int = int64_t;
using Vec = array<Int,8>;
using Octet = int8_t;
int d;
void require(bool ok) {
    if (!ok) throw logic_error("certificate or arithmetic check failed");
}
Int gcd0(Int a, Int b) {
    while (b) {
        Int c=a%b;
        a=b;
        b=c;
    }
    return a;
}
Int binom(int n,int k) {
    Int ans=1;
    for (int j=1;j<=k;++j) ans=ans*(n+1-j)/j;
    return ans;
}
Int dot(const Vec& a,const Vec& b) {
    return inner_product(a.begin(),a.end(),b.begin(),Int(0));
}
Int divfloor(Int u,Int v) {
    return (u-(u%v<0 ? v : 0))/v;
}

// Any potentially relevant minor has order <= 6 and entries <= 14 in
// absolute value. By Hadamard its modulus is <= 14^6*6^3 < 2^31-1.
// Thus reduction modulo the Mersenne prime preserves the relevant ranks.
// Products and differences before reduction fit signed 64-bit integers.
bool rank_enough(vector<Vec> a) {
    const Int mod=2147483647;
    int r=0, m=int(a.size());
    for (int j=0;j<d && r<d-2;++j) {
        int k=r;
        while (k<m && !a[k][j]) ++k;
        if (k==m) continue;
        swap(a[k],a[r]);
        for (int i=r+1;i<m;++i) if (a[i][j]) {
            const Int t=a[i][j];
            for (int h=j;h<d;++h)
                a[i][h]=(a[i][h]*a[r][j]-t*a[r][h])%mod;
        }
        ++r;
    }
    return r>=d-2;
}

vector<Vec> exponents, walls;
vector<pair<int,int>> groups;
int baseline, target;
struct Vertex {
    Vec g;
    vector<Octet> low,high;
    vector<int> tight;
};
using Ptr=shared_ptr<Vertex>;
using Rays=vector<Ptr>;
Int nodes, leaves, deepest, most, minleaf, biggest, tested;
void setup() {
    map<pair<Vec,int>,vector<Vec>> family;
    Int ternary=0, all=0;
    // A composition is a weakly increasing word of d indices.
    vector<int> word(d);
    while (true) {
        Vec p{};
        for (int j=0;j<d;++j) p[j]=-1;
        for (int j:word) ++p[j];
        ++all;
        if (*max_element(p.begin(),p.end())<=1) ++ternary;
        else {
            int mask=0;
            for (int j=0;j<d;++j) if (p[j]) mask|=1<<j;
            Vec shape=p;
            sort(shape.begin(),shape.begin()+d);
            family[{shape,mask}].push_back(p);
        }
        int k=d-1;
        while (k>=0 && word[k]==d-1) --k;
        if (k<0) break;
        int next=word[k]+1;
        fill(word.begin()+k,word.end(),next);
    }
    require(all==binom(2*d-1,d) && ternary%2==1);
    baseline=int((ternary+1)/2);
    target=1;
    for (int i=1;i<d;++i) target+=int(binom(2*i-1,i));
    groups.clear();
    walls.clear();
    exponents.clear();
    for (const auto& entry:family) {
        Vec sum{};
        int start=int(exponents.size());
        for (auto& p:entry.second) {
            for (int i=0;i<d;++i) sum[i]+=p[i];
            exponents.push_back(p);
        }
        require(sum==Vec{});
        groups.push_back({start,int(exponents.size())});
    }
    require(exponents.size()+ternary==size_t(all) && all<10000);
    // g_d >= 0, g_j >= g_d for all j < d.
    for (int i=0;i<d;++i) {
        Vec w{};
        w[i]=1;
        if (i<d-1) w[d-1]=-1;
        walls.push_back(w);
    }
}

Ptr vertex(Vec v) {
    auto obj=make_shared<Vertex>();
    obj->g=v;
    Vec b{};
    for (int i=0;i<d;++i) {
        require(v[i]>=0 && v[i]<=1000000);
        if (i>0) b[i]=b[i-1]+v[i-1];
    }
    Int mass=b[d-1]+v[d-1];
    require(mass>0 && mass<=1000000);
    biggest=max(biggest,mass);
    for (int i=0;i<int(walls.size());++i)
        if (dot(v,walls[i])==0) obj->tight.push_back(i);
    obj->low.reserve(exponents.size());
    obj->high.reserve(exponents.size());
    for (auto& p:exponents) {
        Int z=dot(p,b);
        require(z> -d*mass && z<d*mass);
        obj->low.push_back(Octet(divfloor(z,mass)));
        obj->high.push_back(Octet(divfloor(z-1,mass)));
    }
    return obj;
}

bool adjacent(const Vertex& x,const Vertex& y) {
    vector<Vec> a;
    size_t i=0,j=0;
    while (i<x.tight.size() && j<y.tight.size()) {
        int h=x.tight[i], k=y.tight[j];
        if (h==k) a.push_back(walls[h]);
        if (h<=k) ++i;
        if (h>=k) ++j;
    }
    if (int(a.size())<d-2) return false;
    return rank_enough(a);
}

void check(const Rays& rays) {
    ++nodes;
    if (nodes%250000==0)
        cout<<"dimension "<<d<<"  nodes "<<nodes<<endl;
    most=max(most,Int(rays.size()));
    deepest=max(deepest,Int(walls.size())-d);
    require(int(rays.size())>=d && rays.size()<100000);
    int total=int(exponents.size());
    vector<Octet> low=rays.front()->low, high=rays.front()->high;
    for (size_t j=1;j<rays.size();++j) {
        const auto& l=rays[j]->low;
        const auto& h=rays[j]->high;
        for (int i=0;i<total;++i) {
            low[i]=min(low[i],l[i]);
            high[i]=max(high[i],h[i]);
        }
    }
    int lower=baseline;
    pair<int,int> opt={10000000,10000000};
    vector<int> possible;
    for (auto G:groups) {
        int sum=0;
        for (int i=G.first;i<G.second;++i) sum-=high[i];
        lower+=max(1,sum);
        pair<int,int> preference{max(0,1-sum),G.second-G.first};
        if (preference>opt) continue;
        for (int i=G.first;i<G.second;++i) if (low[i]<high[i]) {
            if (preference<opt) {
                opt=preference;
                possible.clear();
            }
            possible.push_back(i);
        }
    }
    if (lower>=target) {
        minleaf=min(minleaf,Int(lower));
        ++leaves;
        return;
    }
    require(!possible.empty());
    int chosen=-1,cut=0;
    pair<int,int> quality{-1,-1};
    for (int i:possible) {
        int t=int(divfloor(int(low[i])+int(high[i])+1,2));
        int pos=0,neg=0;
        for (auto& x:rays) {
            pos+=x->high[i]>=t;
            neg+=x->low[i]<t;
        }
        pair<int,int> val{min(pos,neg),pos+neg};
        if (val>quality) {
            quality=val;
            chosen=i;
            cut=t;
        }
    }
    require(chosen>=0);
    Vec w{};
    for (int j=0;j<d;++j) {
        w[j]=accumulate(exponents[chosen].begin()+j+1,
                        exponents[chosen].begin()+d,Int(0))-cut;
        require(abs(w[j])<=14);
    }
    walls.push_back(w);
    Rays left,right,shared;
    for (auto& p:rays) {
        Int f=dot(p->g,w);
        if (f==0) {
            // The new wall will be active on both subslices.
            p->tight.push_back(int(walls.size())-1);
            shared.push_back(p);
        } else (f<0 ? left : right).push_back(p);
    }
    require(!left.empty() && !right.empty());
    size_t oldshared=shared.size();
    set<Vec> created;
    for (const auto& a:left) for (const auto& b:right) {
        if (!adjacent(*a,*b)) continue;
        ++tested;
        Int l=-dot(a->g,w), r=dot(b->g,w);
        // l,r <= 14*10^6, v_i <= 28*10^12 before taking the gcd.
        Vec v{};
        Int scale=0;
        for (int i=0;i<d;++i) {
            v[i]=r*a->g[i]+l*b->g[i];
            scale=gcd0(scale,v[i]);
        }
        require(scale>0);
        for (auto& c:v) c/=scale;
        require(created.insert(v).second);
        shared.push_back(vertex(v));
    }
    left.insert(left.end(),shared.begin(),shared.end());
    right.insert(right.end(),shared.begin(),shared.end());
    check(left);
    check(right);
    for (size_t j=0;j<oldshared;++j) {
        auto& tight=shared[j]->tight;
        require(tight.back()==int(walls.size())-1);
        tight.pop_back();
    }
    walls.pop_back();
}

int main(int argc,char**argv) {
    int last=argc>1 ? atoi(argv[1]) : 7;
    require(last>=5 && last<=8);
    for (d=5;d<=last;++d) {
        setup();
        nodes=leaves=deepest=most=biggest=tested=0;
        minleaf=1000000;
        Rays initial;
        for (int i=0;i<d;++i) {
            Vec g{};
            if (i<d-1) g[i]=1;
            else fill(g.begin(),g.begin()+d,1);
            initial.push_back(vertex(g));
        }
        check(initial);
        require(minleaf==target && nodes==2*leaves-1 && int(walls.size())==d);
        cout<<"PASS d="<<d<<" lower="<<minleaf<<" M="<<target+binom(2*d-1,d)
            <<" nodes="<<nodes<<" leaves="<<leaves<<" depth="<<deepest
            <<" vertices="<<most<<" largest_mass="<<biggest
            <<" intersections="<<tested<<endl;
    }
}
