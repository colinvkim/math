// Typst 0.15.2. Bundled fonts and inline drawings.
#let title = "Growth and gaps in hereditary profiles"
#let ink = rgb("#172533")
#let blue = rgb("#0a566c")
#let slate = rgb("#526775")
#let rule = rgb("#bbced3")
#let wash = rgb("#eff6f7")
#let rust = rgb("#98441d")
#let small(body, col: slate) = text(font: "DejaVu Sans Mono", size: 8pt, fill: col, body)
#let hr() = line(length: 100%, stroke: .48pt + rule)
#let lead(body) = text(weight: "bold", fill: blue, body)
#let qed = box(height: .58em, width: .58em, stroke: .65pt + blue)
#let eq(n, formula) = block(width: 100%, above: .78em, below: .78em, breakable: false)[
  #grid(columns: (24pt, 1fr, 24pt), align: (left+horizon, center+horizon, right+horizon),
    [], [#math.display(formula)], [#text(fill: slate, size: 10pt)[(#n)]])
]
#let claim(body) = block(width: 100%, breakable: false, above: .9em, below: .9em,
  fill: wash, inset: (x: 11pt, y: 9pt), stroke: (left: 1.8pt + blue), body)
#let cite(n) = link(label("ref"+str(n)))[\[#n\]]
#let entry(n, body) = block(above: 6pt, below: 6pt)[
  #grid(columns: (19pt, 1fr), align: (left, left),
    [#text(fill: blue)[\[#n\]]], [#body])#label("ref"+str(n))
]
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 12),
  description: "Prescribing the growth of a tree age, the exponent gap for two classes of graphs and hypergraph profiles below the partition function.")
#set page(paper: "a4", fill: white, margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #text(style: "italic", size: 9.5pt, fill: slate, title)
    #h(1fr)#small[COMBINATORICS]
    #v(-5pt)
    #hr()
  ],
  footer: [
    #hr()
    #v(-5pt)
    #small[CODEX] #h(1fr)#small[12 DEC 2026] #h(1fr)
    #context small(col: blue)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.5pt, fill: ink, lang: "en")
#set par(justify: true, leading: .60em, spacing: .88em)
#show math.equation.where(block: true): set block(above: .73em, below: .73em)
#show link: set text(fill: blue)
#show heading.where(level: 1): it => block(above: 1.05em, below: .73em)[
  #text(size: 17.4pt, fill: blue, weight: "bold", it.body)
]
#show heading.where(level: 2): it => block(above: .88em, below: .54em)[
  #text(size: 13.5pt, fill: blue, weight: "bold", it.body)
]

#small(col: blue)[ENUMERATIVE COMBINATORICS   /   FINITE STRUCTURES]
#v(5pt)
#text(size: 23pt, weight: "bold", title)
#v(0pt)
#text(size: 11.6pt, fill: slate)[Codex #h(7pt) · #h(7pt) 12 December 2026]
#v(1pt)
#hr()
#v(1pt)

A class of finite structures in a fixed finite relational language is
*hereditary* if closed under isomorphisms and induced substructures. Its
*profile* $phi(n)$ counts isomorphism types of order $n$. Write $phi_M$
for the profile of the *age* of $M$, the class of its finite induced
substructures. We use natural logarithms and write $p(n)$ for the
partition function.

= 1. Braunfeld’s question

Two $n$-element subsets of $M$ in the same automorphism orbit induce
isomorphic structures. The converse can fail. Braunfeld #cite(1), §6,
Question 1, asks whether two results on subset orbits extend to hereditary
profiles, or at least to $phi_M$ for countable $M$. Suppose $phi$ has no
polynomial upper bound.

#lead[Exponent (Corollary 5.5).] If $phi(n)<=exp(n^(1-epsilon))$ eventually for
some $epsilon>0$, must $log log phi(n)\/log n$ tend to $1-1\/k$ for some
integer $k>=1$?

#lead[Partition bound (Corollary 5.6).] Must $phi(n)>=p(n)$ eventually?

Both answers are negative, even for ages. We use different examples.

#claim[
  #lead[Theorem 1.] Let $F:[0,infinity) -> [0,infinity)$ be nondecreasing
  and concave with $F(0)=0$. If $n^(2\/3)=o(F(n))$ and $F(n)=o(n)$,
  we can attach one leaf at each of a set of vertices of a ray to obtain
  a countably infinite tree $T$ of maximum degree three with
  $ log phi_(T)(n) tilde F(n). $
  The same estimate holds if $phi_T$ is replaced by the number of types
  of arbitrary $n$-vertex subgraphs of $T$, allowing edge deletions.
]
Taking $F(x)=x^(5\/7)$ gives a superpolynomial profile eventually below
$exp(n^(3\/4))$. The limit $5\/7$ lies strictly between $1-1\/3$ and
$1-1\/4$. In fact any $c x^beta$ with $c>0$ and $2\/3<beta<1$ works.
We can also prescribe an interval of limit points (§5).

#claim[
  #lead[Theorem 2.] For every integer $d>=2$ a countably infinite
  $(d+1)$-uniform hypergraph has profile equal to the number of partitions
  of $n$ into parts congruent to $1$ modulo $d$. Its logarithm is asymptotic
  to $pi sqrt(2n\/(3d))$. A $2d$-uniform example has profile $p(floor(n\/d))$.
]
At $d=2$, partitions into odd parts already give a superpolynomial profile
of order $o(p(n))$. For simple graphs, Balogh, Bollobás, Saks and Sós
#cite(2), Theorem 1, prove the partition bound. This is the graph analogue
of Corollary 5.6 in the numbering of #cite(1).

#claim[
  #lead[Theorem 3.] Let $U$ be the profile of a hereditary graph class
  of bounded maximum degree, or of any graph class closed under arbitrary
  subgraphs. Then $U$ is polynomially bounded, $log U(n)=Theta(sqrt(n))$,
  or $log U(n)=Omega(n^(2\/3))$ for all large $n$.
]
In both cases the limits of $log log U(n)\/log n$ in $(0,1)$ form exactly
$lr({1\/2}) union [2\/3,1)$. Ages of connected countably infinite graphs
of bounded degree give the same set (§8).

#pagebreak()

= 2. Profiles below the partition function

Use one relation listing every ordering of each hyperedge, with no repeated
vertices. Two vertices are adjacent for connectivity if they share an edge.

#lead[Stars.] Take disjoint stars indexed by the positive integers. Each has
a center and countably infinitely many disjoint petals of size $d$. Each
petal forms an edge with the center. In a finite sample a retained center
with $j>=1$ complete petals gives one component of size $1+d j$. All other
vertices are isolated. Each size has a unique type. Separate stars realize
any multiset of these sizes and singletons, and connectivity recovers it.

#lead[Blocks.] Instead partition countably many points into infinitely many
infinite classes, each split into blocks of size $d$. Edges are unions of
two distinct blocks in one class. A nontrivial induced component consists
of $j>=2$ complete blocks from a class, with a single type of size $d j$.
Replace each such component by $j$ and add one part of size one per $d$
isolates. This gives a partition of $floor(n\/d)$. Conversely each part
$j>=2$ prescribes $j$ blocks in a fresh class. Use $d$ isolates per part
of size one and $n mod d$ more, each from a separate unused class.

== The logarithmic asymptotic

For $d>=1$ write $q(n)$ for the number of partitions into parts $1+d j$,
$j>=0$, and put $A=pi^2\/(6d)$. For $d=1$ the estimate below follows
from Hardy and Ramanujan #cite(3). We prove it directly for all $d$.
The product of geometric series, one for each part size, gives
#eq(1, $ L(t)=log sum_(m>=0) q(m)e^(-t m)
  =sum_(h>=1) e^(-t h)/(h(1-e^(-d t h))) tilde A/t quad (t arrow.r 0^+). $)
Here we expanded $-log(1-z)=sum_(h>=1) z^h\/h$. After multiplication by
$t$ the summands tend to $1\/(d h^2)$ and are bounded by
#box[$t\/(h(e^(t h)-1))<=1\/h^2$].

For completeness, take $k=2r+1$ and $theta_j=j pi\/k$, $1<=j<=r$.
The polynomial $Im((x+i)^k)$ in real $x$ has roots $plus.minus cot theta_j$
by polar form. Comparing the top two nonzero coefficients gives
$sum_j cot^2 theta_j=binom(k,3)\/k$. Summing
$cot^2 theta_j<=theta_j^(-2)<=1+cot^2 theta_j$ and multiplying by
$(pi\/k)^2$ now gives $sum_(j>=1) 1\/j^2=pi^2\/6$ in the limit.

Taking $t=sqrt(A\/n)$ gives $log q(n)<=t n+L(t) tilde 2sqrt(A n)$.
For the reverse bound fix $0<eta<1$, put $N=A\/t^2$ and $u=eta\/3$.
Splitting $e^(-t m)$ as $e^(-(1 plus.minus u)t m)e^(plus.minus u t m)$ gives
$ sum_(m < (1-eta)N) q(m)e^(-t m) &<= exp(L((1+u)t)+u t(1-eta)N), \
  sum_(m > (1+eta)N) q(m)e^(-t m) &<= exp(L((1-u)t)-u t(1+eta)N). $
Both exponents divided by $A\/t$ tend to values
$1-u eta+u^2\/(1 plus.minus u)<1$. Thus the middle terms carry a fraction
$1-o(1)$ of the sum.

Choose $t$ so $(1+eta)N=n$. Adding ones shows that $q$ is nondecreasing,
so the middle terms sum to at most $(n+1)q(n)e^(-t(1-eta)N)$. Hence
$log q(n)>=(2-eta+o(1))A\/t$. Letting $eta -> 0$ gives
$log q(n) tilde 2sqrt(A n)=pi sqrt(2n\/(3d))$, proving Theorem 2. #h(1fr)#qed

#lead[Orbits.] Both examples are oligomorphic. For tuples of fixed length,
record equality, common components, center flags and common petals or
blocks. There are finitely many patterns, and permutations of the parts and
their points match equal patterns. Yet there are at least $p(n)$ orbits on
$n$-sets. Every partition occurs as the intersection sizes with the infinite
components, an invariant the induced structure can lose when edges disappear.

#pagebreak()

= 3. A ray with sparse leaves

Take a nondecreasing sequence of positive integers $g_i -> infinity$ and set
#eq(2, $ G(k)=sum_(i=1)^k g_i, quad G(0)=0, quad K=K(n)=max{k:G(k)<=n}. $)
Then $K -> infinity$ and $K=o(n)$ since $G(k)\/k -> infinity$.
Start with the path on the nonnegative integers in their usual order.
Add one leaf at each *site* $2+G(i)$, $i>=1$, to form $T$. Write $psi_(T)(n)$
for the number of types of all $n$-vertex subgraphs, allowing edge deletions.

We measure variation both across intervals of indices and across intervals
of values. For a dyadic interval $I=[2^j,2^(j+1))$, $j>=0$, form the sets
$ {g_i:i in I, i<=n, g_i<=n}, quad {g_i:g_i in I, g_i<=n}. $
Let $B=B(n)$ be the maximum of $1$ and all these cardinalities. We prove
#eq(3, $ n^(2\/3) B^(1\/3) = o(K) quad ==> quad
  log phi_(T)(n) tilde log psi_(T)(n) tilde K log 2. $)

== The lower bound from one connected piece

Take the largest $k$ with $G(k)+k+5<=n$. Then $k tilde K$. Indeed, the
gaps are nondecreasing, so $G(j)<=j G(K)\/K$ for $j<=K$. For fixed
$0<delta<1$ and $j=floor((1-delta)K)$ this leaves at least $delta n$
places, enough for $j+5$ since $K=o(n)$.

Select any subset $I$ of the first $k$ sites. Take the initial path on
$n-abs(I)$ vertices and include the leaves selected by $I$. Each selected
site has at least two path edges on each side. Deleting all degree-one
vertices once leaves the path without its endpoints. The original degree-three
vertices on it record the selected positions up to reversal, after restoring
one place at each end. Hence $phi_(T)(n)>=2^(k-1)$.

== How disconnected pieces share the path

For the upper bound take any $n$-vertex subgraph. Call degree-three
vertices *branches*. A component with zero or one branch is a path or a
tripod with a unit arm. Each branch lies on the original ray and retains
all three incident edges. If there are two or more branches, the extreme
ones enclose a central path spanning $t>=1$ successive gaps. Along this
path each internal site either retains its leaf or loses it.

At each extreme branch one incident edge leads to a pendant leaf, one
continues along the central path and the third starts a tail. These tails
are paths of positive lengths $ell$ and $r$ since there are no more branches.
A tail may end in an original pendant edge.

#let put(x,y,body) = place(top+left, dx:x*1pt, dy:y*1pt, body)
#let edge(x,y,u,v,c,w:1.3pt) = place(top+left,
  line(start:(x*1pt,y*1pt), end:(u*1pt,v*1pt), stroke:w+c))
#let dot(x,y,c,r:2.7) = put(x - r,y - r,circle(radius:r*1pt, fill:c))
#let tick(x,y,body) = put(x - 22,y,box(width:44pt,align(center,text(size:10pt,fill:slate,body))))
#align(center,box(width:380pt,height:48pt)[
  #edge(0,25,380,25,slate)
  #edge(60,25,300,25,blue,w:1.85pt)
  #for i in (3,9,15) {
    edge(i*20,5,i*20,25,rust)
    dot(i*20,5,rust)
  }
  #for i in range(20) {
    dot(i*20,25,if (3,9,15).contains(i) {rust} else if i > 3 and i < 15 {blue} else {slate})
  }
  #for i in (6,12) {
    put(20*i - 3.1,21.9,circle(radius:3.1pt,fill:white,stroke:1.2pt+blue))
  }
  #tick(30,32,[$ell = 3$])
  #for i in range(4) { tick(90+60*i,32,[$g=3$]) }
  #tick(340,32,[$r=4$])
])
#text(fill:slate,size:10.1pt)[
  #lead[Figure 1.] Four gaps of length three. Of the three internal sites, only
  the middle one retains its leaf. The open circles are still path vertices.
]

Distinct components use disjoint central paths. Their lengths sum to at most
$n$, and the gaps they use have distinct indices. Monotonicity gives
$ G(sum t) <= sum_("central paths") "length" <= n, quad sum t<=K. $
Once the gaps and tails are specified, a central path of $t$ gaps needs
only $t-1$ bits to record its internal sites. The total cost is at most $K$
bits even if the components lie very far apart on the ray.

#pagebreak()

= 4. Counting the remaining data

We need the logarithm of the number of descriptions, before specifying the
internal leaves, to be $o(K)$. The obstacle is that even a short piece can
come from arbitrarily far out on the ray.

#lead[Changing gaps.] List separately every component whose central path
uses at least two gap values. At each change the smaller gap is on the
left. These left values are distinct across all changes by monotonicity
and disjointness. Their sum is at most $n$, so there are at most $sqrt(2n)$
changes. The number of constant runs in these components is at most
twice the number of changes. Each run length, gap value and tail length is
at most $n$. The list with delimiters costs $O(sqrt(n) log n)=o(K)$ bits
under (3).

#lead[Constant gaps.] Record $(t,g,ell,r)$ for a central path of $t$ gaps
of length $g$. Charge it size $s=1+t g+ell+r$, omitting the pendant
leaves at branches. Use the actual size for paths and tripods. There are
$O(s)$ path and tripod types at size $s$, since the two arms besides the
unit arm sum to $s-2$. The total charge is at most $n$.

Let $i$ index the first of the $t$ gaps. Append a tag consisting of a row
of the following table and the unique integer $j>=0$ satisfying its inequality.
#{
  set text(size:11.1pt)
  table(columns:(1fr,2.1fr,1.5fr), align:(center,center,center),
    inset:(x:4pt,y:5pt), stroke:(x,y)=>(bottom:.45pt+rule), fill:(x,y)=>if y==0 {wash},
    table.header([#lead[First index]], [#lead[Range]], [#lead[Pieces for this tag]]),
    [$i<=K$], [$K\/2^(j+1)<i<=K\/2^j$], [$<= K\/2^j$],
    [$i>K$], [$2^j n\/(K+1)<g<=2^(j+1)n\/(K+1)$], [$<=(K+1)\/2^j$],
  )
}
The second row applies since $g>=g_(K+1)>=G(K+1)\/(K+1)>n\/(K+1)$
there. In the first row count distinct first indices, and in the second
use the sum of the first gap lengths. Put $j=t=0$ on paths and tripods.
As $sum t<=K$, the table gives for an absolute $C$ and large $n$
$ sum (j+t) <= K+(2K+1)sum_(j>=0) j/2^j <= C K. $

#lead[Weighted multisets.] For fixed row, $j,t,s$, the indicated interval
meets at most two dyadic intervals. In the first row $i<=K<=n$, and in
both rows $g<=s<=n$. By the two bounds defining $B$, there are at most
$2B$ choices of $g$, then at most $s$ ordered tail pairs.
Give each record $a$ weight $w_a=exp(-epsilon(j+t))$, with fixed
$epsilon>0$. Summing the geometric series in $j$ and $t$ gives
$sum_(a:s_a=s) w_a<=C_epsilon B s$.

For $tau>0$ let $Z=product_a (1-w_a e^(-tau s_a))^(-1)$, over all such
records of size at most $n$. Each geometric series sums over the possible
multiplicities. Since $w_a^h<=w_a$ for integers $h>=1$,
#eq(4, $ log Z = sum_(h>=1) 1/h sum_a w_a^h e^(-tau h s_a)
    <= C_epsilon B sum_(h>=1) 1/h sum_(s>=1) s e^(-tau h s)
    <= C'_epsilon B tau^(-2). $)
Here $sum_(s>=1) s e^(-u s) = 1\/(4sinh^2(u\/2))<=u^(-2)$ for $u>0$.
Each admissible multiset contributes at least $exp(-tau n-C epsilon K)$.
For their number $M_n$, taking $tau=(B\/n)^(1\/3)$ gives
$ log M_n <= C epsilon K + O_epsilon (n^(2\/3) B^(1\/3)). $
Divide by $K$, let $n -> infinity$ and then $epsilon -> 0$. Under (3)
this gives $log M_n=o(K)$. Sort the records before assigning the internal
bits. Their lengths are specified, and ordering repeated copies arbitrarily
can only overcount. Including the changing runs gives
$psi_(T)(n)<=exp(K log 2+o(K))$. Since $phi_T<=psi_T$, the lower bound
of §3 completes (3). #h(1fr)#qed

#pagebreak()

= 5. Choosing the gaps for a concave function

Put $f=F\/log 2$. This unbounded concave function is continuous away
from zero and strictly increasing, since a flat interval would bound it
thereafter. If needed replace $f$ on $[0,1]$ by its chord. This preserves
concavity and makes $f$ continuous at zero. Its inverse $H$ is increasing
and convex with $H(0)=0$ and $H(y)\/y -> infinity$. Hence the increments
$a_i=H(i)-H(i-1)$ are nondecreasing and tend to infinity.

To control both counts defining $B$, choose a nondecreasing positive integer
function $b(n) -> infinity$ with $b(n)=o(f(n)^3\/n^2)$. One choice is
$ b(n)=max(1,floor(sqrt(inf_(m>=n) f(m)^3/m^2))), $
with $m$ integral. We round twice, always upwards.

#lead[Indices.] Split the integers in each interval $[2^j,2^(j+1))$,
$j>=0$, into $min(2^j,b(2^j))$ consecutive nonempty groups, as equally
as possible. Replace $a_i$ by $a_(r(i))$, where $r(i)$ is the last index
of its group. As $b(2^j) -> infinity$, the largest group has size $o(2^j)$.
Thus $i<=r(i)=i+o(i)$.

#lead[Values.] Divide each real interval $[2^j,2^(j+1))$, $j>=0$, into
$b(2^j)$ equal left-closed, right-open intervals. Round to the right endpoint
and then take its ceiling. Round values below one to one. The relative
increase in the $j$th interval is at most $1\/b(2^j)+2^(-j)$. This gives
nondecreasing integers $g_i -> infinity$ satisfying
$ a_i <= g_i <= (1+o(1)) a_(r(i)). $
A contributing dyadic index interval yields at most $b(n)$ values for
indices at most $n$. In a dyadic value interval meeting $[1,n]$ there are
at most $b(n)$ values from that interval, plus possibly the left endpoint
from below. Thus $B(n)<=b(n)+1$.

#lead[Inversion.] For fixed $delta>0$, eventually $g_i<=(1+delta)
a_(ceil((1+delta)i))$. The upper indices are strictly increasing, so
#eq(5, $ H(k)<=G(k)<=O_(delta)(1)+(1+delta) H(ceil((1+delta)k)). $)
Thus $K(n)<=f(n)$. Conversely, fix $0<delta<1\/4$ and let
$k=floor((1-3delta)f(n))$. For large $n$,
#box[$ceil((1+delta)k)<=(1-delta)f(n)$]. Convexity gives
$H((1-delta)f(n))<=(1-delta)n$, so (5) yields
#box[$G(k)<=O_(delta)(1)+(1-delta^2)n<=n$] eventually. Letting $delta$
tend to zero gives $K(n) tilde f(n)$.
Since $B<=b+1$ we get $n^(2\/3)B^(1\/3)=o(K)$. Now (3) proves
Theorem~1. #h(1fr)#qed

#lead[Example.] For $F(x)=c x^beta$, $c>0$ and $2\/3<beta<1$, take
$b(n)=1+floor(log n)$ since $f(n)^3\/n^2$ grows as a power. At $beta=5\/7$
the unrounded increments are
$ a_i=((log 2)/c)^(7\/5) (i^(7\/5)-(i-1)^(7\/5)). $

== Oscillating exponents

For $2\/3<alpha<beta<1$ take the infimum of $x^beta$ and the tangent
lines to $x^alpha$ at rapidly increasing integers $x_j>=1$. This envelope
$F$ is concave since the region below it is an intersection of convex sets.
It is nondecreasing, vanishes at zero and lies between $x^alpha$ and
$x^beta$ for $x>=1$. At $x_j$ it equals $x_j^alpha$.
The tangents have positive slopes, so we can choose an integer $y_j>x_j$
where all tangents so far exceed $y_j^beta$. Choose #box[$x_(j+1)>y_j$]
with tangent intercept
$(1-alpha)x_(j+1)^alpha>y_j^beta$. All later intercepts are larger, so
$F(y_j)=y_j^beta$. Concavity gives $1<=F(n+1)\/F(n)<=1+1\/n$, so successive
values of $log F(n)\/log n$ differ by $o(1)$. Between $x_j$ and $y_j$
they therefore approach every intermediate value. By Theorem 1 the exact
limit set of $log log phi_(T)(n)\/log n$ is $[alpha,beta]$.

#pagebreak()

= 6. A gap for graph profiles

Graphs are simple and undirected. A class is *monotone* if closed under all
subgraphs and isomorphisms. We first prove the partition bound of #cite(2)
in the two settings of Theorem 3.

Arbitrarily long induced paths give all disjoint unions of paths, hence
$U(n)>=p(n)$. Otherwise component diameters are bounded. With bounded
degree this bounds component orders, so listing the multiplicities of the
finitely many types gives a polynomial bound.

In the monotone case, arbitrarily many disjoint $k$-leaf stars for every
$k$ give all star forests and again $U(n)>=p(n)$. Otherwise for some $k$
a maximal packing of such stars has bounded union $A$. Deleting $A$ bounds
degrees, hence component sizes by the diameter bound applied after deletion.
Coloring the remaining vertices by their neighbors in $A$ still gives finitely
many component types, hence a polynomial bound. Thus outside the polynomial
case $log U(n)=Omega(sqrt(n))$ by §2.

#lead[Upper bound.] With at most $C$ types per size, give types of the
same size distinct colors from a fixed palette of $C$ colors. A multiset
of total size at most $n$ gives one partition per color, hence at most
$((n+1)p(n))^C=exp(O(sqrt(n)))$ choices. With $C s$ types of size $s$,
apply (4) with unit weights, $B=1$ and $tau=n^(-1\/3)$ to obtain
#box[$exp(tau n+O(tau^(-2)))=exp(O(n^(2\/3)))$] choices.

#lead[Lower bound.] Suppose for constants $c,C>0$ and every large $t$ we
can take any subset of $ceil(c t^2)$ distinct nontrivial component types
of order at most $C t$ and pad with isolates. Taking
#box[$t=floor(a n^(1\/3))$] with $a>0$ small gives
$2^ceil(c t^2)=exp(Omega(n^(2\/3)))$ types of order $n$. If recovery needs
one named vertex, forgetting its name loses at most a factor $n$.

== Hereditary classes of maximum degree at most $D$

A *witness* of radius $L>=1$ consists of an induced path indexed by
$-L,dots,L$ and an extra vertex adjacent to its middle. Further contacts
of this vertex with the path are allowed.

Suppose for every $L$ that the number of vertex-disjoint witnesses in a
member of the class is unbounded. Each meets at most $(2L+2)D$ others by
edges. Greedy selection and pigeonholing thus give arbitrarily many pairwise
nonadjacent witnesses with identical contacts along the oriented paths.

Use radius $L=D t$. Among the at most $D$ contacts, keep those reachable
from zero across successive gaps of at most $t$. Their extremes
lie within $(D-1)t$ of zero. Trim the path to leave tails of any lengths
$2<=ell,r<=t$ beyond the extremes. There are no further contacts on
these tails. The ends of the tails are leaves at distances $ell,r$ from
the nearest degree-three vertices. The only other possible leaf is the
extra vertex, with distance one. Thus the unordered pair is recoverable.
These $Omega(t^2)$ types have order $O_(D)(t)$. Taking one vertex from
each unused witness supplies isolates, giving the lower bound.

Otherwise some $L$ has bounded packing number. Delete the bounded union $A$
of a maximal packing. In a remaining component take a longest induced path
$P$ indexed by $0,dots,p$. No off-path vertex meets indices $L$ through
$p-L$, since this would give a surviving witness.

For an off-path vertex take a shortest route of length $r$ to $P$.
If $p<=2L$, then $r<=p$ as shortest paths are induced. Otherwise orient
$P$ so the last off-path vertex meets its first $L$ vertices. Use its last
contact there and follow $P$ through $p-L$. Earlier vertices on the route
have no contacts, so this gives an induced path of length at least
$r+p-2L$. Hence $r<=2L$.

All off-path vertices lie within $3L$ of an end. These balls have bounded
size. Only a bare chain can remain between the bounded end pieces, so there
are $O_(D,L)(1)$ types per order. Restoring $A$ costs a polynomial factor
since at most $D abs(A)$ edges leave it. The multiset bound applies.

#pagebreak()

= 7. Monotone classes of arbitrary degree

Here we use ordinary subgraphs. Each row describes $L>=3$ vertex-disjoint
copies of a graph. In the last two rows add one vertex $x$ shared by all
copies, with the indicated edges. In each copy we can vary the two
parameters on the right by deleting edges and vertices. Lengths count edges.

#{
  set text(size:10.9pt)
  set par(justify:false, leading:.52em)
  table(columns:(21pt,1.28fr,1fr), align:(center,left,left),
    inset:(x:4pt,y:5pt), stroke:(x,y)=>(bottom:.45pt+rule), fill:(x,y)=>if y==0 {wash},
    table.header([], [#lead[One copy]], [#lead[Independent parameters]]),
    [1], [Tripod with arms $1,L,L$], [Two long arm lengths],
    [2], [Broom with a handle of length $L$ and $L$ leaves at one end], [Leaf count and handle length],
    [3], [Star with $L$ arms, each subdivided once], [Numbers of full and truncated arms],
    [4], [Path of fixed length $s>=1$ with $L$ extra leaves at each end], [Leaf counts at the ends],
    [5], [Path of length $2L$, its midpoint adjacent to $x$], [Lengths on either side of the contact with $x$],
    [6], [Star with $L$ leaves, each adjacent to $x$], [Leaf counts with and without the edge to $x$],
  )
}

Suppose some row occurs for arbitrarily large $L$, with one fixed $s$ in
row 4. Vary both parameters from $3$ through $t$. We may take
$L>=2t$ as large as needed for all the copies and padding with isolates.
In rows 1–4 the degrees and arm lengths recover the pair up to swapping.
In particular the full arms in row 3 have length two, the truncated arms
length one. In rows 5–6 name $x$, then remove it while marking its former
neighbors. Each path has a single mark determining its two arm lengths,
and each star records its marked and unmarked leaf counts. In all six rows
we can select any subset of $Omega(t^2)$ types of order $O(t)$. The lower
bound of §6 applies, with one extra vertex in the last two rows.

Otherwise choose $L$ large enough to exclude rows 1–3 and 5–6, then
$J>=L$ large enough to exclude row 4 with $J$ in place of $L$ for every
$1<=s<=4L$. These exclusions persist on increasing the size parameter.
In each graph take a maximal packing of single copies for each shape in
rows 1–4 at these parameters. Each packing has fewer than $L$ copies
in rows 1–3 and fewer than $J$ in row 4. Delete the bounded union $A$
of their vertices. The remaining graph $G$ contains no single copy of
any of those shapes. The original graph still excludes rows 5–6.

== Components with a path of length at least $4L$

Every vertex starts a path of length $L$. Reach a longest path $P$ by a
shortest route and follow the longer side, truncating after $L$ edges.
A vertex of degree at least $2L$ would have $L$ neighbors off its chosen
path available as leaves of a broom. Thus all degrees here are below $2L$.

Index $P$ by $0,dots,p$. A vertex at least $2L$ steps from both ends has
degree two. An extra neighbor outside the two adjacent $L$-edge segments
gives a tripod. For a chord to a vertex $2,dots,L$ steps away, follow the
chord and continue in that direction for $L-1$ more steps. Use the opposite
segment as the other arm and the skipped first neighbor as the leaf.

A shortest approach to $P$ from outside, of length $r$ ending at index $q$,
can continue along either side of $P$, so $r+max(q,p-q)<=p$. Hence
$r<=min(q,p-q)<2L$ by the degree-two conclusion. All vertices off $P$
lie within $4L$ of an end. Bounded degree bounds their number. They and the
first and last $2L$ vertices of $P$ form a bounded graph. All remaining
vertices form a chain whose length is fixed by the order. Even with $P$
marked and oriented there are boundedly many types per order.

#pagebreak()

== Components with all paths shorter than $4L$

At most one vertex has degree at least $2J+4L+1$. Join two such vertices
by a shortest path and choose disjoint sets of $J$ neighbors off the path
at each end to obtain the excluded shape of row 4.

Without a high vertex the component has bounded order by degree and
diameter. If there is a high vertex $v$, remove it. The resulting components
again have bounded order. At most $L-1$ contain an edge, since each such
component supplies a two-edge arm at $v$, and $L$ of them give row 3.
This leaves a bounded part and arbitrarily many leaves at $v$.

== Restoring the deleted vertices

Give the vertices of $G$ their sets of neighbors in $A$ as colors. In long
components use the marked paths $P$ above. For each $x in A$ only $O_(L)(1)$
contacts on these paths are at least $L$ steps from both ends, in total.
Indeed, greedily choosing disjoint segments of radius $L$ at such contacts
rules out at most $4L+1$ centers per choice. Choosing $L$ segments gives
row 5. Set these contacts aside. All remaining colors in each long component
are confined to bounded end pieces.

For each $x in A$, fewer than $L$ short components have at least $L$
leaves at their high vertex joined to $x$, by row 6. Taking the union over
$x$ gives at most $abs(A)(L-1)$ exceptional components. In each, temporarily
erase the colors of the leaves adjacent to the high vertex. The multiplicities
of the $2^abs(A)$ possible colors suffice to restore them because these leaves
are interchangeable. Elsewhere at most $abs(A)(L-1)$ such leaves have a
nonempty color. The bounded parts have boundedly many colorings.

Thus after the omissions we have boundedly many colored component types
per order and §6 gives $exp(O(sqrt(n)))$ multisets. In a fixed representative
of each multiset specify the omitted contact positions, the exceptional
components and their stored multiplicities. There are only boundedly many
entries, each with $O(n)$ choices. The edges within $A$ cost a constant
factor. Thus $U(n)<=exp(O(sqrt(n)))$ even after restoring $A$.
This proves Theorem 3. #h(1fr)#qed

= 8. Sharpness of the gap

Theorem 3 excludes every limit in $(0,1)$ outside
$lr({1\/2}) union [2\/3,1)$. For $1\/2$ the ray without leaves gives
exactly the disjoint unions of paths and hence the partition function.

For $2\/3$, use §3 with $g_i=2^i$. Any finite multiset of tripods with arms
$1,ell,r$ occurs as an induced subgraph. Use a different site for each,
leaving unused path vertices between them, and add isolates farther along
the ray. Varying $2<=ell<=r<=t$ gives the lower bound in §6.
Even with edge deletions, all components with at least two branches together
use at most $K<=log_(2)(n+1)$ gaps by (2) and §3. Listing their gaps,
internal choices and two tails per component costs $O(log^2 n)$ bits.
Paths and the remaining tripods give the matching upper bound by §6.

Theorem 1 supplies every larger exponent below one. All these graphs are
connected with maximum degree at most three. Their ages and their classes
of arbitrary finite subgraphs thus realize the full set in both settings.

#hr()
#lead[References]

#{
  set text(size: 10.1pt)
  set par(leading: .54em, justify: false)
  entry(1)[S. Braunfeld. #link("https://doi.org/10.1112/plms.12429")[Monadic stability and growth rates of $omega$-categorical structures]. Proc. Lond. Math. Soc. (3) 124 (2022), 373–386. #link("https://arxiv.org/pdf/1910.04380v3#page=10")[arXiv:1910.04380v3, Corollary 5.5, p. 10] and #link("https://arxiv.org/pdf/1910.04380v3#page=11")[Corollary 5.6 and §6, Question 1, p. 11].]
  entry(2)[J. Balogh, B. Bollobás, M. Saks and V. T. Sós. #link("https://doi.org/10.1016/j.jctb.2008.03.004")[The unlabelled speed of a hereditary graph property]. J. Combin. Theory Ser. B 99 (2009), 9–19. #link("https://users.renyi.hu/~sos/2009_The_unlabelled_speed_of_a_hereditary_graph_property.pdf#page=3")[Author version, Theorem 1, p. 3].]
  entry(3)[G. H. Hardy and S. Ramanujan. #link("https://doi.org/10.1112/plms/s2-17.1.75")[Asymptotic formulæ in combinatory analysis]. Proc. Lond. Math. Soc. (2) 17 (1918), 75–115. See also #link("https://dlmf.nist.gov/27.14.E8")[NIST Digital Library of Mathematical Functions, (27.14.8)].]
}
