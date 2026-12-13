// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Minimum degree for trees versus cliques"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 13), description: "Sharp Ramsey host thresholds for paths and double stars, and obstructions to a proposed threshold for trees.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[RAMSEY THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", title)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  RAMSEY THEORY] #h(1fr) #small[13 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.95pt, lang: "en", fill: ink)
#set par(leading: .665em, justify: true, first-line-indent: 0pt, spacing: 1.14em)
#show math.equation.where(block: true): set block(above: .74em, below: .74em)
#show link: set text(fill: ocean)
#show heading.where(level: 1): it => block(above: 1em, below: .68em)[
  #text(size: 18pt, fill: ocean, weight: "semibold", it.body)
]
#let labeltext(body) = text(fill: ocean, weight: "bold", body)
#let claim(body) = block(width:100%, fill: wash, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + ocean), breakable:false, body)
#let endmark = box(width: .63em, height: .63em, stroke: .65pt + ocean)
#let eq(n, body) = block(width: 100%, above: 1em, below: 1em, breakable: false)[
  #grid(columns: (31pt,1fr,31pt), align: (left+horizon,center+horizon,right+horizon),
    [],[#math.display(body)], [#text(size: 10pt, fill: slate)[(#n)]])
]
#let cite(n) = link(label("ref" + str(n)))[#text(fill:ocean)[\[#n\]]]

#let blue = rgb("#087a99")
#let red = rgb("#ab4638")
#let green = rgb("#33765f")
#let lemtitle(n, title) = labeltext[Lemma #n #h(1.5pt) (#title).]
#let sub(title) = block(above: 1.1em, below: .65em, sticky: true)[#text(size: 13pt, weight: "semibold", fill: ocean, title)]
#let begin(n, title) = {
  pagebreak()
  heading(level: 1)[#n. #title]
}
#let caption(body) = block(above: 4pt, below: 10pt)[
  #set text(size:9.7pt, fill:slate)
  #set par(leading:.5em)
  #body
]
#let point(x,y) = (x*1pt,y*1pt)
#let draw(x, y, body) = place(top+left, dx:x*1pt, dy:y*1pt, body)
#let dot(x, y, col, r: 3) = draw(x - r,y - r,circle(radius:r*1pt,fill:col))
#let edge(x,y,u,v,col,w: 1.35pt) = place(top+left,line(start:point(x,y),end:point(u,v),stroke: w+col))

#small(tint: ocean)[COMBINATORICS  /  RAMSEY THEORY]
#v(7pt)
#text(size: 23.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 13 December 2026]
#v(2pt)
#divider()

#v(4pt)

How many edges may be missing at each vertex of a graph that forces
a red tree or a blue clique? Let $T$ be a tree on $n>=2$ vertices
and let $m>=2$. Write $d_N (T,m)$ for the least minimum degree that
forces this alternative in every red–blue coloring of every
$N$-vertex graph. Copies are ordinary subgraphs. Throughout, put
$ h=n-1, quad N>h(m-1), quad q=ceil(N/(m-1)), quad
 k=floor((q-1)/h), quad L=floor(q/(k+1)). $
Thus $k>=1$ and $k h<q<=(k+1)h$. Write $P_n$ for a path on $n$ vertices.

#claim[
  #labeltext[Theorem A.] For all the indicated orders,
  $ d_N (P_n,m)=N-q+L. $
  This proves Conjecture 1.3 of Aragão, Marciano and Mendonça #cite(1).
  The proposed extension to arbitrary trees, Conjecture 1.4 of Luo and
  Peng #cite(2), fails by earlier embedding obstructions (§1).
]

Let $w_q (T)$ be the least minimum degree that forces a copy of $T$
in a graph on $q$ vertices. This is the case of a single edge as
blue target. We find that for several classes of trees the entire
problem reduces to this case.

#claim[
  #labeltext[Theorem B.] For every double star, at every admissible order,
  $ d_N (T,m) = N-q+w_q (T). $
  The same identity holds for all trees when $k$ exceeds an absolute
  constant, and for sufficiently large trees of any fixed maximum
  degree when $k>=2$.
]

For a fixed order, one graph invariant and one parity calculation
determine $w_q$ for every double star. Near $q=k h$ the invariant
is governed by a diameter problem with vertex deletions. We also
translate Theorems A and B into multicolor Ramsey numbers.

#sub[Outline]
Sections 1–3 prove Theorem A and the general transfer. Sections 4–5
give direct proofs of the independence estimates. Sections 6–15 treat
double stars, including the exceptional parity cases. Sections 16–20
give asymptotics, products, a link to strong coloring and comparisons.


#begin(1,[One block and two obstructions])

Every tree satisfies $L<=w_q (T)<=h$. For the lower bound use $k+1$
cliques as equal as possible, each of order at most $h$. For the upper
bound embed in parent-first order. More generally
#eq(1,$d_N (T,m)>=N-q+w_q (T).$)
Take $m-1$ blocks of sizes $q$ or $q-1$, with all edges between
blocks blue. Inside each block put a red graph of order $q$ avoiding
$T$ with minimum degree $w_q (T)-1$, removing one vertex if the block
is smaller. Leave all other pairs missing. A blue clique takes at
most one vertex per block. The red tree cannot cross between blocks.
The host minimum degree is exactly $N-q+w_q (T)-1$.

#sub[The tree conjecture]
Luo and Peng #cite(2) propose the upper bound
$N-q+max(L,Delta(T)-epsilon+1)$, with $epsilon in {1,2}$
according to parity. The examples meet the bound for $epsilon=1$.

#grid(columns:(1fr,1.07fr),gutter:10pt,
  [#align(center)[#box(width:160pt,height:72pt)[
    #for i in range(3) {for j in range(3) {edge(32,9+26*i,124,9+26*j,red,w:.96pt)}}
    #for i in range(3) {dot(32,9+26*i,red,r:3.8); dot(124,9+26*i,red,r:3.8)}
  ]]#align(center)[#small[RED BLOCK]]],
  [#align(center)[#box(width:160pt,height:72pt)[
    #for i in range(4){edge(12+34*i,46,46+34*i,46,ink)}
    #edge(46,46,46,11,ink)
    #for i in range(5){dot(12+34*i,46,if calc.odd(i){blue}else{red},r:4)}
    #dot(46,11,red,r:4)
  ]]#align(center)[#small[EXCLUDED TREE]]])
#caption[At $N=6(m-1)$ the blocks are copies of $K_(3,3)$. The tree is a five-vertex
path with one leaf added at its second vertex. Its parts have sizes two and four.
This is the order-six exception of Yan and Peng #cite(19).]

#sub[Balanced examples]
Corollary 4 of #cite(15) gives failures at $q=n=2d>=8$ by
deleting the star color. Section 20 deduces linear excess at $k=1$
and failures at unbounded $k$ from #cite(20). A grid reduces
the degree deficit to order $sqrt(n)$.

Let $u>=4$ be even, $n=u^2$, $1<=k<=u\/2-1$, $q=k h+1$ and
$N=q(m-1)$. Take a double star with both center degrees $n\/2$.
Use $k-1$ red cliques of order $h$ and one red graph on a $u$ by $u$
grid in each block. Join positions differing in both coordinates.
Every red grid edge misses the other two corners of its rectangle
at both ends. Thus its centers cannot cover the grid. No red copy
exists, yet the red minimum degree is
$ (u-1)^2>=max(n\/2,L), quad
 L=h-ceil((h-1)/(k+1)), $
since $(k+1)(2u-3)<h-1$. At $k=1$ the excess over the proposed
threshold is $n\/2-2sqrt(n)+1$. #endmark


#begin(2,[A path versus a clique])

Put $M=q-1$. A missing pair belongs to neither color. Write $F$ for
the graph of all red and missing pairs. Its independent sets are
blue cliques. At most $M-L$ neighbors per vertex may be missing at
the proposed threshold. We use two estimates, treating the first
interval separately.

#lemtitle(1,[Small red components])
Suppose $u$ vertices are partitioned into parts of order at most $h$,
and each vertex has at most $M-L$ neighbors outside its part in $F$.
Then $alpha(F)>=u\/M$.

*Proof.* For $k=1$ we have $2(M-L)<=M$. Ignore edges inside the parts,
pad each to size $M$ with isolated vertices, and give the original
vertices weight one, the others zero. The weighted transversal theorem
of Aharoni, Berger and Ziv #cite(5) supplies an independent transversal
of weight at least $u\/M$. Keep the original vertices it selects.
The domination criterion in #cite(1), Theorem 3.1, works here too.

For $k>=2$, complete each part to a clique. A clique of order $q$
would use at least $k+1$ parts and would take at least $L+1$ vertices
from each, impossible. With $s=h-L$, every closed degree is at most
$M+s$. If $s=0$ use greedy coloring. For $s=1$, $M>=2h>=4$ and
Brooks' theorem gives an $M$-coloring since complete components have
order at most $M$. For $s>=2$ we have
$ k h+1<=q<(k+1)(h-s+1), quad h>=(k+1)(s-1)+2>=3s-1. $
Thus $M>=6s-2>=5s$. Theorem 4 of Hou and Wang #cite(6) gives
$ alpha(F)>=u/max(omega(F),5(Delta(F)+1)\/6)>=u/M . $
The independent set also works before completion. #endmark

#sub[Proof of Theorem A]
Repeatedly choose a vertex of closed degree at most $M$ in $F$,
retaining it and deleting its closed neighborhood. The surviving red
minimum degree is at least $L>=floor((h+1)\/2)$. A connected graph
of minimum degree $d$ and order $p$ has a path on at least
$min(p,2d+1)$ vertices. Indeed if a longest path $x_1,...,x_l$ is
shorter, comparing the indices $i$ with $x_1 x_(i+1)$ and $x_i x_l$
edges closes a cycle on it since $2d>l-1$. An edge into the cycle
extends the path.

In the absence of a red $P_n$, apply Lemma 1 to the remaining red
components. With $j$ retained vertices we get a blue clique of size
at least $j+(N-j M)\/M>m-1$. Use (1) for the reverse bound. #endmark


#begin(3,[Transferring a minimum degree condition])

The preceding proof uses the path only to bound the orders of red
components. It extends directly whenever every connected graph of
order at least $n$ and minimum degree at least $w=w_q (T)$ contains
$T$. A weaker embedding condition also suffices over much of the
range.

#claim[
  #labeltext[Transfer theorem.] Suppose every graph of minimum
  degree at least $w$ with some degree at least $h$ contains $T$.
  If $k>=2$ or $5(h-w)<=q$, then $d_N (T,m)=N-q+w$.
]

*Proof.* At the claimed upper bound each vertex has at most
$D=M-w$ missing neighbors. Run the deletion in §2. In the surviving
graph red minimum degree is at least $w$. If red avoids $T$, red
maximum degree is at most $h-1$ by the hypothesis. No $q$-clique
in $F$ is possible, since it would have red minimum degree
at least $q-1-D=w$ internally. Thus
$ omega(F)<=M, quad Delta(F)+1<=M+h-w . $
For $k>=2$ use $w>=L$ and the same estimates as in Lemma 1. For
the other case with $M>=5(h-w)-1$ use the integer version of the
independence estimate proved in §5. In either case add the retained
vertices to obtain a blue clique as before. Apply (1). #endmark

#sub[When the embedding condition holds]
If one vertex of $T$ has at least $h-w$ leaf neighbors, remove this
many and map the vertex to a point of degree at least $h$. Embed the
remaining tree greedily, then restore those leaves #cite(8). This
covers all double stars since $w>=floor((h+1)\/2)$.

For sufficiently large trees of bounded maximum degree and $k>=2$
we have $w>=L>=floor(2h\/3)$. Theorem 1.9 of Pokrovskiy, Versteegen
and Williams #cite(9) applies. Its order condition depends only
on the degree bound.

For all trees, take $gamma>0$ from Theorem 1.3 of Havet, Reed,
Stein and Wood #cite(8). They require maximum degree at least
$h$ and minimum degree at least $(1-gamma)h$. Fix $K>=2$ with
$2\/(K+1)<=gamma$. For $k>=K$ put $s=h-w$. If $s<=1$ use the
leaf argument. Otherwise
$ 2<=s<=ceil((h-1)/(k+1))<=2(h-1)/(k+1)<=gamma h. $
This proves the two general assertions of Theorem B. #endmark


#begin(4,[An obstruction to extending a transversal])

Here and in §5 we give direct proofs of the independence estimates.
The argument in this section is a form of King's Lemma 8 #cite(7).
A transversal selects one vertex of every part. A partial transversal
meets any number of parts, taking at most one vertex in each.
Ignore edges inside parts throughout this section.

#claim[
  #lemtitle(2,[Extension obstruction])
  Suppose a family admits an independent transversal, yet no such
  transversal extends to a nonempty extra part $V_0$. Then some
  $r>=1$ original parts with union $U$ admit disjoint independent
  sets $X,Y$ such that
  - $Y$ represents those $r$ parts exactly once each,
  - $X subset.eq U union V_0$, $X inter V_0 != emptyset$, $|X|<=r$,
  - every vertex of $U union V_0$ has a neighbor in $X union Y$.
]

*Proof.* For an independent transversal $P$ of the original parts,
write $D_X (P)$ for its vertices adjacent to some element of $X$.
Maintain an inclusion-minimal possible value $Y=D_X (P)$, starting
with $X=Y=emptyset$. Each member of $X$ will have a neighbor in $Y$
and lie in $V_0$ or a part represented in $Y$.

Unless the last condition of the lemma holds, take an undominated
vertex $x$ in those parts or $V_0$. The first choice lies in $V_0$.
Among transversals with $D_X (P)=Y$ minimize $|A|$ for $A=P inter N(x)$.
If $A$ is empty we can extend by $x$ when $x in V_0$. In an original
part we may replace its representative by $x$, losing a
member of $Y$ and adding no contact. Both are impossible.

Add $x$ to $X$ and $A$ to $Y$. These sets remain disjoint and
independent. A transversal with new contacts contained in $Y union A$
(using the old letters) must have exactly $Y$ as contacts with the
old $X$, by minimality and since $A$ avoids $X$. Its contacts with
$x$ lie in $A$ and number at least $|A|$, so the new value is
minimal. Each step adds at least one representative. This proves
termination with $|X|<=|Y|$. #endmark

#sub[Partial transversals with bounded degrees]
If parts have size at most $M$ and external degrees at most $D$
with $2D<=M$, there is an independent partial transversal of size
at least $u\/M$ on $u$ vertices. Take one of maximum size $j$.
Merge all missed parts into $V_0$. If this is nonempty, Lemma 2
covers $r$ represented parts and all missed vertices by at most
$2r$ open neighborhoods, hence by at most $r M$ sites. The other
$j-r$ parts hold at most $(j-r)M$ sites. Thus $u<=j M$ in all
cases, proving the first part of Lemma 1. #endmark


#begin(5,[The integer independence estimate])

#lemtitle(3,[After Hou and Wang #cite(6)])
If $s>=1$, $M>=5s-1$, $omega(F)<=M$ and $Delta(F)+1<=M+s$, then
$M alpha(F)>=|F|$. The last unit of rounding covers $M=4$, $s=1$.

*Proof.* In a smallest counterexample of order $u$, deleting the
closed neighborhoods of any nonempty independent set $I$ leaves
independence number at most $alpha(F)-|I|$. Consequently
#eq(2,$ |N[I]|>M|I|, quad e(I):=sum_(v in I)|N[v]|-|N[I]|<s|I|. $)
The repeated coverage bound persists in induced subgraphs. Nonadjacent
vertices have fewer than $2s$ common neighbors. Call cliques of size
greater than $M-s$ large. Distinct maximal large cliques are disjoint.
Otherwise a nonedge between their exclusive parts bounds the intersection
by $2s-1$, giving union size at least $2(M-s+1)-(2s-1)>M+s$
in a single closed neighborhood. Each outside vertex sees fewer
than $2s$ members of a maximal clique, by comparison with a
nonneighbor there. A large clique member sees fewer than $2s$ vertices
outside its clique.

#sub[Choosing representatives]
Take large subsets $B_i$ of distinct maximal large cliques $C_i$.
Their independent transversal can avoid any one vertex $z$ outside
the $C_i$, or two nonadjacent such vertices $z,v$. For one vertex
induct on the number of parts, prescribing a nonneighbor $v$ of $z$
in the last part. If extension fails, apply Lemma 2 to the earlier
parts stripped of neighbors of $z$, with extra part $brace.l v brace.r$. In the
full union $U$ of the $r$ obstructing parts, neighbors of $z$ and
cross edges from $Y$ together count fewer than $s(r+1)$ sites by
(2) on $Y union {z}$. Every site is already covered by its own
representative. The testers in $X$ cover fewer than $2s r$ further
sites via cross edges, contradicting $|U|>=4s r$.

For two outside vertices use the one-vertex case and try to
extend by $v$. The first count is unchanged. The $r-1$ other
testers cover at most $2s(r-1)$ sites, and $v$ sees fewer than
$s(r+1)$ sites by the first count on a transversal avoiding $v$.
Again the sum falls short.

#sub[Removing cliques]
Start with a maximum independent set $I$. After removing $j$ whole
cliques $C_i$ keep $|I|+j=alpha(F)$, with $I$ in the remainder
$W$ and anticomplete to each $B_i$. Since $|W|>M|I|$, $I$ must
cover $W$ or we could add a vertex and complete by avoidance.
Vertices of $W$ covered only by $v in I$ form a clique, since
two nonadjacent ones could replace $v$ and still allow completion.
By (2) some such clique is large. Take it as the next $B_i$,
extend to a maximal $C_i$ and drop $v$. This preserves all conditions
while strictly reducing the nonempty set $I$, a contradiction. #endmark


#begin(6,[One invariant for every double star])

Let the two center degrees be $Delta>=d>=2$, so $Delta+d=h+1$.
An edge $x y$ with endpoint degrees at least $Delta,d$ in that
order works as the center edge precisely when its closed union
has size at least $h+1$. Indeed, after excluding $x,y$, the two
lists meet their individual demands and together have at least
$h-1$ elements. Take exclusive elements first, then use common
elements to finish.

Let $mu_t (v)$ minimize the maximum degree of a graph of order $v$
in which every nonadjacent pair has at least $t$ common neighbors.
Equivalently, diameter stays at most two under any $t-1$ or fewer
vertex deletions, for $1<=t<v$ #cite(18). By complementation
$b=b(q,h)=q-mu_(q-h)(q)$ is the largest minimum closed degree when
every adjacent union has size at most $h$. This is the graph
problem in §3 of Norin, Sun and Zhao #cite(10).

#claim[
  #labeltext[Theorem C.] Put $s=q-Delta$. Set $eta=1$ when $q$
  is odd, $Delta$ even and $(s-1)^2<Delta(q-h)$. Otherwise put
  $eta=0$. Then $w_q (T)=max(b,Delta-eta)$.
]

*Proof.* The edge criterion gives $b<=w<=max(b,Delta)$.
A $(Delta-1)$-regular graph gives $w>=Delta$ except for the stated
parity, when a $(Delta-2)$-regular one gives $w>=Delta-1$.
For regular graphs use paired cyclic offsets, adding the opposite
matching when the degree is odd.

Assume that parity. If $s>=Delta+1$, then
$(s-1)^2>=Delta(q-h)$. Take a clique of size $Delta+1$ together
with a $(Delta-1)$-regular graph on the remaining $s-1$ vertices.
This gives $w>=Delta$.

Suppose $s<=Delta-1$ and $(s-1)^2>=Delta(q-h)$. Construct a
complement graph with one vertex $x$ of degree $s-1$ and all
others of degree $s$. Give $x$ neighbors $A$ of size $s-1$.
On the remaining $Delta$ vertices $B$, assign to each $a in A$
a successive run of $s-1$ neighbors in cyclic order, continuing
where the previous run ended. Write $(s-1)^2=c Delta+t$,
$0<=t<Delta$. Then $c>=q-h$, $t$ is even, and the first $t$
vertices receive $c+1$ neighbors, the others $c$. Inside $B$ add
a regular graph of degree $s-c$ containing a perfect matching of
consecutive pairs and delete its first $t\/2$ pairs. Use the
matching alone for degree one, otherwise start with offset one.
In the original graph only $x$ can be the larger center, and each
edge from $x$ misses at least $c$ vertices in its closed union.

Finally if $(s-1)^2<Delta(q-h)$ then minimum degree $Delta-1$
gives some vertex of degree at least $Delta$ by parity. Every
neighbor meets the smaller demand since $d<=s$. If no copy exists,
the complement needs at least $Delta(q-h)$ two-step walks from
this vertex to its other nonneighbors, but allows at most $(s-1)^2$.
#endmark


#begin(7,[Red components and shortest blue pairs])

#lemtitle(4,[A circular construction])
For every $q>=h+1$ we have $3b(q,h)>=2h-1$.

*Proof.* Join pairs at cyclic distance at most $a=floor((h-1)\/3)$
on $q$ points. Adjacent closed unions have size at most $3a+1$.
The closed degree $2a+1$ suffices unless $h=3l$. In that case,
distance-$l$ edges form disjoint cycles. On each even cycle add
a perfect matching, and on each odd cycle add a path of two edges
and a perfect matching of the remaining path. Closed degrees are
now at least $2l$.

On an old edge the starting union has size at most $3l-2$. Each
end can add at most one vertex outside it, as its distance-$l$
position towards the other end lies in that union. On a new edge
the starting union has size at most $3l-1$. The edge itself adds
nothing to it, and at most one end gains a second edge. #endmark

#sub[Reduction to an expanding induced subgraph]
It remains to prove Theorem B for $k=1$. Put $D=M-w$, so
$2D<=M$. Suppose a coloring at the claimed degree avoids both
targets. In its nonblue graph take a smallest induced subgraph $F$
with $M alpha(F)<|F|$. Such a subgraph exists since $N>M(m-1)$.
Write $R$ for red, $A_x=N_R [x]$, $B_x=N_F [x]$. Every independent
nonempty set $I$ satisfies
#eq(3,$abs(union_(x in I) B_x)>M|I|,$)
by the deletion argument in §5. Thus $|A_x|>=w+1$, as at most
$D$ edges at $x$ are missing. Also $omega(F)<=M$ by the definition
of $w$. Suppose first that $w>=Delta$. Every red edge has closed
red union of size at most $h$.

If any red component fails to be a clique of $F$, take a blue
pair at shortest finite red distance $r$. Name a shortest red
path $0,...,r$. We contradict $|B_0 union B_r|>2M$ in three ways.

- At $r=2$, $|A_0 union A_2|<=2h-|A_1|<=2w$ by Lemma 4.
  Adding $2D$ gives the contradiction.
- At $r=3$, $A_0,A_3$ are disjoint. Summing the three edge
  unions and subtracting the intermediate sets gives
  $|A_0|+|A_3|<=3h-|A_1|-|A_2|$. Both $B_0,B_3$ contain
  $A_1 inter A_2$ by minimality. Hence
  $|B_0 union B_3|<=4h-2|A_1|-2|A_2|+2D<=2M$.
- At $r>=4$ both nonblue neighborhoods contain $A_2$, so their
  union has size at most $2(h+D)-(w+1)<=2M$.

Thus the components have size at most $M$ and external degrees at
most $D$. Section 4 contradicts the choice of $F$. #endmark


#begin(8,[The exceptional parity and its clusters])

Suppose $w=Delta-1$. By Theorem C, $q$ is odd, $Delta$ is even
and $(D-1)^2<Delta(q-h)$. Write $j=q-n$ and $t=j+1$, so
$D=d+j$, $h=w+d$. By §3 we may assume $q<5d$. Substituting
$Delta<=4d-t$ gives
$ (d-2-t)^2+(t-4)^2<16 . $
Hence $1<=t<=7$ and $2<=d<=12$. Loop over these two ranges and even
$Delta$ from $d$ to $4d-t$, retaining just
$ q=Delta+d+t-1 " odd", quad D<=w, quad 3w>=2h-1, quad (D-1)^2<Delta t. $
This gives 29 triples. For $d=2$ both have $w>=3$. The other 27
have $w>=3d-4$. We give the shorter lists when they are needed.

#sub[High vertices]
Let $p_x=deg_F (x)-M>=0$. For independent nonempty $I$, (3) gives
#eq(4,$ e(I)<=sum_(x in I)(1+p_x)-1. $)
In particular nonneighbors have at most $1+p_x+p_y$ common
neighbors. Call red degrees at least $Delta$ high and others low.
Lows have degree $w$ in red and $p_x=0$. On red edges with a
high end the red union has size at most $h$. Thus $p_x<=d-1$,
and red degree $h-1$ closes a whole component of order $h$.

#lemtitle(5,[Clusters])
For $d>=3$ the high vertices and their red neighbors partition
into cliques $C$ of $F$ of sizes $w+2$ through $M$, each in one
red component. Every high vertex keeps all red neighbors inside
and every clustered low has a high red neighbor there. External
degrees in $F$ are at most $D$, and at most $D-1$ for lows.

*Proof.* Take the union of the closed red neighborhoods of each
component induced in red by high vertices. If such a set fails to
be a clique, repeat the shortest-path argument of §7 requiring
high internal vertices. At distance two the same contradiction
works. At distance three the nonblue ends have at least
$2(w+2)-h=w+4-d>=2d$ common neighbors, and at distance four or
more at least $w+2>=2d$. Both violate (4).

These cliques meet only at lows. Merge two meeting at $v$. Their
union lies in $B_v$ of size $M+1$. The exterior bounds follow
from the red neighborhoods of highs and the part size for lows.
If a cross pair is nonadjacent its closed union in $F$ has size
at most $M+1+2D<=2M+1$. By (3) equality holds. Both ends are
high with $D$ exterior neighbors, so are red-complete inside their
own cliques, in particular to $v$. The distance-two argument at
$v$ still works, a contradiction. Merging preserves the
properties. #endmark


#begin(9,[Counting the low vertices])

We need a way to combine a partial transversal on one set with
an independent set in the remainder. A Gallai tree is a connected
graph all of whose blocks are cliques or odd cycles. Include a
singleton.

#lemtitle(6,[Counting lemma])
Let $A$ be partitioned into parts $P$ of size at most $M$, each with
maximum degree $d_P<=D$ into other parts. Let $H=F-A$. Assume
$2D<=M$ and $deg_F x<=M$ for every $x in H$. Let $g$ count Gallai
tree components of $H$ whose vertices have degree $M$ in $F$.
Specify some parts and give them credit
$ c(P)=min(M-|P|,M-D-d_P), $
with all other credits zero. Construct $I$ in $H$ as below. If the
specified parts admit an independent transversal after removing all
neighbors of $I$, then
#eq(5,$ M alpha(F)>=|F|+sum_P c(P)-g. $)

*Proof.* In each component $J$ of $H$ start with a singleton of
degree below $M$ in $F$ if possible. If $J$ is counted by $g$, use
any singleton. Otherwise use an induced even cycle with at most one
chord, by Rubin's lemma #cite(11). Choose one parity class avoiding
at least one end of the chord if present. The opposite class is
covered twice. Thus for this initial independent set $I_J$ we have
$ abs(N_J [I_J])<=M|I_J|-e(I_J,A)+bold(1)_(J " counted"), $
where $e(I_J,A)$ counts edges to $A$. Until all of $J$ is covered
add a vertex at distance two from the current set. At least one
site is already covered, so the inequality persists. Taking the
union $I$ gives $|H|+e(I,A)<=M|I|+g$.

Remove the neighbors of $I$ from $A$, leaving $A'$ of size at least
$|A|-e(I,A)$. Among independent partial transversals representing all
specified parts take one of maximum size $l$. If any nonempty parts
are missed, merge them and apply Lemma 2. The obstruction involves
$r$ represented parts, say $cal(P)$, and the missed sites.
Its total size is at most
$ r D+sum_(P in cal(P))d_P<= r M-sum_(P in cal(P)) c(P), $
since one of the two independent sets represents each such part.
Each other represented part costs at most $M-c(P)$ sites. This
size estimate alone suffices when no sites are missed outside the
represented parts. Thus $|A'|+sum_P c(P)<=l M$. Add the two
inequalities and use $alpha(F)>=l+|I|$. #endmark

The survival condition on the specified parts is essential to this
count. In each application we will keep an independent choice of
representatives in distinct original components of the low vertices.


#begin(10,[Regular components and large centers])

Call a red component large when it has order greater than $M$.
Every high vertex there has $p_x<=d-2$, by §8.

#sub[The two cases with $d=2$]
The triples $(d,Delta,q)$ are $(2,4,7)$ and $(2,6,9)$. In a
large red component all vertices have red degree $w$, since a
higher degree would close the component at order $h$. Take small
red components as parts of $A$, and let $U$ consist of the remaining
lows. A Gallai tree component $J$ of $F[U]$ contains a large red
component and cannot be a clique or cycle. A leaf block is a clique
of size $p>=w+2$. Each noncut vertex has $w>=3$ red neighbors
there, and at size $w+1$ regularity even at the cut vertex would
give a whole small red component.

No cut lies in two leaves since $2(w+1)>M$. Some leaf has cut $u$
in exactly two blocks. Otherwise its block-cut tree has at least
one distinct branch vertex per leaf, impossible by the degree sum.
When $M=2D$ move this leaf into $A$ as one specified part. Here
$p<M$, since at $p=M$ only $u$ can send a red edge out, at most
one, whereas the number must be positive and even by regularity.
Its exterior degree is at most $M+1-p<=D-1$. The remainder is
connected as the other block at $u$ stays connected. For $M>2D$
move only the noncut vertices and start the remaining component
in Lemma 6 at a remaining neighbor of $u$. Again the part earns
one unit or more. Noncut representatives survive and different
components give independent choices. Lemma 6 contradicts (3)
and the choice of $F$.

#sub[The 19 cases with $d>=3$ and $Delta>=3d$]
Set $c=M-d+1=Delta+j>=D+2d$. Any maximal clique of size at least
$c$ contains each cluster it meets. The intersection has size
at least $c-D>=2d$, so (4) forces the union to be a clique.

Repeat the removal in §5 with $|B_i|>=c$, extending $B_i$ to a
maximal clique $C_i$ in the current remainder. Clusters stay intact.
Each representative sees at most $D$ vertices in other parts by
Lemma 5 for highs, and by $M+1-c=d$ for lows. A high vertex still
in the remainder sees at most $D$ sites in all parts. A low sees
at most $d$ per part, by (4) with a nonneighbor in $C_i$.

In the one-vertex avoidance proof the repeated coverage from $z,Y$
is at most $d r+d-1$ by (4), and $X$ covers at most $D r$ more,
less than $c r$ altogether. For two vertices put a high one last
if present, giving the same bound. For two lows the first term
drops to $d r$, the last low sees at most $d r$ sites and other
testers cover at most $D(r-1)$. Thus avoidance holds. By (4)
fewer than $d|I|$ sites have repeated coverage. Some private clique
has size at least $c$, so §5 gives the contradiction. #endmark


#begin(11,[Seven cases below the ratio three])

There are seven triples with $d>=3$, $Delta<3d$ and $M>2D$.
In these we have $w-D+2>=d$. We first show that a cluster of
order $M$ in a large red component has at least $d$ lows.

Suppose such a cluster $C$ has $l<=d-1$ lows. An edge must leave
in red and its endpoint $x$ in the cluster is low. Every low in
$C$ has only one exterior neighbor in $F$. Thus $X=A_x inter C$
has size $w$. Let $a$ count lows in $X$ other than $x$.

#sub[Counting across a low neighborhood]
Every high red neighbor of $x$ has at most $d-1$ red edges to
$C without X$ by the union bound at $x$. Highs in $C without X$
send at least $w+2-D$ red edges to $X$, and lows there at least
$w-D$. Thus
$ D(w+2-D)-2(l-1-a)<=(w-1-a)(d-1)+a D. $
Using $0<=a<=l-1<=d-2$ gives
#eq(6,$ f=(j+1)w+D(2-D)+d-1-(d-2)max(2,j+1)<=0. $)

#sub[Counting across a high neighborhood]
Choose any high $y$ in $C$ and put $b'=M-|A_y|$. We have
$j+1<=b'<=D-2$, since $|A_y|<=h-1$ in a large component. Each
of the $M-b'-1$ red neighbors sends at most $b'-j$ red edges to
the remaining $b'$ vertices of $C$. These send at least
$b'(w+2-b')-2l$ edges back. Consequently
#eq(7,$ g(b')=b'(3-D)+j(M-b'-1)-2(d-1)<=0. $)
This is nonincreasing in $b'$.

#align(center)[
  #set text(size:10.7pt)
  #table(columns:(43pt,43pt,43pt,53pt,78pt),align:right,
    stroke:none,inset:(x:7pt,y:3pt),fill:(_,i)=>if calc.even(i){wash},
    table.header([$d$],[$Delta$],[$q$],[$f$],[$g(D-2)$]),
    [3],[6],[9],[2],[−4],
    [3],[8],[11],[4],[−4],
    [3],[8],[13],[5],[6],
    [4],[10],[15],[2],[−2],
    [4],[10],[17],[−4],[4],
    [5],[14],[21],[−1],[0],
    [5],[14],[23],[−9],[6])
]

In every row (6) or (7) fails, except possibly at equality in
(7). There choose $y$ red-adjacent to a low, as guaranteed by
Lemma 5. At most $l-1$ lows remain among the $b'$ vertices,
improving the lower bound by two. This rules out equality. #endmark


#begin(12,[Using the low vertices in the seven cases])

Initially take small red components as parts of $A$, and the highs
of each cluster in a large red component as another part. Let
$U=V(F) without A$. Call lows outside clusters loose.

In each Gallai tree component $J$ of $F[U]$ choose a leaf block
$B$ with cut vertex $u$. In a single-block component, including a
singleton, take the whole component with no cut. Call $B$ minus
its cut, if present, the interior. Move the entire interior into
$A$ as follows. If a cluster meets the interior, all its lows lie
in $B$, being adjacent to a noncut vertex of $B$. In particular
different components use different clusters.

#sub[All interior vertices loose]
They have all $w$ red neighbors in $B$, which must then be a clique
of size at least $w+1$. At equality every interior vertex is
red-complete to the rest of $B$, saturating also the low cut if
present. This would close a small red component. Hence $|B|>=w+2$.
Use the interior as one new part. It has size at least $w+1$
and at most $M$, strictly less than $M$ if there is a cut.
External degrees are at most $D$.

#sub[Both loose and clustered vertices in the interior]
Again $B$ is a clique of size at least $w+1$. A cluster $C$ meeting
the interior has $|B inter C|>=w-D+2>=d$ by Lemma 5 at such a
low. Every vertex of $B$ sees every high of $C$ by (4) and
$p_y<=d-2$ there. Thus $B union C$ is a clique. Two clusters
meeting the interior would give a loose interior vertex at least
$2(w+2)>M$ neighbors. Add the interior to the part of the unique
cluster. It has size at least $w+2$, and less than $M$ if there
is a cut. External degrees between parts stay at most $D$ since
only the cut could be omitted from $C$, and it stays outside $A$.

#sub[All interior vertices clustered]
Add each to its cluster's part. The exterior bound again holds.
If there is a cut, at least one enlarged part has size below $M$.
Otherwise each participating cluster has size $M$ and all its
lows are interior. In a clique block their only exterior neighbor
is the cut, so they form a single cluster's low set. The cut has
a nonneighbor in that cluster by the clique cap, necessarily a high
$y$. Thus there are at most $1+p_y<=d-1$ lows by (4), violating
§11. On an odd cycle of length at least five each cluster has
at most two lows, again impossible.

With a cut the remainder is connected. Start Lemma 6 at a neighbor
of $u$ beyond $B$, so $u$ stays out of $I$. Specify one part of
size below $M$ containing an interior vertex for each such $J$.
They have credit at least one and surviving independent interior
representatives. Single blocks leave no remainder. Now (5) finishes
these seven cases. #endmark


#begin(13,[The last case and a weighted bound])

The remaining triple is $(d,Delta,q)=(3,6,11)$ with $M=10$
and $w=D=5$. A unit of credit in (5) can now fail even for a
small part, since it needs exterior degree at most four throughout.
We use the exterior degrees of individual vertices.

#claim[
  #lemtitle(7,[Weighted partial transversals])
  Let a graph be partitioned into parts, with degrees $d_v$
  across parts at most $D>0$. Give each vertex a weight
  $0<=a_v<=1+(D-d_v)\/D$ with each part total at most $2D$.
  There is an independent partial transversal of size at least
  $sum_v a_v\/(2D)$.
]

*Proof.* We use the topological Hall theorem and the degree bound
in Haxell and Wdowinski #cite(12), Theorems 7 and 8 and Lemma 12.
Write $rho(J)$ for two plus the connectivity of the independence
complex of $J$. For maximum degree at most $D$,
$ rho(J)>= frac(abs(J), D)-frac(abs(E(J)), D^2) . $
The bound at positive maximum degree extends to a larger $D$
since the right side is nonincreasing there by $2|E(J)|<=D|J|$.
An isolated vertex gives infinite $rho$ and the empty graph has
value zero.

Ignore edges within parts. For any subfamily, the induced graph
has $rho$ at least its retained weight divided by $2D$, since
crossing degrees only decrease. With $l$ parts, total weight $W$
and $a=ceil(W\/(2D))$, add $l-a$ disjoint cliques of dummy vertices,
one dummy per part in each clique and no further edges. In any
$r>=1$ parts the original vertices contribute at least
$ W/(2D)-(l-r)>a-1-l+r, $
hence at least $a-l+r$ by integrality. Each dummy clique contributes
at least one by superadditivity on disjoint unions. Thus $rho>=r$
for every such subfamily. Topological Hall gives a full independent
transversal with at most $l-a$ dummies. #endmark

#sub[The structure at eleven]
In a large red component every high has red degree six and
$F$-degree at most eleven. Every low has red degree five and
$F$-degree ten. A cluster $C$ has size $s in [7,10]$ and a low
$y$ with a red neighbor outside. Each high red neighbor $v$ of
$y$ has $|A_v|=7$ and $|A_y union A_v|<=8$. Since $A_v subset.eq C$,
the exit from $y$ is unique and all four internal red neighbors
of $y$ lie in $A_v$. In particular the high neighbors of $y$ in
red form a red clique. This restricts the ways in which a cluster
can meet the remaining low vertices.


#begin(14,[The low graph at eleven])

#lemtitle(8,[Three lows])
Every cluster in a large red component has at least three lows.

*Proof.* Keep $s,y$ from §13. If $y$ is the only low, each of
its four high red neighbors misses $s-7$ highs in red, all among
the remaining $s-5$ highs. Each of these misses only $s-8$ highs,
contradicting $4(s-7)>(s-5)(s-8)$.

If there are two lows $y,z$, the number of exits is positive
and even by the red degree sum. Each has one. If they are red
neighbors, their sets of three high red neighbors coincide by the
inclusion in §13. They form a red clique, and the same count
contradicts $3(s-7)>(s-5)(s-9)$.

Otherwise their sets $X,Z$ of high red neighbors are cliques of
order four. If disjoint, $s=10$ and some red edge must join
the cliques by degree six. Its closed union contains both cliques
and both lows. If $t=|X inter Z|>0$ a common member needs at least
$9-t$ neighbors, so $t>=3$. At $t=3$ the three common highs are
saturated. A high outside the union would have at most four options,
the two exclusive highs and at most two other outside highs. With
none outside, an exclusive high has at most five options. At $t=4$
count missed highs again, contradicting $4(s-7)>(s-6)(s-9)$.
#endmark

#sub[Expanding blocks]
Let $H$ be induced in $F$ by lows in large red components. Every
component $J$ of $H$ is a Gallai tree. Otherwise the initial
parity class of Lemma 6 covers at most ten times its size in $F$,
contrary to (3).

Each cluster has its lows in a unique block, since they form a
clique of order at least three. Adjoin its highs to that block.
Each block receiving highs was a clique and remains one. Every
low in the block sees every added high by (4), since a nonadjacent
pair would have three common neighbors, exceeding two. Highs
added from different clusters similarly have six, exceeding three.
The expanded clique has order at most ten. Different expansions
share only their original cut vertices.

Each noncut low has all red neighbors in its expanded block,
as do the added highs. Thus $J$ cannot be a single clique, since
its expansion would contain a whole large component in red.
Nontriangular odd cycles can contain only cuts by the red degree
condition. Every leaf block therefore expands to a clique of
size $p>=7$. At six the noncuts would saturate even the low cut
in red. Each leaf has at least two low noncuts by Lemma 8 or by
absence of highs. A cut belongs to at most one expanded block
of size at least seven since $6+6>10$.


#begin(15,[Choosing leaves and finishing the proof])

Call a leaf of the block-cut tree eligible if its cut is in exactly
two blocks. With $l$ leaves there are at most $l-2$ branching
nodes. Ineligible leaves give distinct branching cuts, so at
least two leaves are eligible. Select eligible leaves together
with their cuts, leaving a connected or empty remainder in $J$.

- If some eligible leaf has expanded size $p>=9$, take it alone.
- Otherwise, with at least three eligible leaves, take three.
  Group them by the block beyond the cut. Take from three different
  groups if possible. With at most two groups the only risk is
  deleting nonconsecutive vertices of a nontriangular odd cycle.
  All its vertices are cuts. Each branch from it contains an
  eligible leaf, since otherwise the distinct branching cuts would
  number at least as many as the leaves in that rooted branch.
  If such a cycle is a group block, at most one branch can fail to
  attach an eligible leaf directly, as each indirect branch uses a
  different other group. Take three consecutive direct attachments.
  Without such a cycle any three work.
- With only two eligible leaves take both. Equality in the branch
  count forces all branching nodes to be cuts. The block beyond
  each chosen cut is a bridge. It has at most two cuts, excluding
  a longer odd cycle. A larger clique with a noncut expands to
  size at least six by red degree, forcing $6+5$ neighbors at the
  shared cut.

In each case remaining blocks stay connected when nonempty and
only terminal branches are pruned. Take as parts of $A$ the small
red components, the selected expanded leaves, and remaining highs
grouped by cluster. Each selected cut lies in no cluster assigned
elsewhere, by the size-seven bound. Thus highs keep all red
neighbors in $A$ inside their parts. Crossing degrees are at most
five, using $11-p$ for the selected lows.

#sub[Paying for each nonempty remainder]
Construct $I$ as in Lemma 6 on the $g$ nonempty remainders. For
a single selected leaf start at a remaining neighbor of its cut.
For two size-seven leaves let $u$ be the other end of the bridge
at the first cut. It remains, since otherwise the remainder would
be empty. It has a remaining neighbor, as a singleton remainder
has at most two neighbors in $H$ and no triangle, excluding red
degree five. Start at that neighbor to keep $u$ out of $I$.

Delete neighbors of $I$ from $A$, leaving $A'$. Low noncuts
survive, each giving at least $p-6$ units of deficit below crossing
degree five. One large leaf, three leaves, or two with one of size
eight give at least six units. Two of size seven give four plus
one from the surviving first cut. Each part used has at most nine
survivors. By Lemma 7 assign weight one throughout and one extra
unit per remainder, using five deficits. We obtain at least
$(|A'|+g)\/10$ choices. Since $|F-A|+e(I,A)<=10|I|+g$, this gives
$10alpha(F)>=|F|$, concluding Theorem B. #endmark


#begin(16,[Near the start of a quotient interval])

For $|Delta-d|<=1$, Lemma 4 gives $b>=Delta$ after rounding.
One balanced double star therefore determines the invariant needed
in Theorem C for all splits of the same order. The correction can
matter. At $q=4u-1$, $Delta=2u$ with $u>=4$, smaller degrees three
and four give $w=2u-1$ and $2u$ respectively. Indeed
$ 2u(2u-4)<=(2u-2)^2<2u(2u-3). $
For the second tree the construction of §6 applies. At degree
$2u$ the walk count would need $2u(2u-4)<=(2u-2)(2u-3)$,
impossible. For the first the parity argument gives the claim.

#sub[The cost of a larger component]
Write $q=k h+r$ with $1<=r<=h$, $x=ceil(r\/k)$, and put
$ E_t=mu_t (h+t)-t quad (t>=1), quad E_0=0, quad e=h-b(q,h). $
Thus $E_t$ is the cost in minimum closed degree of using $h+t$
vertices in one part, under the adjacent union condition.

#claim[
  #labeltext[Theorem D.] Uniformly as $h$ tends to infinity, if
  $x=o(h)$, then
  $ e=min(h-L, (1+O((x\/h)^(19\/80)))sqrt(h x)). $
  Here both bounds use an absolute implied constant. In the range
  $x=o(h^(19\/99))$ we have exactly $e=min(h-L,E_x)$ for sufficiently
  large $h$.
]

*Proof.* We first estimate the cost of one part. At any sufficiently
large order $v$ a graph of diameter at most two exists with maximum
degree at most $sqrt(v)+O(v^(21\/80))$. Indeed let $y=sqrt(v)-1$.
Take a prime $p in [y-y^0.525,y]$ by Baker, Harman and Pintz
#cite(13). Use the $a=p^2+p+1$ one-dimensional subspaces of
$bb(F)_p^3$, joining distinct orthogonal pairs. Degrees are at most
$p+1$. For a nonadjacent pair the two perpendicular planes meet in
a point different from either original point.

Add $v-a=O(v^(61\/80))$ independent uniform copies, joining equal
points as well. The old points remain, preserving the diameter
bound. At most $p+2$ original points contribute to each closed
neighborhood. For $j=ceil(C v^(21\/80))$ with a large absolute
$C$, the probability of at least $j$ additions there is at most
$ binom(v-a,j)((p+2)/a)^j <= (upright(e)(v-a)(p+2)/(j a))^j <=2^(-j). $
A union bound proves the assertion, since each copy has the
same closed neighborhood as its original.


#begin(17,[Controlling the largest component])

For $1<=t=o(h)$ use §16 at $v=floor((h+t)\/t)$. Replace each
point by a clique of size $t$ and distribute the fewer than $t$
surplus vertices among these cliques. Nonadjacent pairs have at
least one whole clique of common neighbors. The maximum degree
is at most $t(sqrt(v)+O(v^(21\/80))+1)+t-1$.

Conversely on $h+t$ vertices with maximum degree at most $E+t$
and at least $t$ common neighbors on each nonedge, counting
two-step walks from one vertex gives
#eq(8,$ t(h-E-1)<=(E+t)(E+t-1), quad E(E-1)>=t(h-3E-t). $)
Use $E=E_t>=0$ and the upper bound $E_t=O(sqrt(t h))$.
The relative lower error is $O(sqrt(t\/h))$, so
#eq(9,$ E_t=(1+O((t\/h)^(19\/80)))sqrt(t h). $)

Take $k+1$ cliques as equal as possible. This shows $e<=h-L$.
Alternatively partition into $k$ parts of orders $h+x,h+x-1$.
Within each take the complement of an optimal graph for the
corresponding $mu$, using a clique at order $h$. Hence
$ e<=max(E_x,E_(x-1))=O(sqrt(h x)). $

Suppose $e<h-L$ and take a graph attaining $b$. Every component
has size at least $h-e>L$, so at most $k$ components occur.
One has order $h+z$ for $z>=x$. Its closed neighborhoods have
size between $h-e$ and $h$. Crossing an edge changes the closed
neighborhood by at most $e$ points in either direction.

Fix a closed neighborhood $A$. A point at distance three from
its center would have at least $h-4e>0$ neighbors in $A$, impossible.
Each point outside $A$ has at least $h-3e$ neighbors in it, and
each point inside has at most $e$ neighbors outside. Thus
$z(h-3e)<=h e$ and $z=O(e)$. Apply (8) to the complement in the
component with $t=z$ and $E=e$, obtaining
$ e>=(1-O(sqrt(x\/h)))sqrt(z h). $
This and (9) give the first formula of Theorem D.

If $x=o(h^(19\/99))$, then $(x\/h)^(19\/80)=o(1\/x)$. Thus (9)
gives $E_(x-1)<E_x$, also true at $x=1$ for large $h$. The last
lower bound excludes $z>=x+1$, since $sqrt(1+1\/x)>=1+1\/(3x)$
and $e<=E_x$. At $z=x$ the component itself gives $e>=E_x$. #endmark

#sub[Two consequences]
When $r<=k$ the exact formula uses just the diameter-two parameter
$mu_1 (h+1)$. For fixed $epsilon>0$ and $k>=(1+epsilon)sqrt(h)$,
we have $b=L$ throughout the interval for all sufficiently large
$h$, since $h-L=ceil((h-r)\/(k+1))$. Here $x=o(h)$ automatically.


#begin(18,[A star color for the missing pairs])

Let $cal(K)$ be a nonempty list of cliques of order at least two,
each in a different color, with Ramsey number $c=R(cal(K))$.
Write $S_j=K_(1,j+1)$ for $j>=0$.

#claim[
  #labeltext[Theorem E.] For a fixed tree $T$ the following are
  equivalent.
  + For all $m>=2$ and $N>h(m-1)$ we have
    $d_N (T,m)=N-q+w_q (T)$.
  + For all $j>=0$ and all such lists,
    $ R(T,S_j,cal(K))=(R(T,S_j)-1)(c-1)+1. $
]

Thus the product holds for all paths and double stars. This gives
families of pairs for the question following (3) in Shiu, Lam and
Li #cite(14). For each $p>=n$, complementing gives
#eq(10,$ R(T,S_j)<=p quad <==> quad w_p (T)<=p-1-j. $)
Both sides are false for $j>=p-1$. For $p<n$ the all-tree coloring
avoids the pair.

*Proof.* Assume the degree identity. Set $p=R(T,S_j)$ and take
$N=(p-1)(c-1)+1$, so $q=p$ with $m=c$. If the star is absent,
removing its color leaves minimum degree at least
$N-1-j>=N-p+w_p (T)$ by (10). Merge the clique colors. The
identity gives $T$ or a merged $K_c$, which forces one of the
cliques in its own color.

For the reverse bound take $c-1$ copies of an avoiding coloring of
$K_(p-1)$ in the two tree colors. Between copies use an avoiding
clique coloring on the quotient. Neither tree can cross between
copies in its color, and the cliques use distinct copies. This is
the usual lifting argument #cite(15).

Conversely, take just one clique $K_m$. For $0<=j<N$ a host degree
of $N-1-j$ suffices exactly when $N>=R(T,S_j,K_m)$, by coloring
the missing pairs with the star color. By the product this is
equivalent to $q>=R(T,S_j)$, hence to $q-1-j>=w_q (T)$ by (10).
Testing all $j$ proves the identity. #endmark

#sub[Scope]
Luo and Peng #cite(2) suggest computing the three-color path numbers. For one
clique, they give the product for every tree at $j=t h$, and for
nonstars at $j=t h+1$ if $h$ does not divide $m-2$ ($t>=0$).

For a fixed star the forward implication only needs the degree upper
bound at quotient $p$. In particular the transfer theorem of §3
applies directly there. For a path the two-color number $p$ is
classical #cite(21). By Theorem A it is the first $p>=h+1$ with $floor(p\/(1+floor((p-1)\/h)))<=p-1-j$.


#begin(19,[When the product comes from coloring])

A tuple is Ramsey-nice #cite(16) if every graph with chromatic
number equal to its Ramsey number forces the tuple. By taking
an induced subgraph minimal with chromatic number at least that
number, this is equivalent to requiring the conclusion at every
larger chromatic number too.

Niceness suffices for the product in Theorem E. In any avoiding
coloring of the complete graph at the proposed threshold, the
union of the two tree colors has a proper coloring with at most
$R(T,S_j)-1$ colors. One color class has size at least $c$, and
all its edges use clique colors. For paths one encounters an
established conjecture when attempting this stronger approach.

#claim[
  #labeltext[Proposition.] Let $j>=1$ and $h>=2j$. Then
  $R(P_(h+1),S_j)=h+1$, and the following are equivalent.
  + The pair $(P_(h+1),S_j)$ is Ramsey-nice.
  + For every graph of maximum degree at most $j$ and every
    partition of its vertices into sets of size $h$, there is
    a proper $h$-coloring giving each part all $h$ colors.
]

*Proof.* On $K_(h+1)$ an avoiding star color leaves minimum
degree at least $h-j>=h\/2$. The remaining graph is connected,
so the longest path argument of §2 gives the desired path.
Coloring all of $K_h$ red gives the lower bound.

Assume the first condition. Make all the parts red cliques and
color original edges between parts with the star color. The
union avoids both targets, so has chromatic number at most $h$.
Its red cliques force all colors in each part, and original
edges within parts are properly colored as well.

Assume the second condition. If a graph of chromatic number
at least $h+1$ admits an avoiding coloring, restrict it to a
minimal induced subgraph with chromatic number at least $h+1$.
Minimum degree is at least $h$, since a vertex of smaller degree
could be colored last. Red therefore has minimum degree at least
$h-j>=h\/2$. Each red component has order at most $h$ by §2.
Pad the components to parts of size $h$ with isolated vertices.
Apply the second condition to the star-colored graph with these
parts. This properly colors the entire original subgraph with
$h$ colors, a contradiction. #endmark

Taking $h=2j$ for every $j>=1$ gives precisely the strong coloring
conjecture #cite(17). Theorems A and E give the product throughout
this range using only a single large independent set. The strong
coloring question remains open here.


#begin(20,[Scope of the results])

#sub[The path conjecture]
In the letters of this paper the interval of Aragão, Marciano
and Mendonça #cite(1) is
$ k h(m-1)<N<=(k+1)h(m-1). $
The ceiling subtracted from $N$ in their conjecture is
$ceil(k q\/(k+1))=q-L$. Their Theorem 1.2 covers $m=3$.
They give the lower construction and already use independent
transversals in proving upper bounds. You proves the conjecture
for $k>=3m-4$ #cite(3) and for $k>=n-3$ #cite(4).
The nonblue graph in the latter proof also plays a central role
here. For example $n=10$, $m=5$, $N=73$ gives $k=2$, $q=19$,
$L=6$, outside both ranges. The integer estimate of §5 allows us
to treat intermediate orders.

#sub[Which tree properties matter]
In Luo and Peng #cite(2) the interval parameter is $k-1$.
Their Theorem 1.3 supplies the bound $N-(k-1)h-1$.
At $q=k h+1$ this is $N-q+h$. To see the obstruction in #cite(20),
let $z>=8$ be a prime power and $n=2z^3>z(z^2+z+1)$. The
complement of their $G_2 (n,z,2)$ has minimum degree at least
$n-4z^2$. It avoids two disjoint equal stars covering all vertices,
so avoids the balanced double star. Add $k-1$ cliques as in §1.
For $1<=k<=z\/2-1$ we have $h-L=ceil((n-2)\/(k+1))>=4z^2$.

For $T$ with larger and smaller center degrees $a+1,b+1$,
$a>=b>=3$, the adjacent-union obstruction gives
$ R(T,T)=max(2a+2,a+2b+2,R(T,S_a)). $
Indeed the first two lower bounds are classical #cite(10) and
$S_a$ is a subgraph of $T$. At an order $p$ at least the displayed
maximum, a coloring avoiding two copies would give, by Theorem 2.4
of #cite(10), a graph with minimum degree at least $p-a-1$ and
every adjacent union of size at most $h$. This graph avoids $T$
and its complement avoids $S_a$, a contradiction.

#sub[Remaining questions]
It is natural to ask whether the identity of Theorem B holds for
all trees at every order. Theorem E gives an equivalent formulation
using only complete hosts. Even for double stars, evaluating
$mu_t (v)$ in the remaining proportional ranges includes the
asymptotic problem in Question 5.1 of #cite(10). The reduction
to a graph invariant leaves this problem open.

#sub[Formal scope]
The sharp path threshold, the six-vertex counterexample for
every $m$ and the conditional transfer of §3 have Lean proofs.
The unconditional double-star argument and the applications in
§§16–19 are written proofs.


#pagebreak()
= References
#let entry(n, body) = block(above: 4.5pt, below: 4.5pt)[
  #grid(columns:(21pt,1fr),
    [#text(fill:ocean)[\[#n\]]], [#body])#label("ref" + str(n))
]
#{
  set text(size: 11.0pt)
  set par(leading: .6em, justify:false)
  entry(1)[L. Aragão, J. P. Marciano and W. Mendonça. #link("https://arxiv.org/pdf/2403.13742v1#page=3")[Degree conditions for Ramsey goodness of paths]. Conjecture 1.3 and §2.]
  entry(2)[Z. Luo and Y. Peng. #link("https://arxiv.org/pdf/2512.04402v1#page=3")[A note on degree conditions for Ramsey goodness of trees]. Conjecture 1.4 and Theorems 2.1 and 3.3.]
  entry(3)[C. You. #link("https://doi.org/10.1016/j.dam.2025.11.012")[A note on degree conditions for Ramsey goodness of paths]. Discrete Applied Mathematics 381.]
  entry(4)[C. You. #link("https://arxiv.org/pdf/2604.23131v1#page=2")[Towards a conjecture on degree conditions for Ramsey goodness of paths]. Theorem 2.]
  entry(5)[R. Aharoni, E. Berger and R. Ziv. #link("https://doi.org/10.1007/s00493-007-2086-y")[Independent systems of representatives in weighted graphs]. See A. Graf, D. G. Harris and P. Haxell, #link("https://arxiv.org/pdf/1907.00033v8#page=2")[Algorithms for weighted independent transversals and strong colouring], Theorem 2.]
  entry(6)[X. Hou and X. Wang. #link("https://arxiv.org/pdf/2611.27126v1#page=2")[Independence number, clique number, and maximum degree]. Theorem 4 and Lemmas 5–8.]
  entry(7)[A. D. King. #link("https://arxiv.org/pdf/0911.1741v4#page=4")[Hitting all maximum cliques with a stable set using lopsided independent transversals]. Lemma 8.]
  entry(8)[F. Havet, B. Reed, M. Stein and D. R. Wood. #link("https://arxiv.org/pdf/1606.09343v3#page=3")[A variant of the Erdős–Sós conjecture]. Theorem 1.3.]
  entry(9)[A. Pokrovskiy, L. Versteegen and E. Williams. #link("https://arxiv.org/pdf/2512.16799v2#page=4")[Embedding trees using minimum and maximum degree conditions]. Theorem 1.9.]
  entry(10)[S. Norin, Y. R. Sun and Y. Zhao. #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Asymptotics of Ramsey numbers of double stars]. Theorem 2.4 and §3.]
  entry(11)[P. Erdős, A. L. Rubin and H. Taylor. #link("https://www.renyi.hu/~p_erdos/1980-07.pdf#page=13")[Choosability in graphs]. Rubin's block lemma.]
  entry(12)[P. Haxell and R. Wdowinski. #link("https://arxiv.org/pdf/2305.10595#page=3")[Degree criteria and stability for independent transversals]. Theorems 7 and 8, Lemma 12.]
  entry(13)[R. C. Baker, G. Harman and J. Pintz. #link("https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1")[The difference between consecutive primes, II]. Theorem 1.]
  entry(14)[W. C. Shiu, P. C. B. Lam and Y. Li. #link("https://scholars.hkbu.edu.hk/ws/files/55631298/RO_math_ja-22_JA028606.pdf#page=5")[On some three-color Ramsey numbers], §3 after (3).]
  entry(15)[J. F. Alm, N. Hommowun and A. Schneider. #link("https://arxiv.org/pdf/1403.0273#page=6")[Mixed, multi-color, and bipartite Ramsey numbers involving trees of small diameter].]
  entry(16)[R. Aharoni, N. Alon, M. Amir, P. Haxell, D. Hefetz, Z. Jiang, G. Kronenberg and A. Naor. #link("https://arxiv.org/pdf/1708.07369#page=2")[Ramsey-nice families of graphs].]
  entry(17)[A. Lo and N. Sanhueza-Matamala. #link("https://pure-oai.bham.ac.uk/ws/files/53649219/strongchromatic_aftercomments.pdf#page=2")[An asymptotic bound for the strong chromatic number]. Conjecture 1.1. See L.-D. Öhman, #link("https://www.lars-daniel.se/papers/3or4characterisation.pdf#page=3")[Strong chromatic numbers of graphs with maximum degree 2] for monotonicity.]
  entry(18)[C. Komusiewicz, A. Nichterlein, R. Niedermeier and M. Picker. #link("https://arxiv.org/pdf/1807.07516v2#page=4")[Exact algorithms for finding well-connected 2-clubs in real-world graphs]. Lemma 1.]
  entry(19)[Z. Yan and Y. Peng. #link("https://arxiv.org/pdf/2112.14955v1#page=2")[Tree embeddings and tree-star Ramsey numbers]. Theorem 1.2(i).]
  entry(20)[B. Bollobás, A. Kostochka and K. Nakprasit. #link("https://kostochk.web.illinois.edu/docs/2008/cpc05bn.pdf#page=13")[On two conjectures on packing of graphs]. Claims 5.1 and 5.2.]
  entry(21)[T. D. Parsons, #link("https://doi.org/10.1016/0095-8956(74)90048-3")[Path-star Ramsey numbers], and C. C. Rousseau and J. Sheehan, #link("https://doi.org/10.1112/jlms/s2-18.3.392")[A class of Ramsey problems involving trees]. See B. Li and B. Ning, #link("https://journals.umcs.pl/a/article/download/371/370#page=2")[On path-quasar Ramsey numbers], Theorems 1 and 2.]
}
