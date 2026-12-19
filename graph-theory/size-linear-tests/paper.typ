// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "A four-thirds clique test for Ramsey size linearity"
#let shorttitle = "A four-thirds clique test"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "A sufficient clique bound for a Ramsey bound linear in the number of target edges.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[RAMSEY THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", shorttitle)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  RAMSEY THEORY] #h(1fr) #small[18 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.4pt, lang: "en", fill: ink)
#set par(leading: .58em, justify: true, first-line-indent: 0pt, spacing: .97em)
#show math.equation.where(block: true): set block(above: .74em, below: .74em)
#show link: set text(fill: ocean)
#show heading.where(level: 1): it => block(above: 1em, below: .68em)[
  #text(size: 18pt, fill: ocean, weight: "semibold", it.body)
]
#let labeltext(body) = text(fill: ocean, weight: "bold", body)
#let claim(body) = block(width:100%, fill: wash, inset: (x: 12pt, y: 10pt), stroke: (left: 2pt + ocean), breakable:false, body)
#let endmark = box(width: .63em, height: .63em, stroke: .65pt + ocean)
#let fit(body) = layout(size => {
    let w = measure(body).width
    if w > size.width {
      let r = size.width / w * 100%
      scale(x:r, y:r, reflow:true, body)
    } else { body }
})
#let formula(tag, body) = block(width: 100%, above: .9em, below: .95em, breakable: false)[
  #if tag=="" {
    align(center, fit(box(body)))
  } else {
    grid(columns: (24pt, 1fr, 26pt), align: (left+horizon,center+horizon,right+horizon),
      [], fit(box(body)), text(size: 9.8pt, fill: slate)[(#tag)])
  }
]
#show heading.where(level: 2): it => block(above: 1.2em, below: .65em, sticky:true)[
  #text(size: 13.5pt, fill:ocean, weight: "semibold", it.body)
]
#show heading.where(level: 3): it => block(above: 1em, below: .6em, sticky:true)[
  #text(size: 12pt, fill:ink, weight: "semibold", it.body)
]
#set list(indent: 4pt, body-indent: 7pt, spacing:.7em)
#set enum(indent: 4pt, body-indent: 7pt, spacing:.7em)
#let entry(n, name, dest) = block(width:100%,above:.55em,below:.55em)[
  #grid(columns: (27pt,1fr,27pt),align:(left+horizon,left+horizon,right+horizon),
    [#small(tint:ocean, sz:8.5pt)[#n]], [#link(dest)[#name]],
    [#context link(dest)[#counter(page).at(dest).first()]])
]
#let paperpart(n, ident, body) = {
  pagebreak(weak:true)
  small(tint: ocean)[#n #h(6pt) / #h(6pt) #ident]
  v(-4pt)
  heading(level: 1, body)
}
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
#small(tint: ocean)[COMBINATORICS  /  RAMSEY THEORY]
#v(7pt)
#text(size: 23.5pt, weight: "bold")[A four-thirds clique test for \ Ramsey size linearity]
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 18 December 2026]
#v(2pt)
#divider()

#v(4pt)

#claim[
  #labeltext[Theorem 1.] Fix a finite simple graph $G$. Suppose that $R(G,K_t) ≤ C t^(4/3)$ for every positive integer $t$. Then some $K = K(G,C)$ satisfies
  $ R(G,H) ≤ K e(H) $
  for every finite simple graph $H$ with at least one edge and no isolated vertices.
]

Here $R$ is the ordinary Ramsey number, measured in vertices. Copies need not be induced. Erdős, Faudree, Rousseau and Schelp #cite(1) asked whether a quadratic clique bound and a linear tree bound suffice for this conclusion. The tree bound is automatic. For $r = abs(G) ≥ 2$, a blue graph on $(r-1)(s-1)+1$ vertices missing a given $s$-vertex tree, $s ≥ 2$, has no subgraph of minimum degree $s-1$ or more, by greedy embedding. It is $(s-1)$-colorable, giving a red $K_r$. The quadratic clique case of #link("https://www.erdosproblems.com/568")[Problem 568] remains open here.

The nested restrictions of #cite(2) give a sufficient clique exponent of $5/4$ with a subpower factor. To reach $4/3$ we first force an ordering of $G$. If the maximum red degree drops early, just three restrictions suffice for a blue embedding. Otherwise we compare many red neighborhoods. A suitable one lets us place a red vertex adjacent to three prescribed earlier images while preserving many choices for its later neighbors.

= 1. Density forced by the clique bound

We may assume $G$ has an edge, since the edgeless case is immediate. Every subgraph $J ⊆ G$ on $v ≥ 3$ vertices and $e$ edges satisfies
#formula("1", $ (e-1) \/ (v-2) ≤ 4\/3, quad "equivalently" quad 4v - 3e ≥ 5. $)

Here is the argument for the needed form of Spencer’s density bound #cite(3). Otherwise take $(v-2)\/(e-1) < a < b < 3\/4$. In the random graph on $n$ vertices with edge probability $p=n^(-a)$, every $t=ceil(n^b)$ vertices span at least $p t^2\/4$ edges with high probability, by a binomial tail bound and $t log n=o(p t^2)$.

Put $h=floor(p t^2\/(8e))$. For a fixed $t$-set the probability that $h$ edge-disjoint copies of $J$ each meet it in at least two vertices is at most
$ (O_J (t^2 n^(v-2) p^e))^h / (h!) ≤ (O_J (n^(v-2) p^(e-1)))^h = n^(-Ω(h)). $
Count unordered collections and use independence on disjoint edge sets. Another union bound excludes this event for every $t$-set. Delete all edges of a maximal edge-disjoint packing of $J$. Each $t$-set loses at most $e h$ edges, so the remaining $J$-free graph has independence number below $t$. This contradicts $n>C t^(4/3)$ for large $n$.

#begin(2, [An ordering with independent exceptions])

#claim[
  #lemtitle(2, [Ordering]) If every nonempty subgraph has average degree below $8\/3$, there is an independent set of _centers_ and a vertex order in which centers have at most three earlier neighbors. All other vertices, called _terminals_, have at most one earlier neighbor.
]

A terminal may follow a neighboring center. This is why a center will need many options for further steps even after it has met all its earlier neighbors. By (1) and the cases of one and two vertices, this lemma applies to $G$.

#labeltext[Proof.] Give each vertex a type with weight $w$ equal to $4$ for free, $3$ for marked and $3\/2$ for reserved. Suppose $p(X)=sum_(x in X) w(x) - 3 e(X)>0$ for every nonempty set, counting induced edges. We delete vertices and reverse the deletion order. Throughout, the centers must be independent. Only free vertices can be centers, and they may have up to three remaining neighbors. Terminals may have one remaining neighbor, or none if reserved. We prove this strengthened assertion by induction, starting the lemma with all vertices free.

Treat components separately, and delete any available terminal first. Thus free and marked vertices now have degree at least two and reserved vertices at least one. Call a free vertex of degree two or three eligible. Only eligible vertices can contribute positively to
$ d(x)=2w(x)-3 deg(x), quad sum_x d(x)=2p(V)>0. $

Delete an eligible $x$ as a center and mark its free neighbors. If a remaining set $Y$ contains $r ≥ 2$ neighbors of $x$, then $p(Y)>3r-4 ≥ r$ by adjoining $x$. So unless induction already works, each eligible $x$ has a _blocking set_ excluding $x$ with just one neighbor of $x$, free, and potential at most one. Call any nonempty proper set of potential at most one _low_.

#labeltext[Cutting off a low set.] Minimize $p(A)$ over low sets. By positivity on adjoining one vertex, each exterior vertex has at most one edge to $A$ and no reserved vertex has one. Make all exterior endpoints reserved. For a set $Y$ outside $A$ with $r>0$ edges to $A$, the loss is at most $5r\/2$. If $A ∪ Y≠V$, minimality gives $p(Y)=p(A ∪ Y)-p(A)+3r≥3r$. Otherwise $p(Y)≥3r-1\/2$ by half-integrality. If positivity survives, delete the exterior by induction, then $A$. Each changed vertex was originally free or marked. It is now a terminal with no remaining neighbor in the exterior, so it tolerates the one extra neighbor in $A$ and prevents adjacent centers across the cut.

The only possible failure has $p(V)=1\/2$, $p(A)=1$, $r=1$ and a free exterior endpoint. Thus if no minimum choice works, every low set has potential one and a single outgoing edge with free exterior endpoint. Its sum of $d$ is $2-3=-1$ and that of its complement is $+2$.

#pagebreak()
== The bridge case

Choose an inclusion-minimal low set $A$ and root the connected graph outside $A$, orienting bridges towards the root. For each eligible $x in A$, a blocking set $T$ cannot be inside $A$ by minimality. If disjoint, it would be the entire complement of $A$, since the edge from $x$ to $T$ must be the unique cut edge of both sets. That complement has sum $+2$, impossible.

Thus $T$ meets $A$ without containing it. Two sides of bridges are nested, disjoint or cover the graph, as seen by contracting the components after removing all bridges. Hence $A ∪ T=V$. The side $V ∖ T$ lies in $A$, has sum $+2$, and is joined by a bridge from $x$ to its free parent $z in A$.

Take the maximal such descendant sides. They are disjoint and cover every eligible vertex in $A$. Their parents lie outside the chosen sides by maximality. Each parent is free of degree at least four, with $d≤-4$. Every other uncovered vertex has $d=0$ or $d≤-3$. If each parent received at most one contribution $+2$, the sum in $A$ would be zero or at most $-2$, contradicting $-1$.

Two chosen sides therefore have the same parent $z$. Delete their nonadjacent endpoints $x,y$ as centers and mark all remaining free neighbors of either once. Outside the two sides only $z$ can lose weight. Any set there containing $z$ had at least two outgoing edges, so was not low. Inside either side minus its endpoint no nonempty set was low, by minimality of $A$. A set there losing two or more units is covered by the earlier inequality $p(Y)>3r-4≥r$. These three regions have no edges between them, so positivity follows by addition. Induction finishes the proof. #h(1fr)#endmark

= 3. A sparse restriction

#lemtitle(3, [Single restriction #cite(2)]) Set $ρ=0.3334$. Let $F$ be red $G$-free on $M$ vertices. For large $d$, put $k=ceil(d log^3 d)$ and $L=ceil(C k^(4/3))$, with $C≥1$. If $M≥L$, some set $S$ has $abs(S)≥M\/d^ρ$ and $Δ(F[S])≤abs(S)\/d$.

#labeltext[Proof.] Every $L$-set contains an independent $k$-set. Double counting gives at least $(M\/L)^k k! ≥ (M\/(2 exp(1) C k^(1/3)))^k$ ordered independent tuples. Suppose the conclusion fails. Scan a maximum-degree vertex of the remaining pool with fixed tie breaking while at least $M\/d^ρ$ vertices remain. If it belongs to the independent tuple, mark it and remove it with all its neighbors. Otherwise discard it alone. Each mark shrinks the pool by a factor at most $1-1\/d$, giving at most $f=ceil(ρ d log d)+1$ marks.

Replay from the marked set determines the final pool. Choose the marked positions and their entries first, then fill from this pool. The upper bound is
$ (M\/d^ρ)^k sum_(i=0)^f binom(k,i) d^(ρ i). $
The sum has logarithm $O(d log^2 d)=o(k)$, whereas $d^ρ\/k^(1/3) → ∞$. This contradicts the lower bound. #h(1fr)#endmark

#pagebreak()
= 4. Either a blue copy or many red neighborhoods

Put $m=e(H)$, and take a red $G$-free graph $F$ on $N=K m$ vertices for a sufficiently large integer $K=K(G,C)$. We may make $N$ large uniformly even for $m=1$. Blue denotes the complement. Delete one current maximum-degree vertex $v$ at a time for $floor(N\/2)$ steps. Just before each deletion write $M≥N\/2$ for the order, $D$ for the maximum degree and $U$ for the current neighborhood of $v$.

== If the degree drops

Suppose $D ≤ N^0.942$ at some step. Start with the current vertex set $S_1$ and put
#formula("2",$ (b_1,b_2,b_3,b_4)=(0.0579, 0.173, 0.345, 0.505), quad a_j=ρ sum_(i=2)^j b_i. $)
Here $a_1=0$ and $D≤M^(1-b_1)$ for large $N$. For $j=2,3,4$, apply Lemma 3 inside $S_(j-1)$ with $d=M^(b_j)$ to get $S_j ⊆ S_(j-1)$ satisfying
$ abs(S_j) ≥ M^(1-a_j), quad Δ(F[S_j]) ≤ abs(S_j) M^(-b_j). $
Indeed $(a_2,a_3,a_4)=(0.0576782,0.1727012,0.3410682)$, and in each step
$ 1-a_(j-1) > (1+ρ)b_j, quad a_j < b_(j-1). $
The first inequality absorbs the logarithmic factors in $L$. The second controls occupancy.

Embed $H$ in blue in nonincreasing order of degree. There are at most $8m M^(-b_4) ≤ 8 M^0.495$ vertices above degree $M^(b_4)\/4$. Embed these in $S_4$. Even all earlier images together exclude at most $8M^(0.495-0.505) abs(S_4)$ red neighbors, and occupancy is $o(abs(S_4))$.

For $j=4,3,2$, use $S_j$ for degrees in $(M^(b_(j-1))\/4,M^(b_j)\/4]$. All earlier images lie in $S_j$. Their number is at most $8m M^(-b_(j-1))=o(abs(S_j))$, and the already embedded neighbors of the next vertex exclude at most $abs(S_j)\/4$ points by red adjacency. Finish inside $S_1$ using the same red bound and $abs(H)≤2m≤M\/4$.

#pagebreak()
== If the degree stays high

Now $D>N^0.942$ at every step. Put $k=ceil(N^0.64)$. In $F[U]$ take an edge-maximal spanning subgraph of maximum degree at most $100k$.

If fewer than $D\/2$ vertices attain this cap, the unsaturated vertices induce a graph of maximum degree at most $100k$ even in $F$, by maximality. The clique hypothesis gives a red-independent set there of size $Ω_C (D^(3/4))$. This accommodates all vertices of $H$ above degree $D\/(1000k)$, since their number is at most
$ 2000 m k \/ D = O(N^0.698) = o(D^(3/4)). $
Continue in nonincreasing degree order among the unsaturated vertices through degrees at least $N\/(16D)$. At most $D\/10$ points are forbidden by red adjacency and at most $32D\/K$ by occupancy. Finish in the current graph with red exclusions at most $N\/16$ and occupancy at most $2m$. This gives a blue copy.

In the remaining case there are at least $25D k$ edges in the capped graph. Repeatedly discard vertices of degree below $10k$, losing at most $10D k$ edges. The maximum degree bound implies that at least $0.3D$ vertices survive. We obtain, for each selected $v$, a graph $L_v$ on a set $V_v$ with
#formula("3",$ V_v ⊆ N_F (v), quad abs(V_v) ≥ 0.3 N^0.942, quad 10k ≤ δ(L_v) ≤ Δ(L_v) ≤ 100k. $)
We keep all these choices and from now on work in the original graph $F$.

= 5. Overlap of neighborhoods

Put $g=10+abs(G)$. For $0≤j≤3$ and a $j$-set $A⊆ V_v$, call $(v,A)$ bad if fewer than $g$ common neighbors $w$ of $A$ in $F$ satisfy
#formula("4",$ abs(N_F (w) ∩ V_v) ≥ N^0.86. $)
Every vertex is a common neighbor of the empty set.

#lemtitle(4, [Overlap]) For each fixed $A$ there are $O_g (N^0.058)$ bad choices of $v$.

#labeltext[Proof.] Join two bad choices when their sets intersect in at least $N^0.86$ points. Each neighbor $u$ of $v$ in this auxiliary graph is adjacent to all of $A$ and satisfies (4) as $w=u$, since $V_u ⊆ N_F (u)$. Thus the auxiliary maximum degree is below $g$. An independent set of $s=ceil(10 N^0.058)$ choices would have union of size at least
$ 0.3 s N^0.942 - binom(s,2) N^0.86 ≥ 3N - O(N^0.976) > N. $
Greedy independent selection now gives the result. #h(1fr)#endmark

Sum Lemma 4 over all $A$ of size $j$ and divide by $floor(N\/2)$. For each $j$, at most one eighth of the selected vertices exceed eight times the mean count. Fix a single $v$ for which at every arity $j$ the number of bad sets is
#formula("5",$ O_g (N^(j-1+0.058)). $)
In particular the empty set is good. Write $V=V_v$ and $L=L_v$.

#pagebreak()
= 6. Sequential red embedding

Follow the order from Lemma 2 and use distinct images. At a center let $A$ be the images of its earlier neighbors, all terminals. Stop if $(v,A)$ is bad. Otherwise use any unused common neighbor satisfying (4), with a fixed tie rule. There are at least $g$ candidates before excluding used vertices.

At a terminal choose uniformly from the unused points in the following set.
- With no earlier neighbor, use $V$.
- With an earlier terminal neighbor, use its image’s neighborhood in $L$.
- With an earlier center neighbor, use its image’s neighborhood in $F$ intersected with $V$.

By (3) and (4), at least $k$ choices remain in every case and $Ω(N^0.86)$ in the first and third. For each terminal the unconditional probability of placement at a specified point is $O_g (N^(-0.86))$. Count placement after a stop as impossible. In the second case, at most $100k$ possible parent images can lead to that point, each with conditional transition probability at most $1\/k$. Induction gives the marginal bound, since there are fewer than $g$ steps.

For any $j≥1$ specified terminals the probability of prescribed ordered images is therefore $O_g (N^(-0.86) k^(1-j))$. Use the marginal for the earliest and the conditional bound for each subsequent choice, without conditioning on eventual success. By (5), allowing $j!$ orders per set, the probability of stopping at a fixed center with $j≥1$ earlier neighbors is at most
$ O_g (N^(j-1+0.058-0.86-0.64(j-1))) = o(1). $
The largest exponent is $-0.082$ at $j=3$. There are fewer than $g$ centers, so some history succeeds. It embeds $G$ in red, a contradiction. This proves Theorem 1. #h(1fr)#endmark

== References
#set text(size: 10.1pt)
#set par(leading: .48em, spacing:.7em)
\[1\] P. Erdős, R. Faudree, C. C. Rousseau and R. H. Schelp. #link("https://doi.org/10.1017/S096354830000078X")[Ramsey size linear graphs]. _Combinatorics, Probability and Computing_ *2* (1993), 389–399. See the #link("https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearTree.html")[question at UC San Diego]. <ref1>

\[2\] 1337isnot1337. #link("https://github.com/1337isnot1337/solved-conjectures/blob/ce148face2f09101d76c927307d9c69121647505/research/erdos-568-ramsey-size-linear/nested.md")[A clique test for Ramsey size linearity across all degree scales]. See also the #link("https://github.com/1337isnot1337/solved-conjectures/blob/ce148face2f09101d76c927307d9c69121647505/research/erdos-568-ramsey-size-linear/containers.md")[single-scale argument] and its attribution to #link("https://doi.org/10.5281/zenodo.25081176")[Demin]. Lemma 3 and the nesting in §4 follow this approach. <ref2>

\[3\] D. Bradač, L. Gishboliner and B. Sudakov. #link("https://arxiv.org/pdf/2202.10388#page=1")[On Ramsey size-linear graphs and related questions], introduction, for the density lower bound due to Spencer. <ref3>
