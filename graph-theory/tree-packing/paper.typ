// Self-contained. Uses only fonts embedded in Typst 0.15.2.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Exact tree packing with a positive proportion of arbitrary exceptions"
#let shorttitle = "Exact tree packing with arbitrary exceptions"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "A tree of each order, with a positive fraction of exceptions to the degree bound.")
#set page(paper: "a4", margin: (x: 26mm, top: 23mm, bottom: 23mm),
  header: context if counter(page).get().first() > 1 [
    #small[GRAPH THEORY] #h(1fr) #text(size: 9pt, fill: slate, style: "italic", shorttitle)
    #v(-5pt)
    #divider()
  ],
  footer: [
    #divider()
    #v(-5pt)
    #small[CODEX  /  GRAPH THEORY] #h(1fr) #small[18 DEC 2026] #h(1fr)
    #context small(tint: ocean)[#counter(page).display("1") / #counter(page).final().first()]
  ])
#set text(font: "Libertinus Serif", size: 11.2pt, lang: "en", fill: ink)
#set par(leading: .58em, justify: true, first-line-indent: 0pt, spacing: .83em)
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
#small(tint: ocean)[COMBINATORICS  /  GRAPH THEORY]
#v(7pt)
#text(size: 23.5pt, weight: "bold")[Exact tree packing with a positive \ proportion of arbitrary exceptions]
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 18 December 2026]
#v(2pt)
#divider()

#v(4pt)

#let refentry(key,body) = block(above:1em, breakable:false)[
  #grid(columns:(46pt,1fr),align:(left+top,left+top), [#labeltext[\[#key\]]], body)
]
#labeltext[Abstract.] We consider the Gyárfás–Lehel conjecture on packing trees of consecutive orders into a complete graph. We show that the almost-linear maximum degree bound may be violated by a small positive fraction of the trees, at arbitrary orders. We also give a sufficient condition for extending a specified partial packing. Our proof separates the vertices of low residual degree, then covers their incident edges by one of two methods. Concentrated degree mass permits an online assignment in a small number of trees. In the other case we prescribe positions in many forests and repair their images after a random embedding.

= 1. Statements and reduction <s1>

A packing consists of one injection per guest graph, with edge-disjoint images in the host. Vertices may be shared between guests. A decomposition is a packing covering every edge. For one tree of each order 2 through $n$ the total number of edges is $binom(n,2)$, so packing into $K_n$ suffices.

#claim[
  #labeltext[Theorem 1.] There exist absolute constants $ε,c >0$ and $n_0$ such that, for $n≥n_0$, any trees $T_2,dots.h,T_n$ with $|T_i|=i$ decompose $K_n$ provided at most $ε n$ of them have maximum degree greater than $c n \/log n$.
]

In particular the exceptions need not be the largest members. This extends the degree range of #link(<refA>)[\[A, Theorem 6, p.~5\]] and gives the sufficiently-large case of #link(<refG>)[\[G, §3, Conjecture 3.1\]], in which only $T_n$ is arbitrary and the remaining trees are paths. It leaves open the unrestricted conjecture and gives no practical threshold.

Joos, Kim, Kühn and Osthus #link(<refJKKO>)[\[JKKO, Theorem 1.2\]] already allow unrestricted trees at the smallest orders with a fixed maximum degree bound on the rest. A short argument with #link(<refA>)[\[A, Theorem 8\]] even allows the bound $c n \/log n$ on the other rows when each exceptional tree has order $≤(1-δ)n$ and maximum degree $≤ε n$, for fixed $δ >0$ and sufficiently small $ε$. Greedily embed those $≤ε n$ exceptions in parent-first order, excluding host vertices already carrying degree above $sqrt(ε) n$. There are at most $2sqrt(ε) n$ exclusions and the maximum used degree is $≤(sqrt(ε)+ε)n$. Taking $3sqrt(ε)+ε <δ$ leaves room for every choice. The remainder meets any prescribed fixed quasirandomness tolerances for sufficiently small $ε$, and more than $0.6n$ of the remaining orders lie in $[0.1n,0.9n]$. Indexing these medium trees first verifies Theorem 8 with density parameter $0.3$ and order parameter $0.1$. The freedom of the exceptional orders is important. A single spanning star leaves an isolated vertex, preventing direct application of a quasirandom host theorem such as #link(<refA>)[\[A, Theorem 8\]]. Our second result specifies residual hosts in which the partial packing may nevertheless be kept.

#claim[
  #labeltext[Theorem 2.] Fix $0<γ≤1\/10$. For sufficiently small $ε,c >0$ and sufficiently large $n$, start with an arbitrary packing of at most $ε n$ of the prescribed trees. Let $H$ be the unused graph. Suppose $B ⊆V(H)$ has size $≤ε n$, each vertex outside $B$ has $H$-degree at least $n -1-ε n$, and vertices of $H$-degree below $γ n$ form an independent set. If each remaining tree has order $≤n -|B|$ and maximum degree $≤c n \/log n$, then the given packing extends to a decomposition without changing any of its maps.
]

#pagebreak(weak:true)
== Proof outline

We first reduce Theorem 1 to the situation of Theorem 2. We then prove the extension in two cases. We refer to a prescribed tree and its index as a row. All vertex degrees on the guest side are in the indicated tree or forest. Constants implicit in asymptotic notation can depend on parameters fixed before the passage to the limit. Indices counting rows or vertices are rounded down unless stated otherwise. Changes of bounded size are absorbed in strict margins.

If Theorem 1 fails, choose counterexamples with $ε,c$ tending to zero together and $n→∞$. Thus $k=o(n)$ rows are arbitrary exceptions and the ordinary rows have maximum degree $Δ=o(n \/log n)$. It suffices to derive a contradiction on a subsequence. Likewise a failure of Theorem 2 for some fixed $γ$ gives counterexamples with $o(n)$ rows already packed, $b=|B|=o(n)$, $o(n)$ missing degree outside $B$, and maximum degree $Δ=o(n \/log n)$ in the remaining rows. In either case all rows left to pack after §2 are ordinary.

== Contents

#entry("01", [Statements and reduction], <s1>)
#entry("02", [Packing the exceptions], <s2>)
#entry("03", [Two distributions of degree mass], <s3>)
#entry("04", [Concentrated degree mass], <s4>)
#entry("05", [Diffuse degree mass and prescribed positions], <s5>)
#entry("06", [Packing and editing the forests], <s6>)
#entry("07", [Verification of the Stage A conditions], <s7>)
#entry("08", [The independent-set hypothesis], <s8>)
#entry("I", [Random embedding of forests], <app>)
#entry("", [References], <refs>)

#pagebreak(weak:true)
= 2. Packing the exceptions <s2>

This section is needed only for Theorem 1. We construct a partial packing with the hypotheses of the second limiting problem for $γ=1\/10$. The argument adapts #link(<refJM>)[\[JM, pp.~21–23\]]. We need the small-degree vertices to be independent, and the number of atypical labels to be smaller than the gap in the remaining orders.

Take the leaf cutoff $λ$ tending to zero slowly, and a load threshold $τ$ tending to zero slowly. At each fixed pair take $R$ a sufficiently small fixed proportion of $n$ with $R \/n≪τ$ and $R \/(τ n)$ small enough for both #link(<refJM>)[\[JM\]] applications at this $λ$. Then take $n$ sufficiently large along the counterexamples, $k \/R$ and $Δ \/(τ n)$ arbitrarily small. Diagonalize so $R \/n→0$, $R→∞$, $k=o(R)$ and $R \/τ=o(n)$. The promotions below involve only exceptional rows. The total load of selected ordinary few-leaf rows on a set of size $m$ is $≤R (2m+3λ n)$, since the branching vertices in each have total degree at most three times its leaf count.

Select all $k$ exceptions and the $R -k$ largest ordinary trees. Let $r$ be the number of largest original orders down to and including the last selected ordinary tree, so $R -k≤r≤R$. The selected exceptions below this interval, listed by decreasing order, have jth order at most $n -r -j+1$. Promote that row to this order by appending leaves at a maximum-degree vertex. This gives precisely the $R$ largest orders. We show that the selected trees can be packed so vertices of degree below $n \/10$ in the remainder are independent.

As in #link(<refJM>)[\[JM\]] pp.~21–23, replace every tree with $≥λ n$ leaves by a star of the same order. Apply #link(<refJM>)[\[JM\]] Theorem 2.1 (p.~3) to these $R$ trees, each a star or having at most $λ n$ leaves, with any ordering of the host vertices. Each star is centered before all its leaves. Centers are distinct by degree. Remove dummy leaves from already embedded few-leaf trees now, before adjusting the stars. The graph $G$ left after taking out the trimmed few-leaf trees has minimum degree $≥0.9n -O(1)$ by #link(<refJM>)[\[JM\]] Theorem 2.1 outside the centers and by the reserved stars at their centers. Order the replacing stars by center. A Case 1 star stands for a tree of maximum degree $≥3n \/4$, and all such trees have $≥λ n$ leaves. For each pair of Case 1 centers whose edge is free in $G$ and not yet reserved, allocate it to the earlier star by exchanging out an edge to a noncenter. There are $n -O(R)$ such choices and no other star uses the new edge.

For precision we give the induction adapting #link(<refJM>)[\[JM\]] Claim 5.3. Keep the later stars in the graph left by the trees already restored. Each of these stars avoids edges to earlier centers among the still pending stars. All vertices in the pending stars have current degree at least $n \/5-ℓ$ after $ℓ$ replacements. These hold initially. For a current star at $v$ use the graph on its vertex set, where $v$ is universal.

- In Case 1 put aside the $m≤R$ future centers among its leaves and remove $m$ direct leaves of the maximum vertex of the tree. This is possible since it has at least twice its degree minus the order plus one direct leaves. Apply #link(<refJM>)[\[JM\]] Lemma 5.1 (p.~19) to the remaining induced host and tree. That lemma requires a universal vertex, minimum degree $≥n '\/10$ and at most $2ε '(n ')^2$ missing edges, with $ε '$ sufficiently small given the tree leaf fraction. It sends labels of host degree $≤0.99n '$ to leaf positions (K1) and places a maximum vertex of degree $≥2n '\/3$ at the designated universal label (K2). Its order $n '≥n -2R$ gives minimum degree at least $n \/5-3R≥n '\/10$. There are $O(R n)$ missing edges, $≥(λ \/2)n '$ tree leaves, and maximum degree $≥3n \/4-R≥2n '\/3$. Thus K2 of that lemma places the maximum at $v$. Restore the $m$ edges to the omitted centers as leaves. No future star is disturbed.

- In Case 2 temporarily remove $floor(n \/10)$ edges at each future center to vertices other than $v$ and the pending centers. This is possible by its reserved star. On the current star's vertex set the future centers present still have degree $≥n -O(R)-n \/10$ by their reservations. Other vertices lose at most $R$ additional edges, so the minimum degree and missing-edge bounds above still hold with $O(R)$ losses. Apply the same lemma. Each future center present is forced to be a leaf by K1. If its incident edge is reserved to its own star, give that star the edge to $v$ instead. This edge was available because of the pending-center order and the unique incident edge just used. These repairs are disjoint. In particular an edge between two future centers cannot be disturbed.

All selected ordinary rows having $≥λ n$ leaves are Case 2 for large $n$. During restoration of such a row on $n '$ labels keep track of the cumulative degree used by earlier ordinary Case 2 rows of this kind. Declare labels of load $≥τ n$ heavy. There are $≤2R \/τ$ of them. In addition to the normal temporary deletions at future centers, force every heavy label present except the current center to be a leaf. For this, at any such nonfuture label still of degree above $0.99n '$ in the induced graph, temporarily delete $⌊0.05n ⌋$ incident edges avoiding the current and future centers and all other heavy labels. This is possible by the degree threshold. Previously lower degrees cannot increase. The current center remains universal. Vertices subject to these extra deletions retain degree above $0.9n '$ and all other losses from extra deletions per label are $O(R \/τ)$. The minimum degree still exceeds $n '\/10$ since the initial margin in that argument is $n \/5-O(R)$. The extra missing edges are $O(n R \/τ)$, permitted by the choice of $R$. #link(<refJM>)[\[JM\]] Lemma 5.1 K1 now gives the desired leaves, with the same repairs of future stars. All temporary deletions are undone after the embedding.

In both applications take a sufficiently small fixed missing-edge parameter for Lemma 5.1 after fixing $λ \/2$, using the preceding diagonal choice. By K1 every nonleaf used in the auxiliary host had degree above $0.99n '>0.98n$. Outside the current Case 1 center, a vertex loses at most one edge or retains degree $≥0.98n -0.75n$. In Case 1 this uses the tree degree sum to bound every other degree by $n \/4$. A restored Case 1 center is absent from all future reservations. Thus the pending-star degree invariant holds, including a current Case 2 center newly added to a reservation. All vertices other than Case 1 centers retain degree $≥0.23n -R -O(1)$. Indeed repairs only add the current Case 2 center to a later reservation. In a Case 2 tree previous Case 1 centers are absent and later ones present are leaves, so no edge between two Case 1 centers is used there. Hence every pair of Case 1 centers is still covered by a genuine few-leaf edge or by a Case 1 tree.

Trim remaining promotions. A Case 2 tree has no edge between Case 1 centers. A promoted Case 1 tree received its dummy leaves at its unique maximum vertex. If fewer than $n \/10$ were added, choose the deletions outside the center set, since at least $n \/2-O(R)$ of its interchangeable direct leaves remain there. If at least $n \/10$ were added, the center has residual degree $≥n \/10$ after trimming. This proves the independence assertion, including when many promoted trees were originally small.

Let $H$ be the unused graph. For fixed $η >0$ let $B$ be the vertices missing at least $η n$ neighbours in $H$, write $b=|B|$, $X=V(H)∖B$ and $N=n -b$.

Thus each label incurs total ordinary rich load $≤τ n+2Δ+R$, allowing one overshoot, one exemption since current centers are distinct, and leaf uses thereafter. This is $o(n)$. For fixed $η >0$ there are $O(R)$ labels missing $≥η n$ edges in the remainder. Their total ordinary loss is $o(n R)$ by the two estimates, and exceptional loss is $≤2k n=o(n R)$. Consequently $b=o(R)$. Take $η→0$ sufficiently slowly along the sequence that $b=o(R)$ persists. Then $n -r≤N$ since $r≥R -k$. We have $X$ of size $N=n -b$ missing $o(n)$ edges per vertex internally, every remaining order $≤N$, and the vertices of $B$ with residual degree below $n \/10$ independent. Every other $B$ vertex has at least $n \/10-b$ neighbours in $X$.

#pagebreak(weak:true)
= 3. Two distributions of degree mass <s3>

Henceforth we work with either partial packing. Write $b=|B|$, $X=V(H)∖B$ and $N=n -b$. The remaining orders are at most $N$, only $o(n)$ rows have been packed and the missing degree inside $X$ is $o(n)$. Call vertices in $B$ of $H$-degree below $γ n$ weak. No two weak vertices are adjacent. Every nonweak vertex in $B$ has at least $γ n -b$ neighbours in $X$.

For each integer $g$ write $F_n (g)$ for the sum of the degrees above $g$ over remaining rows, divided by $n^2$. If $lim_(g→∞) limsup_n F_n (g)=0$, then the sup over the sequence tends to zero as well by treating the finitely many initial terms individually. Choose increasing $g_j$ with $sup_n F_n (g_j)≤2^(-2j -12)$ for $j≥1$. In each instance discard from consideration as good rows those with degree sum above threshold $g_j$ exceeding $2^(-j)n$ for any $j$. At most $sum 2^(-j -12)n < 0.001n$ rows are lost. On the rest the common tail function 2 below $g_1$ and $2^(-j)$ on $[g_j,g_(j+1)$) tends to zero. Call this the diffuse case. We treat it in §§5–7.

Otherwise after passing to a subsequence there are $g→∞$ and a constant $σ >0$ with $F_n (g)≥σ$. Hence there are fixed $α,β >0$ and at least $β n$ remaining rows of orders in $[α n,(1-α)n]$ each having degree sum $≥β n$ at vertices of degree above $g$. Indeed deleting the extreme orders loses at most $(4α+o(1))n^2$ and each row contributes $≤2n$. Choose $α,β$ sufficiently small. These special rows each have $≥β n \/2$ leaves by the identity for the sum of excess degrees above two. We use a vanishing proportion of them to cover all edges at the exceptional host labels. The rest give a many-leaf completion. We treat this concentrated case first.

We use the following consequence of #link(<refL>)[\[L, Definition 1 and Theorem 2, p.~3\]]. On $N$ vertices call a graph of density $p$ quasirandom of order $L_0$ with relative error $ξ$ if every set of $t≤L_0$ vertices has $(1±ξ)p^t N$ common neighbours. At density bounded away from zero and order 11 with error $o(1)$, forests of maximum degree $o(N \/log N)$ and total size in edges at most the host edge count pack if, for some small fixed $μ >0$, the last $⌊μ N ⌋$ forests each have $N -⌊μ N ⌋$ vertices and at least $⌊μ N ⌋$ leaves and the others have $N$ vertices. This is the degeneracy-one case. We will add isolated vertices to attain these orders.

#pagebreak(weak:true)
= 4. Concentrated degree mass <s4>

== The three pools

Take $h≈t n$, $a≈t^3 n$, $A≈sqrt(h n)$, rounded to integers, with $t→0$ sufficiently slowly that the initial maximum missing degree inside $X$ is $o(h)$ and

#formula("", $b + n\/g + Δ log n + log n = o(a (h\/n)^2).$)

In particular $a=o(h)$, $h=o(A)$, $A=o(n)$, $sqrt(a n)=o(h)$. Use disjoint pools of $a,a,A$ special rows respectively. Embed one row completely before starting the next.

+ Assign each residual edge inside $B$ to one endpoint $z$ of degree $≥γ n$, its center. The other endpoint $w$ is its partner. In pool one place $z$ at a position with many direct leaf children. Give these leaves as many outstanding $B$ partners as fit under the rule below. All other neighbours of $z$ are in $X$.

+ In pool two use high-degree positions for vertices $v in B$ having at least $h$ neighbours left. Give them their entire neighbourhood in that row from $X$. The aim is residual degree below $h$ at every such $v$.

+ In pool three assign all remaining $B$-to-$X$ edges to their endpoint $z in X$ as center, with $w in B$ as partner. Use the leaf rule again.

All prescribed incidences use previously unused edges. In pools one and three a center and its partners form a star within the row. Call such an assignment a job. Pool two has just a center and $X$ neighbours. The cost of a job is the entire guest degree of its center. The terms “center” and “partner” in a given pool refer only to jobs, not to other uses of labels.

== Positions and order of exposure

Root each special tree arbitrarily, excluding the root itself as a possible job position. In pools one and three there are nonroot positions of total degree $Ω (n)$ at each of which the number $d$ of leaf children is at least $λ$ times its degree, for a fixed $λ >0$. Indeed ignore the possible root leaf and the at most $Δ$ leaf children of the root. Positions with fewer than $λ$ times their degree in leaf children account for $≤2λ n$ leaves. In pool two use positions of degree $>g$, also with total degree $Ω (n)$. In each case keep a depth class modulo three carrying at least a third of this weight.

Let $u=n$ in the first and third pools and $u=h$ in the second. Fix a constant $κ >0$ sufficiently small for the supplies above and with $κ <10^(-6)γ$. Choose a subset of the retained positions with total degree $W$ in $[κ u,2κ u]$ by accumulating until the lower bound is reached. The overshoot is at most $Δ=o(h)$. Call them candidates. Fix these choices and the processing order in advance. In this row let $P$ be the candidates and #labeltext[all] their neighbours, closed under adding any vertex with at least two neighbours already in $P$. The forest edge count bounds the final size by twice the initial size, hence $≤8κ u$. Every vertex outside has at most one neighbour in $P$.

Process the forest on $P$ by increasing original depth, skipping already placed children. Every candidate has its parent and all its children in $P$. When a candidate gets a job, place its children immediately as specified below. They have no other earlier neighbour, because scheduling is by depth and their only neighbour of smaller depth is this candidate. The only early draws are these children, which are reserved before any vertex in the next layer is processed. No candidate is the child of another candidate, and no candidate's parent can itself be a candidate or the child of one, by the depth class. Thus each distinct candidate parent is embedded by a free uniform $X$ draw. Its already exposed neighbour, if any, lies in $X$, since $B$ occurs only at candidates or at leaves that are partners.

Every ordinary draw on $P$ is uniform among unused $X$ labels allowed by its earlier neighbour, if any, and the cap below. When no job is selected at a candidate it too gets an ordinary draw. Children of a job that are not $B$ partners are assigned to distinct unused $X$ neighbours of the job center, subject to the same cap. After $P$, embed the remaining forest in a parent-first order within each remaining component. Each vertex then has at most two earlier neighbours, both in $X$. It suffices to choose any unused $X$ label satisfying these adjacencies and the cap.

== Costs and available labels

Within a pool of $m$ rows charge each placement in $X$ its entire guest degree. Keep a separate account for pool-three job centers. On all other $X$ placements exclude labels already charged above $sqrt(m n)$ within this pool. At most $2sqrt(m n)$ labels are excluded and the overshoot is $≤Δ$. We bound the pool-three center account separately. In particular the charge already made at a parent covers future incidences even if some children have high degree.

In pools one and three call the $d$ leaf slots full when all $d$ are assigned $B$ partners. Full jobs cost $≤1\/λ$ times the number of partners. Underfilled jobs will be limited to $O(log n)$ per center. This gives cost $O(b+Δ log n)$ per center, since both pools have at most $b$ partners per center. In particular each nonweak center of pool one retains $≥γ n -o(n)$ $X$ neighbours throughout that pool. The total costs of all jobs in the three pools respectively are at most

#formula("8", $O(b^2+b Δ log n), quad b n, quad O(b h+n Δ log n).$)

In the middle bound every incidence is a distinct edge touching $B$. In the last bound we have used the success of pool two. All estimates hold through each partial run satisfying the underfill limits. In particular the third-pool center account is $o(n)$ at each $X$ label.

Thus the graph on $X$ always misses $o(n)$ edges per vertex, including the charges of preceding pools, and free positions after $P$ have the fixed order slack $α n -o(n)$. For pool one the at most $8κ n$ used positions on $P$ and the $o(n)$ excluded labels leave ample $X$ neighbours for immediate children. For pool two the corresponding bounds are $8κ h$ and $o(h)$, and any center with $≥h$ remaining neighbours has room even after allowing for the parent edge and $Δ$ children. For pool three the $X$ host is nearly complete. These facts hold for any choices made subject to the rules. Formally abort before executing a job that would cross an underfill limit, so no probability estimate relies on future success.

== The leaf rule

Within each of pools one and three let $m$ be its row count. For every center $z$ and row there is an independent Bernoulli mark of probability

#formula("", $p = (C log n)/m,$)

with a fixed sufficiently large $C$. Reveal it only at the first actual underfill opportunity for $z$ in this row. At each candidate scan centers in a fixed order until one accepts. Require that $z$ be unused in this row, its edge to the already placed parent be available, and that at least one outstanding partner be unused in the row. If at least $d$ such partners are available, accept at once and use $d$ of them, without consulting the mark. If fewer are available, accept exactly on a positive mark and use #labeltext[all] those partners. After a negative mark pass over further underfill opportunities for $z$ in this row. A positive mark commits the job immediately. Additional $X$ positions always fit by the preceding bounds.

With probability tending to one each center has $≤2C log n$ positive marks over the pool by the binomial tail and a union bound. This supplies the underfill limit used above. There is a second useful bound. For each fixed job edge $z w$ consider only fresh mark queries at $z$ while $z w$ is outstanding and $w$ is still unused in the current row. Whether the next query qualifies is known before the reveal. On a run without abort every success at such a query serves $z w$. For any fixed $q >0$ the probability of at least $q m$ such queries and no success among the first $⌈q m ⌉$ is at most

#formula("", $(1-p)^ceil(q m) ≤ n^(-q C).$)

Indeed the successive qualifying trials have fresh coins, with the possibility that the next query is never reached. This remains valid on abort by considering only queries actually made. We choose $q$ below and $C$ with $q C >5$. The bound then holds simultaneously for every surviving edge in the sense that none has this many qualifying queries, with high probability. This is where we avoid a possible factor $log n$ in the number of blocked rows when the set of wanted partners shrinks.

In pool two no marks are needed. Use the first unused $B$ label of remaining degree at least $h$ with its parent edge available. If there is none, make an ordinary draw.

== Finding enough opportunities

Here are the exposure estimates. All probabilities concern the process before abort. Center a martingale difference only when its draw is reached, and set later differences to zero. We use the estimates on runs without abort. Each pool may start from any successful preceding history with the stated bounds.

For a fixed potential center $z$ (only nonweak $B$ vertices in pool one) count the weight of candidates whose parent image is an available $X$ neighbour of $z$ #labeltext[immediately before drawing the parent]. Weight means guest degree. For each distinct parent one indicator contributes the sum of the weights of its candidate children. The sum of squared ranges over $m$ rows is at most $4m κ^2 u^2$. The conditional success probability at each such draw is at least $γ \/2$ in pools one and three, and at least $h \/(2n)$ in pool two as long as the label has residual degree $≥h$. Indeed the ordinary draw excludes positions already in P's image, capped labels and nonneighbours of at most one earlier $X$ label. In the second pool each of these exclusions is $≤8κ h$ or $o(h)$, #labeltext[provided the missing degree on $X$ is $o(h)$]. We may and do choose $t$ tending to zero sufficiently slowly also for the starting missing degree to be $o(h)$. The first two pools add at most $O(sqrt(a n)+Δ)=o(h)$ missing edges per label. In the third pool use the neighbourhood before that draw even if $z$ has already appeared in the row and the draw itself could consume the edge. Such rows will be discarded.

By Azuma with these ranges, simultaneously for all centers the total weights are at least

#formula("9", $(γ κ m n)/5 " in pools one and three," quad (κ a h^2)/(4n) " in pool two"$)

in the latter case for any label still of degree $≥h$ at the end. For that estimate one may stop counting when degree drops below $h$. The tails are $exp(-Ω (m))$ or $exp(-Ω (a (h \/n)^2))$, respectively. A draw with many candidate children is counted only once with their combined weight.

For a fixed $z in X$ in pool three, its ordinary appearances on $P$, including children of jobs other than partner leaves, must also be controlled. Use uniform draws among allowed $X$ labels for all these children in pool three. The conditional probability of choosing $z$ at any such draw is at most $2\/n$ by near completeness and the size of $P$. The chance per row of any such appearance is at most $16κ$, by summing conditional probabilities. Hence with high probability each $z$ has at most $32κ A$ such rows by stopped Azuma. Its use after $P$ is immaterial.

Suppose some pool-one edge $z w$ survives. Remove from (9) all rows where $z$ or $w$ was used. There are at most $2b$, since each use in $B$ costs a distinct $B$ edge in this pool. In pool three, for a surviving edge remove rows using $z$ on $P$ or $w$ in $B$. There are at most $32κ A+b+h$ by the preceding bound, since each $z$ job uses a distinct partner and $w$ starts the pool with degree below $h$. In either case discard also the weight of every candidate taking any job, bounded in (8) by $o(m n)$. The removed rows each cost at most $2κ n$. Thus at least $γ κ m n \/10$ weight remains for large $n$, in at least $γ m \/20$ rows. At any such candidate the edge from $z$ to the parent is still available because $z$ has not appeared on $P$ in the row. The partner $w$ is free. The candidate took no job, so the scan must have queried $z$ for an underfill either here or earlier in that row. This is a qualifying query for $z w$. Taking $q=γ \/25$ gives the contradiction to the query estimate.

In pool two, if $v$ ends with degree $≥h$, remove all rows using $v$. There are at most $n \/g$ since each use consumed $>g$ edges. These rows cost $≤2κ h n \/g$. All jobs combined cost $≤b n$. Both are $o(a h^2 \/n)$ by the scale conditions. Some positive weight in (9) remains, at a candidate taking no job even though $v$ was available with unused parent edge. This contradicts the scan. Thus all three pools succeed with positive probability.

== Completion

The leftover edges lie in $X$ with missing degree $o(n)$ per label. At least $β n -o(n)$ untouched special rows of order $≤(1-α)n$ have $≥β n \/2$ leaves each. Apply the many-leaf theorem in §3, with degeneracy one, density floor $0.5$ and $μ=min(α,β)\/10$. Put $⌊μ N ⌋$ of those rows last and pad them to $N -⌊μ N ⌋$ with isolates. Pad all other remaining rows to $N$, possible by prepacking. The host meets the order-11 quasirandomness condition, maximum degree is $o(N \/log N)$ in the guests and edge counts agree. The resulting packing completes a decomposition. This contradicts the assumed sequence.

= 5. Diffuse degree mass and prescribed positions <s5>

Return to the diffuse case of §3, resetting the auxiliary parameters. Good rows have a common degree-tail bound. For each integer $t$ the degree sum on vertices of degree above $t$ is at most $θ (t)n$, with $θ (t)→0$. In particular any $o(n)$ vertices of one good row have total degree $o(n)$, uniformly. Indeed for fixed $t$ the sum over a set $Z$ is at most $t|Z|$ plus the tail bound. This also implies that for each fixed radius and each fixed positive fraction, a sufficiently large constant degree threshold leaves fewer than that fraction of $n$ vertices within that radius of vertices above threshold. Start with at most $2n$ divided by the threshold, and iterate the bound on the size of a closed neighbourhood. All constants here are uniform over good rows.

Use good ordinary trees of orders in $[0.1n,0.8n]$, called medium rows. At least $0.698n$ such rows remain for large $n$. Take

#formula("", $h = ceil(n ((b+1)\/n)^(1/4)).$)

Then $h=o(n)$, $h^2≫(b+1)n$ (ratio tending to infinity), and $h≥n^(3\/4)$. We will pack $O(h+b)$ medium rows immediately, and use $floor(0.55n)$ further medium rows for the main assignments. All estimates in this section allow constants depending on the fixed tail bound.

== Available positions

Every medium tree has linearly many internal vertices. The total incident degree on them is at least its order minus two, and the uniform tail property bounds the part at large degrees. Internal vertices induce a tree, so there are also linearly many adjacent pairs of internal vertices. There is an absolute small constant $κ >0$ such that each medium tree has $≥κ n$ leaves or $≥κ n$ degree-two vertices having two internal neighbours. Indeed the number of branching vertices is at most the number of leaves and each leaf spoils at most one degree-two vertex.

Fix a constant $M≥10^7$ sufficiently large that each of these linear supplies when needed retains a positive linear supply with every vertex within distance four of the pattern having degree $≤M$. This follows from the radius observation above, using radius six around high vertices to exclude unsuitable roots of patterns. For internal edges one may instead remove all edges incident to this small excluded set, whose total degree is small by the tail bound. We can greedily use $o(n)$ patterns per row at mutual distance at least five since excluding each bounded ball costs $O_M (1)$ eligible positions (start with radius ten if needed). We may also avoid the radius-five neighbourhood of two preselected leaves, which has size $o(n)$ by the same tail property. Some degree $d_s$ in $[2,M]$ occurs at a linear number of these internal positions in each medium row $s$.

== Packing the auxiliary rows immediately

We explain how to cover the edges inside $B$, then the small remaining degrees into $X$ and all remainders from division into groups. In a row, prescribe separated connected patterns to distinct vertices of $B$, mapping every other neighbour of a pattern injectively to $X$ along unused edges. We prescribe exactly the edges incident to $B$ in that row. Each ordinary pattern has bounded degree throughout its neighbourhood. Distinct patterns are at distance $≥5$. Two outside neighbours of one pattern cannot be adjacent or have a common outside neighbour in a tree. Thus the fixed $X$ positions are independent and each still free position has at most one fixed $X$ neighbour.

For edges between nonweak vertices of $B$ use greedy edge colouring into at most $2b$ matchings, one row per matching. Place matched endpoints at adjacent internal positions. For weak-to-nonweak edges choose the pattern type supplied by linearly many rows in the leaf versus degree-two dichotomy. With many leaves use matchings, putting the weak vertex at a leaf and its partner at its parent. Otherwise pair edges at each weak vertex and place each triple at a degree-two vertex with both neighbours internal, putting the weak vertex in the middle. Colour the triples greedily with $≤3b+1$ colours so they are disjoint on $B$ in each row. Put aside at most one leftover edge per weak vertex. Weak vertices in these patterns need no other incidences. Every nonweak vertex has ample unused neighbours in $X$ for the remaining positions, since only $O_M (b)$ incidences there have been spent per vertex, and each row needs only $O_M (b)$ distinct labels.

There is one special rule for leftover single edges. Group them by their common partner $z$ (the nonweak endpoint here, an $X$ endpoint later). Use dedicated fresh rows. In each choose an endpoint of the subtree of internal vertices. Its degree $q$ has $q -1$ direct leaves. Map it to $z$, putting as many as possible of the outstanding single edges there using distinct $B$ leaves. At most one row per $z$ underfills the $q -1$ slots at its last use. Thus $t$ single edges at $z$ cost at most $2t+max q$ incidences at $z$, even if every available leaf has a high-degree parent. The cost is $o(n)$ since the total number of single edges is $O_M (b)$ and all ordinary degrees are $o(n)$. If $z$ lies in $B$ choose its required $X$ neighbours freely from its $≥γ n -o(n)$ remaining options, counting these choices under the free load cap below. This includes the single internal neighbour, which may itself have unbounded degree. Only $o(n)$ choices are needed in one such row. If $z$ lies in $X$ it is the only fixed $X$ position and its other neighbours can be placed in $X$. This rule uses at most one row per single edge.

After the $B$-internal work, for every $v in B$ with fewer than $h$ remaining neighbours in $X$, handle all those edges immediately. Use $O_M (h+b)$ fresh rows. Choose $d_s$ as above for each such row. While $v$ has at least $M$ neighbours left, take $M$ of them, choose a row $s$ not yet used at $v$ or at any of these $M$ labels, and group $d_s$ of the edges at $v$ in row $s$. There are at most $h+M b$ excluded rows since an $X$ label has at most $b$ edges to $B$. Use more than $h+M b$ rows in this pool. Realize the grouped stars at the separated internal positions and treat the $<M$ leftover edges per vertex by the single-edge rule.

For all other $v$, with $≥h$ edges to $X$, fix the $floor(0.55n)$ main rows. For each $v$ separately assign groups of $d_s$ edges to distinct rows $s$, taking successive rows until fewer than $M$ edges remain. The available sizes sum to more than $n$. For now assign only counts and choose the few leftover edges arbitrarily. Handle those leftovers immediately by the same single-edge rule. Write $Y_v$ for the remaining neighbours and $m_v=|Y_v|≥h -M$. In a main row each group is realized by one suitable internal position destined for $v$, whose neighbours are the $d_s$ slots for this group. Use separated patterns avoiding the protected leaves. Which label in $Y_v$ occupies which slot is still open. The auxiliary rows only use their prescribed edges at $B$, so the $Y_v$ are unaffected. The two protected leaves mentioned here can be chosen in every main tree before selecting the separated positions. Their purpose in §6 is to allow a final parity correction.

Here are details ensuring the immediate embeddings on $X$ can all be made. After the prescriptions embed the free forest in parent-first order, so each choice has at most two already placed neighbours, including at most one fixed $X$ neighbour. It suffices to avoid labels already used, nonneighbours in the residual on $X$ and labels at high cumulative load. If the number of auxiliary rows is $a$, count at each $X$ label the sum of guest degrees placed there by free choices. Exclude labels already above $sqrt((a+1)n)$. There are $o(n)$ such labels by total degree, and the overshoot is $o(n)$. The fixed $X$ positions at bounded patterns cost $O_M (b)$ per label, since each is paid by a distinct edge to $B$. The single-edge rule costs $o(n)$ per label as just proved. Thus along the process the missing degree inside $X$ is $o(n)$. Each row uses $≤0.8n$ positions, so every choice has room for large $n$. Internal-$B$ work with nonweak partners uses $o(n)$ incidences per such partner before the divisions into $X$ groups. This verifies every required availability bound.

== The remaining problem

Let $H_0$ be the residual on $X$ after auxiliary rows. All remaining edges touching $B$ are the $v Y_v$ edges. In each main row delete the vertices destined for $B$ to form a forest $F_s$. Their neighbouring slots $S_s$ form an independent set of size $≤M b$, with degrees bounded by $M$ throughout distance two in the forest. For other remaining rows use the full tree. The sum of forest edge counts equals $e(H_0)$, all orders are $≤N$, and all maximum degrees are $o(N \/log N)$. Each label in $X$ belongs to at most $b$ of the sets $Y_v$. If we can pack these forests and biject the slots of each $v$ to $Y_v$ by their images, restoring the deleted vertices completes the decomposition.

#pagebreak(weak:true)
= 6. Packing and editing the forests <s6>

We use the forest estimates in Appendix I. Their local equation numbers are (1)–(7). The other external completion result needed here is the implication from Stage A to a complete packing in #link(<refA>)[\[A, §6.4, pp.~32–43\]]. We give the exact interface because we shall change the maps after the random step.

For #link(<refA>)[\[A\]] we use host order $N$. Quasirandomness of order $L$ with error $ξ$ means that each set of $t≤L$ vertices has $(1±ξ)p^t N$ common neighbours, where $p$ is host edge density (#link(<refA>)[\[A\]] Definition 4, p.~5). $H_0$ has missing degree $o(N)$ and hence this property for every fixed $L$ and $ξ >0$ eventually. Its edge count is $≥0.4N^2$.

For the bare-path case we record the exact inputs. In #link(<refA>)[\[A\]] Definition 9 (p.~6), take $D_0≥M$, $d=0.3$, and a small fixed $δ≤0.001$. Use disjoint index sets $J$ and $K$ of nonspanning graphs of order $≤(1-δ)N$. We require $δ N≤|J|≤N$, and every member of $J$ must supply $δ N$ vertex-disjoint bare paths of length 11. In $K$ reserve one or two independent leaves per guest $("OddVerts", D_("odd")=1)$, totaling $ceil((1+δ)N)$. Graphs outside $J$ and $K$ may be spanning. The families below have total edge count exactly $e(H_0)$, are forests and obey the maximum-degree requirement for all large $N$. Use the rounding of #link(<refA>)[\[A\]] §6.1 pp.~28–30, in particular decreasing $δ$ by less than $1\/N$ if needed for integrality. In §6.2 reduce $J$ and its paths to $λ N$ each, padding retained $K$ and $J$ guests to $(1-δ)N$, all others to $N$. The odd-vertex count is already within the unnumbered bounds after (6). In particular surplus $J$ guests pass outside the reserved sets. Inside $J$ use the choices and omissions of #link(<refA>)[\[A\]] §6.3, (7)–(13). A different $λ$ is used here than in #link(<refJM>)[\[JM\]].

More explicitly, in the retained $J$ take classes $J_0,J_1,J_2$ of sizes $σ_0 N$, $σ_1 N$, $(λ -σ_0 -σ_1)N$. Mark $λ N$ disjoint length-11 paths per $J_0$ guest, $σ_1 N$ per $J_1$ guest and the central length-7 subpaths of $λ N$ disjoint length-11 paths per $J_2$ guest. Delete their internal vertices, keeping the two endpoints of each marked path as anchors. This is #link(<refA>)[\[A, §6.3, pp.~31–32\]]. In $K$ delete just the reserved leaves. Choose all parameters by #link(<refA>)[\[A, (4), pp.~28–30\]], with the indicated rounding intervals. In particular $D≥D_0$. As in #link(<refA>)[\[A, p.~4\]], bare paths are induced paths whose vertices, including both endpoints, all have degree two in the guest.

#labeltext[Continuation criterion.] We spell out the specialization of #link(<refA>)[\[A, Lemma 30, pp.~34–35\]] needed as input to #link(<refA>)[\[A, Lemmas 31 and 33\]]. Write $U_s$ for the partial image, $H_A$ for the unused graph, and $d_A$ for its density. Write $r_i$ for the number of marked paths in each member of $J_i$, so $(r_0,r_1,r_2)=N(λ,σ_1,λ)$. The omitted fractions $q_i=1-|U_s|\/N$ for $s in J_i$ are $δ+10λ$, $δ+10σ_1$, $δ+6λ$, respectively. Use relative tolerance $γ_A$ for (ii), (iii) and (vi), and $γ_A \/2$ for (vii) and (viii).

- (A.i) The maps pack exactly the indicated partial guests.

- (A.ii) For any set $S$ of at most $2D$ labels and any $T ⊆J∪K$ of size at most $D$, the common neighbourhood of $S$ in $H_A$ outside all $U_s$ for $s in T$ has size within tolerance of $N d_A^(|S|) product_(s in T)(1-|U_s|\/N)$.

- (A.iii) For disjoint $S_1,S_2$ with sizes at most $D$, the number of $s in J_i$ such that $U_s$ avoids $S_1$ and contains $S_2$ is within tolerance of $|J_i| q_i^(|S_1|) (1-q_i)^(|S_2|)$.

- (A.iv) Each label is used at most $20c N \/log N$ times as the image of a reserved leaf's parent in $K$, counting multiplicity. Here $c$ is the fixed degree parameter of #link(<refA>)[\[A\]].

- (A.v) For each label $v$, count the reserved leaves of guests $s in K$ with $v$ outside $U_s$ whose parent images are adjacent to $v$ in $H_A$. Require at least $4^(-200Z)N$, where $Z=D^2 d_A^(-D) δ^(-1)$.

- (A.vi) For $s in J_i$ and $v$ outside $U_s$, the number of marked endpoint images adjacent to $v$ in $H_A$ is within tolerance of $2r_i d_A$.

- (A.vii)–(A.viii) For each $v$ the number of $s in J_i$ with $v$ a marked endpoint image and $j$ other specified distinct labels outside $U_s$ is within tolerance of $|J_i|(2r_i \/N)q_i^j$. Require this for $j=0,1$, and for $j=2$ when $i=0$.

- (A.ix) Each pair of distinct labels is the pair of endpoint images of at most $N^(0.3)$ marked paths over all of $J$.

Stage A, Lemma 30 pp.~34–35, packs everything except the reserved leaves of $K$ and parts of the bare paths of $J$. We produce the required maps by the forest argument in Appendix I. First pack the at most $2N$ guests outside $K∪J$ leaving arbitrarily accurate fixed quasirandomness, using the spanning construction there. Next run random greedy embedding on the partial $K$ and $J$ guests, main rows first. We may fix any ordering with left degree $≤2$. Use order $L≥4D+3$. All intermediate densities are at least $d_A$, bounded below by a positive constant by #link(<refA>)[\[A\]] §6.4, p.~35, (14)–(15). For sufficiently small initial error the estimates hold simultaneously with probability tending to one, except for the squared parent load where positive probability suffices. All conditional estimates start at a good preceding history and stop at the first failed embedding or failed intermediate estimate. The random maps include §6.2 padding but no extra temporary isolates.

In particular every specified guest vertex maps to each given label with probability at most $2\/N$ by (4) of the appendix. By (7) with cuts, in the final leftover there are $Ω (N)$ common neighbours of every set of $≤M$ labels outside each individual $K$ image. This uses the $δ N$ unused labels per guest and the positive density floor. These options also exist just after the main rows. In the many-leaf case we use these same conclusions directly on the main rows with no other guests in the random process.

== The two bulk families

Take $τ=10^(-5)$. All rows still present in $[0.81n,0.9n]$ are untouched. There are $(0.09-o(1))n$ such rows.

#labeltext[Many leaves.] Suppose $≥0.02n$ of these rows have $≥τ n$ leaves each. Pack just the main forests by random greedy embedding, without padding or reserving any leaves. Use Appendix I with $L≥max(11,M,4)$. Their orders are $≤0.8n$ and the remaining orders above $0.8n$ alone contribute $(0.18-o(1))n^2$ edges. Thus density stays above $0.19$. The resulting host has quasirandomness error $o(1)$ by (7), still true after the edits below because the symmetric difference has maximum degree $o(N)$.

Use #link(<refL>)[\[L, Definition 1 and Theorem 2, p.~3\]] with degeneracy 1, $μ=τ \/100$, density floor $0.1$ and order 11. Choose $⌊μ N ⌋$ rich guests from the untouched interval, put them last and pad them with isolates to $N -⌊μ N ⌋$. Each already has $≥⌊μ N ⌋$ leaves. Pad the others to $N$. The maximum degrees are $o(N \/log N)$, and the exact residual budget meets the edge hypothesis. This is also the setting of #link(<refA>)[\[A\]] Theorem 5.

#labeltext[Many bare paths.] Otherwise at least $0.06n$ untouched rows in that interval have fewer than $τ n$ leaves. In each, at most twice the leaf count consists of vertices of degree other than two, with degree sum at most four times the leaf count. Their removal leaves at most $1+4τ n$ paths. Partitioning into sets of twelve consecutive vertices provides $≥0.05n$ disjoint bare paths of length 11. Choose $δ N$ of these rows as $J$. For $K$ use $0.68n$ good remaining medium rows (rounded down), including all main rows, protecting two leaves per row as possible odd vertices before choosing the special positions. Choose one or two of them to meet the total. Keep the main positions at distance $≥5$ from protected leaves. The remaining $K$ members after the main prefix account for at least $(0.13-o(1))n$ rows of $≥0.1n -O(1)$ edges each even after leaf withholding. Thus the density during the main rows again exceeds $0.01$. Use all remaining actual guests, with the normalization above, and run Stage A with error $γ_A \/2$ where subsequent stages use $γ_A$. This is permitted by #link(<refA>)[\[A\]] (4) and the constant choices on p.~30, taking the final $c,ξ$ sufficiently small for both choices.

== Choosing the targets after Stage A

During each main row we want to avoid assigning a slot to a label occupied by a vertex of degree $>M$ in the partial guest. Place those high vertices first, with the following adjustment. Close their set under adjoining vertices having at least two neighbours already present. Since a forest on a nonempty set has fewer edges than vertices, each addition contributing at least two edges, the closure has at most twice the initial size, thus at most $4N \/M$. Order the closure with left degree $≤1$ and then its complement with left degree $≤1$ internally. Every outside vertex has at most one neighbour in the closure. This is an allowed left-degree-two ordering, fixed before the random run.

For each $v$ with assignments, form a bipartite graph between its $m_v$ slots and $Y_v$. Forbid a slot in row $s$ to take $y$ if $y$ is occupied by a high vertex in $s$, or is an image of the parent of a protected leaf of that row. In the many-leaf application there are no protected parents. We claim that with probability tending to one these exclusions remove fewer than $m_v \/10$ options at each vertex of this bipartite graph, simultaneously for all $v$.

- For a fixed row and $Y_v$, each draw of a high vertex is uniform on a set of size $≥0.004N$ because there is at most one earlier neighbour, the starting density is $≥0.01$, the host relative error is $≤0.1$ and at most $4N \/M$ labels are used. Its conditional probability of hitting $Y_v$ is at most $250m_v \/N$. There are at most $2N \/M$ such draws. The probability of $≥m_v \/20$ hits is exponentially small in $m_v$ by the binomial upper tail for conditionally bounded indicators (or sum over specified successful draws). The two protected parents cost at most two more.

- At a given label and row, appendix (4) bounds the probability of a high occupant or protected parent by $(2\/N)(2N \/M+2)$. There are at most $m_v$ relevant rows and each accounts for $≤M$ slots. For the high occupants we need a weighted estimate. If $w_s$ is the slot count in row $s$ then $sum w_s=m_v$, so the sum of conditional expected excluded weights is $≤(4\/M+4\/N)m_v$. Stopped Azuma with increments $≤M$ gives an exponentially small upper tail at $m_v \/10$. The union bounds hold since $m_v≥h -M$.

In addition, for each fixed host label the number of main rows placing a vertex within distance two of $S_s$ there is $o(n)$, simultaneously for all labels. The relevant sets have $O_M (b)$ vertices each. Use appendix (4), a stopped martingale deviation $n^(2\/3)$ and a union bound. In the bare-path case let $l(x)$ count protected parent images at $x$ across $K$, counting a shared parent once per reserved leaf. We can ensure $sum l(x)^2=O(n)$. Within-guest ordered pairs contribute $O(n)$. Across guests the probability of a coincidence is $O(1\/N)$ by conditioning on the earlier placement and using appendix (4) in the stopped process. Markov gives this bound with probability bounded away from zero, which suffices in conjunction with the high probability events.

Fix a successful realization of these events and the source estimates. Assign $v$ in any order. From its bipartite graph also delete pairs that would repeat a target within a main row from an earlier assignment. Each slot loses at most $M b$ options, and each label at most $M b$ slots, since it occurs in at most $b$ of the $Y_v$ and each row contributes at most $M$ slots to the current $v$. As $b=o(h)$, both sides now have minimum degree $≥0.8m_v$. Hall gives a perfect matching. We choose a uniform such matching conditionally on the past.

The following extra bound is needed because a displaced occupant can have a neighbour of large degree. For any $t≤m_v \/4$ specified distinct matched pairs, the probability all occur is at most $(4\/m_v)^t$. Incompatible pairs give zero. After fixing fewer than $t$ pairs, the remaining graph has order $m '$ per side and minimum degree $≥0.8m_v -(m_v -m ')$. For a matching using the next required pair there are $≥0.6m_v -(m_v -m ')-1$ other matching edges with which it can exchange partners. Each resulting matching has at most one inverse switch using the required pair. This proves the conditional bound, and hence the product bound.

Fix a host vertex $x$. Count matched pairs $("slot",y)$ such that an old embedded edge $x y$ occurs in that $"slot" 's$ row. There are at most $M N b$ candidate events since each $x y$ occurs in at most one row of the original packing and that row has at most $M b$ slots. For $t=floor(h \/10)$, the probability of $≥t$ events is at most

#formula("", $binom(M N b,t) (8\/h)^t ≤ ((8 exp(1) M N b)/(t h))^t.$)

Indeed for each specified list the conditional bounds multiply across $v$ by iterated expectation, regardless of the earlier exclusions. This is $o(1\/N)$ since $h^2 \/(N b)$ tends to infinity when $b >0$. For $b=0$ there is nothing to choose. We can thus fix the assignments so only $o(N)$ such old edges touch any one $x$.

== Local changes and completion

For each main guest unembed $S_s$, its neighbours and the old occupants of its assigned targets. Map $S_s$ to those targets. It is independent and all its neighbours are being reinserted. Every displaced vertex has degree $≤M$. The deleted old edges have maximum total incidence $o(N)$ per label, for three reasons.

+ For edges at the slots or their neighbours, the other endpoints are within distance two of $S_s$. All such vertices have degree $≤M$ and each label appears there in $o(N)$ rows.

+ A label used as a target occurs in at most $b$ rows, displacing occupants of degree $≤M$.

+ At the other endpoints of displaced occupants' edges use the matched-pair estimate above. This counts edges and does not assume a bound on the degree of a stationary neighbour.

Reinsert the remaining displaced vertices greedily into the leftover graph, using only previously unused edges to already placed neighbours. Avoid the entire old image of this guest, its targets and its new placements. By (A.ii) there were $Ω (N)$ choices outside the old image for each possible set of at most $M$ prescribed neighbours. There are $O_M (b)$ further exclusions per guest. Cap uses of a label for fresh insertions at $ceil(sqrt((b+1)n))$. This excludes $o(N)$ labels since there are $O_M ((b+1)n)$ insertions altogether. The new edges at any stationary image are bounded by the number deleted there, at any target by $M b$ in this role, and at fresh positions by $M$ times the cap. Thus only $o(N)$ options at each neighbour have been spent, proving that the greedy steps succeed. Return the deleted edges to the residual after the edits. The residual density is unchanged, its symmetric difference has maximum degree $o(N)$, and every label changes membership in only $o(N)$ guest images. For the last fact, removals at the slots or their neighbours are covered by the distance-two estimate even for isolated slots. Other removals occur at targets, and insertions obey the caps.

In the many-leaf case the resulting residual meets the many-leaf theorem above. Pack all remaining guests there. In the bare-path case the edited partial embedding still satisfies #link(<refA>)[\[A\]] Lemma 30 with error $γ_A$. We check every item.

- (A.i) has unchanged guest graphs and edge count. (A.ii) changes by $o(N)$ on every bounded intersection since both the neighbourhoods and individual images change by $o(N)$. The main terms are $Ω (N)$.

- (A.iii) and (A.vii)–(A.ix) are unchanged because $J$ images were fixed. For (A.vi), the marked endpoints within a single $J$ guest are distinct, so the count changes by $o(N)$ at each label. Its main term is $Ω (N)$.

- The parent images of reserved $K$ leaves are fixed because the slots were far away and we expressly forbade these images as targets. Thus (A.iv) is unchanged. For (A.v) at $v$, changed membership costs at most two incidences per affected $K$ guest. Changes to the residual neighbourhood cost at most $sum_(x in Z_v)l(x)$, where $|Z_v|=o(N)$ is the size of the changed neighbourhood. This is $o(N)$ by the squared-sum bound. Section 7 supplies the needed strict margin. In fact the distinct labels counted there lose at most $|Z_v|$ from changed edges and at most two per changed $K$ membership, independently confirming stability without the squared-load estimate.

#link(<refA>)[\[A\]] Lemma 31 (p.~36) takes partial embeddings satisfying Lemma 30 as input. Its proof in #link(<refA>)[\[A, §9\]] chooses new orientations and matchings on this input without a distributional hypothesis on the maps. Stages B–G extend these maps as in #link(<refA>)[\[A, §6.4, p.~43, conclusion of Theorem 10\]], via Lemmas 31, 33, 34, 36, 37 and 38. No omitted $K$ leaf can invalidate an assigned neighbour image. Discard padding and restore the deleted $B$ vertices and their incident edges by the bijections. This covers every remaining edge and contradicts the assumed counterexamples.

For clarity about this use of the continuation, Lemma 31 chooses the parity correction afresh from the edited residual. Its output and the Stage A maps are exactly the inputs to Lemma 33 #link(<refA>)[\[A, pp.~38–39\]]. In odd order the images used in Definition 32 on the reduced host are restricted to its vertices, retaining the full maps for the packing. This changes each size by at most one and leaves the surviving anchors and pair indices unchanged. From the resulting setup use the subsequent lemmas as in #link(<refA>)[\[A, §6.4\]]. We use these continuation results as external inputs.

= 7. Verification of the Stage A conditions <s7>

Use the prescribed normalization in §6. Here $m$ denotes the order of the current partial guest, $p$ the density immediately before it is placed, $ξ_0$ the initial normalized error and $t$ the vanishing error parameter of Appendix I. The nonspanning phase has a fixed positive density floor $d_A$ bounded away from zero over the rounding intervals. The initial error can be arbitrarily small by the preceding construction. All $O(ξ_0+t)$ errors can thus be made small compared with the fixed tolerances and all positive constant main terms of #link(<refA>)[\[A\]] Lemma 30. For the many-leaf application only (1)–(7) are required, starting directly with the main guests.

- (A.i),(A.ii) follow from the process and (7) with cuts. For (A.iii) use inclusion-exclusion on $S_2$ in (3) with $S_1$ always avoided. This gives $(1-m \/N)^(|S_1|) (m \/N)^(|S_2|)$ up to $O(ξ_0+t)$, since at most $2^D$ terms occur. Sum the indicators over each class by stopped Azuma with deviation $N^(2\/3)$. The omitted fractions in $J_0,J_1,J_2$ are $δ+10λ$, $δ+10σ_1$, $δ+6λ$ by #link(<refA>)[\[A\]] p.~78.

- (A.iv) follows from the squared parent load in §6, since the maximum is then $O(sqrt(N))=o(N \/log N)$, and (A.v) follows from the distinct-label calculation below.

- For (A.vi) fix $v$ and a $J$ guest. At each marked endpoint draw while $v$ is still unused before the draw, adjacency to $v$ has probability $p ±O(ξ_0+t)$ by (1) for common neighbourhoods. As above stop on use of $v$. Azuma gives count $p$ times the number of marked endpoints up to $O((ξ_0+t)N)+O(N^(2\/3))$ simultaneously for all $v$ unused at guest end. No edge at $v$ is deleted in that step. Start (7) with the marked images then fixed and $S={v }$ to replace $p$ by $d_A$.

- For (A.vii),(A.viii) sum (4) over the $2|"SpecPaths"|$ distinct marked positions in one guest, with $k=0,1,2$ respectively. The events are disjoint for a prescribed image. Thus the probability is the marked fraction times the kth power of the omitted fraction, within relative $O(ξ_0+t)$. Stopped Azuma over each class again gives error at most $N^(2\/3)$. Each class and marked set has linear size. For (A.ix) any ordered pair of specified distinct positions has two given images with probability $O(N^(-2))$ by the candidate bound and negligible failure probability. At most $2N$ ordered choices per guest give $O(1\/N)$. A union bound over lists of $⌈N^(0.3)⌉$ successful guests, multiplying conditional bounds, suffices even after summing over all label pairs.

All single-guest failures have superpolynomially small probability at good starts. Cross-guest martingale bounds use increments zero after stopping and the estimates are read on the event of no stop.

== A strict margin for parity correction

Only the bare-path application needs (A.v) after edits. Before editing, for each $v$ track the number $W_s$ of #labeltext[distinct] labels $u$ for which $v u$ remains in the leftover after step $s$ and $u$ is the image of a reserved parent in at least one already packed $K$ guest whose image avoids $v$. In (A.v) each such label contributes at least one. The steps here are the nonspanning $K$ and $J$ steps only. Write $I_s$ for the indicator that step $s$ is in $K$.

At any good history and a $K$ step use one predetermined reserved parent. By appendix (4), summing over the current neighbours of $v$, the probability that its image is adjacent to $v$ and the guest avoids $v$ is $≥δ d_A \/4$. Indeed the unoccupied fraction is at least $δ$ and the current degree at least $d_A N \/2$. The edge to $v$ survives on this event. By appendix (4) the cost of a repeated label is $≤2W_(s -1)\/N$. By appendix (6) each previously counted edge is lost with probability $≤4\/(d_A N)$, using that all step graphs are forests with at most $N$ edges. Set $a=1-(2+4\/d_A)\/N$. Thus, given the past,

#formula("", $bb(E)[W_s] ≥ a W_(s-1) + I_s δ d_A \/4 - o(1).$)

We may freeze on a failed embedding, costing $O(N)$ times the failure probability $N^(-ω (1))$ in this estimate. Conditional absolute first moments of increments are $≤2+4\/d_A+o(1)$, and absolute increments are $≤2+Δ^(∗)$, where $Δ^(∗)$ is the maximum ordinary degree. This last bound uses distinct labels, since each loss requires a different edge at $v$. The conditional second moments are therefore $O(1+Δ^(∗))$.

Let $s^(∗)≤3N \/2$ be the final step. Take the centered differences, multiplied by $a^(s^(∗)-s)$, and set differences after stopping equal to zero. For a fixed sufficiently small positive constant $ρ$ the probability their sum is below $-ρ N$ is $exp(-Ω_ρ (N \/(1+Δ^(∗))))$. Indeed the differences have absolute bound $L=O(1+Δ^(∗))$ and total conditional variance at most $L N$ after increasing $L$ by a constant factor. For $0<t≤1\/L$ the inequality $exp(-t x)≤1-t x+2t^2 x^2$ for $|x|≤L$ gives an exponential moment bound $exp(2t^2 L N)$ by conditioning iteratively. Use $t=ρ \/(4L)$. Since $Δ^(∗)=o(N \/log N)$, a union bound over $v$ succeeds. All estimates hold on the same high probability event as nonstopping, without conditioning the individual random choices on future success.

On this event unroll the drift with $W_0=0$, $|K|≥0.6N$ and $a^(s^(∗))≥exp(-20\/d_A)$. We obtain simultaneously

#formula("", $W_"final" ≥ (0.15 δ d_A exp(-20\/d_A) - ρ - o(1)) N.$)

With $Z=D^2 d_A^(-D) δ^(-1)$ as in #link(<refA>)[\[A\]] (A.v), this exceeds twice $4^(-200Z)N$ for $ρ$ sufficiently small since $Z≥1\/(δ d_A)$, so even the first positive coefficient is $≥0.15 exp(-20Z)\/Z$. The rounded parameters in A range over fixed intervals bounded away from zero. Thus a uniform $ρ$ exists. This proves the margin without invoking the weighted probability argument on A pp.~100–101.

This verifies every input to the continuation in §6 and finishes both theorems, subject to the forest estimates below.

#pagebreak(weak:true)
= 8. The independent-set hypothesis <s8>

By Theorem 2, along any sequence of nonextendable packings meeting the other hypotheses with $o(n)$ packed rows, $|B|=o(n)$, $o(n)$ missing degree outside $B$ and remaining maximum degree $o(n \/log n)$, some residual edge has both endpoint degrees $o(n)$. Otherwise a fixed $γ$ would work on a subsequence.

In Theorem 2 take $γ=1\/10$. The independent-set condition cannot be dropped in general. For all sufficiently large $n$ (in particular $n≥11$) pack $T_n$ as a star with center $x$ except that one leaf $y$ is reattached to another leaf $z$. The sole residual neighbour of $x$ is $y$. Pack $T_(n -1)$ on the vertices other than $x$ with center $y$ adjacent to all of them except $y$ and $z$, attaching $z$ to some other leaf $w$. These edges are all free. Now $x y$ is an isolated edge in the unused graph. Also pack $T_2$ on two other vertices outside ${x,y,z,w }$, which are adjacent in the unused graph. With $B={x,y }$ all other vertices have lost at most three edges and all remaining orders fit $n -2$. Take the remaining trees to be paths. None can use $x y$, since every remaining connected guest has at least two edges. Thus even three prepacked rows can block extension when the two weak labels are adjacent.

#pagebreak(weak:true)
= Appendix I. Random embedding of forests <app>

We specialize and rework #link(<refP>)[\[P, §§4–7\]] and #link(<refA>)[\[A, §8\]]. In particular the prefix calculation below counts each label only through the draw using it. It replaces the cover blocks in #link(<refP>)[\[P, Definition 22\]] and #link(<refA>)[\[A, Definition 45\]]. We give the proof to specify the conditioning and the sets which can be chosen adaptively.

== A single guest

Take a host $H$ of order $N$, density $p$ bounded below by a constant, and an ordered forest $G$ of order $m≤(1-a)N$, for a fixed $a >0$. Each vertex has at most two earlier neighbours. Write $Δ≥1$ for a common maximum degree bound with $Δ=o(N \/log N)$. For fixed $L≥3$ let $ξ$ be the maximum over sets $S$ of at most $L$ labels of

#formula("", $abs(abs(N_H (S)) - p^abs(S) N) / N.$)

We use absolute errors divided by $N$. These convert to relative errors at fixed positive densities. All constants in $O$ estimates may depend on $L$, a and the density floor. Take $ξ$ sufficiently small and set

#formula("", $t = (((1+Δ) log N) / N)^(1/8).$)

Choose images $φ(x)$ in order, uniformly among unused common neighbours of the earlier neighbours' images. This is #link(<refA>)[\[A\]] Algorithm 3, stopping at the actual guest order. Except with probability $N^(-ω (1))$, the algorithm succeeds and for every $j≤m$ and every set $T$ from a polynomial-size list fixed before this guest,

#formula("1", $abs(T ∖ {"first " j " images"}) = (1-j\/N) abs(T) ± O((ξ+t) N).$)

Include all common neighbourhoods of order $≤L$ in the list. The list may depend on all previous guests. Throughout, stochastic bounds conditional on earlier guests are uniform over histories meeting the starting conditions.

#labeltext[Proof.] Let $e_j$ be the largest absolute error divided by $N$ for the remaining common neighbourhoods against $p^(|S|)(N -j)$. Stop after the first crossing of a small fixed threshold below $a p^2 \/2$. Up to and including that draw, each candidate denominator at $x$ is

#formula("", $p^d (N-x+1) ± N e_(x-1),$)

where $d$ is the left degree. Thus it is positive. All martingales below are stopped, with later differences zero.

Fix a host label $u$ and deterministic prefix $q$. For each $x≤q$ define $M_x$ initially 1. At each exposure of an earlier neighbour $j$ of $x$ multiply $M_x$ by $bb(1){φ(j) " adjacent to " u} \/p$. Track

#formula("", $sum_(x≤q) N/(N-x+1) · (M_x -1)$)

through $q$ draws, stopping also just after $u$ is used. While $u$ is unused before draw $j$, its adjacency probability differs from $p$ by $O(e_(j -1))$ by the ratio of common neighbourhoods with and without $u$. Indeed $u$ is distinct from every previously used label. Thus the drift at $j$ has magnitude at most $O(deg_G (j)e_(j -1))$, and the centered increment has magnitude $O(deg_G (j))$. Since $sum deg^2≤2N Δ$, Azuma bounds the total noise by $t^2 N$ simultaneously for all $u,q$ with failure probability $N^(-ω (1))$. Here and below constant factors on $t^2 N$ are immaterial since $t^4 N \/Δ≫log N$. All $M_x$ for $x≤q$ have their final values before draw $q$ whenever the process reaches $q$ with $u$ still unused.

For any prefix $i$ up to the global stop, take $q$ for each $u$ to be the smaller of $i$ and the draw using $u$, or $i$ if unused. On summing the preceding estimate for $u in T$ and dividing by $N$, we get the cumulative predictable probability of hitting $T$ through draw $i$ in the form

#formula("2", $sum_(x≤i) (U_(x-1) (T))/(N-x+1) ± O(abs(T)/N · (t^2 N + sum_(j≤i) (1+deg_G (j)) e_(j-1))),$)

where $U_j$ counts still unused labels. Indeed each unused $u$ contributes its final $M_x$ divided by $N -x+1$ to the approximate hazard at $x$. Replacing the actual denominator by its prediction costs $O(e_(x -1)\/N)$ per unused label per draw. Choosing $q$ retrospectively is valid by simultaneous concentration. The calculation applies even to the draw using $u$.

Actual hits differ from the compensator by at most $t^2 N$ simultaneously for the listed sets and prefixes by Azuma. Subtract the deterministic recurrence starting at $|T|$ with losses $|T|\/N$ per draw. For common neighbourhoods start instead at $p^(|S|)N$ with initial discrepancy $≤ξ N$. Taking maxima gives

#formula("", $e_i ≤ ξ + O(t^2) + K/N sum_(j≤i) (1+deg_G (j)) e_(j-1).$)

Iterating gives a factor at most $exp(3K)$ since $sum deg≤2N$. For sufficiently small $ξ$ this rules out the first crossing. For the other $T$ the same recurrence with the now controlled $e_j$ proves (1). This proof uses no assertion of simultaneous concentration for arbitrary subsets chosen after the draws.

== Individual probabilities

Write $E=ξ+t$. For any fixed bounded set of labels, the probability that all $k$ remain unused through $m$ is

#formula("3", $(1±O(E)) (1-m\/N)^k.$)

For $x$ prescribed to a given image with $k$ distinct labels other than that image avoided throughout, the probability is

#formula("4", $(1±O(E)) N^(-1) (1-m\/N)^k.$)

For an ordered guest edge mapped to a specified ordered host edge it is

#formula("5", $(1±O(E)) p^(-1) N^(-2).$)

In particular (4) gives the analogues of #link(<refA>)[\[A\]] (43)–(45). Here is a justification including rare conditioning events.

Consider an interval of draws $i+1$ through $j$, starting with $k$ specified labels still free. Condition on any event measurable through $i$ of probability $≥N^(-4)$ ensuring this. The conditional exceptional probability in the single guest estimates is still $N^(-ω (1))$ by division. Along nonexceptional paths surviving the interval the sum of the hazards of hitting these labels is

#formula("", $k sum_(i<x≤j) 1/(N-x+1) ± O(E).$)

This follows by subtracting the two prefix estimates in (2) for their set. The hazards are $O(1\/N)$ before stopping, hence on survival the product of one minus each hazard is $((N -j)\/(N -i))^k$ times $1±O(E)$. The indicator of survival divided by the running product is a mean-one martingale, frozen at the global stop and zero after a hit. It is bounded by a constant since the hazards are capped and there are at most $N$ draws. Thus exceptional histories contribute negligibly and the conditional survival probability has the same estimate as the product. This proves (3) and its interval version.

To prove (4), separate out the draws of the earlier neighbours of $x$ and $x$ itself. Keep all specified labels free until individually used or the end. At an earlier neighbour draw require adjacency to the intended image of $x$ and avoidance of the free labels. The conditional probability is $p ±O(E)$ by the neighbourhood ratio, losing $O(1\/N)$ for exclusions. At $x$ the probability is $(1±O(E))p^(-d)\/(N -x+1)$. The adjacency factors cancel $p^(-d)$, and the survival factors telescope, contributing $(N -x+1)\/N$ for the image and $(1-m \/N)^k$ for the rest up to relative $O(1\/N)$ from the bounded number of separate draws. For (5) separate out both endpoints and the union of their earlier neighbours. A shared earlier neighbour would give a triangle, impossible in a forest. The adjacency between the two specified images is automatic, leaving one factor $p^(-1)$. Each partial event has probability $Ω (N^(-2))$ or larger by induction, so the stated conditional exception bound applies throughout. No estimate conditions on future success.

For fixed $k$ distinct current edges with a common center, the chance of losing at least one is

#formula("6", $(1±O(E)) (2k e(G))/(p N^2).$)

Sum (5) and subtract overlaps. A given ordered pair of distinct incident edges requires one of at most $2e (G)Δ$ ordered guest triples. Each triple maps with probability $O(N^(-3))$ by stopped candidate bounds and negligible exceptional probability. This costs relative $O(Δ \/N)$ when $e(G)>0$. For $e(G)=0$ the formula is exact. This is the needed form of #link(<refA>)[\[A\]] (46).

== Many guests

Run at most $2N$ such steps, deleting the newly used edges. Suppose the deterministic density schedule $p_s$ stays bounded below. Let $ξ_s$ denote absolute normalized quasirandomness error of order $L≥4$ after $s$ steps. For sufficiently small $ξ_0$, with probability tending to one all steps succeed and

#formula("", $max_s ξ_s = O(ξ_0+t).$)

Also, for a set $T$ fixed at time $i$, possibly depending on the past, and $|S|=k≤L$, the size of $T$ intersected with the common neighbourhood of $S$ evolves from $i$ to $j$ as

#formula("7", $("size at "i) · (p_j \/ p_i)^k ± O((ξ_0+t) N).$)

Polynomially many such trackers with designated starting times are allowed.

Indeed, stop on first error threshold crossing or embedding failure. At any good start the expected loss from a current intersection of size $U$ is $U$ times (6), with current $p$ and next guest $G$. Since $p$ decreases by $2e (G)\/(N(N -1))$, the drift of $U \/p^k$ is $O(ξ_s+t)$, using $U≤N$ and $e(G)≤N$. Freeze on failure with the previous density, costing negligible error. Loss is bounded by $k Δ$ and has bounded first moment. Thus centered increments have bound $O(1+Δ)$ and total conditional variance $O(N(1+Δ))$. Their sums over any tracked period have magnitude $≤t^2 N$ except with probability $N^(-ω (1))$. Indeed for bound $B$ and total variance $V$, iterating $exp(z)≤1+z+2z^2$ for $|z|≤1$ at parameter $min(1\/B,t^2 N \/(4V))$ gives a two-sided bound $2exp(-Ω (min(t^2 N \/B,t^4 N^2 \/V)))$. This argument also applies below to nonnegative increments with bounded mean and size $O(1+Δ)$.

Take $T$ the full set from step zero and compare to $N$ after division by $p^k$. Then

#formula("", $ξ_j ≤ O(ξ_0+t) + K/N sum_(s<j) ξ_s.$)

Discrete iteration again bounds this even through the first crossing, ruling it out for $ξ_0$ sufficiently small. A union bound excludes embedding failures. The same noise estimate and summed drift prove (7). This directly addresses the end step of the stopping argument in A pp.~78,89–90.

For up to a fixed number of designated guests on a tracker one may cut away their images as they occur. By (1) each cut multiplies the previous size by $1-m \/N$ up to $O((ξ_0+t)N)$. The edge deletion at that step costs at most $k Δ=o(N)$. Restart (7) after each cut. Thus (7) acquires the product of the cut factors with the same order of additive error. This gives #link(<refA>)[\[A\]] (A.ii).

== Spanning guests before the nonspanning process

Here the initial host lacks $o(N)$ edges per vertex, and after packing the specified list of at most $2N$ forests a fixed positive density will remain. For any fixed order $L≥4$ and tolerance we can leave a quasirandom host within that tolerance. This gives the forest specialization needed from #link(<refA>)[\[A\]] §8.2, first step. Pad all forests with isolates to $N$. Choose a small fixed reservoir density $z$, then a much smaller fixed fraction $f$. We can decrease $z$ first to fit the desired tolerance and the final density floor. Put each existing edge independently into $R$ with probability $z$ and the rest into the bulk. Fix an outcome with common neighbourhood counts for disjoint label sets $S,T$ of sizes $≤L$ in the two graphs equal to

#formula("", $((1-z)^abs(S) z^abs(T) + o(1)) N,$)

by independent concentration over vertices outside $S∪T$ and a polynomial union bound. There are only $o(N)$ potential neighbours missing at any fixed list of labels. The bulk density is initially $1-z+o(1)$.

In each forest remove $m=⌊f N ⌋$ independent vertices of a common degree $d≤2$. At least $N \/3$ vertices have degree $≤2$ and one class of these has at least $N \/9$ vertices, from which a greedy independent set suffices. Embed the remaining forest in parent-first order into the bulk as above. Complete by matching removed vertices to the $m$ unused labels, using only edges of the current reservoir $R '⊆R$, separately after each guest. Bulk density stays bounded below since at most the total forest budget is removed from it. Equations (1)–(7) therefore apply with $o(1)$ errors for fixed $f,z$. By (7) with the fixed initial $R$-neighbourhoods as trackers we retain the mixed estimates above with the new bulk density replacing $1-z$. Only disjoint $S,T$ are asserted. Reservoir decisions never affect subsequent bulk choices.

#labeltext[Reservoir loss.] Charge each label twice if unused by the prefix, and otherwise its number of incidences from the embedded position to removed vertices. This upper bounds all losses from $R$ for any successful matching. Conditional expected charge is at most $(4+o(1))f$ by (3),(4) since $d m≤2m$. The increment is bounded by $2+Δ$. The variance argument following (7) gives total charge $≤12f N$ simultaneously at all labels with high probability, stopping on bad starting histories. One can use a fixed sufficiently small initial error in that argument, or stop at the deterministic $o(1)$ envelope from (7). This estimate concerns just the bulk choices. Continue these regardless of earlier reservoir failure, using dummy lists if necessary, and set charge to zero at any failed bulk step.

#labeltext[Matching.] At each step assume that at most $12f N$ reservoir edges per label have gone. Put $w=z^d$. In the bipartite graph of allowed pairs each left vertex has degree at least $(w -24f -o(1))m$. Indeed its $d$ neighbours in the forest have distinct images. Apply (1) to all common neighbourhoods in $R '$ of up to four labels, known before this guest, then use the initial estimate and the loss cap. For two left vertices with disjoint sets of neighbours the codegree is at most $(w^2+o(1))m$ by the corresponding upper estimate in $R$. At most $2m Δ$ ordered pairs share a neighbour, since the total number of incidences is $≤2m$.

For a right label $v$, look at the images of the $d$ neighbours of each removed position. Through the draw using $v$, the chance of adjacency in $R '$ to $v$ at an exposure is $z ±O(f)±o(1)$. To see this apply (1) to $N_(R ')(v)$ intersected with each possible bulk constraint (none or one), all fixed before the guest. At the start their sizes differ from $z$ times the unconstrained-by-$R'$ candidate counts by $≤12f N+o(N)$ by mixed quasirandomness. The bulk anchor, when present, differs from $v$ since $v$ was unused before this draw. Thinning multiplies both counts by the same remaining fraction $≥m \/N$ with additive $o(N)$ error. The $O(f)$ constant depends only on the bulk density floor, since the remaining fraction cancels in the ratio. The $o(1)$ term can depend on fixed $f,z$.

For each removed position start with weight $z^d$ and replace one factor $z$ by the actual adjacency indicator whenever its neighbour is drawn. Stop for $v$ just after it is used. The sum of the weights has total drift $O(f)m+o(m)$ on the good paths by the preceding estimate, with centered increments bounded by the number of affected incidences, whose squared sum is $≤2m Δ$. By Azuma simultaneously for every surviving $v$ the final right degree is at least $(w -O(f)-o(1))m$. This uses predictable increments before the draw, with no conditioning on $v$ surviving. All per-guest adaptive lists in (1) are fixed once the preceding matchings are known, so a union bound up to first failure is valid.

Both minimum degrees exceed $w m \/2$. A Hall witness would give an empty rectangle with side sizes summing to more than $m$, hence each at least $w m \/2$. For its left side $U$, Cauchy applied to the multiplicities on its neighbourhood gives

#formula("", $abs(Γ(U)) ≥ ((w-24f-o(1))^2 m)/(w^2+o(1)) > (1-w\/2)m.$)

Indeed diagonal and shared-neighbour terms cost $o(m^3)$ in the sum of codegrees over $U^2$. Choose $f$ sufficiently small for all $d in {0,1,2}$. This contradicts the other side's size. Thus every completion succeeds on simultaneous good events. Returning the remaining reservoir changes each common neighbourhood count by at most $L(z+o(1))N$ and the density by at most $z+o(1)$. This gives the claimed arbitrary fixed accuracy.

#pagebreak(weak:true)
= References <refs>

Theorem and page numbers refer to the linked versions. The continuation uses the specified version of #link(<refA>)[\[A\]].

#refentry("A")[P. Allen, J. Böttcher, D. Clemens, J. Hladký, D. Piguet and A. Taraz, #link("https://arxiv.org/pdf/2106.11720v3")[The tree packing conjecture for trees of almost linear maximum degree], arXiv:2106.11720v3.] <refA>

#refentry("G")[A. Gyárfás, #link("https://real.mtak.hu/162708/1/ejc40.pdf")[Problems close to my heart], §3, Conjecture 3.1, #link("https://doi.org/10.1016/j.ejc.2023.103695")[European Journal of Combinatorics 111 (2023), 103695].] <refG>

#refentry("JM")[B. Janzer and R. Montgomery, #link("https://arxiv.org/pdf/2403.10515v2")[Packing the largest trees in the tree packing conjecture], arXiv:2403.10515v2, #link("https://doi.org/10.4171/JEMS/1794")[J. Eur. Math. Soc.].] <refJM>

#refentry("JKKO")[F. Joos, J. Kim, D. Kühn and D. Osthus, #link("https://arxiv.org/pdf/1606.03953v2")[Optimal packings of bounded degree trees], Theorem 1.2.] <refJKKO>

#refentry("L")[P. Allen, J. Böttcher, D. Clemens and A. Taraz, #link("https://arxiv.org/pdf/1906.11558v1")[Perfectly packing graphs with bounded degeneracy and many leaves], arXiv:1906.11558v1, #link("https://doi.org/10.1007/s11856-022-2447-7")[Israel J. Math.].] <refL>

#refentry("P")[P. Allen, J. Böttcher, J. Hladký and D. Piguet, #link("https://arxiv.org/pdf/1711.04869v4")[Packing degenerate graphs], corrected arXiv:1711.04869v4.] <refP>
