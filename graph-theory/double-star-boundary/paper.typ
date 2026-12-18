// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Double stars at the two-to-one boundary"
#let shorttitle = "Double stars at the two-to-one boundary"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "The Kneser graph, exact rounding and plateaus for the double-star Ramsey number.")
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
#text(size: 23.5pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 18 December 2026]
#v(2pt)
#divider()

#v(4pt)


Let $S(n,m)$ consist of two adjacent centers with $n$ and $m$
private leaves. Let $R$ denote the diagonal two-color Ramsey
number. Norin, Sun and Zhao #cite(1) asked whether the example
on the 21 edges of $K_7$ is asymptotically optimal when one
center has twice as many leaves as the other.

#claim[
  #labeltext[Theorem A.] For every positive integer $m$,
  $ 21 floor(m/5)+1 <= R(S(2m,m)) <= ceil((21m+7)/5). $
  If $m=5a+s$, $0<=s<=4$, then for all sufficiently large $a$,
  $ R(S(2m,m))=21a+(1,4,8,12,17)_s, $
  indexing from zero.
]

The proof determines the equality case of a weighted graph
inequality. Throughout, neighborhoods are open unless brackets
indicate otherwise. A nonedge may repeat a vertex.

#claim[
  #labeltext[Theorem B.] Give the vertices of a finite simple
  graph positive masses totaling 21. Suppose every degree is
  at most ten and every nonedge has common neighborhood of mass
  at least six. Then the vertices split into 21 classes of mass
  one, indexed by pairs of a seven-element set. Two vertices
  are adjacent exactly when their labels are disjoint.
]

We check a finite inequality on eight positions using integer
arithmetic. The Lean proof of the bounds in Theorem A assumes
the sign test #raw("EightTest"). Theorem B also requires the zero
cases in #raw("SharpTest"). Two programs independently check both
using the same certificate. The eventual exact values use a
separate stability argument.

#sub[Stability]
Allow degrees up to $10+eta$ and common masses down to
$6-eta$, where $0<=eta<=10^(-70)$. Every required join
remains complete. Each class has mass in
$[1-12.5eta,1+3.25eta]$, and every vertex gains at most
$21eta$ in other neighbors. We exploit the complete joins
to resolve the integer thresholds near ratio two.

#pagebreak()
= The two sides of the transition

#sub[Changing the smaller center]
Write $n=10a+g$, $0<=g<=9$, and $b=m+1-n/2$. For
$n>=10^72$ and $0<=b<=10^(-72)n$ the answer is
$ R(S(n,m))=21a+2g+1-r. $
The correction $r$ is one for $g in {1,2,3,5}$. It is
also one for $g=4,6,8$ if $b$ is respectively below
$2,3,1$. Otherwise $r=0$. We give the smallest value
of $m$ retaining this answer, even when that requires $b<0$.

#claim[
  #labeltext[Theorem C.] On the other side put
  $ h=n-2m-2, quad U=(21n)/10-(21h)/46. $
  For some absolute $kappa>0$ and all sufficiently large $n$,
  if $0<=h<=kappa sqrt(n)$ then
  $ U-(R(S(n,m))-1) in {0} union [33/115,9/5]. $
  Zero occurs exactly for $10 divides n$ and $46 divides h$.
  Both positive endpoints occur infinitely often.
]

Thus only two consecutive integers remain possible.
The choice is eventually periodic in the sense of Section
PERIOD. We prove existence of a finite table. Its
complete evaluation remains open.

#sub[Other degree caps]
For mass one let $F(d)$ be the supremum of the minimum
common mass on nonedges under degree cap $d$. The function jumps at $10/21$ and has a cubic expansion
on the right. At every cap, compression preserves the degree
bound and loses arbitrarily little in common mass. It can
even preserve the order of an unweighted witness. We use
this to prove right continuity and rationality of all
jump locations, and to control the possible arithmetic
corrections along a plateau.

#sub[Other leaf ratios]
For $n>=m>=3$ the classical formula $max(2n+2,n+2m+2)$
holds when $n<=min(2m,(427(m+1))/250)$ or $n+1>=(67m)/25$.
The intermediate range is only partly determined. For
Question 5.3 of #cite(1) we narrow the interval to
$46/67<=c_"inf"<=0.69461325536$.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 10.7pt)
#entry("01", [Proof guide and conventions], <ch-proof>)
#entry("02", [The two-to-one double star], <ch-boundary>)
#entry("03", [Recognition from six-position graphs], <ch-recognition>)
#entry("04", [Stability with complete joins], <ch-stability>)
#entry("05", [Exact Ramsey numbers up to the two-to-one boundary], <ch-residues>)
#entry("06", [How far can the smaller center shrink?], <ch-plateau>)
#entry("07", [The upper side of the Kneser jump], <ch-right>)
#entry("08", [The diagonal problem just beyond ratio two], <ch-curve>)
#entry("09", [Two consecutive values at the transition], <ch-strip>)
#entry("10", [The first positive gap], <ch-gap>)
#entry("11", [An eventual periodicity theorem], <ch-period>)
#entry("12", [The integer defect at the right of the Kneser point], <ch-defect>)
#entry("13", [Strict growth every two steps], <ch-growth>)
#entry("14", [An upper bound at the two-to-one ratio], <ch-flags>)
#entry("15", [Exact ranges on both sides of the two-to-one question], <ch-ranges>)
#entry("16", [Bounded size at an exact degree cap], <ch-compress>)
#entry("17", [Where the limiting Ramsey number is constant], <ch-jumps>)
#entry("18", [A periodic approximation on every rational line], <ch-arithmetic>)
#entry("19", [Correlated joins for double stars], <ch-polar>)
#entry("20", [The sparse end of the common-neighbor problem], <ch-sparse>)
#entry("21", [Small witnesses for equality], <ch-designs>)
#entry("22", [Arbitrary bounded joins over a strongly regular graph], <ch-outer>)
#entry("23", [Recognizing the Kneser graph at one vertex], <ch-local>)
#entry("24", [Equality above a common-neighbor threshold], <ch-tangent>)
#entry("25", [Removing edges with nearly identical neighborhoods], <ch-deletion>)
#entry("26", [A neighborhood with small codegree errors], <ch-robust>)
#entry("27", [What the lowest codegrees would force], <ch-minimum>)
#entry("28", [Binary nonedge codegrees], <ch-binary>)
#entry("29", [The independence number three case], <ch-quad>)
#entry("30", [Equality and the claw obstruction], <ch-claw>)
#entry("31", [Rigidity of the line graph example], <ch-rigidity>)
#entry("32", [What Lean checks], <ch-formal>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) PROOF]
#v(-3pt)
= Proof guide and conventions
<ch-proof>
A double star $S\(n\,m\)$ has $n gt.eq m$ #strong[private leaves] at two adjacent vertices. The two center degrees are $n + 1\,m + 1$. For $m gt.eq 1$ put $A = max\(2 n + 2\,n + 2 m + 2\)$. At order $N gt.eq A$, the #link("https://arxiv.org/pdf/1605.03612v1#page=4")[reduction of Norin, Sun and Zhao] gives the following equivalence. There is a two-coloring avoiding $S\(n\,m\)$ if and only if some graph $H$ of order $N$ satisfies #formula("", $display(Delta\(H\)lt.eq n\,#h(2em)\|N_H\(x\)inter N_H\(y\)\|gt.eq N - n - m - 1 quad\(x eq.not y\,med x y in.not E\(H\)\).)$) Indeed $H$ is the complement of their graph. A witness gives a coloring immediately. In $H$ no center can have degree $n + 1$. In its complement, the union of the two closed neighborhoods at any edge is too small for the tree.

== The endpoint
<ch-proof-the-endpoint>
On the line $n = 2 m$, normalize the mass to 21. A coloring at order near $21 m\/5$ requires all degrees at most about ten and all common masses on nonedges at least about six. The pairs of a seven-element set give a solution with both bounds tight. Join disjoint pairs. There are ten neighbors of every pair and six common neighbors for two intersecting distinct pairs.

#link(<ch-boundary>)[BOUNDARY] proves necessity. Take eight independent samples with replacement. An integer combination of nonnegative expectations vanishes on the proposed example. The sign in the opposite direction is checked on the 12,346 isomorphism types of simple graphs on eight positions. The zeros constrain all supported samples. #link(<ch-recognition>)[RECOGNITION] then recovers the labels from the neighborhoods. This gives the coefficient with a bounded error, using just one finite certificate. #link(<ch-flags>)[FLAGS] is a weaker seven-position comparison, independent of this proof.

The Lean proofs of the finite bounds on $R(S(2m,m))$ and the exact ray $R(S(10q,5q-1))=21q+1$ use #raw("EightTest"). The weighted classification and the classification of critical colorings on that ray for $q>=2$ use #raw("SharpTest"), which also checks the zero cases. See #link(<ch-formal>)[§32] for the interface with the integer calculations.

== From equality to rounding
<ch-proof-from-equality-to-rounding>
#link(<ch-stability>)[STABILITY] converts a perturbation of the two bounds into a partition with #strong[complete] joins on disjoint labels. Only the sizes of the classes and the extra edges can vary. This one-sided property matters at a loss of one vertex. #link(<ch-residues>)[RESIDUES] finds the largest possible order near ratio two for $b = m + 1 - n\/2 gt.eq 0$. #link(<ch-plateau>)[PLATEAU] finds the smallest $m$ that retains it. The two different expressions $S\(2 m\,m\)$ and $S\(2 k - 1\,k - 1\)$ correspond respectively to leaf ratio two and part ratio two. These yield different residue tables.

On the other side let $h = - 2 b gt.eq 0$. #link(<ch-right>)[RIGHT] bounds the nonedge common mass to third order. The matching constructions in #link(<ch-polar>)[POLAR] and #link(<ch-sparse>)[SPARSE] correlate the extra edges. #link(<ch-curve>)[CURVE] converts this estimate to the Ramsey scale for $h = o\(n\)$. At $h lt.eq kappa sqrt(n)$ the quadratic correction can be made smaller than the arithmetic spacing. #link(<ch-strip>)[STRIP] and #link(<ch-gap>)[GAP] then leave at most two consecutive choices and give both sharp ends of the positive rounding error. #link(<ch-period>)[PERIOD] proves eventual periodicity of the correction, without evaluating the entire finite table.

== General degree caps
<ch-proof-general-degree-caps>
For a graph with masses totaling one let $D$ denote its maximum open degree and $c$ its least common mass on nonedges, including repetitions. Let $F\(d\)$ be the supremum of $c$ under $D lt.eq d$. At $d < 1\/2$ and order at least two each vertex has a distinct nonneighbor, so repetition cannot lower the minimum. At any cap the supremum with repetitions is unchanged by restricting to unweighted graphs. On a fixed support, either degree feasibility has slack or the cap is the optimum of a rational linear program and so is rational. In the former case mix slightly with a slack point, then approximate by rational weights. In the latter case rational points are dense in the feasible polytope. The common masses change continuously. Drop zero weights and replace rational weights by independent sets of twins.

#link(<ch-compress>)[COMPRESS] keeps the exact cap while bounding the support at any prescribed accuracy, even with the original denominator. This yields rational jumps and a formula for constant intervals in #link(<ch-jumps>)[JUMPS]. One way to see the limiting formula directly is to take $1 + m\/n arrow.r z$ with $n gt.eq m gt.eq 3$ and $n arrow.r oo$. Then #formula("", $display(lim R\(S\(n\,m\)\)\/n = max { 2\,2 z - 1\,Phi\(1\,z\)}\,#h(2em) Phi\(1\,z\)= sup_H min { 1\/D\,z\/\(1 - c\)} .)$) Use $1\/0 = oo$. The first two lower bounds are the #link(<ch-ranges-the-lower-constructions>)[classical colorings]. Any larger scale strictly below $Phi$ is attainable up to $O\(1\)$ vertices by equal independent blowups of a fixed graph, using the two strict inequalities. Conversely any subsequential limit above both linear bounds is at most $Phi$ by applying the displayed finite criterion at $N = R - 1$. Repeats are redundant at those orders, and replacing $\(n + m + 1\)\/n$ by $z$ in the second ratio changes the minimum by $o\(1\)$ since $D < 1\/2$ and $c lt.eq D$. Orders are $O\(n\)$ already by the criterion, since $N - n - m - 1 lt.eq n$.

For the equivalent bistar-versus-star formulation we use #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=4")[the exact balance formula (§3)] and #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=8")[the uniform estimate (§7)]. #link(<ch-arithmetic>)[ARITHMETIC] gives periodic approximations at specified orders and explains why exact corrections can change only at locally finitely many ratios in an open plateau. #link(<ch-ranges>)[RANGES] gives two outer intervals with exact values. The full diagonal curve and the optimal constant in #link("https://arxiv.org/pdf/1605.03612v1#page=12")[Question 5.3] remain open.

== List Ramsey consequence
<ch-proof-list-ramsey-consequence>
Write $r_ell\(T\;2\)$ for the two-color list Ramsey number. For $n gt.eq m gt.eq 3$ and $n + 1 gt.eq 67 m\/25$, #formula("", $display(r_ell\(S\(n\,m\)\;2\)= R\(S\(n\,m\)\)= 2 n + 2 .)$) Indeed $n gt.eq 2 m$, so #link(<ch-ranges>)[RANGES] gives $2 n + 2$, twice the largest degree. This is exactly the range of the transfer in #link("https://arxiv.org/pdf/2609.06378v1#page=3")[Zhao, Mao and Zhou, Theorem 1.5(i)]. Their part (ii) already includes $n gt.eq 3 m$. For the ratios where $R > 2 n + 2$ the same transfer only supplies a lower bound.

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) BOUNDARY]
#v(-3pt)
= The two-to-one double star
<ch-boundary>
Let $S\(n\,m\)$ denote two adjacent centers with $n\,m$ private leaves, respectively. Thus the number of vertices is $n + m + 2$.

#strong[Theorem.] For every positive integer $m$, #formula("", $display(21 floor.l m\/5 floor.r + 1 med lt.eq med R\(S\(2 m\,m\)\)med lt.eq ⌈frac(21 m + 7, 5)⌉ .)$) In particular $R\(S\(2 m\,m\)\)=\(21\/5\)m + O\(1\)$, answering #link("https://arxiv.org/pdf/1605.03612v1#page=11")[Norin, Sun and Zhao, Question 5.1]. See #link(<ch-residues>)[the integer argument] for exact eventual values. The proof below is computer-assisted. Its only computational hypothesis is an explicit finite inequality with two integer checks.

== The weighted statement
<ch-boundary-the-weighted-statement>
Let $H$ be a finite simple graph with positive masses of total 21. Write $d_x =\|N\(x\)\|$ and $c_(x y) =\|N\(x\)inter N\(y\)\|$ for the masses of open neighborhoods and their intersections. Suppose #formula("1", $display(d_x lt.eq 10\,#h(2em) c_(x y) gt.eq 6 quad\(x y in.not E\(H\)\).)$) Here and below nonedges include repetitions. For a graph of order at least two repetitions can equivalently be omitted. A universal vertex would have mass at least eleven and force a degree greater than ten elsewhere. Every vertex therefore has a distinct nonneighbor and degree at least six.

#strong[Classification.] The graphs satisfying (1) are exactly the balanced independent blowups of $K G\(7\,2\)$. There is one class of mass one for each pair in $\[7\]$, with adjacency precisely between vertices bearing disjoint labels.

For the converse, ten pairs are disjoint from a given pair. Two intersecting distinct pairs have six common disjoint pairs, and repeated labels have ten. To prove necessity we will also use #formula("2", $display(c_(x y) gt.eq 2 #h(2em)\(x y in E\(H\)\).)$) Indeed some $z$ misses both $x$ and $y$ since $d_x + d_y lt.eq 20$. Within $N\(z\)$ the sets seen by $x$ and $y$ each have mass at least six, giving (2).

== A finite integer inequality
<ch-boundary-a-finite-integer-inequality>
Number eight positions $0\,dots.h\,7$. Encode a graph by the integer with bit $binom(j, 2) + i$ indicating the edge $i j$ for $i < j$. A row in the #text(fill: ink)[certificate] is a list $\[8\,t\,a\,cal(M)\,B\]$, where $t$ is 4, 5 or 7. The file also contains $D = 20160$ under the key `multiplier`.

A row scores zero unless the first $t$ positions, called roots, induce mask $a$ in their given order. Otherwise put $u = floor.l\(8 - t\)\/2 floor.r$. Take the next $u$ positions as one list and then the next $u$ as a second list.

- For each list take its induced graph with the roots, putting the roots first and retaining their order. Minimize the mask over permutations of that list. Delete the low $binom(t, 2)$ root bits. Its flag number is the zero-based rank among all possible resulting integers for this $t\,u$, in increasing order. In particular the two lists ignore edges between them.
- If $u > 0$ and these numbers are $i\,j$, the initial score is $D\(B^(sans(T)) B\)_(i j)$ for the given integer matrix $B$. If $u = 0$ it is the nonnegative integer $B$.
- If $t = 4$, $cal(M)$ is empty and the initial score is final. Otherwise $cal(M)$ contains one mark made of one or two distinct roots. Write $b_i$ for adjacency of root $i$ to the last position 7. Multiply the initial score by the factor in the following table.

#figure(
  align(center)[#table(
    columns: 2,
    align: (auto,auto,),
    table.header([Mark], [Factor],),
    table.hline(),
    [$i$], [$10 - 21 b_i$],
    [Nonadjacent $i\,j$], [$21 b_i b_j - 6$],
    [Adjacent $i\,j$], [$21 b_i b_j - 2$],
  )]
  , kind: table
  )

Write $F\(J\)$ for the sum of the rows evaluated on $J$, and put #formula("", $display(T\(J\)= sum_(pi in frak(S)_8) F\(pi J\).)$) Call a graph #emph[supported] if its positions can be labeled by pairs in $\[7\]$, with repetitions allowed, so adjacency is equivalent to disjointness.

#strong[Finite lemma.] The following two assertions hold.

+ $T\(J\)lt.eq 0$ on all eight-position graphs. Equality holds exactly on the supported graphs.
+ On every supported seven-position graph, each vertex has a strictly positive scalar coefficient in a row with $t = 7$ marking that vertex, after ordering the roots suitably. The same holds for each nonedge whose endpoints have different neighborhoods within those seven positions.

There are 12,346 isomorphism classes in the first test, 612 supported and 11,734 with negative sums. The second test has 199 supported classes, 1,393 vertex tests and 1,842 pair tests on their representatives. See #link(<ch-boundary-verification>)[verification] for executable proofs.

For #link(<ch-stability>)[explicit stability] use the following two additional integer comparisons. Let $gamma$ be the least positive value of $- T$, and $L$ the least positive scalar in any row with $t = 7$. For each #strong[marked] row define its cost as the scalar if $u = 0$, and otherwise as $D sum_i max_j B_(i j)^2$. Let $M$ be the sum of these costs over the marked rows. Then #formula("", $display(8 ! thin M lt.eq 10^9 gamma\,#h(2em) M lt.eq 10^9 L .)$) Both checkers verify these comparisons by integer arithmetic. The values are $gamma = 310100294246400$, $M = 2270856921829760789$ and $L = 3845887520$.

== From scores to a graph
<ch-boundary-from-scores-to-a-graph>
Sample eight vertices of $H$ independently, with probability equal to mass divided by 21. Use adjacency in $H$ on distinct positions, so two occurrences of the same vertex are nonadjacent. The resulting graph $J$ is invariant in law under all permutations.

Each row has nonnegative expectation. Conditional on the roots, the two lists are independent with the same flag probabilities $pi$. The matrix term has conditional expectation $D parallel B pi parallel^2$. A scalar is nonnegative directly. The marked position, when present, is independent of the two lists conditional on the roots. Its factor has conditional expectation $10 - d_x$, $c_(x y) - 6$ or $c_(x y) - 2$, nonnegative by (1) and (2). Consequently #formula("", $display(0 lt.eq 8 ! thin bb(E) F = bb(E) T lt.eq 0 .)$) Every row therefore has expectation zero, and every sample of eight vertices is supported. This holds for every tuple because the masses are positive. All shorter tuples are also supported, by extending them.

The second assertion of the finite lemma now gives $d_x = 10$ everywhere. Indeed place $x$ among the seven roots, choose the appropriate ordering, and use the zero expectation of the degree row. For nonadjacent vertices $x\,y$ with distinct neighborhoods put a distinguishing vertex among the roots too. The corresponding row gives $c_(x y) = 6$. Explicitly only two scalar rows are needed at exact equality. Repeat $x$ seven times for the first. For the second, order $x\,y$ so that $x$ sees a distinguishing vertex $z$ and $y$ misses it, and use roots $\(x\,z\,y\,y\,y\,y\,y\)$. The certificate has positive scalars at $\(a\,upright("mark")\)=\(0\,{ 0 }\)$ and $\(1\,{ 0\,2 }\)$. The general test is useful for #link(<ch-stability>)[stability].

The #link(<ch-recognition>)[six-position recognition lemma] now applies and proves the classification. It also allows small errors in the equalities, which will be needed for #link(<ch-stability>)[stability].

== The Ramsey consequence
<ch-boundary-the-ramsey-consequence>
By #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Norin, Sun and Zhao, Theorem 2.4], for $p gt.eq 4 m + 2$ an avoiding coloring of order $p$ exists exactly when there is a simple graph $H$ on $p$ vertices with #formula("3", $display(d_x lt.eq 2 m\,#h(2em) c_(x y) gt.eq p - 3 m - 1 quad\(x eq.not y\,med x y in.not E\(H\)\))$) in vertex counts. Use the complement of their graph. At $p = ceil.l\(21 m + 7\)\/5 ceil.r$ the size condition holds, and giving each vertex mass $21\/p$ makes every degree strictly below ten and each nonedge codegree at least six. This contradicts the classification.

For $m gt.eq 5$ replace each Kneser vertex by an independent set of $floor.l m\/5 floor.r$ vertices, coloring its edges blue and all remaining pairs red. Blue degrees are at most $2 m$. A red edge has a closed red neighborhood union of order at most $15 floor.l m\/5 floor.r lt.eq 3 m$, too small to contain the two centers and all their leaves. This gives the lower bound. For $m < 5$ that bound is trivial. $square.stroked.tiny$

== Verification
<ch-boundary-verification>
The certificate #raw("checks/boundary.json.gz") is a gzip-compressed file of 668,940 bytes containing 11 unmarked squares with four roots, 223 marked squares with five roots and 7,982 scalars with seven roots. The factor widths are 272 and 32 respectively. All 295,392 factor entries have absolute value at most 383,807. All stored integers fit in 53 bits. Use exact integers for the calculations, as the sums can be much larger. The SHA-256 digest of the compressed file is `b4239f667146e240c3a6d90700697b1c6c9e563ace1b10d02618c96e038ec1e0`. Run the commands from the paper directory. The first needs only the Python standard library. The optional second check also uses a C++17 compiler with checked 128-bit arithmetic, such as Clang or GCC.

```sh
python3 checks/check_boundary.py
python3 checks/census.py checks/boundary.json.gz
```

#strong[First calculation.] #text(fill: ink)[The Python check] generates all seven-position graphs, marking isomorphism classes by the $7 !$ labelings of each new representative. Append a vertex with one of 128 incidence patterns. Identify extensions under the automorphisms of the prefix and under swaps moving the last vertex into each prefix position, normalizing the prefix again. These identifications are exactly isomorphism, since permutations of the prefix and swaps of the last position generate the full group. The size of an orbit is the sum of the prefix orbit sizes over its extension entries. In fact each distinct labeled prefix has a bijection of its extensions with those of its representative.

The checker forms the integer Gram entries, groups each free list by its flag and counts the unused edge bits. Each list contributes the number of orderings giving its flag, and two different lists can be interchanged when their flag numbers are different. All unused edges are enumerated. Thus the labeled scores are counted once each. Multiplying the sum in each orbit by $8 !$ divided by its size gives $T$. Supported classes are generated by all multisets of eight pairs of $\[7\]$, fixing the presence of ${ 1\,2 }$ by symmetry. Supported seven-position graphs are precisely prefixes of supported extensions. All required positive scalar marks are checked up to the automorphisms of the prefix.

#strong[Second calculation.] The #text(fill: ink)[independent census] and #text(fill: ink)[permutation code] traverse the $2^28 = 268\,435\,456$ masks and sum directly over all $8 !$ orders in each new orbit. Adjacent transpositions are checked on every bit, as is coverage of all permutations. The total over all labeled masks is also computed by the two independent flag multiplicities and compared with the census. To check the scalar marks the program visits all $7 !$ orders of each supported seven-position orbit. The largest negative permutation sum is $- 310100294246400$, attained only on the complete graph. All 11,061 orbits containing a triangle and a fourth position missing it have negative sums. The SHA-256 digest of the 12,346 permutation sums, sorted as integers and serialized in decimal with a newline after each, in both computations is `199cdbe748f7f367362a86548974c053a2d146fdc8295171fd3b886116967ab9`.

Both sign checks use the supplied integer factors. None of the numerical searches is needed to replay them.

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) RECOGNITION]
#v(-3pt)
= Recognition from six-position graphs
<ch-recognition>
Identify vertices with the same open neighborhood, summing their positive masses. This is the #emph[twin quotient]. These classes are independent sets, and between two classes all edges are present or all are absent. Call a tuple #emph[supported] if one can label its positions by pairs of $\[7\]$, allowing repetition, so adjacency is precisely disjointness.

== Recognition lemma
<ch-recognition-recognition-lemma>
Give a finite simple graph total mass 21. Suppose that

- every tuple of at most six positions is supported,
- each degree is in $\[9.99\,10.01\]$,
- each nonadjacent pair with different open neighborhoods has common mass in $\[5.99\,6.01\]$.

Then the twin quotient is $K G\(7\,2\)$. If the degrees are ten exactly, every quotient vertex has mass one.

=== The two sides
<ch-recognition-the-two-sides>
Work in the quotient and write $w_x$ for a vertex mass. For $x$ let $P = N\(x\)$ and $Q = V\\\(P union { x }\)$. If $Q$ is empty then $w_x gt.eq 10.99$, impossible at a neighbor. Each vertex of $Q$ has degree in $\[3.98\,4.02\]$ within $Q$.

There is no triangle or five-cycle in $Q$. Together with $x$ it would be supported. But among the pairs meeting the label of $x$, this label itself is isolated and the others split into two independent sets according to the point of intersection. Fix $y in Q$. The vertices sharing a neighbor with $y$ inside $Q$ form an independent set. An edge among them would give a closed walk of length five and hence a triangle or a five-cycle. All remaining vertices have their neighbors in $Q$ outside $N\(y\)$. Two such vertices have a common neighbor there since $3\(3.98\)> 11.01 gt.eq\|Q\|$. Thus they also form an independent set.

Choose a bipartition of $Q$ with side masses $a\,b$. Each is at least $3.98$. Counting the edges by product mass from both sides gives $4\|a - b\|lt.eq 0.02\(a + b\)$. Since $\|a + b -\(11 - w_x\)\|lt.eq 0.01$ and $a + b lt.eq 11.01$, we have #formula("1", $display(lr(|a - frac(11 - w_x, 2)|)\,med lr(|b - frac(11 - w_x, 2)|) < 0.033 .)$) In particular both sides have mass below $5.54$.

For $y in Q$ let $M_y = P\\N\(y\)$ of mass in $\[3.98\,4.02\]$. Distinct vertices $y\,z$ on one side have at least $7.96 - 5.54$ common mass on the other and at least $1.97 +\|M_y inter M_z\|$ in $P$. Their common mass is at most $6.01$, so #formula("2", $display(\|M_y inter M_z\|lt.eq 1.62 .)$) On opposite sides, if $y\,z$ are nonadjacent then all their common neighbors lie in $P$, so $\|M_y\\M_z\|lt.eq 0.02$ and similarly with roles reversed. Thus any vertex misses at most one vertex on the opposite side by (2).

=== Bounding all the weights at once
<ch-recognition-bounding-all-the-weights-at-once>
If $w_x lt.eq 2.8$, (1) makes both sides heavier than $4.02$. Each vertex then misses exactly one on the opposite side, so the missing pairs form a perfect matching. Subtracting its partner\'s degree in $Q$ from the side mass gives #formula("3", $display(lr(|w_y - frac(3 - w_x, 2)|) lt.eq 0.053 #h(2em)\(y in Q\).)$) For arbitrary $x$, first $w_x lt.eq 21 - 9.99 - 2\(3.98\)= 3.05$. Thus each side has at least two vertices. Some $y in Q$ has $w_y lt.eq 5.54\/2 < 2.8$. Apply (3) with $y$ as root to get $w_x lt.eq 1.553$. Now (3) applies everywhere. For any distinct nonadjacent pair, substituting one of the two inequalities into the other gives $\|w_x - 1\|lt.eq 0.106$.

By (1) the sides have mass between $4.91$ and $5.09$. Since $4\(1.106\)< 4.91$ and $6\(0.894\)> 5.09$, each side has five vertices. Thus every quotient vertex has exactly ten distinct nonneighbors other than itself. For $v$ vertices in the quotient, summing the masses of these ten over all vertices gives $210$. Hence #formula("", $display(10.99 v lt.eq 210 + 21 lt.eq 11.01 v\,)$) so $v = 21$.

=== Reconstructing the labels
<ch-recognition-reconstructing-the-labels>
Now count vertices without weights. Around every $x$ the two sides of $Q$ induce $K_(5\,5)$ minus a perfect matching. Each side with $x$ gives an independent six-set. These are the only ones through $x$, since any independent set meeting both sides contains at most one vertex of each. Thus there are $21 dot.op 2\/6 = 7$ independent six-sets.

Label each vertex by the pair of six-sets containing it. Two vertices are nonadjacent exactly when they share a six-set. Equal labels would give twins, so the 21 labels occur once each. Adjacency is disjointness as required.

If all weighted degrees are ten, put $s_i = sum_(j eq.not i) w_(i j)$. For every pair, $s_i + s_j - w_(i j) = 11$. Summing in $j eq.not i$ gives $4 s_i + 42 = 66$, so $s_i = 6$ and $w_(i j) = 1$. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[04 #h(6pt) / #h(6pt) STABILITY]
#v(-3pt)
= Stability with complete joins
<ch-stability>
A partition into classes $C_e$ indexed by pairs $e$ of $\[7\]$ is a #emph[Kneser partition] if #strong[all] edges between classes with disjoint indices are present. Other pairs are unrestricted.

#strong[Theorem.] Give a finite simple graph $H$ positive vertex masses totaling 21. Suppose $0 lt.eq eta lt.eq 10^(- 70)$ and #formula("1", $display(d_x lt.eq 10 + eta\,#h(2em) c_(x y) gt.eq 6 - eta quad\(x y in.not E\(H\)\)\,)$) including repetitions. Then $H$ has a Kneser partition with #formula("", $display(1 - 12.5 eta lt.eq\|C_e\|lt.eq 1 + 3.25 eta .)$) Each vertex has at most $21 eta$ mass of neighbors beyond the required joins.

Thus at a degree cap of ten #link(<ch-boundary>)[the exact graph] is forced even with the relaxed codegree inequality. Reducing the cap strictly below ten causes a fixed drop in the attainable nonedge floor. The numerical threshold in this proof is deliberately conservative.

== An explicit sampling estimate
<ch-stability-an-explicit-sampling-estimate>
Use the notation and the three comparisons (sign, gap and scalar weight) in the #link(<ch-boundary-a-finite-integer-inequality>)[finite lemma]. At each edge a common nonneighbor exists by the degree bound, giving $c_(x y) gt.eq 2 - 3 eta$ as in the exact case. Conditional on the roots, the expected marked factor is therefore at least $- 3 eta$. The nonnegative initial conditional expectation is bounded by the row\'s cost, since the flag probabilities sum to one. The total of the #strong[positive parts of conditional expectations], averaged over the roots with the weights of $F$, is at most $3 M eta$. Indeed the negative parts have at most that total and $bb(E) F lt.eq 0$.

An unsupported tuple of eight positions has probability at most $3 dot.op 8 ! thin M eta\/gamma lt.eq 3 dot.op 10^9 eta$, by the bound on $bb(E) T$. This also bounds the failure probability for any shorter tuple, by extending it with independent samples.

For a supported seven-tuple suppose a degree, or the common mass at a nonedge distinguished by some position of the tuple, differs from ten or six respectively by more than $0.004$. By (1) the corresponding slack is positive. Under some permutation of the seven positions a scalar row contributes at least $L dot.op 0.004$ to the positive total. Use invariance under permutations and sum over the $7 !$ orders. The probability of this event is at most #formula("", $display(frac(7 ! dot.op 3 M eta, L dot.op 0.004) < 10^16 eta .)$) For any specified three positions this yields an error bound $2 dot.op 10^16 eta$ for the ambient degree and codegree tests which they witness, by extending to seven and allowing failure of support as well.

Sample $j = 10^9\,10^9 + 1$ or $10^9 + 2$ positions independently with probability proportional to mass. Give each position mass $21\/j$ and inherit adjacency. The probability of any unsupported six-subset, or of any failed ambient test at a triple, is at most #formula("", $display(binom(j, 6) thin 3 dot.op 10^9 eta + binom(j, 3) thin 2 dot.op 10^16 eta < 10^(- 9) .)$) Conditional on one or two positions, the remaining incidence or common-neighbor indicators are iid. By Hoeffding\'s inequality, the chance of an error exceeding $0.005$ in the mass estimate from the remaining positions, in any of these tests, is at most #formula("", $display(2 j^2 exp\(- 2\(j - 2\)\(0.005\/21\)^2\)< 10^(- 20) .)$) Restoring the conditioned positions costs at most $42\/j$. Different twin classes of the sample have a distinguishing position in the sample. Thus the #link(<ch-recognition>)[recognition lemma] applies except with probability less than $10^(- 8)$. Call a tuple good if its twin quotient is $K G\(7\,2\)$.

== From a sample to a large set of vertices
<ch-stability-from-a-sample-to-a-large-set-of-vertices>
Choose a good prefix of $10^9$ positions for which each of the conditional probabilities of failure on extension by one or two new positions is at most $10^(- 7)$. This is possible by averaging the prefix failure indicator and the two conditional probabilities. Fix the labeling of the prefix. In any good extension the 21 classes restrict to exactly the classes of the prefix, since the latter already have 21 distinct neighborhood signatures.

Label every ambient vertex whose adjacency to the prefix is one of these signatures, using the corresponding class. At most $21 dot.op 10^(- 7)$ mass is unlabeled by the one-position estimate. By the two-position estimate, the product mass of ordered pairs on disjoint labels that are nonadjacent in $H$ is at most $21^2 dot.op 10^(- 7)$.

Write $G$ for the complement, $B_x = N_G\[x\]$, $m_e$ for the labeled masses and $W = sum m_e$. For one prefix representative of each label $e$, the closed neighborhood has mass at least $11 - eta$ and its labeled vertices have labels meeting $e$. Thus for $s_i = sum_(e in.rev i) m_e$ we have #formula("", $display(s_i + s_j - m_(i j) gt.eq 11 - 10^(- 5) .)$) The 21 left sides sum to $11 W lt.eq 231$, giving an upper bound $11 + 20 dot.op 10^(- 5)$ for each. Summing at $i$ gives $\|4 s_i + 2 W - 66\|lt.eq 120 dot.op 10^(- 5)$. In particular $\|s_i - 6\|< 0.00031$ and $\|m_e - 1\|< 0.001$.

Discard unlabeled vertices and vertices having more than one unit of $G$-neighbors on disjoint labels. This costs less than $0.001$ mass. Retained vertices with disjoint labels have closed intersection at most $4\(1.001\)+ 2 + 0.001$, since only four labels meet both. A $G$-edge needs intersection at least $2\(11 - eta\)-\(15 + eta\)= 7 - 3 eta$. Thus there are no such edges among the retained vertices.

== Absorbing every vertex
<ch-stability-absorbing-every-vertex>
Write $C_e$ temporarily for the retained classes. For any vertex $x$ let #formula("", $display(u_e =\|B_x inter C_e\|\,#h(2em) U = sum_e u_e .)$) We have $u_e lt.eq 1.001$ and $U > 10.998$. If $u_e > 0$, choose $y in B_x inter C_e$. As $B_y$ misses all retained disjoint labels, #formula("", $display(sum_(f inter e = diameter) u_f lt.eq\|B_x\\B_y\|lt.eq 4 + 2 eta .)$) If a matching $M$ of three pairs with positive $u_e$ leaves point $a$, summing gives #formula("", $display(U + u\(M\)+ sum_(e in.rev a) u_e lt.eq 12 + 6 eta .)$) The complete tripartite graph on the three matched pairs would then have weight at least $2 U - 12 - 6 eta > 9.99$. A uniform perfect matching in it includes each edge with probability $1\/4$. Some matching has weight greater than $2.49$, hence consists of three positive edges, contradicting the same inequality for that matching.

The support thus has at least eleven pairs and no matching of three. By the elementary count in #link(<ch-rigidity-absorbing-an-exceptional-set>)[Proposition 2] it consists of the eleven pairs meeting a unique pair. Assign this pair to $x$. The assignment preserves retained labels. Vertices on disjoint assigned labels have closed intersection at most $4\(1.001\)+ 0.001$, so there are no $G$-edges between them. We have a Kneser partition in $H$.

== Linear control
<ch-stability-linear-control>
Let $A$ be adjacency of $K G\(7\,2\)$ and $m$ the final mass vector. Put $t =\(10 + eta\)upright(bold(1)) - A m$. Each class is nonempty, $t gt.eq 0$ and $sum t_e = 21 eta$, so every extra degree is at most $21 eta$. Since $A^2 = 4 I - 3 A + 6 J$ and $A upright(bold(1)) = 10 upright(bold(1))$, #formula("", $display(A^(- 1) = 1 / 4\(A + 3 I - 3 / 5 J\)\,#h(2em) m - upright(bold(1)) = 1 / 4\(13 eta upright(bold(1)) - A t - 3 t\).)$) This gives both claimed bounds, using $0 lt.eq\(A t\)_e + 3 t_e lt.eq 63 eta$. At a degree cap of ten use $t = 10 upright(bold(1)) - A m$, whose sum is zero. All classes have mass one and there are no extra edges. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[05 #h(6pt) / #h(6pt) RESIDUES]
#v(-3pt)
= Exact Ramsey numbers up to the two-to-one boundary
<ch-residues>
#strong[Theorem.] Take $epsilon.alt = 10^(- 72)$ and $n_0 = 10^72$. For integers $n gt.eq n_0$ and $m$ with $0 lt.eq b = m + 1 - n\/2 lt.eq epsilon.alt n$, write $n = 10 a + g$, $0 lt.eq g lt.eq 9$. Then #formula("", $display(R\(S\(n\,m\)\)= 21 a + 2 g + 1 - r)$) where $r$ is given by the following table.

#figure(
  align(center)[#table(
    columns: 2,
    align: (auto,auto,),
    table.header([$g$], [When $r = 1$],),
    table.hline(),
    [$1\,2\,3\,5$], [Always],
    [$4$], [$b < 2$],
    [$6$], [$b < 3$],
    [$8$], [$b < 1$],
    [$0\,7\,9$], [Never],
  )]
  , kind: table
  )

In every other case $r = 0$. In particular for $m = 5 a + s$ and $a$ sufficiently large, the answer to #link("https://arxiv.org/pdf/1605.03612v1#page=11")[Norin, Sun and Zhao\'s Question 5.1] has the following exact form.

#figure(
  align(center)[#table(
    columns: 6,
    align: (auto,right,right,right,right,right,),
    table.header([$s$], [$0$], [$1$], [$2$], [$3$], [$4$],),
    table.hline(),
    [$R\(S\(2 m\,m\)\)- 21 a$], [1], [4], [8], [12], [17],
  )]
  , kind: table
  )

The estimates are uniform. The numerical choices make the proof effective and leave substantial room for improvement.

== The slack graph
<ch-residues-the-slack-graph>
Put $N_0 = floor.l 21 n\/10 floor.r = 21 a + 2 g$. For $N in { N_0 - 1\,N_0\,N_0 + 1 }$ we have $N gt.eq max\(2 n + 2\,n + 2 m + 2\)$. By #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Norin, Sun and Zhao\'s reduction], an avoiding coloring at $N$ exists if and only if there is a simple graph $H$ of order $N$ with #formula("1", $display(d_x lt.eq n\,#h(2em) c_(x y) gt.eq N - n - m - 1 = N - 3 / 2 n - b quad\(x eq.not y\,med x y in.not E\(H\)\).)$) Every vertex has a distinct nonneighbor, so we can include repeats. Normalize all masses by $21\/N$. Since $0 lt.eq 21 n - 10 N < 20$ for the lower two orders and $21 n - 10 N < 0$ at the largest one, #formula("", $display(frac(21 n, N) lt.eq 10 + 20 / N\,#h(2em) frac(21\(N - 3 / 2 n - b\), N) gt.eq 6 - frac(30 + 21 b, N) .)$) Both errors are below $10^(- 70)$. By #link(<ch-stability>)[stability] we get a Kneser partition with every class of size at least $a\/2$. Its classes are indexed by the edges of $K_7$. All pairs between classes with disjoint labels are edges of $H$. Call the remaining edges of $H$ #emph[extra].

For each pair $i j$ put $x_(i j) =\|C_(i j)\|$, $R_i = sum_(j eq.not i) x_(i j)$. The number of extra neighbors of each vertex in $C_(i j)$ is at most #formula("", $display(l_(i j) = n - N + R_i + R_j - x_(i j) .)$) Thus $l$ is a loopless multigraph on the seven indices, with nonnegative edge multiplicities. Summing over all labels gives #formula("", $display(D = sum_(i < j) l_(i j) = 21 n - 10 N gt.eq 0\,)$) which rules out $N_0 + 1$. For $N = N_0 - r$ with $r = 0\,1$, $D = g + 10 r$. Set $u_i = 1 / 4 sum_(j eq.not i) l_(i j)$. Summing the slack equations at $i$ and then substituting gives #formula("2", $display(R_i & = N - 3 / 2 n + u_i\, & sum_i u_i & = D\/2\, & u_i & equiv n\/2 med\(mod med 1\)\,\
x_(i j) & = a - r + u_i + u_j - l_(i j) . &  &)$) Conversely any such multigraph with this $D$ and degree congruence gives positive integral class sizes for $a gt.eq 22$, since $l_(i j) lt.eq 19$. Their sum is $N$ and the required joins have degrees $n - l_(i j)$, by substitution in (2).

Write $u\(T\)= sum_(i in T) u_i$ and $l\(T\)= sum_({ i\,j } subset T) l_(i j)$. Between $C_(i j)$ and $C_(i k)$, $T = { i\,j\,k }$, the common neighbors supplied by the required joins number #formula("3", $display(N - sum_(z in T) R_z + sum_(e subset T\,med\|e\|= 2) x_e = N - 3 / 2 n + u\(T\)- l\(T\).)$) Within one class they number $n - l_(i j)$, which is enough in (1). Thus no extra edges are needed if $max_(\|T\|= 3)\(l\(T\)- u\(T\)\)lt.eq b$.

== Why extra edges cannot save a vertex
<ch-residues-why-extra-edges-cannot-save-a-vertex>
It remains to rule out $N = N_0$ in the rows requiring loss one. Here $D = g$. For $g = 1\,3\,5$, all seven $u_i$ are half-integers at least $1\/2$, contradicting (2). For $g = 2$ only one $u_i$ could be positive and an edge needs two endpoints.

For $g = 4\,6\,8$ the nonnegative integers $u_i$ sum to $g\/2$. If at most three are positive, take a triple $T$ containing them. Every extra edge has both endpoints in the three classes with labels in $T$. For two distinct such classes, an additional common neighbor would have to use #strong[two] extra edges. A vertex has at most $g + g^2$ other vertices at distance at most two using only extra edges. Thus we can choose a nonedge across those classes with precisely the common count (3), short by $g\/2 - b$ when $b < g\/2$.

The only case left is $g = 8$, $b = 0$ with four positive $u_i$, necessarily all one. The multigraph is 4-regular on these four indices. For each of their four triples $T$, $l\(T\)= 4$ and $u\(T\)= 3$. Each of the twelve pairs of distinct intersecting labels therefore needs one more common neighbor on every nonedge across its classes.

Choose one representative from each of the six classes at pairwise distances greater than two in the graph of extra edges. This is possible greedily, since each earlier choice forbids at most $8 + 8^2 + 1$ vertices and $5\(8 + 8^2 + 1\)< a\/2$. Each of the twelve pairs now needs a common neighbor using exactly one extra edge. An extra edge at a representative can help against at most one other representative. Indeed, among the six labels only one is disjoint from the label of its other endpoint. At most $sum_e l_e = 8$ extra edges are available at the representatives, a contradiction. This proves every upper bound.

== Colorings
<ch-residues-colorings>
Index the seven points by $0\,dots.h\,6$. The following multigraphs in (2) give the required order $N_0 - r$ with #strong[no] extra edges. Write $K_s$ on the first $s$ points, $C\(i dots.h j\)$ for the cycle through the consecutive points $i\,dots.h\,j$ and $X : Y$ for all edges between digit lists $X\,Y$. Addition counts multiplicities. The last column gives twice the maximum of $l\(T\)- u\(T\)$ over the 35 triples.

#figure(
  align(center)[#table(
    columns: 4,
    align: (right,right,auto,right,),
    table.header([$g$], [$r$], [Multiset of edges], [$2 max\(l - u\)$],),
    table.hline(),
    [0], [0], [Empty], [0],
    [1], [1], [$01 + 01 : 23456$], [$- 1$],
    [2], [1], [$K_6 - 01 - 23 - 45$], [0],
    [3], [1], [$01 + 2\(02 + 12\)+ 12 : 3 + 02 : 4 + 01 : 56$], [1],
    [4], [0], [$4\(01\)$], [4],
    [4], [1], [$K_7 - C\(0 dots.h 6\)$], [0],
    [5], [1], [$K_4 + 01 + 12 + 23 + 01 : 4 + 03 : 5 + 23 : 6$], [1],
    [6], [0], [$2 K_3$], [6],
    [6], [1], [$0 : 123456 + 01 + 04 + C\(1 dots.h 6\)+ 25 + 36$], [0],
    [7], [0], [$C\(0 dots.h 6\)$], [1],
    [8], [0], [$K_4 + 01 + 23$], [2],
    [8], [1], [$3\(01\)+ 01 : 23456 + C\(2 dots.h 6\)$], [0],
    [9], [0], [$0 : 123456 + 12 + 34 + 56$], [1],
  )]
  , kind: table
  )

For instance for $g = 8\,r = 0$ each of the four active points has $u_i = 1$. A triple on those points has four edges. A triple with at most two active points has $l\(T\)lt.eq u\(T\)$. Thus $b gt.eq 1$ suffices. The entries are small enough for direct substitution. #text(fill: ink)[This check] verifies the table, the multiplicities and the degree and codegree counts directly using the class sizes.

```sh
python3 checks/check_residues.py
```

Since $b gt.eq 1\/2$ for odd $n$ and $b gt.eq 0$ for even $n$, the last column is at most $2 b$ on every selected row. Color the required joins blue and everything else red. The blue degree cap and (3) exclude a copy in either color. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[06 #h(6pt) / #h(6pt) PLATEAU]
#v(-3pt)
= How far can the smaller center shrink?
<ch-plateau>
This gives the full plateau in the smaller parameter at every order occurring in #link(<ch-residues>)[the residue theorem]. The thresholds include negative values of $b$.

== The plateau theorem
<ch-plateau-the-plateau-theorem>
Fix $n = 10 a + g gt.eq 10^72$ with $0 lt.eq g lt.eq 9$. Let $m$ be an integer with $\|b\|lt.eq 10^(- 72) n$, where $b = m + 1 - n\/2$. Write #formula("", $display(N = 21 a + 2 g - r\,#h(2em) D = g + 10 r\,#h(2em) r in { 0\,1 } .)$) For the rows listed below, $K_N$ has a coloring avoiding $S\(n\,m\)$ #strong[if and only if] $b gt.eq B_D$.

#figure(
  align(center)[#table(
    columns: (7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%, 7.14%),
    align: (right,right,right,right,right,right,right,right,right,right,right,right,right,right,),
    table.header([$D$], [$0$], [$4$], [$6$], [$7$], [$8$], [$9$], [$11$], [$12$], [$13$], [$14$], [$15$], [$16$], [$18$],),
    table.hline(),
    [$B_D$], [0], [2], [3], [$1\/2$], [1], [$1\/2$], [$- 1\/2$], [$- 1$], [$- 1\/2$], [$- 1$], [$- 1\/2$], [0], [$- 1$],
  )]
  , kind: table
  )

The table states feasibility at #strong[one order] for each row. For a fixed $n$, use the row at the largest feasible order in §5. Then the Ramsey number stays unchanged as $m$ decreases precisely down to the threshold on that row.

== Local constraints
<ch-plateau-local-constraints>
Use #link(<ch-residues-the-slack-graph>)[the slack equations], which remain valid. The enlargement to negative $b$ only increases the common-neighbor requirement, and the lower bound $N gt.eq max\(2 n + 2\,n + 2 m + 2\)$ still holds. The 21 labels are the edges of the complete graph on $0\,dots.h\,6$. For each label $e$ there is an integer $ell_e gt.eq 0$, the budget for extra neighbors at each vertex of $C_e$. Write #formula("", $display(sum_e ell_e = D\,#h(2em) u_i = 1 / 4 sum_(e in.rev i) ell_e equiv n\/2 med\(mod med 1\)\,#h(2em)\|C_(i j)\|= a - r + u_i + u_j - ell_(i j) .)$) In particular $sum_i u_i = D\/2$ and every class has size between $a - 20$ and $a + 20$.

Take two distinct intersecting labels $e\,f$ and put $T = e union f$. A nonedge between their classes requires at least #formula("1", $display(h\(T\)= ell\(T\)- u\(T\)- b)$) common neighbors beyond those supplied by whole joins. Here $ell\(T\)$ is the sum over the three labels in $T$ and $u\(T\)$ the sum over its three points.

Choose a representative of each class at pairwise distance greater than two in the graph of extra edges. Any one of these choices can be prescribed, since every earlier representative excludes at most $1 + D + D^2$ vertices. For this pair the additional common neighbors must use #strong[exactly one] extra edge. An extra edge at $i j$ helps against $i k$ only if it goes to a class $j z$ with $z in.not { i\,j\,k }$ and $ell_(j z) > 0$. Consequently #formula("2", $display(ell_(j k) lt.eq u\(T\)+ b #h(2em)\(i\,j\,k upright(" distinct")\)\,)$) by comparing (1) with $ell_(i j) + ell_(i k)$.

An extra incidence helps at most four comparisons. Its target meets the source label, and a compared label must meet the source and be disjoint from the target. Within one triple an incidence helps at most one of the three comparisons, so $3 h\(T\)lt.eq ell\(T\)$. Summing (1), including negative demands, gives #formula("3", $display(3 (5 D - 15 D \/ 2 - 35 b) lt.eq 4 D .)$) It suffices to exclude $b = B_D - 1$ since allowable $b$ are spaced by one. For $D = 0\,4\,6\,8$ the result follows from (3) or the upper bounds of §5. For $D = 12\,14\,18$ inequality (3) rules out $b = - 2$. At $D = 11\,13$ it rules out $b = - 3\/2$.

== The odd orders of slack
<ch-plateau-the-odd-orders-of-slack>
For odd $D$ write $v_i = u_i - 1\/2 gt.eq 0$. A low point has $v_i = 0$ and degree two in $ell$. A high point has $v_i gt.eq 1$. Their total excess is $sum_i v_i =\(D - 7\)\/2$.

#strong[$D = 7\,9$.] Suppose $b = - 1\/2$. Then $h\(T\)= ell\(T\)- v\(T\)- 1$. On every triple of lows $3\(ell\(T\)- 1\)lt.eq ell\(T\)$ gives $ell\(T\)lt.eq 1$. Thus the edges on the six or more low points form a matching. This excludes $D = 7$. For $D = 9$ the one high point $p$ has degree six. Each low point needs at least one edge to it, so the low matching is perfect. For a matched pair $i\,j$ we have $h\(p i j\)= 1$, yet $p i\,p j$ cannot help one another.

#strong[$D = 15$.] Suppose $b = - 3\/2$. Now $h\(T\)= ell\(T\)- v\(T\)$. By (2) the lows are independent and high-high edges satisfy $ell_(i j) lt.eq v_i + v_j$, using a third low point. If $q$ points are high, their internal edge sum is $15 - 2\(7 - q\)= 2 q + 1 lt.eq 4\(q - 1\)$, so $q = 3$ or $4$. For three high points their triple needs $3\(7 - 4\)= 9$ contributions but has budget seven. For four, each $v_i = 1$ there. For any high $i$ and distinct lows $j\,k$, $3 h\(i j k\)lt.eq ell\(i j k\)$ gives $ell_(i j) + ell_(i k) lt.eq floor.l 3\/2 floor.r = 1$. Each high thus sends at most one edge to the three lows, against their combined demand six.

== The obstruction at sixteen
<ch-plateau-the-obstruction-at-sixteen>
Here $b = - 1$ must be excluded. We describe the whole #text(fill: ink)[finite calculation]. It uses integer comparisons. Let $u$ be nondecreasing, with integer coordinates in $\[0\,4\]$ summing to eight. The upper bound holds since each degree is at most $D$. Enumerate the nonnegative $ell$ of row sums $4 u_i$ satisfying (2) and $3 h\(T\)lt.eq ell\(T\)$ on every triple. There are 125, 193 and 4,245 possibilities for $u$ equal to $0111113\,0111122\,1111112$ respectively, writing out the seven entries. No other $u$ occurs. We retain all labelings compatible with the chosen order of $u$.

The profile $X$ of a vertex in $C_e$ is the multiset of labels of its extra neighbors in #strong[other] classes. It has at most $ell_e$ elements, each an intersecting label $f eq.not e$ with $ell_f > 0$. Repetitions of $f$ in the multiset are allowed. Let $c\(X\,f\)$ be the number of its elements disjoint from $f$, with multiplicity. Start with a list $cal(D)_e$ of all such profiles for each $e$.

- For each pair of distinct intersecting labels $e\,f$ with $h = h\(e union f\)> 0$, split the demand into $t\,h - t$ in all nonnegative integer ways. Retain only profiles with $c\(X\,f\)gt.eq t$ at $e$ and $c\(Y\,e\)gt.eq h - t$ at $f$. Some simultaneous choice retains all but at most 2,720 vertices in each class. Indeed form the 273rd smallest value on #strong[each] side, over actual vertices before deletion. Among the 273 vertices on each side attaining values at most these cutoffs, two across the pair have extra distance above two, since $16 + 16^2 = 272$. Thus the cutoffs sum to at least $h$ and admit such a split below them. Each label has ten comparisons.
- Once all comparisons are split, simultaneously remove every remaining profile $X$ at $e$ which references a label $f$ whose retained profiles never reference $e$. In the actual graph each newly lost vertex then uses an extra edge to a previously lost vertex. Thus a true witness would retain all but at most $17 dot.op 21 dot.op 2720 < 10^6$ vertices in total.
- Reject any empty list. Also reject if, for some $f$, #formula("4", $display(sum_(e eq.not f) min_(X in cal(D)_e) "mult"_f\(X\)> ell_f .)$) Indeed at least $\(ell_f + 1\)\(a - 20 - 10^6\)$ edges into $C_f$ would be required against budget $ell_f\(a + 20\)$, impossible since $a gt.eq 10^71$.

The checker counts 161,652 splits with all lists nonempty before the simultaneous removal. Every one fails the final tests. This excludes the last case.

== Constructions at the thresholds
<ch-plateau-constructions-at-the-thresholds>
Use #link(<ch-residues-colorings>)[the residue constructions] for $D = 0\,4\,6\,7\,8\,9\,11\,16$ and for the slack multigraph at $13$. In the following table use $i j\/k l$ for a perfect matching between classes. All other extra joins are empty. For $D = 14$ list single edges, for $D = 12$ use $K_6$ on $0\,dots.h\,5$, and use the notation $X : Y$ of §5.

#figure(
  align(center)[#table(
    columns: (27pt,1fr,190pt),
    inset:(x:5pt,y:6pt), stroke: 0.45pt + muted,
    fill:(x,y)=> if y==0 { wash },
    align:(center+horizon,left+horizon,left+horizon),
    table.header([$D$], [Slack multigraph $ell$], [Perfect matchings],),
    table.hline(),
    [12], [$K_6 - 01 - 23 - 45$], [$02\/12$, $03\/13$, $24\/34$, $25\/35$, $04\/05$, $14\/15$],
    [13], [As in §5], [$02\/23$, $12\/24$, $02\/05$, $12\/15$],
    [14], [$03 + 04 + 05 + 06 + 12 + 14 + 15 + 16 + 23 + 25 + 26 + 34 + 36 + 45$], [$03\/23$, $34\/45$, $04\/06$, $16\/36$, $12\/14$, $05\/15$, $25\/26$],
    [15], [$2\(02 + 03 + 12 + 13\)+ 23 + 01 : 56 + 23 : 4$], [$02\/05$, $03\/06$, $12\/15$, $13\/16$, $02\/12$],
    [18], [$2\(01 + 02 + 12 + 05 + 14 + 23\)+ 03 + 04 + 13 + 15 + 24 + 25$], [$01\/12$, $01\/03$, $02\/04$, $13\/15$, $02\/24$, $12\/25$],
  )]
  , kind: table
  )

The matched classes have equal sizes by the size formula, and the number of matchings at each class does not exceed its budget. For distinct intersecting $e\,f$, the number of matching partners of $e$ disjoint from $f$, plus the reverse count, is at least (1). This counts only common neighbors using one extra edge, which suffices. Within a class the whole joins suffice. These small table checks are included in #text(fill: ink)[the construction checker], which also expands the graphs at $a = 40$ as a separate test. The lower bound follows at the stated thresholds and all larger $b$ by monotonicity. $square.stroked.tiny$

```sh
python3 checks/check_plateau.py
python3 checks/check_sixteen.py
```

#pagebreak(weak:true)
#small(tint:ocean)[07 #h(6pt) / #h(6pt) RIGHT]
#v(-3pt)
= The upper side of the Kneser jump
<ch-right>
Let $F\(d\)$ be the supremum of the minimum mass of common neighbors on all nonedges including repetitions, over finite simple graphs with positive masses totaling one and maximum degree at most $d$.

#strong[Theorem.] For all sufficiently small $p > 0$, #formula("1", $display(6 + 8 p + 5 p^2 + 5 p^3 - O\(p^(3 + 19\/40)\)med lt.eq med 21 F\(\(10 + 10 p\)\/21\)med lt.eq med 6 + 8 p + frac(5 p^2, 1 - p) .)$) Equivalently, #formula("", $display(F\(10\/21 + delta\)= 2 / 7 + 4 / 5 delta + 21 / 20 delta^2 + 441 / 200 delta^3 + O\(delta^(3 + 19\/40)\)quad\(delta arrow.b 0\).)$) Compare #link(<ch-stability>)[the fixed gap on the lower side]. The lower bound follows from #link(<ch-polar-a-product-for-common-neighborhoods>)[the correlated product] with base $K G\(7\,2\)$ and #link(<ch-sparse-the-first-two-terms>)[the sparse regular constructions] of degree fraction tending to $p$ from below. Independent random additions give the quadratic term but miss the cubic term.

The proof of the upper bound gives #strong[linear] control of the deviation from the proposed sizes and degrees in terms of the loss in the common-neighbor floor. The calculation applies to every $K G\(q\,2\)$ with $q gt.eq 5$ whenever the required partition is present. We only assert the partition theorem at $q = 7$.

== Near equality forces individual join degrees
<ch-right-near-equality-forces-individual-join-degrees>
Use $v = binom(q, 2)$ units of total mass. Write $A$ for the adjacency matrix of $K G\(q\,2\)$, $B = J - I - A$ and $i perp j$ to mean that the labels $i\,j$ are distinct and intersect. In particular $B$ is the adjacency matrix of the line graph of $K_q$. Set #formula("", $display(k = binom(q - 2, 2)\,quad mu = binom(q - 3, 2)\,quad D = k - mu = q - 3\,quad b = 2\(q - 2\)\,quad t = q - 2 .)$) Here $b$ is the row sum of $B$ and $t$ the number of common neighbors in $B$ at each edge of $B$. For $i perp j$ we have $\(A B\)_(i j) = D$.

#strong[Lemma.] Suppose there is a partition into nonempty classes $V_i$ with all edges across disjoint labels. Let the degree cap and the common-neighbor floor in these mass units be #formula("", $display(k + b p\,#h(2em) mu + 2 D p + frac(t p^2, 1 - p) - xi #h(2em)\(p\,xi gt.eq 0\).)$) For all sufficiently small $p$, every class has mass $1 + O_q\(xi\)$. At each vertex the extra degree into #strong[each] other intersecting class is $p + O_q\(xi\)$, and its internal degree is $O_q\(xi\)$.

#emph[Proof.] Put $w_i =\|V_i\|= 1 + alpha_i$. The mandatory degrees give $A alpha lt.eq b p upright(bold(1))$ with sum zero, so $alpha = O_q\(p\)$. Indeed $A^2 = D I +\(lambda - mu\)A + mu J$, where $lambda = binom(q - 4, 2)$, makes $A$ invertible. For $x in V_i$ write $f_x$ for the column of extra neighbor masses in all classes, zero on $A$-neighbors of $i$. Then #formula("", $display(upright(bold(1))^top f_x lt.eq r_i = b p -\(A alpha\)_i = O_q\(p\).)$) Write $F_i$ for the mean of $f_x$ in $V_i$ by mass and $M$ for the matrix with rows $F_i^top$. We have $w_i M_(i j) = w_j M_(j i)$. Set #formula("", $display(C = A "diag"\(alpha\)A\,#h(2em) R = max { parallel alpha parallel_oo\,max_(i\,x in V_i) parallel f_x - p B e_i parallel_oo }\,#h(2em) u = p R + xi .)$) Constants below can depend on $q$. We have $R = O\(p\)$.

For $i perp j$, $x in V_i$, $y in V_j$, the common mass minus $mu$ is #formula("2", $display(C_(i j) +\(A f_x\)_j +\(A f_y\)_i + e\(x\,y\)\,)$) where $e\(x\,y\)$ counts intersections using two extra edges. Fix $x$ and sample $y$ in $V_j$. The probability of adjacency is $p + O\(R\)= O\(p\)$ and the varying linear term has range $O\(R\)$, so conditioning this term on nonadjacency changes its mean by $O\(u\)$. The unconditional mean of $e$ is $t p^2 + O\(u\)$. In each of the $t$ common $B$-neighbor classes $x$ sees $p + O\(R\)$ mass and each such vertex is joined to $y$ with probability $p + O\(R\)$. The two endpoint classes contribute at most $O\(p R\)$ because an internal degree is at most $R$. The conditional mean of $e$ is at most the unconditional mean divided by $1 - p + O\(R\)$, hence at most $t p^2\/\(1 - p\)+ O\(u\)$. Consequently #formula("3", $display(C_(i j) +\(A f_x\)_j +\(A F_j\)_i gt.eq 2 D p - O\(u\).)$)

Average over $x$ and sum over ordered $i perp j$. We have #formula("", $display(sum_(j perp i) C_(i j) =\(k - 1 - lambda\)\(A alpha\)_i\,#h(2em) sum_(j perp i)\(A f_x\)_j = D sum_(z perp i) f_(x z) .)$) The first identity counts, for a neighbor of $i$, its other neighbors outside $N_A\(i\)$. The second counts neighbors of a $B$-neighbor disjoint from the relevant label. Thus the total left side is at most $2 D sum_i r_i = 2 D v b p$. There are just $v b$ inequalities. Each averaged inequality is tight within $O\(u\)$ and every $r_i - sum_(z perp i) M_(i z) = O\(u\)$.

Subtracting in (3) gives $\(A\(f_x - F_i\)\)_j gt.eq - O\(u\)$ for $j perp i$. Their sum is at most $O\(u\)$, so each is $O\(u\)$. This also gives $f_(x i) = O\(u\)$. On the ten other intersecting labels when $q = 7$, and in general on the $2\(q - 2\)$ such labels, the principal submatrix of $A$ has the form #formula("", $display(mat(delim: "(", 0, J - I; J - I, 0)\,)$) which is invertible. Therefore $f_x = F_i + O\(u\)$ uniformly.

Let $E$ be the off-diagonal part of $\(M + M^top\)\/2 - p B$. Balance shows $M = p B + E + O\(u\)$. We have proved #formula("4", $display(E upright(bold(1)) = - A alpha + O\(u\)\,#h(2em) C + A E + E A = O\(u\)quad upright("on ") i perp j .)$)

== A linear system on triples
<ch-right-a-linear-system-on-triples>
We show that (4) forces $alpha\,E = O\(u\)$, a stronger conclusion than just controlling the row sums. By finite dimensionality it suffices to prove that the homogeneous system has zero kernel on $sum_i alpha_i = 0$ and symmetric $E$ supported on $B$.

For points $a\,b\,c$ of $\[q\]$ write #formula("", $display(s_a = sum_(b eq.not a) alpha_(a b)\,quad theta_(a\;b c) = E_(a b\,a c)\,quad h_(a b)^a = sum_(c eq.not a\,b) theta_(a\;b c)\,quad U_a = sum_(b eq.not a) h_(a b)^b\,quad V_a = sum_(b eq.not a) h_(a b)^a .)$) In these sums the index $b$ denotes a point. The row equations give #formula("5", $display(h_(a b)^a + h_(a b)^b = s_a + s_b - alpha_(a b)\,#h(2em) U_a + V_a =\(q - 3\)s_a .)$) Put $Z = C + A E + E A$. For distinct points, #formula("6", $display(0 = Z_(a b\,a c) =  & sum_(e inter { a\,b\,c } = diameter) alpha_e + h_(a b)^b - theta_(b\;a c) + h_(a c)^c - theta_(c\;a b) .)$) Sum over unordered ${ b\,c }$ missing $a$. Each label missing $a$ occurs $mu$ times in the sum of $alpha$\'s, giving $- mu s_a$. Every incidence in $U_a$ occurs $q - 3$ times after subtraction. Thus #formula("", $display(U_a = frac(q - 4, 2) s_a\,#h(2em) V_a = frac(q - 2, 2) s_a .)$) Next sum $Z_(a c\,b c)$ over $c in.not { a\,b }$. This yields #formula("", $display(0 = -\(q - 4\)\(s_a + s_b - alpha_(a b)\)+ V_a + V_b - 2\(h_(a b)^a + h_(a b)^b\).)$) Indeed each label disjoint from $a b$ now occurs $q - 4$ times. Using (5) gives $2 alpha_(a b) = s_a + s_b$. Summing in $b$ gives $2 s_a =\(q - 2\)s_a$, so $s_a = 0$ and $alpha = 0$.

Now $h_(a b)^a = - h_(a b)^b$. Adding two cyclic forms of (6) and subtracting the third gives $theta_(a\;b c) = h_(a b)^a + h_(a c)^a$. Summing over $c$ gives $h_(a b)^a =\(q - 3\)h_(a b)^a + V_a =\(q - 3\)h_(a b)^a$. This forces $h_(a b)^a = 0$, so $E = 0$.

Consequently $R = O\(u\)= O\(p R + xi\)$. For small $p$ the term in $p R$ can be absorbed. This proves the lemma. $square.stroked.tiny$

== The upper bound and equality
<ch-right-the-upper-bound-and-equality>
For $q = 7$ and the floor at least the upper expression in (1), #link(<ch-stability>)[stability] supplies the partition for all sufficiently small $p$. Apply the lemma with $xi = 0$. All classes have mass one. The extra joins are regular of degree $p$ in both directions and internal degrees vanish. In (2) the first three terms now sum to $8 p$. For fixed $x$ and random $y$ the mean of $e\(x\,y\)$ is $5 p^2$. Thus some nonedge has $e\(x\,y\)lt.eq 5 p^2\/\(1 - p\)$, proving (1).

Exactly as in the #text(fill: ink)[companion paper _A Krein bound for arbitrary graphs_, §4], a graph with these sizes and degrees attains the bound precisely when, for every $i perp j$, $x in V_i$, $y in V_j$, #formula("7", $display(e\(x\,y\)= lambda_p thin upright(bold(1))_({ x y in.not E\(H\)})\,#h(2em) lambda_p = frac(5 p^2, 1 - p) .)$) The mean forces zero on adjacent pairs and equality on nonedges. Conversely pairs within a class see ten whole classes, which suffices at small $p$.

If equality holds in (1) for the supremum at fixed sufficiently small $p > 0$, a finite weighted example satisfying (7) exists, $p$ is rational, and $F$ has a strict jump there. There are only finitely many such $p$ in a compact subinterval bounded away from zero. Here are the details of the transfer from the #text(fill: ink)[attainment proof in §4 of the same paper, “Attainment and further jumps”]. For floors within $xi arrow.b 0$ of the rational upper bound, stability gives the partition and the lemma gives $R = O\(xi\)$. In the extra-edge kernel $G$ omitting internal edges, on each block $i perp j$ the rows have mass $p + o\(1\)$ and #formula("", $display(integral_(V_j)\|\(G^2\)_(x y) - lambda_p\(1 - G_(x y)\)\|thin d y = o\(1\)#h(2em)\(x in V_i\))$) uniformly by (2) and equality of the limiting means. From this point the row-separation, finite-rank truncation, forced-block and rationality arguments there use only these two facts, the complete joins and $lambda_p > 0$. They apply with $\(v\,k\,b\,t\)=\(21\,10\,10\,5\)$, using $b$ for the number of other intersecting labels. In particular a sequence with smaller degree caps reaching the same limiting floor is impossible by the representative argument there.

The #text(fill: ink)[arithmetic restrictions in its §4, “Restrictions on a design”,] also apply. For $p = a\/b'$ in lowest terms an equally weighted realization exists whenever there is a weighted one. Its class order is divisible by $b'\(b' - a\)\/gcd\(5\,b' - a\)$, ruling out prime powers at $p < 1\/6$. In an equally weighted realization at $p < 1\/51$ no nonempty collection of extra joins out of one class can give constant summed common counts on distinct pairs within that class. The existence of examples approaching $p = 0$ is open here.

#pagebreak(weak:true)
#small(tint:ocean)[08 #h(6pt) / #h(6pt) CURVE]
#v(-3pt)
= The diagonal problem just beyond ratio two
<ch-curve>
Let $S\(n\,m\)$ have $n gt.eq m$ private leaves at its two centers. In the range #formula("", $display(h = n - 2 m - 2 gt.eq 0\,#h(2em) h = o\(n\)\,)$) put $a = n\/10$, $x = h\/46$ and let $r_(*)$ be the unique solution of #formula("1", $display(h = 46 r_(*) + frac(10 r_(*)^2, a - 2 r_(*))\,#h(2em) 0 lt.eq r_(*) < a\/2 .)$) The right side increases continuously from zero to infinity. Set $N_(*) = 21\(a - r_(*)\)$ and $P = R\(S\(n\,m\)\)- 1$.

== The local curve
<ch-curve-the-local-curve>
#strong[Theorem.] Along all such sequences as $n arrow.r oo$, eventually #formula("2", $display(0 lt.eq N_(*) - P & = O (1 + h^2 / n (h / n)^(19\/40))\,\
N_(*) & = 21 (a - x + 5 / 23 x^2 / a + 180 / 529 x^3 / a^2 + O \( x^4 \/ a^3 \)) .)$) In particular the quadratic correction is sharp for $h gt.double sqrt(n)$ where $gt.double$ here means that the ratio tends to infinity. For #formula("", $display(h gt.double n^(101\/141)\(log n\)^(40\/141))$) the cubic correction is sharp too, with $N_(*) - P = o\(h^3\/n^2\)$. In the other direction, if $h = o\(sqrt(n)\)$ then eventually #formula("3", $display(⌊21 a - 21 h \/ 46⌋ - O\(1\)med lt.eq P lt.eq med ⌊21 a - 21 h \/ 46⌋ .)$) In this last regime exact equality $P = 21 a - 21 h\/46$ holds precisely when $10 divides n$ and $46 divides h$.

=== Upper bound
<ch-curve-upper-bound>
First $P gt.eq 21 floor.l a - h\/46 - 1 floor.r$. Indeed take $s = floor.l a - h\/46 - 1 floor.r$ vertices per class in the Kneser partition. Write $l = floor.l a floor.r - s$. In each of the extra joins between distinct intersecting classes use an $l$-regular bipartite graph, for example the first $l$ cyclic matchings. Degrees are $10 s + 10 l lt.eq n$. At distinct intersecting labels the common count is at least $6 s + 8 l$, and at equal labels at least $10 s$. For $r = a - s$, #formula("4", $display(21 s - n - m - 1 = 6 s + h\/2 - 15 r .)$) The first count suffices since $46 r - 16 { a } gt.eq h$, and the second suffices since $h = o\(n\)$. Color graph edges blue, other pairs red as in #link(<ch-residues>)[§5].

It follows that $P gt.eq 2.1 n - o\(n\)$, so #link("https://arxiv.org/pdf/1605.03612v1#page=4")[the diagonal reduction] applies at $P$. Put $s = P\/21$, $r = a - s$ now allowing real values. If $r < 0$, (4) and the degree cap, in units of $s$, contradict #link(<ch-boundary>)[the weighted boundary]. Thus $0 lt.eq r = o\(s\)$. The #link(<ch-right>)[upper curve] with $p = r\/s$ gives by (4) #formula("", $display(h lt.eq 46 r + frac(10 r^2, s - r) .)$) This also holds at $r = 0$. Hence $r gt.eq r_(*)$ as required. The expansion in (2) follows by series inversion of (1) or by substitution and the derivative lower bound 46. For $h = o\(sqrt(n)\)$ the discrepancy between $N_(*)$ and $21 a - 21 h\/46$ tends to zero and the latter has bounded denominator, proving (3).

If $P = 21 a - 21 h\/46$ in this range then $r = h\/46$. Apply #link(<ch-right-near-equality-forces-individual-join-degrees>)[the individual degree lemma] with $xi = 5 p^2\/\(1 - p\)$, using #link(<ch-stability>)[stability] for the partition. All class sizes are $s + O\(r^2\/s\)= s + o\(1\)$, and all extra degrees to each other intersecting label are $r + o\(1\)$. Since $21 s\,46 r$ are integers, $s\,r$ are integers eventually. Thus also $10 divides n$. Conversely for these divisibilities take the cyclic joins above with $s = a - h\/46$, $l = h\/46$, giving (4) with equality in the linear term.

=== Completing partial joins
<ch-curve-completing-partial-joins>
For the remaining lower bounds take $s$ integral, $r = floor.l a floor.r - s$ integral and $p = r\/s$. We need $r arrow.r oo$, $r = o\(s\)$ here. Suppose a graph $J$ of order $s$ has all degrees in $\[r - C e\,r - c e\]$ for constants $0 < c < C$ and some $e > 0$. For each pair of distinct intersecting labels use as initial join the adjacency matrix of the #strong[same] $J$.

One can complete each join to be $r$-regular. The deficits on each side form two copies of the same list, bounded by $C e$, of total $M gt.eq c s e$. Place the prescribed missing degrees as a bipartite multigraph of $M$ new edges by pairing stubs. If $x y$ is a new edge overlapping an old edge or another new edge, choose a new edge $u v$ such that $x v\,u y$ are both absent in the union. At most $2 r C e$ choices are excluded, fewer than $M$. Replace the two new edges by $x v\,u y$. Each step strictly decreases the sum of excess multiplicities beyond one. This proves completion.

If $J$ has common count at least $B$ on nonedges including repeats, then in the resulting graph each nonedge on different labels has common count at least #formula("5", $display(6 s + 8 r + 5 B .)$) This uses the six common whole classes, the eight whole-to-extra contributions and the five other classes. On same-label pairs the contribution $10 s$ suffices throughout. By (4), writing $z = a - s$ so $r = z - { a }$, it is sufficient that #formula("6", $display(h lt.eq 46 z + 10 B - 16 { a } .)$)

=== Quadratic correction at every growing scale
<ch-curve-quadratic-correction-at-every-growing-scale>
When $h = O\(sqrt(n)\)$ the cyclic construction already proves the estimate for the gap in (2). Suppose $h\/sqrt(n) arrow.r oo$. Use $z = r_(*) + o\(h\)$ with integral $s = a - z$. Thus $r tilde.op h\/46$ and $s tilde.op n\/10$. Put #formula("", $display(beta = 19\/40\,#h(2em) rho = p^beta + s\/r^2 = o\(1\).)$) By the #link(<ch-sparse-the-first-two-terms>)[prime interval used for the sparse construction], for any fixed large $C$ choose a prime #formula("", $display(frac(1 + C rho, p) < q lt.eq frac(1 + C rho + O\(p^beta\), p) .)$) Use as vertices the $M = q^2 + q + 1$ one-dimensional subspaces of $bb(F)_q^3$, joining distinct subspaces perpendicular for the standard dot product. Degrees are $q$ or $q + 1$. For distinct nonadjacent points the common perpendicular is a point different from both. Replace the points by independent sets of sizes $floor.l s\/M floor.r\,ceil.l s\/M ceil.r$ totaling $s$. This is $J$.

All degrees are $s\/q + O\(s\/q^2 + q\)= r - Theta\(rho r\)$ if $C$ is chosen sufficiently large. Indeed $s\/q^2 = O\(p r\)$ and $q = O\(\(s\/r^2\)r\)$. Thus the completion applies. The common count, also on twins, is at least #formula("", $display(B = floor.l s\/M floor.r = r^2\/s - O\(rho r^2\/s\)gt.eq frac(z^2, a - 2 z) - O\(1 +\(h^2\/n\)\(h\/n\)^beta\).)$) Take $s = floor.l a - r_(*) - C'\(1 +\(h^2\/n\)\(h\/n\)^beta\)floor.r$ with $C'$ sufficiently large. This respects $z = r_(*) + o\(h\)$. The implicit constants above are uniform for $r tilde.op h\/46$, $s tilde.op n\/10$. Since the right side of (1) has derivative at least 46, the change from $r_(*)$ to $z$ pays for all errors in (6). This proves (2). The two regimes suffice by subsequences if $h\/sqrt(n)$ oscillates.

=== Cubic correction
<ch-curve-cubic-correction>
Take $s\,r\,p$ as above and suppose $s p^(4 - beta) gt.double log s$. Set #formula("", $display(E = s p^(2 + beta) + sqrt(s p^beta log s) = o\(s p^2\).)$) Use #link(<ch-sparse-the-slab-construction>)[the slab construction] and #link(<ch-sparse-sampling-estimate>)[the two-sided sampling estimates] at order $s$, with target degree fraction $p - C E\/s$ for a large fixed $C$. The symbol $r$ of that calculation corresponds to $p$ here. Its estimates through equation (4) and the estimate for $y - delta^2$ require only that the target fraction be asymptotic to $p$ and that $s p^(4 - beta) gt.double log s$. The degree estimate is two-sided because both random operations control absolute deviations. Thus all degrees are $r - C E + O\(E\)= r - Theta\(E\)$, and the common count on distinct nonedges is at least #formula("", $display(B = s\(p^2 + p^3\)- O\(p E\)= frac(z^2, a - 2 z) - O\(1 + p E\).)$) The change in the target fraction costs $O\(p E\)$ by the mean value theorem, and $s p^4 = O\(p E\)$. Repeats have a larger count.

Complete the joins and use (6) with $s$ just below $a - r_(*)$ by a sufficiently large constant times #formula("", $display(1 + n\(h\/n\)^(3 + beta) + sqrt(n\(h\/n\)^(2 + beta) log n) .)$) As before the estimates are uniform and the loss in order is $O\(1 + p E\)= o\(h^3\/n^2\)$. This proves the cubic assertion. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[09 #h(6pt) / #h(6pt) STRIP]
#v(-3pt)
= Two consecutive values at the transition
<ch-strip>
Let $S\(n\,m\)$ be the double star with $n gt.eq m$ private leaves and set #formula("", $display(h = n - 2 m - 2\,#h(2em) U = 21 n\/10 - 21 h\/46\,#h(2em) N = R\(S\(n\,m\)\)- 1 .)$)

#strong[Theorem.] There exists $kappa > 0$ such that for all sufficiently large $n$ and $0 lt.eq h lt.eq kappa sqrt(n)$, #formula("1", $display(U - 414 / 230 lt.eq N lt.eq U\,#h(2em) R\(S\(n\,m - 2\)\)< R\(S\(n\,m\)\).)$) Thus $N$ is $floor.l U floor.r$ or $floor.l U floor.r - 1$. If ${ U } > 184\/230$, only the larger value is possible. The lower value occurs, for instance at $h = 0$, $n equiv 2 med\(mod med 10\)$ by #link(<ch-residues>)[the residue theorem]. The loss $414\/230 = 9\/5$ is sharp at $h = 0$, $n equiv 8 med\(mod med 10\)$. The companion #link(<ch-gap>)[first gap theorem] shows that a positive loss is at least $33\/115$, also sharp.

For the upper bound use #link(<ch-curve>)[the local curve]. With $a = n\/10$ and $0 lt.eq r_(*) lt.eq h\/46$ as in that theorem, #formula("", $display(N lt.eq U + 105 / 23 frac(r_(*)^2, a - 2 r_(*)) .)$) The correction is $O\(kappa^2\)$ uniformly for large $n$. Make it less than $1\/230$, then use $230 U in bb(Z)$. Reduce $kappa$ further to cover $h + 4$ as well. This change of imbalance decreases $U$ by $420\/230$, more than the entire error in (1). This proves strict growth once we have the lower bound. #link(<ch-growth-sharpness>)[Examples] show why two steps are necessary even with $h$ tending to infinity.

== A uniform lower construction
<ch-strip-a-uniform-lower-construction>
Write #formula("", $display(n = 10\(S + t\)+ g\,#h(2em) h = 46 t + j\,#h(2em) 0 lt.eq g < 10\,quad 0 lt.eq j < 46\,quad g equiv j med\(mod med 2\) .)$) We prove the lower bound whenever $t gt.eq 0$ and $S gt.eq 32\(t + 1\)+ 1$. This includes the whole range of (1) for sufficiently large $n$. The labels are the 21 pairs on seven points. Use $F_i$ for the ten labels disjoint from $i$, and $E_i$ for the other ten labels distinct from $i$.

There are 230 possible pairs $\(g\,j\)$. The #text(fill: ink)[data] give one record per pair, except that 33 pairs use one record for $t = 0$ and another for $t gt.eq 1$. In each record the order is $M = 21 S + L$ with #formula("2", $display(0 lt.eq 483 g - 105 j - 230 L lt.eq 414 .)$) Set $d = floor.l L\/21 floor.r in { - 1\,0 }$, $u = L - 21 d$, $s = S + d$, $G = g - 10 d$. Then $M = 21 s + u$, $n = 10\(s + t\)+ G$. We need a graph with maximum degree $n$ or less and at least #formula("3", $display(M - n - m - 1 = 6 s + 8 t + c\,#h(2em) c = u +\(j - 3 G\)\/2)$) common neighbors on every distinct nonedge. Indeed, coloring edges blue and the remaining pairs red avoids $S\(n\,m\)$. Blue has no center of degree $n + 1$. A red center pair has at most $n + m - 1$ available leaves in total.

Take classes of sizes $s + y_i$, where $y_i in { 0\,1 }$ and $sum_i y_i = u$. Join every pair of disjoint labels completely. Leave classes independent. In each remaining join $i k$ prescribe degree $q_(i k) = t + z_(i k)$ at every vertex on both sides, then modify the prescriptions at a few vertices. The offsets $z$ are symmetric, $0 lt.eq q_(i k) lt.eq t + 3$.

A change at a vertex in class $i$ subtracts one prescribed neighbor in one class and adds one in another. Either operation can be omitted. Use distinct vertices for all changes. Write $t = t_0 + v$, where $t_0$ is the starting value in this record and $v gt.eq 0$, with $v = 0$ for a singleton record. The counts of changes are affine in $v$, using at most $14\(1 + t\)$ vertices in each class. There is room since $s gt.eq 32\(t + 1\)$.

== What is checked
<ch-strip-what-is-checked>
The total prescriptions at the two ends of every join agree. If $delta_(i k)$ is the total change in the prescriptions at $i$ towards $k$, this means #formula("", $display(\(y_i - y_k\)\(t + z_(i k)\)+ delta_(i k) - delta_(k i) = 0 .)$) The verifier checks the constant coefficient and, on a ray, the coefficient of $v$. For each individual profile $\(t + p_r\)_(r in E_i)$, typical or changed, the degrees are nonnegative and #formula("", $display(sum_(r in F_i) y_r + sum_(r in E_i) p_r lt.eq G .)$) For $k in E_i$ and every pair of profiles at $i\,k$ we have #formula("4", $display(sum_(r in F_i inter F_k) y_r + sum_(r in E_i inter F_k) p_r + sum_(r in E_k inter F_i) p'_r med gt.eq med c .)$) The three sets have sizes $6\,4\,4$. These terms count common neighbors using at least one complete join, proving (3). Taking the separate minima over the two profile lists checks all such pairs. Within a class there are already at least $10 s$ common neighbors, enough since $c lt.eq 43$.

== Realizing the joins
<ch-strip-realizing-the-joins>
If $q = q_(i k) = 0$ the degrees are at most one, so a matching works. Otherwise the total number of stubs on each side is at least #formula("", $display(s q - 14\(t + 1\)med gt.eq med 18 q\(t + 1\)med > med 2\(q + 1\)^2\,)$) since $\(q + 1\)^2\/q lt.eq t + 6$. Pair the stubs arbitrarily. For a repeated edge $x y$ choose an edge $x' y'$ with both $x y'\,x' y$ absent. At most $2\(q + 1\)^2$ edges, counted with multiplicity, are excluded by the two neighborhoods. Replace one copy of $x y$ and the edge $x' y'$ by the two absent edges. Each switch decreases the sum of multiplicities in excess of one. Realize all joins separately. This proves the lower bound by (2). $square.stroked.tiny$

== Reproduction
<ch-strip-reproduction>
From this directory run `python3 checks/check_growth.py`. The checker uses integer arithmetic and the standard library. The rows are `[g,j,L,t0,y,z,base,slope]`. A null slope specifies a singleton. Both labels and pairs of distinct intersecting labels use lexicographic order starting at zero. A move `[i,drop,add,count]` has multiplicity `count` in the base list and `v*count` in the slope list. A missing endpoint is encoded by $- 1$. There are 263 records. The largest numerator in (2) occurs at $\(g\,j\)=\(8\,0\)$. Reading off the cases in which (2) gives a numerator below 230 certifies the upper integer for 74 residue pairs at $t = 0$ and 67 at every $t gt.eq 1$.

To find such records, enumerate nearly regular graphs on seven points with $u$ edges as candidate $y$. First solve the degree and common constraints for one integral symmetric $z$. Next list all changes of one vertex preserving these inequalities against typical profiles. Solve the linear balance equations in their multiplicities, forbidding simultaneous use of two changes that would violate (4). Only the final witnesses enter the proof.

#pagebreak(weak:true)
#small(tint:ocean)[10 #h(6pt) / #h(6pt) GAP]
#v(-3pt)
= The first positive gap
<ch-gap>
Use $S\(n\,m\)$ for the double star and write #formula("", $display(h = n - 2 m - 2\,quad U = 21 n\/10 - 21 h\/46\,quad N = R\(S\(n\,m\)\)- 1 .)$)

#strong[Theorem.] For some absolute $kappa > 0$, all sufficiently large $n$ and $0 lt.eq h lt.eq kappa sqrt(n)$, #formula("1", $display(U - N = 0 quad upright("or") quad 33 / 115 lt.eq U - N lt.eq 9 / 5 .)$) Zero occurs exactly when $10 divides n$ and $46 divides h$. Both positive endpoints occur for infinitely many parameters.

The #link(<ch-strip>)[two-value bounds] put $N$ at one of the two consecutive integers $floor.l U floor.r - 1\,floor.l U floor.r$. Consequently, when $0 < { U } < 33\/115$ the smaller is forced. When ${ U } > 92\/115$ the larger is forced. At the two cutoffs the opposite choices occur. Take $n = 10 a + 2\,h = 2$ for the first and $n = 10 a + 8\,h = 0$ for the second. By #link(<ch-plateau>)[the plateau] at $D = 12$ and #link(<ch-residues>)[the residue theorem] these give $N = 21 a + 3$ and $21 a + 15$ respectively.

We prove the exclusion in (1) with a finite integer calculation. Two reductions matter. First, a graph on seven points encodes the entire deviation of the 21 class sizes. Second, even if each class mixes several types of vertices, its contributions to common neighborhoods have #strong[integer] lower bounds. The means themselves need not be integral.

== Ordinary vertices
<ch-gap-ordinary-vertices>
Use #link(<ch-period-an-ordinary-increment>)[the parameters and ordinary increment] of the periodicity theorem, shrinking $kappa$ as needed: #formula("", $display(n = 10\(S + t\)+ g\,#h(2em) h = 46 t + j\,#h(2em) 0 lt.eq g < 10\,quad 0 lt.eq j < 46\,quad g equiv j med\(mod med 2\) .)$) If $0 lt.eq U - N < 33\/115$, then #formula("", $display(N = floor.l U floor.r = 21 S + L\,quad P = 115\(U - N\)=\(483 g - 105 j - 230 L\)\/2 in { 0\,dots.h\,32 } .)$) Put $d = floor.l L\/21 floor.r$, $s = S + d$, $u = L - 21 d$, $G = g - 10 d$, $c_0 =\(j - 3 G\)\/2$. Thus $N = 21 s + u$ and $n = 10\(s + t\)+ G$.

We have a partition indexed by the pairs on seven points, with sizes $s + y_(a b)$ for integers $y_(a b)$ summing to $u$. Write $r_a = sum_(b eq.not a) y_(a b)$. Define #formula("2", $display(g_(a b) & = G - u + r_a + r_b - y_(a b)\,\
C_(a b c) & = c_0 + r_a + r_b + r_c - y_(a b) - y_(a c) - y_(b c) .)$) The first is $G$ minus the sum of offsets at labels disjoint from $a b$. The second is $u + c_0$ minus the sum at labels disjoint from the triple.

In each class take the distribution on profiles supplied by (3) of #link(<ch-period>)[§11]. It has symmetric means $theta_(b c)^a = theta_(c b)^a$ on joins $a b\,a c$, counting only the offsets from $t$. Every pair in the supports across intersecting classes is compatible. These facts follow from the homogeneous balance and the zero counts at exceptional profiles. In particular none of the arguments below assume that the actual graph has equal class sizes, or that all its vertices are ordinary.

Let $x_(a\;b) = sum_(c eq.not a\,b) theta_(b c)^a$. Define nonnegative mean slacks #formula("3", $display(b_(a b) & = g_(a b) - x_(a\;b) - x_(b\;a)\,\
e_(a\;b c) & = x_(b\;a) - theta_(a c)^b + x_(c\;a) - theta_(a b)^c - C_(a b c) .)$) The first uses the degree cap. The second compares classes $a b\,a c$. A neighbor in class $b c$ cannot contribute through a mandatory join to either class, which explains the subtractions. Every extra incidence contributes to four comparisons, so #formula("4", $display(4 sum b + sum e = 4 sum g_(a b) - 3 sum_({ a\,b\,c }) C_(a b c) = 84 G - 115 u - 105 c_0 = P .)$) Here and below $b c$ in $e_(a\;b c)$ is unordered.

== A multigraph of size P
<ch-gap-a-multigraph-of-size-p>
Set $q = 4 G - 5 u - 5 c_0$ and #formula("", $display(W_(a b) = q - r_a - r_b + 2 y_(a b) .)$) These are integers. To see they are nonnegative, put $B_a = sum_(b eq.not a) b_(a b)$, $E_a = sum_({ b\,c }) e_(a\;b c)$ and $F_(a b) = sum_(c eq.not a\,b) e_(c\;a b)$. Then #formula("5", $display(10 W_(a b) = E_a + E_b + 4 F_(a b) + 4\(B_a + B_b - 2 b_(a b)\).)$) Indeed with $I_a = sum_(b eq.not a) x_(b\;a)$ and $V_a = sum_(b eq.not a) x_(a\;b)$, (2) and (3) give #formula("", $display(B_a & = 6 G - 4 u + 4 r_a - I_a - V_a\,\
E_a & = 4 I_a - 15 c_0 - 6 r_a - 9 u\,\
F_(a b) & = V_a + V_b - 2\(x_(a\;b) + x_(b\;a)\)- 5 c_0 - 3\(r_a + r_b\)- 2 u + 3 y_(a b) .)$) Substitution proves (5).

View (5) as expressing $10 W$ as a nonnegative combination of the following 126 vectors, each with coordinate sum ten.

- A comparison slack $e_(a\;b c)$ puts one unit on each edge incident to $a$ and four units on $b c$.
- A degree slack $4 b_(a b)$ puts one unit on each of the ten edges meeting $a b$ in one point.

Their point degrees are between one and six. By (4), $W$ has size $P$ and point degrees $w_a$ satisfying #formula("6", $display(P\/10 lt.eq w_a lt.eq 3 P\/5\,quad w_a = 6 q - 2 u - 3 r_a equiv 2 P med\(mod med 3\)\,quad W_(a b) equiv P + w_a + w_b med\(mod med 2\) .)$) For the congruences use $P = 21 q - 10 u$. Thus given the parameters and $W$, (6) recovers $r_a$ and then $y_(a b)$ uniquely.

If $P = 0$, the two residues are $\(g\,j\)=\(0\,0\)\,\(5\,23\)$, with $u = 0$, $y = 0$ and all slacks zero. The second is impossible by (7) below. In the first all class sizes can equal $S$ and all extra joins can be $t$-regular, as in #link(<ch-curve>)[the local curve]. This proves the assertion about zero.

== Integer bounds on one side
<ch-gap-integer-bounds-on-one-side>
In class $a b$ let $H_(a\;b)$ be the minimum over its chosen profiles of the sum of offsets towards the five classes $a c$. Let $m_(a\;b\,c)$ be the minimum of this sum #strong[minus] the offset towards $a c$, the minimum again taken after evaluating the whole expression on one profile. Compatibility gives $m_(a\;b\,c) + m_(c\;b\,a) gt.eq C_(a b c)$. Lower one of the two integers to arrange equality in each such pair. Then #formula("7", $display(H_(a\;b) lt.eq x_(a\;b)\,quad m_(a\;b\,c) lt.eq x_(a\;b) - theta_(b c)^a\,#h(2em) sum_(c eq.not a\,b) m_(a\;b\,c) lt.eq 4 H_(a\;b)\,\
m_(a\;b\,c) + m_(c\;b\,a) = C_(a b c)\,#h(2em) U_b := sum_(a eq.not b) H_(a\;b) gt.eq ⌈1 / 4 sum_({ a\,c }) C_(a b c)⌉ .)$) For the third inequality take a profile minimizing the half sum and count each of its five coordinates four times. The last bound follows by summing and using integrality. It excludes $P = 0\,g = 5$, since $C = 4$ would imply $sum_b U_b gt.eq 7 dot.op 15 = 105$ with equality by the degree cap, so $H_(a\;b) = x_(a\;b)$ for every half. In (3) zero comparison slack gives the system $F theta = 4 upright(bold(1))$, where $F$ is the common-count matrix described below. Its unique solution is $theta = upright(bold(1))\/2$, contradicting integrality of $H_(a\;b) = 5\/2$.

There is a useful additional inequality. For a triple $T$ set #formula("", $display(d_(a b) = g_(a b) - H_(a\;b) - H_(b\;a)\,#h(2em) K_T = sum_(a b subset T) g_(a b) - 3 C_T .)$) Here $d$ is nonnegative integral. If $K_T$ is odd then #formula("8", $display(sum_(a in T) e_(a\;T\\{ a }) + sum_(a b subset T) d_(a b) gt.eq 1 .)$) Indeed assume all three $d$ vanish. Then each $x$ on these labels equals its corresponding $H$. Each of the three join means is bounded above by two integers, one at either end, #formula("", $display(l_(a\;b\,c) = H_(a\;b) - m_(a\;b\,c)\,quad l_(a\;c\,b) .)$) The sum of the six integers is $K_T$, so at least one pair differs. Summing the six differences from the respective means gives the sum of the three comparison slacks, proving (8).

== The uniform pattern at P equal to 21
<ch-gap-the-uniform-pattern-at-p-equal-to-21>
One case is short enough to give directly. When $P = 21$ and $W$ is all ones, $y = 0$, $u = 0$, and the two possibilities are $\(G\,C\)=\(4\,3\)\,\(9\,7\)$. By (7), each $U_b$ is at least $12\,27$ respectively. The sum of these seven bounds equals $21 G$, so all are tight, $d = 0$ and $x = H$ everywhere. For $\(4\,3\)$ all 35 triples have odd $K_T$. Summing (8) contradicts (4).

For $\(9\,7\)$ we have $V_a = 54 - U_a = 27$. At a fixed point $a$, on the six other points consider the symmetric array #formula("", $display(delta_(b c) = min\(l_(a\;b\,c)\,l_(a\;c\,b)\)- theta_(b c)^a #h(2em)\(b eq.not c\).)$) Its row sums are nonnegative integers since $x = H$. Their total is odd since it is twice an integer minus $V_a$. It cannot be one, as a positive entry contributes to two different rows. Thus it is at least three. Summing over $a$, this already uses all 21 units of the sum of $l - theta$ over the 210 directed positions, which by (3) and (7) equals $sum e = P$. Consequently $l_(a\;b\,c) = l_(a\;c\,b)$ everywhere.

On each triple the three equations for the sums of two $m$\'s now imply #formula("", $display(l_(a\;b\,c) = 10 - H_(b\;a) - H_(c\;a) .)$) For instance add the equations for sums involving the join at $a$ and subtract the third, using $H_(a\;b) + H_(b\;a) = 9$. Summing $l_(a\;b\,c) - theta_(b c)^a$ over $c$ gives $14 - 3 H_(b\;a) gt.eq 0$. Thus $H_(b\;a) lt.eq 4$ for all $b$, contradicting $U_a = 27$.

== The finite check
<ch-gap-the-finite-check>
Run `python3 checks/check_gap.py` from this directory. The #text(fill: ink)[checker] uses the #text(fill: ink)[certificate] with integer arithmetic only.

+ For $1 lt.eq P lt.eq 32$ enumerate nondecreasing point degrees under (6). Start each edge at its prescribed parity and fill the remaining degrees in units of two, a row at a time. Require the support of at least one generator of (5). For equal degrees keep the lexicographically greatest edge vector under permutation. The early swap test compares two later columns of equal degree agreeing on all previous rows, so it preserves a greatest representative. This gives 4,212 patterns.
+ For each supplied linear functional verify that its value on all 126 generators is nonnegative. Discard a $W$ if one such functional is negative there. This leaves 49 patterns. The preceding section covers the all-ones pattern. For each other pattern and corresponding pair $\(g\,j\)$ verify a refutation, 96 in total.
+ The starting rows in the refutations are (3) with nonnegative slacks, (7) and (8). For even $K_T$ the checker includes the trivial lower bound zero in place of one in (8). Coordinates are ordered as 105 symmetric means $theta$, 42 integers $H$ and 210 integers $m$. All coordinates have absolute value at most 5,000, as shown below.
+ A step proves $a v lt.eq B$ for an integral form in the integer coordinates. One option is to refute the additional inequality $- a v lt.eq - B - 1$ recursively. The other is to add current rows with nonnegative integer multipliers. For resulting row $A v lt.eq D$ and positive integer scale $q'$ verify #formula("", $display(D + 5000 parallel A - q' a parallel_1 < q'\(B + 1\).)$) This proves the desired bound by rounding. A final step proves $0 lt.eq - 1$. Each new inequality can be used in all images under symmetries of $W$ fixing the added branch assumptions. The checker generates those images itself.

For the coordinate bound let $F$ be the $105 times 105$ matrix taking $theta$ to the two one-sided contributions summed in each comparison in (3), before subtracting $C$. The checker multiplies one explicit integer row of absolute sum at most 144 by $F$ and obtains 24 times the first unit row. Permuting the seven points carries this identity to every row. Thus $F$ is invertible with maximum absolute row sum of its inverse at most six. Also $\|C\|lt.eq 100$ is checked and $0 lt.eq e lt.eq 32$, whence $\|theta\|lt.eq 792$. The inequalities in (7) give $m lt.eq 3168$ and $m gt.eq - 3268$ by pairing, and hence $- 4085 lt.eq H lt.eq 3960$. This completes the check and the proof of (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[11 #h(6pt) / #h(6pt) PERIOD]
#v(-3pt)
= An eventual periodicity theorem
<ch-period>
The right of the two-to-one transition allows extra edges between the 21 classes. Even when their degrees grow, the first integer correction has the following structure.

#strong[Theorem.] Write #formula("", $display(n = 10\(S + t\)+ g\,#h(2em) h = n - 2 m - 2 = 46 t + j\,#h(2em) 0 lt.eq g lt.eq 9\,quad 0 lt.eq j lt.eq 45\,)$) where $h gt.eq 0$. There exist constants $kappa > 0$, $n_0$, and positive integers $T\,Q$ such that for $n gt.eq n_0$ and $0 lt.eq h lt.eq kappa sqrt(n)$, #formula("", $display(R\(S\(n\,m\)\)= 21 S + 1 + L\,#h(2em) - 21 lt.eq L lt.eq 18 .)$) The correction $L$ depends only on $g\,j\,S med mod med Q$, and on $t$ if $t < T$ or $t med mod med Q$ if $t gt.eq T$, with the two ranges distinguished. In the notation on the left $S\(n\,m\)$ is the tree, and on the right $S$ is the quotient parameter. We prove existence of a finite table, without computing its periods or entries. #link(<ch-strip>)[The two-value theorem] narrows each entry to the two consecutive integers at and immediately below $floor.l\(483 g - 105 j\)\/230 floor.r$.

The proof uses the #link(<ch-right>)[individual join estimates]. It allows a profile represented by very few vertices to fail an inequality satisfied by the typical vertices. The central step is to realize all such exceptions with only a bounded number of additional prescribed edges at each exceptional vertex.

== Finitely many profiles
<ch-period-finitely-many-profiles>
For small enough $kappa$, the upper bound of #link(<ch-curve>)[the local curve] implies #formula("", $display(R\(S\(n\,m\)\)- 1 lt.eq floor.l 21 n\/10 - 21 h\/46 floor.r .)$) Indeed the correction from the real upper curve is $O\(h^2\/n\)$ and the linear expression has denominator dividing 230. Take the class size $S - 1$ with cyclic joins of degree $t + 1$ as in that proof for the lower bound. Condition (4) there is satisfied since $46\(t + 1 + g\/10\)- 16 g\/10 gt.eq 46 t + j$. It therefore suffices to test whether #formula("", $display(N = 21 S + L\,#h(2em) - 21 lt.eq L lt.eq 18)$) admits an avoiding coloring. By the diagonal reduction this asks for a graph of maximum degree at most $n$ with common count on distinct nonedges at least #formula("", $display(c = N - n - m - 1 = 6 S + 8 t + c_(*)\,#h(2em) c_(*) = L +\(j - 3 g\)\/2 .)$) Only $j equiv g med\(mod med 2\)$ is relevant.

For a feasible order put $s = N\/21$ and $r = n\/10 - s$. Under scaling by $1\/s$ the degree and codegree are within the threshold for #link(<ch-stability>)[stability], so there is a Kneser partition. Summing the mandatory degree constraints gives $r gt.eq 0$. Apply the lemma of #link(<ch-right>)[§7] with $p = r\/s$ and #formula("", $display(xi = max { 0\,thin 6 + 8 p + 5 p^2\/\(1 - p\)- c\/s } = O\(1\/s\).)$) The estimate is uniform already for $kappa lt.eq 1$, since $r = t + O\(1\)$ and $t^2 = O\(s\)$. Thus all class sizes are $S + y_i$, all extra degrees toward a distinct intersecting class are $t + z$, and all internal degrees are $O\(1\)$. The offsets $y_i\,z$ are bounded integers.

Fix $g\,j\,L$, the offsets $y_i$ with sum $L$, and a finite list of the #strong[occurring] profiles $tau =\(i\,z_tau\)$, one vector of ten offsets for each type in class $i$. All possibilities form a finite set. Write $i perp i'$ for distinct intersecting labels, with $A$ Kneser adjacency. Extend $z_tau$ by zeros outside $i' perp i$. Require $t + z_(tau i') gt.eq 0$ at each such coordinate and #formula("", $display(\(A y\)_i + sum_(i' perp i) z_(tau i') lt.eq g .)$) Different vertices of the same class need no common-neighbor test since they see $10 S + O\(1\)$ common vertices. Profiles $tau\,sigma$ in classes $i perp i'$ are #emph[incompatible] if #formula("1", $display(\(A "diag"\(y\)A\)_(i i') +\(A z_tau\)_(i') +\(A z_sigma\)_i < c_(*) .)$) All other pairs are compatible. The left side is the constant part of the common count before contributions from two extra edges. Incompatible profiles must have every pair of their vertices adjacent or joined by a two-edge path in the extra graph. Call profiles involved in any such incompatibility #emph[exceptional], and the rest #emph[ordinary]. Every exceptional profile has at most $C\(t + 1\)^2$ vertices, by fixing a vertex of an incompatible profile and counting paths. Here $C$ is absolute.

Let $x_tau gt.eq 1$ be the integer counts. They satisfy #formula("2", $display(sum_(tau in i) x_tau & = S + y_i\,\
sum_(tau in i) x_tau z_(tau i') - sum_(sigma in i') x_sigma z_(sigma i) & =\(y_(i') - y_i\)t #h(2em)\(i perp i'\).)$) The second equation balances the extra edges in one join. The terms $S t$ cancel. Internal edges need no balance in (2).

== An ordinary increment
<ch-period-an-ordinary-increment>
For every list that remains feasible at small enough $kappa$ and large enough $n$, the homogeneous version of (2) with $t = 0$ has a nonnegative integral solution #formula("3", $display(S = S_0 > 0\,#h(2em) x_tau = v_tau gt.eq 0\,#h(2em) v_tau = 0 upright(" on exceptional profiles") .)$) Here the constants $y_i$ are dropped on the first line of (2). Indeed, if no such uniform restriction suffices, choose failures with $kappa arrow.r 0$, $n arrow.r oo$. Pass to a single list and a limit of $x_tau\/S$. Equations (2) hold homogeneously with $S = 1\,t = 0$. The exceptional coordinates vanish since $\(t + 1\)^2\/S arrow.r 0$. This real solution can be chosen rational by solving on its positive support over the rationals and approximating the free coordinates. Clear denominators. This is a contradiction, and there are only finitely many lists.

We use the following elementary property of integral equations. For a fixed system of linear equations with integer coefficients and nonnegative integer unknowns, solutions are a finite union of translates of finitely generated additive monoids. To see it, homogenize with one additional variable $u$ equal to one. For the nonnegative real homogeneous cone, intersect with the hyperplane where the sum of coordinates is one. Every point is a convex combination of the finitely many rational points uniquely determined by their supports. Indeed if it is not unique, perturb along a kernel vector in both directions until a coordinate vanishes and use induction. Scale these rational generators to integral rays. In a nonnegative combination giving an integer point, subtract the integer parts of all coefficients times the rays. The bounded remainder is itself a nonnegative integral solution, so only finitely many such remainders are needed as further generators. With $u = 1$ exactly one summand has $u = 1$ and all others have $u = 0$. Lower bounds and linear inequalities are included by shifts and slack variables.

== Growing extra degrees
<ch-period-growing-extra-degrees>
For lists with (3) and sufficiently large $t$, mere existence of a solution to (2) is sufficient. First we may assume the total exceptional count is $O\(t + 1\)$. Apply the integral decomposition just proved, using $S\,t$ and the shifted counts $x_tau - 1$ as unknowns. Generators with a positive $t$ coordinate occur at most $t$ times in total. For any homogeneous generator with $t = 0$ and $S$ coordinate $S'$, replace every group of $S_0$ copies by $S'$ copies of (3). This preserves $S\,t$ and leaves only a bounded number of unreplaced copies. The base translate keeps each original profile present. This proves the asserted bound. In particular each class has $S - O\(t + 1\)$ ordinary vertices.

Take classes and profiles in these numbers. For every incompatible pair of profiles split each profile\'s vertices into blocks of size at most $floor.l t\/2 floor.r$, using $O\(1\)$ blocks. Write $D$ for the positive deficit in (1). For each pair of blocks, one from each profile, choose $D$ new, distinct ordinary vertices in a third class whose label intersects both labels and differs from them. There are five candidate labels. Join each chosen vertex to every vertex of both blocks. Use no helper twice. These edges are allowed extra edges and supply the missing common neighbors. Each helper uses at most $floor.l t\/2 floor.r$ edges into either class, and each exceptional vertex uses $O\(1\)$ edges in total. All are within the prescribed degrees for sufficiently large $t$.

It remains to complete each join with the required individual degrees. In a join the two residual sums agree by (2) and are $Theta\(S t\)$. Pair the remaining stubs arbitrarily. Every repeated edge can be removed by switching its new copy with a new edge whose cross pairs are absent, as in #link(<ch-curve-completing-partial-joins>)[the completion argument]. At most $O\(t^2\)$ new edges are excluded, fewer than the sum on one side, since $S\/t arrow.r oo$. This gives a simple realization. No internal edges are needed in this regime. Compatible pairs already pass by (1), and the helpers took care of every incompatible pair.

The projection of (2) on $\(S\,t\)$ is eventually periodic in both coordinates in our range. For clarity include $\(S_0\,0\)$ among the homogeneous generators. If none has positive $t$ then the attainable $t$ are bounded. Otherwise some multiple of a generator has coordinates $\(a\,b\)$ with $S_0 divides a$, $b > 0$. For each attained pair of residues modulo $\(S_0\,b\)$, fix one witness $\(S'\,t'\)$. Given large enough $t$ in this residue, add $\(t - t'\)\/b$ copies of $\(a\,b\)$. The resulting first coordinate is $O\(t + 1\)$ with the desired residue. Add copies of $\(S_0\,0\)$ to reach $S$, possible since $S\/t arrow.r oo$. Conversely every attained pair has one of these residues. This proves the assertion for all $t$ above a fixed threshold.

== Bounded extra degrees
<ch-period-bounded-extra-degrees>
Fix a remaining $t$ and a list. If (3) fails, no sufficiently large order works. Otherwise consider any realized graph at some $S'$ with this list. It can be enlarged to every sufficiently large $S equiv S' med\(mod med S_0\)$. Keep all old edges. Add $\(S - S'\)\/S_0$ copies of the vector $\(v_tau\)$ of vertex counts, with the same labels and actual prescribed degrees $t + z$. Add all mandatory edges including those to old vertices. Use extra edges on new vertices alone. Their required sums balance on each join by (3), since there are equally many new vertices per class. For each join the sum is either zero or grows without bound, with bounded maximum degree. The same switching argument realizes all these joins.

Each new vertex has an ordinary profile, so no new pair needs a repair. The common count on any old pair of distinct intersecting labels increases by at least $6\(S - S'\)$, exactly the increase in the required floor. Pairs within a class have sufficient common count at the final order. Degree caps grow by $10\(S - S'\)$. Thus one realization suffices for its eventual residue. Taking the least common multiple of the finitely many periods, and maximizing over the finite set of $L$, proves the theorem. $square.stroked.tiny$

For a finite decision procedure for the bounded-$t$ step, one can enumerate the bounded collection of exceptional vertices and all extra edges incident to them, recording the profiles of the ordinary endpoints they use. Check every incompatible pair on this record, including any common neighbors from two extra edges. Internal edges outside the record may be omitted. For each extra join only residual edges between ordinary endpoints remain. The count equations for the residual degree lists are linear. If their common sum exceeds twice the square of the maximum allowed degree in the extra graph, switching suffices. Otherwise there are boundedly many positive residual degrees on each side and one can enumerate every simple realization and impose the corresponding counts. This gives another finite union of linear systems, without any assumption that ordinary vertices sharing a profile are interchangeable as neighbors of the exceptional set.

#pagebreak(weak:true)
#small(tint:ocean)[12 #h(6pt) / #h(6pt) DEFECT]
#v(-3pt)
= The integer defect at the right of the Kneser point
<ch-defect>
Here $n$ is the degree cap, $N$ the host order, $c$ the required common count on distinct nonedges. Set #formula("", $display(Delta = 84 n - 10 N - 105 c\,#h(2em) s = N\/21\,#h(2em) r = n\/10 - s .)$) For diagonal double stars $c = N - n - m - 1$ and $Delta = 189 n + 105\(m + 1\)- 115 N$. Suppose $0 lt.eq r = o\(sqrt(s)\)$ and $Delta = O\(1\)$ as $s arrow.r oo$. Then $c = 6 s + 8 r - Delta\/105$.

== An integral multigraph of necessary slacks
<ch-defect-an-integral-multigraph-of-necessary-slacks>
Assume a sequence of graphs with these parameters. Pass to a subsequence with fixed $Delta$. #link(<ch-right>)[Right-hand rigidity] shows that class sizes $w_(a b) = s + O\(1\)$ and the extra degrees toward each of the ten neighboring classes of $a b$ in the line graph are $r + O\(1\)$, uniformly. Internal degrees are $O\(1\)$. Write $S_a = sum_(b eq.not a) w_(a b)$.

After subtracting $floor.l r floor.r$ from each extra degree toward a different class, there are only finitely many profiles. Pass to a subsequence with fixed order and cap residues, class offsets and profiles, and convergent relative frequencies. Call a profile #emph[frequent] if its limiting frequency in its own class is positive. All calculations below with unbounded symbols refer to their fixed offsets from the uniform values. In an identity with $O\(1\)$ sides after cancellation we take the limit of the bounded differences. Equivalently, work modulo $o\(1\)$ and use integrality for the final inequality.

For each extra join $a b\,a c$ let $theta_(a\;b c) = theta_(a\;c b)$ be its limiting mean degree with the common integer shift restored. Either side gives the same mean since the difference is $O\(\(r + 1\)\/s\)= o\(1\)$ by double counting. Within each of the seven stars of six labels put #formula("", $display(u_(a b)^a = sum_(c eq.not a\,b) theta_(a\;b c)\,quad U_a = sum_(b eq.not a) u_(a b)^b\,quad V_a = sum_(b eq.not a) u_(a b)^a .)$) The unused degree including any internal extras is #formula("", $display(eta_(a b) = n - N + S_a + S_b - w_(a b) - u_(a b)^a - u_(a b)^b gt.eq 0 .)$) Write $Y_a = sum_b eta_(a b)$, $eta = sum_(a < b) eta_(a b)$.

Any two frequent profiles on $a b\,a c$ have representatives at extra distance greater than two. From the first vertex only $O\(\(r + 1\)^2\)= o\(s\)$ vertices are forbidden. Thus (3) of #link(<ch-residues>)[the residue argument] in its inclusion-exclusion form applies, plus the extra neighbors at either end in classes that see the other by a required join. Average over the two independent frequent profiles. This gives #formula("1", $display(Z_(a\;b c) =  & N - S_a - S_b - S_c + w_(a b) + w_(a c) + w_(b c) - c_0\
 & + u_(a b)^b - theta_(b\;a c) + u_(a c)^c - theta_(c\;a b) gt.eq 0\,)$) where $c_0 = c$ denotes the required count to distinguish it from a point index. This also holds with the actual degrees for #strong[any] two frequent profiles chosen separately. Set #formula("", $display(P_a = sum_({ b\,c } subset\[7\]\\{ a }) Z_(a\;b c)\,#h(2em) X_(a b) = sum_(c eq.not a\,b) Z_(c\;a b) .)$) Summing all inequalities, each forced label contributes to 30 triples with one marked point, and each extra incidence is counted four times. Thus #formula("2", $display(sum_a P_a = sum_(a < b) X_(a b) = Delta - 4 eta .)$) In detail, $30 N + 4\(21 n - 10 N - eta\)- 105 c_0 = Delta - 4 eta$.

Define the integers $l_(a b)$ by #formula("", $display(l_(a b) = 2 w_(a b) - S_a - S_b + 4 n - 5 c_0 .)$) Then #formula("3", $display(10 l_(a b) = P_a + P_b + 4 X_(a b) + 4\(Y_a + Y_b - 2 eta_(a b)\).)$) Indeed, summing (1) with the marked point fixed, and then with the two other points fixed, gives respectively #formula("", $display(P_a & = 6\(N - S_a\)- 15 c_0 + 4 U_a\,\
X_(a b) & = 3\(N - S_a - S_b + w_(a b)\)- 5 c_0 + V_a + V_b - 2\(u_(a b)^a + u_(a b)^b\).)$) Use $U_a + V_a = 6 n - 4 N + 4 S_a - Y_a$ to get (3). In particular $l$ is a loopless multigraph on seven points whose edge multiplicities sum to $Delta$. For $R_a = sum_(b eq.not a) l_(a b)$, #formula("4", $display(R_a = - 3 S_a - 2 N + 6\(4 n - 5 c_0\)equiv 2 Delta med\(mod med 3\)\,#h(2em) l_(a b) equiv Delta + R_a + R_b med\(mod med 2\) .)$) A point with $P_a > 0$ is joined to all six others, and a point with $Y_a > 0$ is joined to at least five. An isolated point would force $Delta = 0$ by (3). Each $X_(a b)$ is paid for by the $P$\'s outside $a\,b$, so $X_(a b) lt.eq sum_(i eq.not a\,b) P_i$.

If $P_a = 0$ for every point, (1) must be equality for every pair of frequent profiles. Varying one endpoint, the ten relevant four-term sums are fixed throughout each class. The corresponding matrix on the ten neighboring labels is the crown adjacency (invertible), so each extra join degree is fixed and integral. Then (3) makes every positive $l_(a b)$ even, and forces $Y_a + Y_b - 2 eta_(a b) gt.eq 5$ at one pair if $Delta > 0$. Thus $Delta = 4 eta gt.eq 20$ in this case.

#pagebreak(weak:true)
#small(tint:ocean)[13 #h(6pt) / #h(6pt) GROWTH]
#v(-3pt)
= Strict growth every two steps
<ch-growth>
#link(<ch-strip>)[The two-value theorem] proves (1) for every $h gt.eq 0$ in the strip using 263 integer witnesses. Here is a second proof for large $h$ that avoids that additional finite calculation.

Put $h = n - 2 m - 2$. There are constants $kappa > 0$ and $H$ such that for all sufficiently large $n$ and #formula("", $display(H lt.eq h lt.eq kappa sqrt(n))$) we have #formula("1", $display(R\(S\(n\,m - 2\)\)< R\(S\(n\,m\)\).)$) Replacing the two steps by one fails, even for arbitrarily large $h = o\(sqrt(n)\)$. This determines how many tree shapes can attain the #link("https://github.com/colinvkim/math/blob/main/graph-theory/two-part-trees/paper.pdf#page=99")[maximum for fixed part sizes (§29)] in this strip.

== Adding one vertex
<ch-growth-adding-one-vertex>
Let $N = R\(S\(n\,m\)\)- 1$ and $c = N - n - m - 1$. If (1) fails, then by monotonicity and #link("https://arxiv.org/pdf/1605.03612v1#page=4")[the diagonal reduction] there is a graph at order $N$ with degree cap $n$ and common-neighbor floor $c + 2$ on distinct nonedges. We will construct one at $N + 1$ with cap $n$ and floor $c + 1$. This is impossible by the definition of $N$.

Use #link(<ch-period>)[the periodicity theorem] with $n = 10\(S + t\)+ g$, $h = 46 t + j$, $N = 21 S + L$. We can take $H$ so large, and $kappa$ so small, that the growing-degree argument there applies at the proposed stronger floor. For clarity, that floor raises $c_(*)$ in (1) of §11 by two. The join and class size estimates at the weaker floor still hold. There are only finitely many lists of profiles, including this threshold change. The same normalization proves (3) there since incompatible profiles have multiplicity $O\(\(t + 1\)^2\)$. Thus we can use #link(<ch-period-growing-extra-degrees>)[the integer decomposition] to choose positive counts satisfying all the balance equations with $O\(t + 1\)$ exceptional vertices in total.

We now have classes $C_i$ of sizes $S + y_i$ for bounded integers $y_i$, where $i$ runs over pairs on seven points. Disjoint labels give mandatory joins. Each vertex prescribes $t + O\(1\)$ extra neighbors in each distinct intersecting class. The prescribed sums on the two sides of every extra join agree. We need no internal edges. Between distinct intersecting classes, the common count from mandatory joins and from paths using one extra edge depends only on the endpoint profiles. This count is at least $c + 2$ unless the profiles are incompatible. Every deficit is bounded.

Choose a label $X$ for which #formula("", $display(sum_(i inter X = diameter)\|C_i\|quad upright("is even") .)$) Such a choice exists. There are 21 labels and each class is counted ten times in the sum over all choices. Let $U$ be these ten labels disjoint from $X$.

Add a vertex to $C_X$ with any occurring ordinary profile there. Such a profile exists since $S gt.double t + 1$. This changes the sums on the extra joins incident with $X$. For each such join reduce the prescription of the requisite number of old vertices of $C_X$ by one on the $X$ side, offsetting exactly the contribution of the new vertex. Take all these vertices distinct. There are only $O\(t + 1\)$ of them and every prescribed degree is positive.

== The ten classes gaining a mandatory neighbor
<ch-growth-the-ten-classes-gaining-a-mandatory-neighbor>
Each vertex over $U$ must lose one extra degree to compensate for its new mandatory neighbor. Make all these reductions on joins within $U$, in equal numbers at the two ends of every such join. Here the allowed joins form $L\(K_5\)$, a connected 6-regular graph containing a triangle.

To see that the numbers exist, start with $floor.l S\/6 floor.r$ reductions per end of each allowed join within $U$. The remaining demands at the ten labels are bounded signed integers of even total. On a connected graph containing a triangle the integer span of the unsigned edge columns $e_i + e_j$ consists of all vectors of even coordinate sum. Alternating around the triangle gives $2 e_i$ at one vertex, and along successive edges one obtains $e_j - e_i$ and $2 e_j$ at all other vertices. These generate the claimed lattice. Only boundedly many demand vectors occur, so bounded corrections suffice. The resulting numbers are nonnegative for large $S$. At each label distribute the reductions to distinct vertices, once per vertex.

Now all caps hold and all extra sums balance. Each originally compatible pair of profiles across intersecting classes needs only $c + 1$ common neighbors. Every endpoint loses at most one contribution. If both lose one, their labels must both belong to $U$ since $X$ is disjoint from every label in $U$. They then gain the new vertex as a common mandatory neighbor. Pairs within a class already have $10 S + O\(1\)$ common neighbors, which suffices.

For the originally incompatible pairs the new deficits are bounded. Retain their original profile names for this step. Split each exceptional profile into boundedly many blocks of size at most $floor.l t\/2 floor.r$. For a pair of blocks from incompatible profiles take as many fresh ordinary helpers as the maximum positive deficit for that pair, in a third class whose label meets both. Connect each to both blocks. The prescribed degrees on all extra joins are still $t + O\(1\)$. Each helper spends at most $floor.l t\/2 floor.r$ per join and each exceptional vertex spends only $O\(1\)$ in total, so the prescriptions suffice for large enough $t$. This covers even pairs that might have been edges in the original graph.

Complete the joins by #link(<ch-curve-completing-partial-joins>)[switching]. Each residual sum is $Theta\(S t\)$, each maximum degree is $O\(t\)$ and $S\/t arrow.r oo$. We obtain the required simple graph at $N + 1$, a contradiction. $square.stroked.tiny$

== Sharpness
<ch-growth-sharpness>
Choose $n = 10 a$ and $h = 46 u - 2$ with $u arrow.r oo$, $u = o\(sqrt(n)\)$. At $m - 1$ the imbalance is $46 u$, so #link(<ch-curve-upper-bound>)[the integral case of the local curve] gives $R\(S\(n\,m - 1\)\)- 1 = 21\(a - u\)$. At $m$ the linear upper bound is #formula("", $display(⌊21 \( a - u \) + 42 \/ 46⌋ = 21\(a - u\).)$) Thus the two numbers agree. At $h = 46 u$, increasing the imbalance to $46 u + 2$ gives an upper bound strictly below $21\(a - u\)$, exhibiting strict growth in one step as well.

#pagebreak(weak:true)
#set par(leading: .53em, spacing: .87em)
#small(tint:ocean)[14 #h(6pt) / #h(6pt) FLAGS]
#v(-3pt)
= An upper bound at the two-to-one ratio
<ch-flags>
Write $S\(a\,b\)$ for the double star with $a\,b$ private leaves. The following result leaves a gap to #link("https://arxiv.org/pdf/1605.03612v1#page=11")[Question 5.1 of Norin, Sun and Zhao].

#strong[Theorem.] For each integer $m gt.eq 1$, #formula("1", $display(R\(S\(2 m\,m\)\)lt.eq ⌈frac(6300 m + 2100, 1499)⌉ .)$) The upper coefficient is $4.2028018679 dots.h$ against a lower coefficient $4.2$. The earlier seven-vertex flag computation #link("https://arxiv.org/pdf/2401.01274v2#page=3")[reported here] gives $4.21526$. We use seven sampled positions with extra squares weighted by local inequalities. The verification uses only integer arithmetic.

== The graph inequality
<ch-flags-the-graph-inequality>
Let $H$ be a simple graph of order at least two. Give its vertices positive masses totaling $M = 6300$. Let $d\(x\)$ be the mass of its open neighborhood and $c\(x\,y\)$ the mass of the intersection of the two open neighborhoods. Put $D = 2998$, $C = 1803$.

#strong[Lemma.] The following two conditions cannot hold together. #formula("2", $display(d\(x\)lt.eq D quad upright("for all ") x\,#h(2em) c\(x\,y\)gt.eq C quad upright("for all distinct nonadjacent ") x\,y .)$)

Here and below in applying this lemma to equal masses, each vertex has mass $6300\/\|V\(H\)\|$. For a weighted graph with (2), every vertex has a distinct nonneighbor. Indeed, a universal vertex would have mass at least $M - D > D$, contradicting the degree bound on any other vertex. Consequently $c\(x\,x\)= d\(x\)gt.eq C$ as well. For any edge $x y$ there is a vertex $z$ outside both open neighborhoods since $2 D < M$. Then #formula("3", $display(c\(x\,y\)gt.eq c\(x\,z\)+ c\(y\,z\)- d\(z\)gt.eq 2 C - D = 608 .)$)

== A finite certificate for the lemma
<ch-flags-a-finite-certificate-for-the-lemma>
Independently sample seven positions $X_0\,dots.h\,X_6$ with probability proportional to mass, #strong[with replacement]. Give positions an edge exactly when the underlying vertices are adjacent in $H$. Repeated vertices give nonedges. The law of this labeled simple graph is invariant under every permutation.

A row of #text(fill: ink)[the certificate] specifies $t$ roots, a labeled graph $A$ on these roots, a test and integer data. The row is zero unless the graph on the first $t$ positions is $A$. Put $u = floor.l\(7 - t\)\/2 floor.r$. Take two consecutive lists of $u$ positions after the roots. On each list record the #strong[flag] formed by the roots and that list, keeping the roots fixed and ignoring the order within the list. Let $i\,j$ be the resulting flag indices. Edges between the lists are unused in this row.

For $u > 0$ the data are the rows of an integer matrix $B$ and the score before weighting is $\(B^(sans(T)) B\)_(i j)$. For $u = 0$ use the recorded nonnegative integer directly. Conditional on the actual root vertices, the two flags are independent with the same distribution $pi$. The expected unweighted score is therefore $parallel B pi parallel^2$ or the given scalar. This is also true when some roots coincide.

For odd $t$ multiply the score by 300. For even $t$ the seventh position $X_6$ is unused so far. Write $b_i$ for its adjacency indicator to root $i$. Multiply the score by the indicated test.

#figure(
  align(center)[#table(
    columns: 2,
    align: (auto,auto,),
    table.header([Mark], [Factor],),
    table.hline(),
    [One root $i$], [$D - M b_i$],
    [Two roots $i\,j$ nonadjacent in $A$], [$M b_i b_j - C$],
    [Two roots $i\,j$ adjacent in $A$], [$M b_i b_j -\(2 C - D\)$],
  )]
  , kind: table
  )

Conditional on the roots, the factor is independent of both flags. Its conditional expectation is nonnegative by (2), (3) and the identical-vertex observation. Thus #strong[each row has nonnegative expectation].

Let $F$ be the sum of the 1,779 row scores including their factors. For every labeled graph $J$ on seven vertices the certificate gives #formula("4", $display(sum_(sigma in frak(S)_7) F\(sigma J\)lt.eq - 4 thin 562 thin 166 thin 112 thin 783 thin 332 .)$) Taking expectations contradicts permutation invariance. This proves the lemma. $square.stroked.tiny$

== Checking the integer calculation
<ch-flags-checking-the-integer-calculation>
Run from the paper directory.

```sh
python3 checks/check_flags.py
```

#text(fill: ink)[The verifier] uses only the Python standard library and unbounded integers. It checks scalar signs and matrix shapes and forms the Gram matrices directly. For $0 lt.eq i < j lt.eq 6$ the bit for $i j$ is $j\(j - 1\)\/2 + i$, numbered from zero. A root graph occupies the first $binom(t, 2)$ bits. Order flags by the least integer extension mask after permuting the $u$ positions. Any fixed flag order would suffice for the nonnegative expectation argument. The two lists must use the same order.

The verifier tabulates all $2^21$ scores and traverses the orbits under a transposition and the full seven-cycle. They generate all permutations, since conjugating the transposition gives adjacent swaps. For an orbit of size $s$ its sum times $7 !\/s$ is exactly the left side of (4). There are 1,044 orbits. The maximum printed is the right side of (4). The computation covers all labeled graphs without needing any graph catalog.

The certificate contains 39 ordinary matrix rows of tests, 52 weighted matrix tests and 1,688 scalar tests. Its SHA-256 digest is `99945a4d5f6a78f038167cf84688872025948b5016c4258639c1ada5264c025a`. The inequality is independent of how the integer data were found.

== The Ramsey consequence
<ch-flags-the-ramsey-consequence>
Take $p = ceil.l\(6300 m + 2100\)\/1499 ceil.r$. Then $p gt.eq 4 m + 2$ since $\(6300 m + 2100\)\/1499 > 4 m + 1$. By #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Norin, Sun and Zhao, Theorem 2.4], a coloring at order $p$ avoiding the monochromatic double star would give a graph with closed minimum degree at least $p - 2 m$ and adjacent closed unions of size at most $3 m + 1$. Its complement $H$ would have maximum degree at most $2 m$ and at least $p - 3 m - 1$ common neighbors on each nonedge. But #formula("", $display(6300\(2 m\)lt.eq 2998 p\,#h(2em) 6300\(p - 3 m - 1\)gt.eq 1803 p)$) since $1499 p gt.eq 6300 m + 2100$. With equal masses this contradicts the lemma, proving (1). $square.stroked.tiny$

== How to search for a certificate
<ch-flags-how-to-search-for-a-certificate>
This part is optional. The search uses a numerical semidefinite relaxation with a variable for each isomorphism class of sampled graphs. The class probabilities are nonnegative and sum to one. For each test with root type fixed, the sum of its weighted flag matrices must be positive semidefinite. The same conditional independence argument proves this by testing an arbitrary linear combination of flags. The program uses symmetries of each root type to reduce the matrices. A dual vector supplies tentative nonnegative scalars and positive semidefinite matrices. Project each matrix to its nonnegative eigenspaces and round scaled square roots to integers. Reconstruct the full matrices and check (4).

The search used Clarabel 0.11.1 with the edge constraints, symmetry reduction and parameter $1/150$. The solver reached its iteration limit at 88 steps. The resulting vector gave a direction for rounding. The proof uses only the integer factors in #raw("checks/seven.json") and the exhaustive test above.

#pagebreak(weak:true)
#set par(leading: .58em, spacing: .97em)
#small(tint:ocean)[15 #h(6pt) / #h(6pt) RANGES]
#v(-3pt)
= Exact ranges on both sides of the two-to-one question
<ch-ranges>
Use private leaf counts $n gt.eq m gt.eq 3$ and set $A = max\(2 n + 2\,n + 2 m + 2\)$. The question on the interval $1.699 m < n < 3 m$ appears in #link("https://arxiv.org/pdf/2611.19632v1#page=28")[Karamchedu, Karamchedu, Klawe and Vindas-Meléndez, p. 28]. The conjectured value $A$ fails in an interior interval #link("https://arxiv.org/pdf/1605.03612v1#page=2")[Norin, Sun and Zhao, Theorem 1.3]. We prove it on two ranges that reach into the gap from opposite sides.

#strong[Theorem.] One has $R\(S\(n\,m\)\)= A$ whenever #formula("1", $display(n lt.eq min {2 m \, 427 / 250 \( m + 1 \)} #h(2em) upright("or") #h(2em) n + 1 gt.eq 67 / 25 m .)$) Thus the two coefficients are $1.708$ and $2.68$. The proof also gives a bound for every intermediate ratio.

== Three local exclusions
<ch-ranges-three-local-exclusions>
Let $H$ be a simple graph of order at least two with positive vertex masses totaling one. Write $Delta$ for its maximum open-neighborhood mass and $mu$ for the minimum common-neighbor mass on distinct nonedges. None of the following rows is possible.

#figure(
  align(center)[#table(
    columns: (23.08%, 23.08%, 23.08%, 30.77%),
    align: (auto,auto,auto,right,),
    table.header([Certificate], [Degree cap], [Codegree floor], [Largest permutation sum],),
    table.hline(),
    [#text(fill: ink)[near]], [$Delta lt.eq 427\/927$], [$mu gt.eq 250\/927$], [$- 918076920476256$],
    [#text(fill: ink)[seven]], [$Delta lt.eq 1499\/3150$], [$mu gt.eq 601\/2100$], [$- 4562166112783332$],
    [#text(fill: ink)[half]], [$Delta < 1\/2$], [$mu gt.eq 21\/67$], [$- 133332643731216$],
  )]
  , kind: table
  )

#emph[Proof.] Use the #link(<ch-flags-a-finite-certificate-for-the-lemma>)[conditional squares and integer check] with the following triples $\(M\,D\,C\)$ of total mass, degree cap and nonedge codegree floor after rescaling. #formula("", $display(\(19467\,8967\,5250\)\,#h(2em)\(6300\,2998\,1803\)\,#h(2em)\(2814\,1407\,882\).)$) The odd-root multiplier is $M\/21$ in each case. All other factors are exactly those in the certificate proof. For the third row the degree cap is strict. This ensures that every vertex has a distinct nonneighbor and that every edge has a common nonneighbor, even though $2 D = M$. The same arguments therefore give the nonnegative conditional expectations, including repeated sites.

The #text(fill: ink)[same verifier] checks all three permutation sums over every labeled seven-vertex graph. Each certificate has 1,779 tests. Each maximum is negative, proving the exclusions. $square.stroked.tiny$

== Ramsey upper bounds for every split
<ch-ranges-ramsey-upper-bounds-for-every-split>
Let $cal(P)$ be the three pairs $\(d\,c\)$ of degree cap and codegree floor in the table, in units totaling one. Then #formula("2", $display(R\(S\(n\,m\)\)lt.eq max {A \, thin min_(\(d\,c\)in cal(P)) ⌈max {n / d \, frac(n + m + 1, 1 - c)}⌉} .)$) In fact the upper bound also holds when $0 lt.eq m lt.eq n$. To see this, take $p$ equal to the right side. By #link("https://arxiv.org/pdf/1605.03612v1#page=4")[Norin, Sun and Zhao, Theorem 2.4], if $p < R\(S\(n\,m\)\)$ there is an $H$ on $p$ vertices with, for equal masses totaling one, #formula("", $display(Delta lt.eq n\/p\,#h(2em) mu gt.eq 1 -\(n + m + 1\)\/p .)$) These meet both tests for a minimizing row of the table. The strict inequality for the last row follows from $p gt.eq 2 n + 2$.

For $n lt.eq 2 m$ take $p = n + 2 m + 2$. The first row applies if $250 n lt.eq 427\(m + 1\)$, as both $n\/p lt.eq 427\/927$ and $\(m + 1\)\/p gt.eq 250\/927$ are equivalent to this inequality. For $n gt.eq 2 m$ take $p = 2 n + 2$. The last row applies if #formula("", $display(frac(n + 1 - m, 2\(n + 1\)) gt.eq 21 / 67\,quad upright("or") quad 25\(n + 1\)gt.eq 67 m .)$) For $m gt.eq 3$ the second range of (1) automatically has $n gt.eq 2 m$. This proves the upper half of (1).

== The lower constructions
<ch-ranges-the-lower-constructions>
For completeness, the classical lower bound $A$ for $n gt.eq m gt.eq 3$ can be obtained as follows. Two red cliques of orders $n + m + 1$ and $m$, with blue across them, have no red component large enough for the tree, and the blue bipartition is too small on one side. Thus $R gt.eq n + 2 m + 2$.

It remains to give an avoiding coloring on $2 n + 1$ vertices when $n > 2 m$. For even $n$ take an $n$-regular red graph on $2 n + 1$ vertices by joining cyclic offsets $plus.minus 1\,dots.h\,plus.minus n\/2$. Both colors then have maximum degree $n$.

For odd $n$ take two red cliques ${ x } union X$ and $Y$ with $\|X\|= n + 1$ and $\|Y\|= n - 1$. Between a subset $X' subset X$ of order $n - 1$ and $Y$, add a red alternating cycle through all their vertices. Within $X'$ remove the edges of a cubic graph, possible by taking a cycle on its even number of vertices and joining opposite points ($n gt.eq 7$). Remove also the edge joining the two vertices of $X\\X'$. All pairs outside the final red graph are blue.

The red degrees are $n$ except at $x$, where the degree is $n + 1$. Thus blue cannot contain the tree. A red copy would have to use $x$ as the larger center. Its partner sees at most two vertices of $Y$, so the union of the closed neighborhoods has order at most $n + 4 < n + m + 2$. This proves the lower bound and completes (1). $square.stroked.tiny$

== An extremal consequence at minimum degree one half
<ch-ranges-an-extremal-consequence-at-minimum-degree-one-half>
Let $c_inf$ be the infimum in #link("https://arxiv.org/pdf/1605.03612v1#page=12")[Norin, Sun and Zhao, Question 5.3]. It concerns the largest adjacent union divided by the order in graphs of minimum open degree strictly greater than half their order. Then #formula("3", $display(46 / 67 lt.eq c_inf lt.eq 389 / 560 .)$) Indeed the last exclusion gives a stronger finite assertion. Whenever every #strong[closed] neighborhood in an ordinary graph $G$ on $p gt.eq 2$ vertices has order strictly greater than $p\/2$, some edge has closed union strictly greater than $46 p\/67$. Otherwise $H = overline(G)$ contradicts the last row. On edges the unions of open and closed neighborhoods agree. This proves the lower bound, improving the explicit $2\/3$ in the question. The upper bound is the sparsified $L\(K_7\)$ construction of the same authors. #link(<ch-polar-a-finite-improvement-at-half-degree>)[The correlated construction] improves the upper bound to $0.69461325535 dots.h$.

This condition transfers to the #link("https://github.com/colinvkim/math/blob/main/graph-theory/host-degree/paper.pdf#page=7")[host degree problem (§6)]. For an integer $h$ with $p\/2 lt.eq h lt.eq 46 p\/67$, among $p$-vertex graphs with every adjacent union of order at most $h$ the largest minimum closed degree is exactly $floor.l p\/2 floor.r$. The upper bound was just proved. Two cliques of orders $floor.l p\/2 floor.r$ and $ceil.l p\/2 ceil.r$ attain it since $h$ is integral. The strict degree comparison is necessary at even orders.

== Computation record
<ch-ranges-computation-record>
The SHA-256 digests are #raw("adb0d3d97a2d3a11c094e22a9e99a44ff8c818cc9bf506e04ae1dbb3b142cc20") for #raw("near.json") and #raw("c738fc86c2fc2daf8642910f955e680350f9fb768a559bb393cb9db3470003c0") for #raw("half.json"). The #link(<ch-flags-how-to-search-for-a-certificate>)[search procedure] maximized a common slack in the normalized moment blocks and scalar tests. The degree and codegree parameters were $(8967/927,5250/927)$ for the first file and $(10.5,441/67)$ for the second. Both searches used 100 iterations and rounding scale $10^6$. The negative integer permutation sums certify the result independently of the solver.

#pagebreak(weak:true)
#small(tint:ocean)[16 #h(6pt) / #h(6pt) COMPRESS]
#v(-3pt)
= Bounded size at an exact degree cap
<ch-compress>
Give the vertices of a finite nonempty simple graph positive masses summing to one. Write $D$ for maximum degree and $c$ for minimum common mass at nonedges #strong[including repeats]. Degrees and common masses use open neighborhoods. An independent blowup replaces a vertex by an independent class of twins, with total mass unchanged.

#strong[Theorem.] For $0 < epsilon.alt lt.eq 1\/2$ there is a computable #formula("", $display(M = exp #scale(x: 120%, y: 120%)[$\($] O\(epsilon.alt^(- 2) log\(1\/epsilon.alt\)\)#scale(x: 120%, y: 120%)[$\)$])$) with the following properties.

- There is a weighted graph on at most $M$ vertices with maximum degree at most $D$ and nonedge floor at least $c - epsilon.alt$.
- If all original masses are $1\/n$, the new masses can be taken to be multiples of $1\/n$. Thus #strong[at the original order] there is an unweighted graph with at most $M$ distinct open neighborhoods, no larger maximum degree and a loss of at most $epsilon.alt n$ in the common count.

In particular strict degree caps are preserved even with no specified amount of slack. The new graph need not be induced in the old one. We use the same vertices several times and may delete edges. The consequences for #link(<ch-jumps>)[jumps and Ramsey numbers] use the assertion for #emph[all] caps at once.

== The groups with little slack
<ch-compress-the-groups-with-little-slack>
Put $delta = epsilon.alt\/12$. Write $f_x = upright(bold(1))_(N\(x\))$, $d_x = integral f_x$ and $c_(x y) = chevron.l f_x\,f_y chevron.r$. Call an edge soft if $c_(x y) gt.eq c - delta$, and define #formula("", $display(s_x = D - d_x +\|{ y in N\(x\): x y upright(" soft") }\|.)$) Call $x$ tight if $s_x lt.eq delta\/8$. The distance between two rows is $parallel f_x - f_y parallel_1$. When this is below $delta$, each neighbor of one missed by the other is a soft neighbor, by comparison of its two common masses. Thus on tight vertices a distance below $delta$ is at most $delta\/4$. Distance below $delta$ defines equivalence classes $X_i$ on these vertices.

Their number is bounded by #formula("1", $display(B = ⌈\( 1 + 4 \/ delta^2 \)^(ceil.l 4\/delta^2 ceil.r)⌉ .)$) Indeed let $A$ be the self-adjoint adjacency operator on $L^2$ of the vertex masses. Its squared Hilbert--Schmidt norm is at most one. For tight vertices in different classes put $u = f_x - f_y$ and $a = parallel u parallel_2^2 = parallel u parallel_1 gt.eq delta$. On all but mass at most $delta\/4$ of the symmetric difference we have $\|\(A u\)\(z\)\|=\|c_(x z) - c_(y z)\|> delta$. Hence #formula("", $display(parallel A u parallel_2^2 gt.eq 3 delta^2 a\/4 .)$) Project to eigenvalues of absolute value at least $delta\/2$. The dimension is at most $4\/delta^2$. The discarded part contributes at most $delta^2 a\/4$ to the last squared norm. By $parallel A parallel lt.eq 1$ the projected rows are separated across classes by at least $delta^(3\/2)\/sqrt(2)$. Pack balls of half this radius about representatives in the unit ball to get (1).

Choose $x_i$ of minimum $s_x$ in each group, put $s_i = s_(x_i)$, and let $K_i$ be the set of its neighbors along edges which are not soft. For every $x in X_i$, #formula("2", $display(K_i subset.eq N\(x\)\,#h(2em)\|K_i\|= D - s_i\,#h(2em)\|N\(x\)\\K_i\|lt.eq s_i .)$) The inclusion follows from the distance test. Moreover for $y in N\(x\)\\K_i$, one has $c_(x y) gt.eq c - 2 delta$. Indeed $y$ either misses $x_i$ or is a soft neighbor of it, and common masses change by at most the row distance.

== Keeping the exceptional vertices
<ch-compress-keeping-the-exceptional-vertices>
Let #formula("", $display(T_i = { y in.not K_i :\|N\(y\)inter X_i\|> delta\|X_i\|} .)$) By (2) and double counting, $\|T_i\|lt.eq s_i\/delta$. For every $x in X_i$ delete its edges to vertices outside $K_i union T_i$, in all groups simultaneously. Write $H_0$ for what remains. Every removed edge has original common mass at least $c - 2 delta$. At any vertex the total lost degree is at most #formula("3", $display(delta\/8 + sum_i delta\|X_i\|lt.eq 9 delta\/8 .)$) The first term accounts for being in a group and the sum for being at the other end. Even a very small set $T_i$ may matter to every vertex it contains. This is why we retain such edges.

In $H_0$ mark all edges with #strong[original] common mass at least $c - 2 delta$. Eventually we will delete marked edges between vertices of the same random color, using $q = floor.l 1\/delta floor.r$ colors. Write $theta = 1\/q$, so $delta lt.eq theta lt.eq 2 delta$. Under independent colors at the two ends, the mean degree of a vertex which is not tight is at most #formula("4", $display(D - theta delta\/8 .)$) Indeed each originally soft neighbor is lost with probability at least $theta$, and $theta s_x > theta delta\/8$. For $x in X_i$, the mean degree outside $K_i$ is at most $\(1 - theta\)s_i$, all of it into $T_i$. We need concentration on the scale of $s_i$ here, even if $s_i$ is very small.

== Independent sparse measures
<ch-compress-independent-sparse-measures>
Use as coordinates the constant one and the indicators of all $K_i\,T_i$, padding by zeros to $r = 2 B + 1$ coordinates. We will use the following elementary fact. A nonnegative mass assignment on any finite list of vertices is the mean of a random assignment on the same list, each outcome preserving all coordinate sums weighted by these masses and supported on at most $4 r^2$ vertices. If the masses are multiples of $1\/n$, so are the outcomes.

To prove the fact, take $m = 4 r^2$ positive entries when there are more than this many. Their $2^m >\(m + 1\)^r$ subset sums of coordinate vectors include a collision. Cancel the intersection. This gives a nonzero signed vector of coefficients $0\,plus.minus 1$ annihilating the coordinates, with both signs present. Move the masses along this vector in both directions to the first zero. Both endpoints preserve the lattice in the integral case, and the original point is a convex combination of them. Iteration proves the assertion.

Put $alpha = delta^2\/16$. Take a power of two $L$ sufficiently large that, with $M = 4 r^2 L + B L^2$, #formula("5", $display(4\/L & lt.eq alpha\/2\,#h(2em)\(B + 1\)L e^(- L\/3) < 1\,\
8 M^2 exp\(- alpha^2 L\/8\) & < 1 .)$) The least such power has $log L = O\(log B + log\(1\/delta\)\)$ since a sufficiently large fixed power of $B\/delta$ suffices. One can use strict rational upper bounds for the exponentials.

For arbitrary weights split the input into $L$ identical lists each carrying $1\/L$ of every mass. In the integral case we instead partition the $n$ vertices into $L$ lists. If $n lt.eq L^2$ keep the graph itself. Otherwise call any $T_i$ of cardinality at most $L^2$ small. Fix all entries belonging to the union of these small sets, at most $B L^2$ vertices. Choose the partition so that each list contains at most a fraction $2\/L$ of all vertices, and of each nonsmall $T_i$. Assigning vertices independently and uniformly to lists works with positive probability. For a set of size above $L^2$ the chance that a specified list exceeds twice its mean is at most $e^(- L\/3)$ by the binomial tail bound, and (5) permits the union bound. In the arbitrary-weight proof no set is called small and no entries are fixed.

On each list apply the elementary fact to the entries which are not fixed. Restore the fixed entries. Choose these random assignments independently and give each list one independent uniform color. The resulting measure preserves $\|K_i\|\,\|T_i\|$ exactly, even list by list, and has at most $M$ positive entries. Vertices in different lists count as distinct even when they come from the same original vertex. Use $H_0$ on these entries by original adjacency and remove the marked edges within each color. This defines a simple graph on the new support.

== Concentration with the cap intact
<ch-compress-concentration-with-the-cap-intact>
Consider an entry or a pair of entries of positive mass. Condition on the complete outcomes and colors of the one or two lists containing the specified entries. For a degree or a common mass, contributions of the other lists are independent in $\[0\,2\/L\]$ with individual range lengths summing to at most one. The same is true for a degree into a nonsmall $T_i$ after division by $\|T_i\|$ if positive, by preservation on each list.

The conditional mean of the sum over these other lists is computed using the original masses on them and a fresh color on each. In the corresponding calculation on all lists, replace the colors of the contributing lists by fresh ones even at the conditioned lists, keeping endpoint colors fixed. Using the actual contribution there instead changes the comparison by at most $4\/L$ in either direction. Hoeffding\'s inequality therefore bounds the probability of error greater than $alpha$ from this full comparison by $2 exp\(- alpha^2 L\/8\)$. Indeed the sum of squared range lengths is at most $2\/L$, and we need deviation at least $alpha\/2$.

For a vertex outside the groups, (4) plus $alpha$ suffices. For $x in X_i$ the degree coming from $K_i$ is at most $D - s_i$. Outside $K_i$ the degree is zero if $\|T_i\|= 0$, and at most $s_i$ deterministically if $T_i$ is small, since every mass there was fixed. Otherwise its contribution is at most #formula("", $display(\(1 - theta\)s_i + alpha\|T_i\|lt.eq\(1 - theta + alpha\/delta\)s_i lt.eq s_i)$) on success of the normalized test. These give the required degree bound.

For every new nonedge, including repeats, the original common mass is at least $c - 2 delta$. By (3) at most $9 delta\/4$ of it was lost in passing to $H_0$. A new color in the comparison loses at most $2 theta$ more in expectation, regardless of the two endpoint colors. Thus the common mass is at least #formula("", $display(c - 2 delta - 9 delta\/4 - 2 theta - alpha > c - epsilon.alt)$) on success. The nonedge test itself depends only on the conditioned lists.

For clarity in the union bound, number the positive entries within each list, padding with empty slots up to the deterministic bound of $4 r^2$ plus its number of fixed entries. Whether a slot is occupied, which test applies and which vertex it represents are determined by the corresponding conditioned lists. There are at most $M$ slots in total. Removing the conditioning and applying (5) proves simultaneous success. The lattice statement follows by blowing each positive entry of mass $j\/n$ up to $j$ twins. This proves the theorem. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[17 #h(6pt) / #h(6pt) JUMPS]
#v(-3pt)
= Where the limiting Ramsey number is constant
<ch-jumps>
For $0 lt.eq d lt.eq 1$ let $F\(d\)$ be the supremum of the minimum common mass on nonedges, including repeats, under maximum degree at most $d$. Use finite nonempty simple graphs with positive masses totaling one. For $d > 0$ write $F\(d -\)$ for the corresponding supremum under a #strong[strict] cap.

== The two limits at every cap
<ch-jumps-the-two-limits-at-every-cap>
#strong[Theorem.] The function $F$ is right continuous. Every discontinuity is a jump from the left at a rational number. There are uniform effective approximations to $F$ and its left limits, by finitely many linear programs. In particular at a rational cap both values are computable reals.

Here are the details. For each simple graph $H$ let $A$ be its adjacency matrix, $C$ the matrix with rows $\(A_(x z) A_(y z)\)_z$ for nonedges $x y$ including repeats. On the closed probability simplex set #formula("", $display(a_H = min_w max_x\(A w\)_x\,#h(2em) f_H\(d\)= max_(w : thin A w lt.eq d upright(bold(1))) min_(x y)\(C w\)_(x y) quad\(d gt.eq a_H\).)$) Zero entries of $w$ cause no problem. Dropping their vertices deletes constraints. For a fixed $H$, $a_H$ is rational and $f_H$ is continuous piecewise affine on its closed domain, with rational data. Project the rational polytope #formula("", $display({\(w\,d\,c\): w gt.eq 0\,med sum w = 1\,med 0 lt.eq c\,d lt.eq 1\,med A w lt.eq d upright(bold(1))\,med C w gt.eq c upright(bold(1)) })$) onto the last two coordinates and take its upper boundary. Rational weights suffice for the supremum at every $d$. At a rational cap the program has a rational optimum. For irrational $d$ in the domain, $d > a_H$ and one can approach from below by rational caps. Rational masses are equivalent to equal weights after replication. Repeats are essential for this assertion.

Let $F_M$ be the maximum of $f_H$ over graphs of order at most $M$ with $a_H lt.eq d$. Its left limit uses $a_H < d$ with the same objective evaluated at $d$. The #link(<ch-compress>)[compression theorem] gives simultaneously #formula("1", $display(0 lt.eq F\(d\)- F_M\(d\)lt.eq epsilon.alt\,#h(2em) 0 lt.eq F\(d -\)- F_M\(d -\)lt.eq epsilon.alt)$) for its explicit $M\(epsilon.alt\)$, the second estimate for $d > 0$. In the strict version one may also mix with a minimizer for $a_H$ to approach the optimum. Each $F_M$ is right continuous and continuous off the rational numbers $a_H$. Uniform convergence proves the assertions. Indeed a jump larger than $epsilon.alt$ must be at one of those finitely many $a_H$. At the endpoints $F\(0\)= 0$ and $F\(1 -\)= F\(1\)= 1$ by complete graphs.

For $d < 1\/2$ this identifies the upper boundary of the #link("https://arxiv.org/pdf/1605.03612v1#page=5")[valid region of Norin, Sun and Zhao, §3] at first coordinate $1 - d$ as precisely $F\(d\)$. Complementation identifies the finite inequalities, since every vertex has a distinct nonneighbor in a graph of order at least two under this cap. Taking the closure allows the cap to approach $d$ from above, which does not change the value. In particular, at fixed $d < 1\/2$ every height strictly below the boundary is directly valid. We make no such assertion at the boundary itself. #link("https://arxiv.org/pdf/1605.03612v1#page=12")[Question 5.3] has value $1 - F\(1\/2 -\)$ by #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=7")[the union reduction (§6)]. Equation (1) is a terminating approximation procedure for this number. It is much too large to resolve the small #link(<ch-polar>)[remaining numerical interval] by enumeration.

== A necessary finite graph at every jump
<ch-jumps-a-necessary-finite-graph-at-every-jump>
Suppose $c > F\(d -\)$ is a floor achieved with cap $d$. Fix $0 < delta < min\(1\/2\,c - F\(d -\)\)$. In every witness let $R$ consist of vertices of degree $d$ all of whose incident edges have common mass #strong[less] than $c - delta$. Merge twins in $R$, retaining one representative per row. Then $\|R\|lt.eq B$ with $B$ as in #link(<ch-compress-the-groups-with-little-slack>)[\(1) of the group argument], using this $delta$. Indeed these vertices have score zero, and two in the same group must be twins.

#strong[Proposition.] There is a probability measure $q$ supported on $R$ such that #formula("2", $display(q\(N\(y\)\)= d #h(2em) upright("for every ") y .)$) In particular the induced graph on the support of $q$ is weighted regular of degree $d$, and in lowest terms the denominator of $d$ is at most $\(B + 1\)^(\(B + 1\)\/2)$.

First suppose some probability vector $w'$ on the full vertex set gives degree strictly below $d$ to every row of $R$, including the possibility $R = diameter$. Mix a sufficiently small positive proportion of $w'$ into the original masses. Rows originally below the cap remain strictly below, as do the rows of $R$ and their twins. To treat the other rows choose a large fixed integer $t$. Replace each vertex by $t$ equal copies and on every edge of original common mass at least $c - delta$ delete the matching of like-indexed copies. Every remaining originally saturated row has at least one such edge, so for fixed $t$ and small enough mixing all degrees are strictly below $d$. Every new nonedge had common mass at least $c - delta$ originally. Losses cost at most $2\/t$ plus the mixing proportion. Choosing $t$ first, this contradicts the definition of $F\(d -\)$.

Thus the convex hull of the neighborhood columns restricted to $R$ is disjoint from the open orthant of vectors strictly below $d upright(bold(1))$. Separation gives a nonnegative normal, normalized to a probability $q$, with $q\(N\(y\)\)gt.eq d$ for all $y$. The average in the original masses is exactly $d$ by the degrees of $R$. This gives (2). On the support of $q$ the equations $A q = d upright(bold(1))$, $sum q = 1$ determine $d$ uniquely, even among signed solutions. Multiply any second solution by the first using symmetry. Taking a nonsingular basis minor and using Cramer\'s rule and Hadamard\'s inequality gives the denominator bound.

This regular induced graph certifies the obstruction to lowering the degree. Its own common masses with weights $q$ need not agree with the original ones. For any bounded set $Y$ of vertices, if every neighborhood restricted to $Y$ agrees with that of some vertex of $Y$, its mass can instead be transferred to such a vertex. This preserves every degree and common mass for vertices of $Y$. Equation (2) alone does not assert this extra property.

== The plateau formula
<ch-jumps-the-plateau-formula>
Let $Phi\(1\,z\)$ be the limiting Ramsey number of a most balanced bistar of order asymptotic to $z s$ against the star with $s$ leaves, divided by $s$, with $z > 0$. Use #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=8")[Theorem D of _Ramsey numbers of bistars against stars_ (§7)], so $Phi\(1\,z\)$ is the supremum of $min\(1\/D\,z\/\(1 - c\)\)$ over finite graphs of cap $D$ and nonedge floor $c$, with $1\/0 = oo$.

#strong[Theorem.] For $u > 1$, $d = 1\/u$, #formula("3", $display(Phi\(1\,z\)= u quad arrow.l.r.double quad u\(1 - F\(d\)\)lt.eq z lt.eq u\(1 - F\(d -\)\).)$) Thus the nondegenerate constant intervals correspond exactly to jumps, and all their heights are rational.

Indeed $Phi\(1\,z\)> u$ is equivalent to $F\(d -\)> 1 - z\/u$ by using both strict inequalities. A sequence approaching a scale at least $u$ gives $F\(d\)gt.eq 1 - z\/u$ by right continuity. That inequality also suffices for scale at least $u$, by taking graphs at cap $d$ approaching the supremum. This proves (3).

For the diagonal problem, in units of the larger leaf count $n$, set $z = 1 + m\/n$. The limiting value is $max\(2\,2 z - 1\,Phi\(1\,z\)\)$ by #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=9")[the diagonal reduction (§8)]. Hence every constant interval again has rational height. For an interval at height above two the same level set (3) is simply restricted by $2 z - 1 lt.eq u$ and $1 lt.eq z lt.eq 2$. At height two use $Phi\(1\,z\)gt.eq 2$ for $z gt.eq 1$ from the complete balanced bipartite graph.

=== Exact orders inside a plateau
<ch-jumps-exact-orders-inside-a-plateau>
Take a compact subinterval of the interior in (3) and set $K = s - 1$, $h = ell - 1$, with $h\/K$ in that subinterval. Let $P\(ell\,s\)$ be the Ramsey number against the star of the most balanced bistar on $ell$ vertices. Uniformly as $K arrow.r oo$, #formula("4", $display(P\(ell\,s\)- 1 lt.eq floor.l u K floor.r\,#h(2em) P\(ell\,s\)- 1 = u K + O\(1\).)$) For some fixed positive integer $L$ we have equality with $u K$ whenever $L divides K$.

Indeed #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=4")[the finite formula (§3)] gives the largest order supporting degrees at most $K$ and common counts at least the order minus $h$ on distinct nonedges. This order exceeds $K + 1$ for large $ell$, so we can include repeats. Thus it is at most $K Phi\(1\,h\/K\)= u K$. Choose one finite unweighted graph of order $v$ at cap $d$ whose floor strictly exceeds every required $1 - h\/\(u K\)$ on the compact subinterval. Its maximum degree fraction must be $d$, since the required values exceed $F\(d -\)$. Equal independent blowups to order $v floor.l u K\/v floor.r$ suffice. Indeed at this smaller order the required fraction only decreases. Take $L = d v$.

The identity $R\(S\(n\,m\)\)= max\(2 n + 2\,n + 2 m + 2\,P\(n + m + 2\,n + 1\)\)$ for $n gt.eq m gt.eq 3$ transfers (4) to the diagonal problem when the two linear terms stay strictly below the limiting height. #link(<ch-arithmetic>)[The arithmetic refinement] deals with orders at bounded distance from $u K$.

#pagebreak(weak:true)
#small(tint:ocean)[18 #h(6pt) / #h(6pt) ARITHMETIC]
#v(-3pt)
= A periodic approximation on every rational line
<ch-arithmetic>
Let $C\(n\,k\)$ be the largest possible minimum common count on nonedges of a simple graph on $n$ vertices with maximum degree at most $k$. Count repeats. When $k < n - 1$ they have no effect. Use the #link(<ch-jumps>)[weighted supremum $F$] for comparison.

== Effective approximation at the given order
<ch-arithmetic-effective-approximation-at-the-given-order>
#strong[Theorem.] Fix integers $a > p > 0$, $b\,q$. Put #formula("", $display(n = a t + b\,#h(2em) k = p t + q\,#h(2em) d = p\/a\,#h(2em) u_t = C\(n\,k\)\/n .)$) For every rational $epsilon.alt > 0$ there is an algorithm giving integers $P\,T > 0$ and rational numbers $v_0\,dots.h\,v_(P - 1)$ such that #formula("1", $display(\|u_t - v_(t med mod med P)\|lt.eq epsilon.alt #h(2em)\(t gt.eq T\).)$) In particular the limsup and liminf are computable. Both are in $\[F\(d -\)\,F\(d\)\]$. The sequence tends to $F\(d -\)$ if $q < d b$ and to $F\(d\)$ at every continuity point. For $b = q = 0$ its limsup equals $F\(d\)$.

To prove this, use #link(<ch-compress>)[integer compression] with tolerance $min\(epsilon.alt\/3\,1\/4\)$. Restrict to blowups of graphs $H$ of order at most the resulting $M$, with multiplicities $x_i$ positive integers. On this finite list we maximize #formula("2", $display(min_(i j)\(C x\)_(i j)\/n\,#h(2em) sum_i x_i = n\,#h(2em) A x lt.eq k upright(bold(1)))$) using the matrices of #link(<ch-jumps-the-two-limits-at-every-cap>)[the two-limit theorem]. The maximum differs from $u_t$ by at most $epsilon.alt\/3$ for every $t$ with $0 lt.eq k < n$. This preserves the given order and cap even when $k - d n$ is negative.

If $a_H > d$ the template is eventually infeasible. Otherwise take a rational optimum $w$ for $f_H\(d\)$. Its zero coordinates are allowed in this step even though (2) uses strictly positive entries. Choose a positive period $P_H$ making $P_H a w$ integral. On each progression modulo $P_H$, test for the existence of #strong[one] feasible $\(t_0\,x_0\)$ in (2) with $t_0 gt.eq 0$, $0 lt.eq k < n$. This is integer linear feasibility. A feasible point supplies #formula("", $display(\(t_0 + j P_H\,med x_0 + j P_H a w\)#h(2em)\(j gt.eq 0\).)$) Its objective is at least $f_H\(d\)- n\(t_0\)\/n\(t\)$. Every feasible point has objective at most $f_H\(k\/n\)$. Continuity on the domain and the explicit affine pieces give a computable threshold for error at most $epsilon.alt\/3$ from $f_H\(d\)$ on the feasible progression. A common period and maximum over the finite list now prove (1). The single empty-edge template ensures a value on every large order.

For the upper limit use $u_t lt.eq F\(k\/n\)$ and right continuity, or $u_t lt.eq F\(d -\)$ when $q < d b$. For the lower limit take any fixed unweighted graph with degree fraction strictly below $d$. Replicating its vertices as equally as possible fits the cap and costs $o\(1\)$ in the normalized floor. Take the supremum. For $b = q = 0$ use orders divisible by the order of any fixed graph with degree fraction at most $d$, then take the supremum again. This proves all the claims.

== What is determined by residues
<ch-arithmetic-what-is-determined-by-residues>
For a sequence of integers tending to infinity and eventually fixed modulo each positive integer, the numbers $u_t$ converge. Indeed (1) makes their oscillation arbitrarily small. Specify consistent residues modulo all integers. Such a sequence exists by using their values modulo $j !$ and adding sufficiently large multiples of $j !$. Its limit is independent of the choice, again by (1). Conversely, any subsequence has a further one with eventually fixed residues by successive extraction and diagonalization. Thus the residue limits give the entire set of subsequential limits. They are uniformly approximated by finite tables. A single finite table of #emph[exact] limits is not asserted.

For example take $k = floor.l d n floor.r$ at a rational jump $d$ with reduced denominator $v$. On the orders not divisible by $v$ the limit is $F\(d -\)$. Multiples of $v$ have limsup $F\(d\)$. For $d = 10\/21$ the latter sequence is constant at $2\/7$ by the #link(<ch-boundary>)[balanced construction]. The gap is genuine by #link(<ch-stability>)[stability].

More can happen for rounding up. At $n = 21 t + 2 g$, $k = 10 t + g$, $0 lt.eq g lt.eq 9$, one has $k = ceil.l 10 n\/21 ceil.r$. For $g = 0\,4\,6\,7\,8\,9$ the sequence tends to $2\/7$. For $g = 1\,2\,3\,5$ even its limsup is strictly smaller. Indeed the #link(<ch-residues-the-slack-graph>)[slack equations and constructions] at total slack $21 k - 10 n = g$ give the first set of cases with common counts $6 t + O\(1\)$, and right continuity gives the upper bound. A subsequence approaching $2\/7$ in the other cases would have a complete-join partition by stability, hence integer slacks summing to $g$. For odd $g < 7$ the seven point degrees would all be at least two by congruence, and for $g = 2$ any nonzero degree would be at least four and at most two. These are impossible.

== A bounded correction at any jump
<ch-arithmetic-a-bounded-correction-at-any-jump>
In fact the precision-dependent periods in (1) can be replaced by #strong[one period] away from the lower endpoint.

#strong[Theorem.] Fix $F\(d -\)< theta < 1$. There is an integer $L = L\(d\,theta\)$ such that $max\(theta\,u_t\)$ converges on every residue class modulo $L$. The set of subsequential limits of $u_t$ is countable. Its only possible accumulation point is $F\(d -\)$.

We prove a uniform lattice assertion for graphs $H$ with $a_H lt.eq d$ and $f_H\(d\)> theta$. All matrices below refer to $H$. Let #formula("", $display(cal(P) = { x gt.eq 0 : upright(bold(1))^top x = 1\,med A x lt.eq d upright(bold(1)) } .)$) Call a row forced if $\(A x\)_j = d$ throughout $cal(P)$, and denote this set of rows by $J$. Choose rational $x$ in the relative interior of $cal(P)$ with floor above $theta$, as close to $f_H\(d\)$ as desired. Mix a rational optimum with a sufficiently small proportion of the average of all vertices of the polytope. Then all unforced rows have strict slack. Write $I$ for the support of $x$ and $Z$ for its complement. Even vertices in $Z$ are tested by the matrix $C$ in the floor constraint.

#strong[Correction lemma.] There exists a probability vector $w$ supported on $I$ with $\(A w\)_j = d$ on $J$ and $L w$ integral. The number $L$ depends only on $d$ and the lower bound $theta$, even if the graph has arbitrarily many vertices. No inequality on other rows is required of $w$.

=== The dual with zero masses
<ch-arithmetic-the-dual-with-zero-masses>
Fix $0 < delta < min\(1\/2\,theta - F\(d -\)\)$. Call an edge soft if its common mass under $x$ is at least $theta - delta$. Multiply its two adjacency entries by $1 - 1\/m$, where $m$ is so large that $theta - delta - 2\/m > F\(d -\)$. Write $A'$ for this symmetric fractional matrix. For #strong[any] $T subset.eq Z$, let $S = I union T$. There is a probability vector $y_T$ on $S$ such that #formula("3", $display(\(A' y_T\)_i gt.eq d quad\(i in S\)\,#h(2em)\(A' y_T\)_i = d quad\(i in I\).)$) Vectors on a subset are extended by zero.

Indeed $A' x lt.eq d upright(bold(1))$. No probability on $S$ can have all its $A'$-degrees on $S$ strictly below $d$. Otherwise mix a small positive proportion into $x$ and replace every vertex of $S$ by $m$ identical copies of equal mass within the class. On soft edges delete the matching of like-indexed copies. Discard zero masses. Degrees are the $A'$-degrees, strictly below $d$. At original nonedges and at all new nonedges, including repeats, common masses exceed $F\(d -\)$, as they start at least at $theta - delta$ before the mix and lose at most the mixing proportion plus $2\/m$. This is impossible. Finite minimax now supplies the first part of (3). Taking the inner product with $x$ gives equality on $I$ by symmetry.

There exists a single probability vector $z$ on $I$ with #formula("4", $display(A' z gt.eq d upright(bold(1))\,#h(2em)\(A' z\)_i = d quad\(i in I\).)$) To see this, form the compact convex set of vectors $p =\(A' z - d upright(bold(1))\)\|_Z$ for probabilities $z$ on $I$ meeting the equalities in (4). It is nonempty by (3) at the empty set. If it misses the nonnegative orthant, strict separation gives $alpha gt.eq 0$ with $alpha^top p < 0$ on this whole set. Choose such a vector with minimum support $T$. For each of these $z$, #formula("", $display(d = z^top A' y_T = y_T^top A' z = d +\(y_T\|_Z\)^top p .)$) If $y_T$ has any mass on $T$, subtract a positive multiple of $y_T\|_Z$ from $alpha$ until a first coordinate vanishes. The smaller support still gives strict separation. Thus $y_T$ is supported on $I$. But then $y_T$ itself gives a vector $p$ nonnegative on $T$ by (3), a contradiction.

=== Merging rows only where needed
<ch-arithmetic-merging-rows-only-where-needed>
For every forced $j$ there is a probability vector $y$ with $y_j > 0$ and $A y gt.eq d upright(bold(1))$. Indeed there is no $lambda gt.eq 0$ with $\(d upright(bold(1)) upright(bold(1))^top - A\)lambda gt.eq e_j$, as normalization would contradict forcing. Farkas\' lemma gives the assertion. We have $\(A y\)_i = d$ on $I$ by averaging against $x$. Now $A z gt.eq A' z gt.eq d upright(bold(1))$ and $z^top A y = d$, so #formula("5", $display(\(A z\)_j =\(A' z\)_j = d #h(2em)\(j in J\).)$) To bound the support needed for these equations, observe that $x^top A' z = d$ and $A' x lt.eq A x lt.eq d upright(bold(1))$. Thus each vertex of positive $z$-mass has degree $d$ under $x$ with no soft neighbor in $I$. By (5) it also has no soft neighbor in $J$.

With masses $x$ on $I$, the #link(<ch-compress-the-groups-with-little-slack>)[separation bound] therefore gives at most $B = B\(delta\)$ distinct neighborhoods on $I$ among the positive entries of $z$. Two such vertices agreeing on $I$ must agree on $J$ too. Otherwise a vertex of $J$ has the same common mass with both, but a nonedge requires at least $theta$ and the edge has less than $theta - delta$. Merge the entries of $z$ by their rows on $I$, placing each combined weight on a representative. The forced equations survive. On the resulting at most $B$ columns choose a basic feasible solution of these equations, nonnegativity and the unit sum. Cramer\'s rule gives a denominator dividing the denominator of $d$ times the absolute determinant of a nonsingular zero-one matrix of order at most $B$. We can take $L$ to be the denominator of $d$ times the least common multiple of the positive integers up to $ceil.l B^(B\/2) ceil.r$. This proves the lemma.

=== Passing from one order to the full progression
<ch-arithmetic-passing-from-one-order-to-the-full-progression>
Suppose the limsup $lambda$ of $u_t$ along a class modulo $L$ is above $theta$. For arbitrarily small $xi > 0$, compress along a subsequence approaching $lambda$, with tolerance $xi$. Some fixed graph $H$ occurs infinitely often for this tolerance. Compactness of the simplex in (2) gives $a_H lt.eq d$ and $f_H\(d\)gt.eq lambda - xi > theta$. Choose the preceding $x$ with floor at least $f_H\(d\)- xi$, and a multiple $P$ of $L$ with $a P x$ integral. Take any one seed $\(t_0\,x_0\)$ from this subsequence for $H$. For every sufficiently large $t$ in the residue class, write #formula("", $display(t = t_0 + m P + j L\,#h(2em) 0 lt.eq j < P\/L\,#h(2em) X = x_0 + m a P x + j a L w .)$) The integer vector $X$ is positive of sum $n\(t\)$. Forced rows cost exactly $p\(m P + j L\)$ in addition to the seed, where $p = a d$ is the slope of $k$. Every other row has growing slack from $x$ which absorbs the bounded correction from $w$. Hence $X$ is feasible and gives limiting floor at least $lambda - 2 xi$. The period $L$ is independent of $xi$, proving convergence on the entire class. The other classes have limsup at most $theta$ and cause no difficulty after truncation. Sending $theta$ down to $F\(d -\)$ proves the assertion about accumulation points. $square.stroked.tiny$

== Application to Ramsey numbers
<ch-arithmetic-application-to-ramsey-numbers>
Stay on a compact subinterval of the open plateau in #link(<ch-jumps-the-plateau-formula>)[\(3) of the plateau formula], of height $u > 1$. Use $K = s - 1$, $h = ell - 1$. By #link(<ch-jumps-exact-orders-inside-a-plateau>)[the bounded-error estimate] there are only boundedly many orders #formula("", $display(n = floor.l u K floor.r - j\,#h(2em) j gt.eq 0)$) to test. The bound on $j$ is effective given rational endpoints in the interior and the rational $u$. One can search for the fixed graph in that proof using strict slack in the floor. By splitting $K$ into progressions modulo the denominator of $u$, (1) gives periodic approximations to $C\(n\,K\)\/n$ at every such order.

If $h\/K arrow.r z$ in the interval and $1 - z\/u$ lies outside all these sets of subsequential limits, the exact difference $floor.l u K floor.r + 1 - P\(ell\,s\)$ is eventually a function of $K$ modulo a fixed integer. Indeed the tests $C\(n\,K\)\/n gt.eq 1 - h\/n$ have right sides converging to $1 - z\/u$. Choose the accuracy in (1) smaller than one fourth of the minimum distance to the finitely many compact sets. Each test is then constant on each sufficiently late progression. At a limit point this argument gives no decision. In particular, it alone does not give the exact Kneser corrections of #link(<ch-residues>)[the residue theorem] or #link(<ch-period>)[the periodicity theorem].

There are only #strong[finitely many exceptional ratios] on the specified compact subinterval. Indeed the required values $1 - z\/u$ have minimum strictly greater than $F\(\(1\/u\)-\)$. The convergence theorem gives only finitely many subsequential limits there for all the progressions and offsets combined. On each remaining interval between these ratios the same table works uniformly on compact subsets. Over the full open plateau the possible exceptions are locally finite. No effectivity of the exact list of exceptions is claimed.

#pagebreak(weak:true)
#small(tint:ocean)[19 #h(6pt) / #h(6pt) POLAR]
#v(-3pt)
= Correlated joins for double stars
<ch-polar>
In #link("https://arxiv.org/pdf/1605.03612v1#page=12")[Question 5.3] Norin, Sun and Zhao ask for the infimum $c_inf$ of the largest adjacent neighborhood union, as a fraction of the order, in graphs of minimum degree strictly greater than half the order. They give $c_inf lt.eq 389\/560$ using the line graph of $K_7$. We obtain #formula("1", $display(46 / 67 lt.eq c_inf lt.eq c_(*) = 122682468112673041 / 176619819975217920 = 0.69461325535 dots.h < 389 / 560 .)$) The #link(<ch-ranges-an-extremal-consequence-at-minimum-degree-one-half>)[lower bound] uses a certificate. The upper bound here is constructive. The same method improves the independent-join construction over a whole interval of leaf ratios. At ratio two it gives no gain.

== A product for common neighborhoods
<ch-polar-a-product-for-common-neighborhoods>
Give all vertices equal mass with total one. Use open neighborhoods in a graph $H$. Call $\(d\,c\)$ attainable if the graph is regular of degree fraction $d$ and #strong[every] nonadjacent pair including repetitions has common-neighbor fraction at least $c$. We will also use limits of attainable pairs.

Take a $k$-regular base $B$ on $v$ labels. Suppose distinct nonadjacent labels have at least $mu$ common neighbors. Take a graph $J$ attaining $\(x\,y\)$ with $0 lt.eq y lt.eq x$. On $V\(B\)times V\(J\)$ put no edges within a label. Between distinct labels put a complete join for a base edge, and use adjacency of the two $J$ coordinates otherwise. Use the same $J$ for every such join. Then the pair #formula("2", $display(d & = frac(k +\(v - 1 - k\)x, v)\,\
c & = 1 / v min { k\,med mu + 2\(k - mu\)x +\(v - 2 - 2 k + mu\)y })$) is attainable. The formula passes to limits by continuity.

Indeed pairs within one label see $k$ whole classes. For a nonedge across distinct labels the two inner coordinates are nonadjacent, possibly equal. Classes adjacent to both labels contribute one each. Those adjacent to just one contribute $x$, and each of the others outside the two labels contributes at least $y$. If the actual common count of the two labels is $m gt.eq mu$, the change in the numerator is $\(m - mu\)\(1 - 2 x + y\)$. This is nonnegative if $x lt.eq 1\/2$. For $x > 1\/2$ the first two groups alone give $m + 2\(k - m\)x gt.eq k$, which suffices.

In #link("https://arxiv.org/pdf/1605.03612v1#page=5")[Norin, Sun and Zhao, Lemma 3.1] the independent construction in the opposite color corresponds to $y = x^2$ in the second term. Using one graph across the joins allows $y > x^2$ precisely where the outer pair is a nonedge. This can raise the bound whenever a third common nonneighbor exists and the cap $k$ in (2) is slack.

== The inner graphs
<ch-polar-the-inner-graphs>
For an odd prime $q$ take the #link("https://aeb.win.tue.nl/drg/graphs/VO.html")[elliptic affine polar graph $V O^(-)\(4\,q\)$]. Write #formula("", $display(V = q^4\,quad K =\(q - 1\)\(q^2 + 1\)= frac(V - 1, q + 1)\,#h(2em) U = q\(q - 1\)\,#h(2em) L = V - 1 - K .)$) The graph has degree $K$ and common count $U$ on distinct nonedges. Here is an elementary verification.

Choose a nonsquare $a$ in $bb(F)_q$ and put $Q\(z\)= z_1 z_2 + z_3^2 - a z_4^2$. Join distinct vectors when their difference has $Q = 0$. The directions of nonzero such vectors have representatives #formula("", $display(\(1\,- s^2 + a t^2\,s\,t\)quad\(s\,t in bb(F)_q\)\,#h(2em)\(0\,1\,0\,0\).)$) This gives $K$. For $Q\(z\)eq.not 0$, a common neighbor of zero and $z$ on direction $u$ must be $alpha u$ with $alpha\(Q\(z + u\)- Q\(z\)- Q\(u\)\)= Q\(z\)$. There is exactly one such nonzero $alpha$ unless the coefficient vanishes. For $z_1 = 0$ this happens on an affine line of $q$ pairs $\(s\,t\)$ and on the last direction. For $z_1 eq.not 0$ it happens just when #formula("", $display(\(z_1 s - z_3\)^2 - a\(z_1 t - z_4\)^2 = Q\(z\).)$) This has $q + 1$ solutions, by the norm map from $bb(F)_(q^2)$ whose nonzero fibers have size $q + 1$ by cyclicity. Thus $q^2 + 1 -\(q + 1\)= U$ directions give common neighbors.

For $K\/V lt.eq x lt.eq 1\/20$ put #formula("3", $display(t = frac(V x - K, L)\,#h(2em) y_q\(x\)= frac(U + 2\(K - U\)t +\(V - 2 - 2 K + U\)t^2, V) .)$) This is attainable in the limit whenever $y_q\(x\)lt.eq K\/V$. Apply the #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=12")[explicit regular construction (§11)] to this polar graph with added density $t$. It gives inner degree fraction at most $x$, tending to $x$, and common fraction at least $y_q\(x\)- o\(1\)$. At $t = 0$ the graph itself suffices.

In particular for every $0 < x lt.eq 1\/20$ there is a prime $1\/x < q < 2\/x$ by Bertrand\'s postulate applied to $floor.l 1\/x floor.r$. For this choice, $K\/V < x$, $0 < t < x$ and #formula("4", $display(x^2 + 3 x^3\/32 lt.eq y_q\(x\)< K\/V .)$) To see the upper inequality put $delta = K\/V$. We have $delta >\(9\/10\)\/q >\(9\/20\)x$. From (3), $y_q\(x\)lt.eq U\/V + 2 delta t + t^2 lt.eq 4 x^2 < delta$. For the lower inequality expand #formula("", $display(y_q\(x\)- x^2 =\(U\/V - delta^2\)\(1 - t\)^2 + frac(2 K t\(1 - t\)- t^2, V^2) .)$) The last term is nonnegative. Since $q gt.eq 19$, #formula("", $display(U\/V - delta^2 >\(q^2 - q - 1\)\/\(q^3\(q + 1\)^2\)gt.eq frac(341, 400 q^3) .)$) Now $\(341\/400\)\(19\/20\)^2 > 3\/4$ and $q < 2\/x$ prove (4). The #link(<ch-sparse>)[sparse limit] identifies the optimal cubic term.

== A finite improvement at half degree
<ch-polar-a-finite-improvement-at-half-degree>
Take $B = K G\(7\,2\)$ with $\(v\,k\,mu\)=\(21\,10\,6\)$. Equation (2) reduces in this range to #formula("5", $display(d = frac(10 + 10 x, 21)\,#h(2em) c = frac(6 + 8 x + 5 y, 21) .)$) First use $J = V O^(-)\(4\,19\)$, so $\(V\,K\,U\)=\(130321\,6516\,342\)$. The product has order $N = 2736741$, degree $1368370 =\(N - 1\)\/2$ and common count on nonedges at least $835764$.

Replace every vertex by three independent twins in $H$. The complement $G$ has order $8210223$ and open degree $8210223 - 1 - 3 dot.op 1368370 = 4105112$, strictly greater than half. For adjacent vertices of $G$, their two open neighborhoods together miss exactly the common neighborhood in $H$. This also holds when they are twins, since a twin pair sees the whole original neighborhood in $H$ after replication. Consequently #formula("", $display(c_inf lt.eq 1 - 835764 / 2736741 = 633659 / 912247 = 389 / 560 - 307 / 10425680 .)$)

Now let $x arrow.t 1\/20$ from below in (3) with $q = 19$ fixed. In this short interval $K\/V lt.eq x < 1\/20$ and $y_19\(x\)< K\/V$, directly from (3). At each fixed $x$ the finite products have degree fraction below $1\/2$. Replicate by a large enough integer to make the complement\'s open degree strictly greater than half. Then pass to the limit. At the endpoint, #formula("", $display(t = 1 / 2476080\,#h(2em) y_19\(1\/20\)= 110359108192751 / 42052338089337600 .)$) Equation (5) now gives $c_(*) = 1 -\(6 + 8\/20 + 5 y_19\(1\/20\)\)\/21$, which proves (1). The limiting graph at degree exactly $1\/2$ was never used as a strict witness.

For comparison any construction with the same complete joins, independent classes and maximum relative degree $1\/20$ on each added join has common fraction on some nonedge at most $\(6 + 8\/20 + 5\/380\)\/21$ by #link(<ch-outer-two-elementary-tests>)[the second test]. Within that restricted class the union fraction is at least $5543\/7980$, within $0.000002$ of $c_(*)$.

== An interval of Ramsey improvements
<ch-polar-an-interval-of-ramsey-improvements>
Use private leaf counts $n gt.eq m$ and assume $n\/m arrow.r a$. For any attainable pair $\(d\,c\)$ as above with $0 < d < 1$, #formula("6", $display(liminf frac(R\(S\(n\,m\)\), m) gt.eq min {a / d \, frac(a + 1, 1 - c)} .)$) Indeed, take an equal independent blowup in blue to the largest multiple of its order at most $min { n\/d\,\(n + m\)\/\(1 - c\)}$. Its maximum degree is at most $n$. Every red edge has union of size at most $n + m$, insufficient to place the centers and $n + m$ leaves. The loss for each fixed graph is bounded by its order. Inequality (6) passes to limits of attainable pairs by continuity.

Define #formula("", $display(a_0 = 280 / 109\,#h(2em) a_(*) = frac(1, 2 c_(*) - 1) = 88309909987608960 / 34372558125064081 = 2.5691980697 dots.h .)$) For every $2 < a lt.eq a_0$, (6) with the correlated construction strictly improves the optimized independent $L\(K_7\)$ bound from #link("https://arxiv.org/pdf/1605.03612v1#page=6")[Corollary 3.2]. For $a_0 lt.eq a < a_(*)$ it exceeds $2 a$. Thus for every $2 < a < a_(*)$ it gives a linear excess over $2 n + 2$.

To verify the first claim set $y = x^2$ in (5). In (6) the first term decreases with $x$ and the second increases. They agree when #formula("", $display(a = frac(10 + 10 x, 5 - 18 x - 5 x^2) .)$) This ratio increases from 2 to $a_0$ as $x$ goes from 0 to $1\/20$. The intersection therefore gives the optimum, even if larger $x$ are allowed, since then the decreasing first term already limits the value. Fix the optimizing $x > 0$. By (4) choose a prime $q$ for which $K\/V < x$ and $y_q\(x\)> x^2$. In (6) the second term increases strictly. Decrease $x$ slightly with the same $q$, retaining both inequalities in (3) required for the construction. By continuity both terms now exceed the old optimum, which was at least $2 a$.

For the second claim let $x$ approach $1\/20$ from below along the $q = 19$ branch. The first term is strictly greater than $2 a$ before the endpoint. The second tends to $\(a + 1\)\/c_(*) > 2 a$ by $a < a_(*)$. Choose $x$ close enough to the endpoint. This also explains why the gain does not give a strict improvement at $a = 2$, where the original optimizing $x$ is zero. $square.stroked.tiny$

#link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=14")[The same product (§13)] with a different base applies to the balanced bistar versus a star.

== Computational cross-check
<ch-polar-computational-cross-check>
#text(fill: ink)[check\_polar.py] tabulates all ordered differences of nonzero singular vectors in the two prime fields using $a = - 1$. It checks 42,458,256 differences at $q = 19$ and 135,955,600 at $q = 23$, covering every displacement. It then counts the common neighborhoods in the product by their classes and verifies the two Ramsey applications by rational arithmetic. This reproduces the constants without constructing an adjacency matrix on millions of vertices.

```sh
python3 checks/check_polar.py
```

#pagebreak(weak:true)
#small(tint:ocean)[20 #h(6pt) / #h(6pt) SPARSE]
#v(-3pt)
= The sparse end of the common-neighbor problem
<ch-sparse>
For $0 < x < 1\/2$ let $F\(x\)$ be the supremum, over simple graphs of order $N gt.eq 2$ with maximum degree at most $x N$, of the minimum number of common neighbors on a distinct nonedge divided by $N$. Let $mu_t\(N\)$ be the least maximum degree in a graph of order $N$ with at least $t$ common neighbors on each distinct nonedge. This is the #link("https://github.com/colinvkim/math/blob/main/graph-theory/host-degree/paper.pdf#page=17")[diameter problem with vertex deletions (§16)]. The degree fraction in this note refers to the complement of the graph used for adjacent unions.

== The first two terms
<ch-sparse-the-first-two-terms>
#strong[Theorem.] As $x arrow.b 0$, #formula("1", $display(F\(x\)= x^2 + x^3 + O\(x^(3 + 19\/40)\).)$) The same estimate holds if the supremum is restricted to regular graphs. Further, for positive integers $t = o\(N\)$ with $t\/\[N^(61\/141)\(log N\)^(80\/141)\]arrow.r oo$, #formula("2", $display(mu_t\(N\)= sqrt(t N) - 1 / 2 t + O (t \( t \/ N \)^(19\/80) + sqrt(N\(t\/N\)^(19\/80) log N)) .)$) Thus the correction in (2) is negative and linear in $t$.

#emph[Proof of (1).] Every vertex misses a distinct vertex. Hence the minimum common count also holds at repeated vertices. Sum all two-step walks from any fixed vertex, including returns. This gives $F\(x\)lt.eq x^2\/\(1 - x\)$.

For the lower bound take a prime $q > 1\/x$ with $q = 1\/x + O\(x^(- 21\/40)\)$. Apply #link("https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1")[Baker, Harman and Pintz, Theorem 1] at $z + 2 z^(21\/40)$ with $z = 1\/x$. The lower endpoint of the prime interval is greater than $z$ for large $z$.

Use #link(<ch-polar-the-inner-graphs>)[the affine polar construction and equation (3)] with this $q$. In its notation $delta = K\/V$ satisfies $delta =\(1 - q^(- 4)\)\/\(q + 1\)< x$, the added density $p =\(V x - K\)\/L$ is $O\(x^(1 + 19\/40)\)$, and #formula("", $display(U\/V - delta^2 = q^(- 3) + O\(q^(- 4)\)= x^3 + O\(x^(3 + 19\/40)\).)$) Consequently #formula("", $display(y_q\(x\)- x^2 =\(U\/V - delta^2\)\(1 - p\)^2 +\(2 K p\(1 - p\)- p^2\)\/V^2 = x^3 + O\(x^(3 + 19\/40)\).)$) The regular graphs used there have degree fraction at most $x$ tending to $x$ and common fraction at least $y_q\(x\)- o\(1\)$ for each fixed $x$. This proves (1). $square.stroked.tiny$

== Passing to every large order
<ch-sparse-passing-to-every-large-order>
We use two operations on a finite graph, a small random deletion and a small random addition of edges. The variance cost for deletion depends on the number omitted. For the edge addition it depends on how many new common neighbors have to be supplied. Here are precise estimates, also useful for #link("https://github.com/colinvkim/math/blob/main/graph-theory/wide-diameter/paper.pdf#page=9")[the two-hop problem (§3)].

Write $r = sqrt(t\/N)$, $beta = 19\/40$ and #formula("", $display(E = N r^(2 + beta) + sqrt(N r^beta log N) .)$) Our range is equivalent to $r = o\(1\)$ and $N r^(4 - beta)\/log N arrow.r oo$. Thus $E = o\(t\)$. In particular $N r^(2 + beta)\/log N arrow.r oo$.

=== Sampling estimate
<ch-sparse-sampling-estimate>
Suppose that a regular graph on $M gt.eq N$ vertices has degree $delta M$, where $delta lt.eq x$, $x tilde.op r$, $x - delta = O\(r^(1 + beta)\)$ and $1 - N\/M = O\(r^beta\)$. Fix a collection of pairs with at least $y M$ common neighbors where $y = O\(r^2\)$ and $y M$ is integral. There is a graph on a subset of $N$ vertices, retaining all induced edges, in which the maximum degree is at most $N x + O\(E\)$ and every surviving pair in the collection has at least #formula("4", $display(N\[x^2 +\(y - delta^2\)\(1 - p\)^2\]- O\(r E\)quad upright("common neighbors")\,#h(2em) p = frac(x - delta, 1 - delta) .)$)

For clarity, a sum of independent indicators of mean total $a$, or a count of marked objects sampled uniformly without replacement with the same mean, differs from $a$ by $O\(sqrt(a log N) + log N\)$ except with probability $O\(N^(- 5)\)$. For either count $X$ the centered exponential moment is at most $exp\(a\(e^s - 1 - s\)\)$. For independent trials multiply the moments and use $1 + u lt.eq e^u$. For sampling without replacement with marked fraction $f$ and sample size $l$, expand $product_(i = 1)^l\(1 +\(e^s - 1\)I_i\)$ for $s gt.eq 0$, where $I_i$ indicates a marked draw. The expectation of a product of $j$ distinct indicators is at most $f^j$. This bounds the uncentered moment by $\(1 + f\(e^s - 1\)\)^l$. For $s < 0$ apply the same argument to unmarked draws and use $X = l -\(l - X\)$. The tail claim follows by Markov with $\|s\|= min\(1\,sqrt(log N\/a)\)$, using $e^s - 1 - s lt.eq s^2$ on $\[- 1\,1\]$ and taking the implied constant in the deviation to be at least seven. The case $a = 0$ is trivial.

Omit $M - N$ vertices uniformly. Count omitted vertices in each neighborhood and in a fixed subset of $y M$ common neighbors per specified pair. The means are $O\(N r^(1 + beta)\)$ and $O\(N r^(2 + beta)\)$, respectively. After a union bound on $O\(N^2\)$ sets we have all retained degrees $d_i = N delta + O\(E\)$ and all retained common counts $c_(i j) gt.eq N y - O\(r E\)$ for the specified pairs.

Now put in each missing edge independently with probability $p = O\(r^(1 + beta)\)$. Each expected degree is $N x + O\(E\)$ and the random part has mean $O\(N p\)$. For any distinct retained pair let $e_(i j)$ denote its adjacency indicator before this operation. Its expected common count is #formula("", $display(\(1 - p\)^2 c_(i j) + p\(1 - p\)\(d_i + d_j - 2 e_(i j)\)+\(N - 2\)p^2 .)$) Indeed each third vertex contributes independently. Those already common contribute deterministically and the remaining indicators have total mean at most $\(d_i + d_j\)p + N p^2 = O\(N r^(2 + beta)\)$. Another union bound gives simultaneous errors $O\(E\)$ on degrees and $O\(r E\)$ on common counts. Substitution proves (4).

=== The slab construction
<ch-sparse-the-slab-construction>
Set $x = r - r^2\/2 + A E\/N$ with $A$ a sufficiently large fixed constant. Choose a prime $q > 1\/x$ as in (1). Put #formula("", $display(L = ceil.l N\/q^4 ceil.r\,#h(2em) m = ceil.l N\/\(L q^3\)ceil.r\,#h(2em) M = L m q^3 .)$) In the #link(<ch-polar-the-inner-graphs>)[affine polar graph] retain $m$ entire slabs with distinct first coordinates and replace each retained vertex by $L$ independent copies. Here $m lt.eq q$, $m asymp min\(q\,N r^3\)arrow.r oo$ and $1 - N\/M < 1\/m = O\(r^beta\)$. The last estimate follows from $N r^(4 - beta) gt.double 1$ and $beta < 1\/2$.

Before replication the degree and minimum common count on distinct nonedges are #formula("", $display(K_m =\(m - 1\)q^2 + q - 1\,#h(2em) U_m =\(m - 2\)q + m .)$) Indeed a vertex has $q^2$ neighbors in each other slab and $q - 1$ in its own. For the common count translate a nonedge to $0\,z$, translating the slab indices as well. Write $R\(u\,v\)= u^2 - a v^2$ as in the quadratic form $Q$ in POLAR. For $z_1 eq.not 0$, in the slab $w_1 = b$ the two equations $Q\(w\)= Q\(w - z\)= 0$ determine $w_2$ by subtraction and reduce to #formula("", $display(R\(w_34 - b z_34\/z_1\)= b\(b - z_1\)Q\(z\)\/z_1^2\,)$) where $w_34 =\(w_3\,w_4\)$. Thus there are $q + 1$ solutions except one each at $b = 0\,z_1$. At $z_1 = 0$ subtraction gives a nonconstant linear constraint on $w_34$. For $b eq.not 0$ there are $q$ choices, each fixing $w_2$. There are none at $b = 0$ by anisotropy of $R$. The resulting $\(m - 1\)q$ is at least $U_m$ since $m lt.eq q$. After replication twins also have at least $L U_m$ common neighbors.

Write $delta = K_m\/\(m q^3\)$ and $y = U_m\/\(m q^3\)$. Then $x gt.eq 1\/q > delta$, $x - delta = O\(r^(1 + beta)\)$ and exactly #formula("", $display(y - delta^2 = 1 / q^3 - frac(2\(q - 1\), m q^4) - frac(\(q^2 - q + 1\)^2, m^2 q^6) .)$) In particular the deficit from $q^(- 3)$ is $O\(r^2\/m^2\)$. Moreover #formula("", $display(r\/m^2 = O\(r^3 + 1\/\(N^2 r^5\)\)= O\(E\/N\).)$) For the second term use $N^3 r^(10 + beta) arrow.r oo$, since $3\(4 - beta\)> 10 + beta$. As $q^(- 3) = x^3 + O\(r^(3 + beta)\)$, applying (4) to all distinct nonedges gives at least $N\(x^2 + x^3\)- O\(r E\)$ common neighbors on every remaining nonedge. The constants here can be taken independently of fixed $A$ once $r\/2 < x < 2 r$. At $r - r^2\/2$ the polynomial $z^2 + z^3$ has value $r^2 + O\(r^4\)$ and its derivative up to $x$ is at least $r$. Thus a large enough $A$ ensures at least $t$ common neighbors. The maximum degree is $sqrt(t N) - t\/2 + O\(E\)$ or smaller.

Conversely $d = mu_t\(N\)< N\/2$ eventually by this construction. Counting two-step walks with returns gives $d^2 gt.eq t\(N - d\)$, so $d gt.eq sqrt(t N) - t\/2$. This proves (2). $square.stroked.tiny$

#text(fill: ink)[check\_slabs.py] counts by the defining quadratic equations for every nonedge displacement at $q = 3\,5\,7\,11$ and checks all selections of at least two slabs through the origin. This tests the algebra independently of the probabilistic argument.

== A second term at growing quotients
<ch-sparse-a-second-term-at-growing-quotients>
Let $q = k h + r$, $1 lt.eq r lt.eq h$, $k gt.eq 1$, $L = floor.l q\/\(k + 1\)floor.r$ and $u = ceil.l r\/k ceil.r$. Set $b\(q\,h\)= q - mu_(q - h)\(q\)$. Suppose $u = o\(h\)$ and $u\/\[h^(61\/141)\(log h\)^(80\/141)\]arrow.r oo$. Then #formula("3", $display(h - b\(q\,h\)= min {h - L \, med sqrt(h u) - 3 / 2 u} + O (u \( u \/ h \)^(19\/80) + sqrt(h\(u\/h\)^(19\/80) log h)) .)$) Together with #link("https://github.com/colinvkim/math/blob/main/graph-theory/host-degree/paper.pdf#page=7")[the split formula (§6)] this gives a second term for the tree thresholds when this invariant determines the value.

#emph[Proof.] Write $e = h - b\(q\,h\)$ and $E_j = mu_j\(h + j\)- j$. The constructions of #link("https://github.com/colinvkim/math/blob/main/graph-theory/host-degree/paper.pdf#page=18")[the component argument (§17)] give $e lt.eq min\(h - L\,max\(E_u\,E_(u - 1)\)\)$. They use $k + 1$ balanced cliques, or the complements of the common-neighbor graphs in $k$ parts of orders $h + u\,h + u - 1$. Equation (2) gives the upper estimate since $sqrt(j\(h + j\)) = sqrt(h j) + O\(j sqrt(j\/h)\)$ in this range.

If $e < h - L$, that same component argument gives a component of order $h + z$ with $z gt.eq u$ and $z\(h - 3 e\)lt.eq h e$. Here $e = o\(h\)$, so $z = o\(h\)$. The complement in the component has maximum degree at most $e + z$ and common counts at least $z$ on nonedges. Since $e + z = o\(h\)$, this holds for repeated vertices too. The walk inequality gives #formula("", $display(\(e + z\)^2 gt.eq z\(h - e\)\,#h(2em) e^2 gt.eq z\(h - 3 e - z\)gt.eq u\(h - 3 e - u\).)$) The last step uses monotonicity on $\[u\,z\]$. Thus $e gt.eq sqrt(h u + 5 u^2\/4) - 3 u\/2$. This proves (3). $square.stroked.tiny$

The error in (2) can exceed the correction at smaller $t$. In particular (2) does not settle the second term in the ordinary degree--diameter problem $t = 1$.

#pagebreak(weak:true)
#set par(leading: .53em, spacing: .87em)
#small(tint:ocean)[21 #h(6pt) / #h(6pt) DESIGNS]
#v(-3pt)
= Small witnesses for equality
<ch-designs>
The equality equations in #link(<ch-right-the-upper-bound-and-equality>)[the Kneser problem] and #link("https://github.com/colinvkim/math/blob/main/graph-theory/krein-boundary/paper.pdf#page=15")[the Krein problem (§4)] have a common form. Here we bound the number of atoms needed in an exact solution by a polynomial in the inverse density.

Let $B$ be a finite $b$-regular simple graph, with $b > 0$ and $t > 0$ common neighbors at every edge. At each label $i$ put a finite probability space $V_i$ with positive atom masses. On every allowed pair $i j in E\(B\)$ put a zero-one matrix $G_(i j)$ with row and column integrals $0 < p < 1$, and $G_(j i) = G_(i j)^top$. Other blocks are zero. Products integrate over the middle space. Require, for every $i j in E\(B\)$, #formula("1", $display(sum_(k in N_B\(i\)inter N_B\(j\)) G_(i k) G_(k j) = frac(t p^2, 1 - p)\(J - G_(i j)\)\,)$) where $J$ is the all-ones kernel.

#strong[Theorem.] Put $z =\(1 - p\)\/p$ and let $R = floor.l\(b\/t\)z^3 floor.r$. For $B = L\(K_7\)$ one can use $R = floor.l 37 z^3\/25 floor.r$ instead. If (1) has a solution, it has a solution with at most #formula("", $display(1 + R\(R + 1\)\/2)$) atoms per class. Also $p$ is rational with reduced denominator at most $\(R + 2\)^(\(R + 2\)\/2)$.

== Local rank
<ch-designs-local-rank>
On the allowed blocks center and scale to $T_(i j) =\(G_(i j) - p J\)\/p$. Each block has both integrals zero, takes values $- 1\,z$ and has squared Hilbert--Schmidt norm $z$. Equation (1) is exactly #formula("", $display(sum_k T_(i k) T_(k j) = -\(t\/z\)T_(i j) #h(2em)\(i j in E\(B\)\).)$) Take $H_i$ to be the restriction of $T$ to $N_B\(i\)$ and $W_i f =\(T_(j i) f\)_(j in N_B\(i\))$ on functions on $V_i$. Then $H_i W_i = -\(t\/z\)W_i$. The operator $H_i$ is self-adjoint for the weighted inner product, with squared Hilbert--Schmidt norm $b t z$. Thus $r_i = "rank" W_i lt.eq\(b\/t\)z^3$.

For $L\(K_7\)$ the local graph is two copies of $K_5$ with a matching between them. Write $P = U U^(*)$ for the orthogonal projection onto the range of $W_i$, with $U^(*) U = I_r$, $r = r_i$. For the two rows of blocks of $U$, indexed in matching order, write $A_j = U_(1 j)^(*) U_(1 j)$ and $D_j = U_(2 j)^(*) U_(2 j)$. Then $A = sum A_j$, $D = sum D_j$ satisfy $A + D = I_r$. Use weights 1 on the clique edges and $8\/5$ on the matching. The weighted sum of the squared norms of $P$ on ordered edges is #formula("", $display(& "tr"\(A^2 + D^2\)- sum_j "tr"\(A_j^2 + D_j^2\)+ 16 / 5 sum_j "tr"\(A_j D_j\)\
 & = r - 2 "tr"\(A D\)- sum_j parallel A_j - D_j parallel_(upright("HS"))^2 + 6 / 5 sum_j "tr"\(A_j D_j\)\
 & lt.eq r - 4 / 5 "tr"\(A D\)- 1 / 5 parallel A - D parallel_(upright("HS"))^2 = 4 / 5 r .)$) Indeed all cross traces are nonnegative by positive semidefiniteness. Use reciprocal weights on $H_i$ in Cauchy--Schwarz to get #formula("", $display(\(5 r\/z\)^2 =\|chevron.l P\,H_i chevron.r\|^2 lt.eq 4 / 5 r thin\(40 + 10 dot.op 5\/8\)z = 37 r z .)$) This gives the claimed rank bound.

== Preserving two-step counts
<ch-designs-preserving-two-step-counts>
On $V_i$ take $r_i$ linearly independent coordinate functions $y_j$ of the outgoing centered rows, spanning all coordinates. Each satisfies $y_j^2 =\(z - 1\)y_j + z$. Preserve their first moments and the moments of $y_j y_k$ for $j < k$. The moment vector is a convex combination of vectors in dimension $r_i\(r_i + 1\)\/2$. Whenever there are more than one plus this many atoms, choose an affine dependence and move the weights along it until a weight vanishes. Iterate. The resulting measure preserves every degree into $V_i$ and every two-step count through $V_i$, even for original endpoints that will later be removed. Carry out these reductions in all classes and restrict to the remaining atoms. This proves the size bound.

For an allowed uncentered block $Y$, its ordinary rank $s$ is at most $R + 1$. In the system #formula("", $display(mat(delim: "(", Y, - upright(bold(1)); upright(bold(1))^top, 0) binom(w, p) = binom(upright(bold(0)), 1))$) the top rows have rank $s$, since the column space of $Y$ contains $upright(bold(1))$. The bottom row is independent by consistency. The value of $p$ is unique even for signed solutions. Multiply $Y w'$ on the left by the original probability vector from the opposite side to get $p$ for any other solution $\(w'\,p'\)$. Take a nonsingular basis minor of order $s + 1$ and set nonbasis variables to zero. Cramer\'s rule and Hadamard\'s determinant inequality now give the denominator bound.

In particular at fixed rational $p$ there is an explicit finite decision procedure. Enumerate the supports and zero-one matrices up to the stated sizes, then solve the rational linear equations for masses with all masses positive. All middle-space products in (1) are linear in those masses. The bound grows too quickly to suggest direct enumeration at $p = 1\/20$.

== Cyclic matching constructions
<ch-designs-cyclic-matching-constructions>
Consider $B = L\(K_7\)$, $p = 1\/Q$ with an integer $Q > 6$. In each class take $m$ equally sized fibers, each with $Q$ equally weighted symbols. Between each allowed pair of fibers take a matching by translation in $bb(Z)\/Q bb(Z)$, with shift $h_(i j)\(x\,y\)$ for fibers $x\,y$ over labels $i\,j$. The reverse shift is its negative.

#strong[Proposition.] Equation (1) implies $Q - 1 divides 5 m$. Also for each prime $ell in.not { 5\,7 }$ with $ell^a parallel Q$, #formula("", $display(ell^(ceil.l a\/2 ceil.r) divides m .)$) For example, $Q = 20$ requires $38 divides m$.

#emph[Proof.] For fixed endpoint fibers the $5 m$ two-step shifts must contain each shift other than $h_(i j)\(x\,y\)$ exactly $L = 5 m\/\(Q - 1\)$ times, with the direct shift missing. In particular $L$ is integral. Summing in the cyclic group gives #formula("", $display(sum_(k\,d) #scale(x: 120%, y: 120%)[$\($] h_(i k)\(x\,d\)+ h_(k j)\(d\,y\)#scale(x: 120%, y: 120%)[$\)$] = L (sum_(s in bb(Z)\/Q bb(Z)) s - h_(i j) \( x \, y \))\,)$) where $k$ is a common neighbor of $i\,j$ and $d$ is a fiber over $k$.

Suppose $e = v_ell\(m\)$ satisfies $2 e < a$. Then $v_ell\(L\)= e$. Taking mixed differences in $x\,y$ shows that $h_(i j)\(x\,y\)- h_(i j)\(x'\,y\)$ is independent of $y$ modulo $ell^(a - e)$. For fixed $i\,x\,x'$ write this difference $D_j$. Subtract the equations for $x\,x'$ modulo $ell^(e + 1)$. Since $a - e gt.eq e + 1$, this gives #formula("", $display(m sum_(k in N_B\(i\)inter N_B\(j\)) D_k = - L D_j .)$) Divide by $ell^e$, reduce modulo $ell$, and use $\(Q - 1\)L = 5 m$ to obtain $sum_k D_k = 5 D_j$ in the residue field. If $U\,V$ are the two vectors of five values on the local cliques, with corresponding indices matched, then $V =\(6 I - J\)U$ and $U =\(6 I - J\)V$. Thus $\(35 I - 7 J\)U = 0$. For the indicated primes this forces $U$ constant and $V = U$.

Consequently, taking reference fibers at all labels, there are functions $u_i$ and constants $c_(i j)$ such that $h_(i j)\(x\,y\)= u_i\(x\)- u_j\(y\)+ c_(i j)$ modulo $ell$. Each third class gives the same residue difference from the direct shift for all its fibers. Every residue count is therefore divisible by $m$. But the counts at zero and at a nonzero residue differ by $L$. Hence $m divides L$, forcing $Q - 1 divides 5$, a contradiction. $square.stroked.tiny$

This restriction uses both the translation condition and uniform fibers. It leaves unrestricted regular joins open.

#pagebreak(weak:true)
#set par(leading: .58em, spacing: .97em)
#small(tint:ocean)[22 #h(6pt) / #h(6pt) OUTER]
#v(-3pt)
= Arbitrary bounded joins over a strongly regular graph
<ch-outer>
Let $D = 10\/21$ and $C = 2\/7$. The question in complement form asks if a graph can have all degrees below $D$ and all nonedge codegrees above $C$, in fractions of the order. A natural construction begins with complete joins forming a strongly regular graph and adds sparse bipartite graphs on the other pairs of classes. The additions can share structure across many pairs, as in #link(<ch-polar>)[the polar construction].

== Theorem
<ch-outer-theorem>
Let $B$ be a strongly regular graph on $v gt.eq 2$ vertices, with degree $0 lt.eq k lt.eq D v$ and common counts $lambda\,mu$ on edges and distinct nonedges respectively. Split a graph $H$ into $v$ independent classes of the same positive size. Put complete joins on edges of $B$. On each remaining pair of distinct classes put any bipartite graph of maximum degree at most a fraction #formula("", $display(p = frac(v D - k, v - 1 - k))$) of the class size, on #strong[both] sides. This includes the case of an edgeless base, when there are no prescribed complete joins.

If every distinct nonadjacent pair in $H$ has at least $C\|H\|$ common neighbors, then $p = 0$ and $H$ is the equal independent blowup of $K G\(7\,2\)$. In particular there is no strict counterexample of this form.

The condition allows unrelated and irregular joins, with full correlation between different joins. It includes the case of equal regular degrees in all the added bipartite graphs. It requires a budget #strong[per pair of classes]. A bound on total degree alone does not imply this condition.

== Two elementary tests
<ch-outer-two-elementary-tests>
Give each class mass one, so that degrees are at most $v D$ and nonedge codegrees at least $v C$. These lower bounds also hold for repeated vertices. Every vertex misses at least one other vertex since the degree fraction is at most $D < 1\/2$. Write $ell = v - 1 - k$, $h = v - 2 - 2 k + mu$. Then $0 lt.eq p < 1\/2$ for $k gt.eq 1$. We handle the edgeless case separately. For all $k$ we need both inequalities #formula("1", $display(v C & lt.eq k + ell p^2\,\
v C & lt.eq mu + 2\(k - mu\)p + h p^2\/\(1 - p\).)$)

For the first, take two independent uniform vertices in the same class. Their expected common mass in each partially joined class is at most $p^2$, by averaging the square of the reverse degree fraction. For the second take classes $i\,j$ nonadjacent in $B$, and a uniform pair across them conditioned to be nonadjacent in $H$. This event has probability at least $1 - p$. The $mu$ complete common classes contribute exactly $mu$. Each class completely joined to just one contributes at most $p$ pointwise. Each of the remaining $h$ classes has unconditional mean contribution at most $p^2$ and hence conditional mean at most $p^2\/\(1 - p\)$. There is no contribution in $i\,j$ themselves.

== Bounding the base
<ch-outer-bounding-the-base>
Suppose $k gt.eq 1$. Use $b = k\/v$, $m = mu\/v$. The identity $k\(k - 1 - lambda\)=\(v - k - 1\)mu$ implies $m lt.eq b\(b - 1\/v\)\/\(1 - b - 1\/v\)lt.eq b^2\/\(1 - b\)$ because $2 b < 1$. Also $mu < k$ as equality would give a nontrivial regular complete multipartite graph. For $v gt.eq 820$, #formula("2", $display(m < b^2 + 1\/25 .)$) Indeed the opposite inequality implies $mu v - k^2 gt.eq v^2\/25$, hence $mu > 0$. The negative adjacency eigenvalue has magnitude greater than $2 v\/25$ and multiplicity $g lt.eq 39$, forcing $v lt.eq 819$ by the absolute bound. See the #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=6")[multiplicity argument (§5)], which uses only the base graph.

The #text(fill: ink)[rational verifier] first treats $v gt.eq 820$. For each interval $a lt.eq b lt.eq z$ of width $1\/10000$ starting at $a = i\/10000$, $0 lt.eq i lt.eq 4761$, use #formula("", $display(P =\(D - a\)\/\(1 - a - 1\/820\)\,#h(2em) U = min { z^2\/\(1 - z\)\,z^2 + 1\/25 } .)$) Then $p lt.eq P$ because $\(D - b\)\/\(1 - b - 1\/820\)$ decreases in $b$. After dividing (1) by $v$ the right sides are at most #formula("", $display(z +\(1 - a\)P^2\,#h(2em) U + 2\(z - U\)P +\(1 - 2 a + U\)P^2\/\(1 - P\).)$) Indeed first increase $p$ using the original nonnegative coefficients, then bound $b$ in each term and use $m lt.eq U$ since $1 - 2 P gt.eq 0$. The smaller bound is always below $C$. The largest of the 4,762 minima is less than $0.2842$.

For $2 lt.eq v lt.eq 819$ and $1 lt.eq k lt.eq floor.l D v floor.r$, try multiples of $k\/gcd\(k\,v - 1\)$ from zero up to but excluding $k$ for $mu$. Calculate $lambda$ by the identity above, requiring $lambda gt.eq 0$. Use #link("https://github.com/colinvkim/math/blob/main/graph-theory/bistar-star/paper.pdf#page=6")[equation (5) (§5)] for the negative eigenvalue multiplicity, requiring a positive integer strictly below $v - 1$ and, if $mu > 0$, $2 v lt.eq g\(g + 3\)$. These conditions admit 4,706 rows. Of these exactly three survive (1), in the order $\(v\,k\,lambda\,mu\)$, #formula("", $display(\(6\,1\,0\,0\)\,quad\(8\,1\,0\,0\)\,quad\(21\,10\,3\,6\).)$)

== A correlation bound for the two matchings
<ch-outer-a-correlation-bound-for-the-two-matchings>
Here $k = 1$ and $mu = 0$. Fix two unmatched classes $i\,j$ and write $L$ for the $h = v - 4$ classes outside their two matched pairs. All integrals within a class are uniform probability averages. View a join as an integral operator $A_(i a)$ from class $a$ to class $i$, with its zero-one adjacency kernel. Let $P_i$ project onto the constants and put #formula("", $display(T_i = sum_(a upright(" unmatched to ") i\,med a eq.not i) A_(i a) A_(i a)^(*)\,#h(2em) epsilon.alt = 1 +\(v - 2\)p^2 - v C .)$) Every kernel entry of $T_i$ is at least $v C - 1$ by the same-class requirement. Every row sum is at most $\(v - 2\)p^2$ using both degree bounds in a join. Thus $T_i -\(v C - 1\)P_i$ has nonnegative entries and row sums at most $epsilon.alt$. It is symmetric, so its operator norm is at most $epsilon.alt$.

Regard $A =\(A_(i a)\)_(a in L)$ and $B' =\(A_(j a)\)_(a in L)$ as block rows on the direct sum of the class spaces. Since $A A^(*) prec.curly.eq T_i$, #formula("", $display(parallel\(I - P_i\)A parallel_(upright("op"))^2 lt.eq epsilon.alt\,#h(2em) parallel B' parallel_(upright("HS"))^2 lt.eq h p .)$) The Hilbert--Schmidt norm here is the square root of the integral of the squared kernel. Write $W = A B' ""^(*)$ for the common mass through $L$. The mean over the first variable satisfies $P_i W lt.eq h p^2$ pointwise, by both degree bounds. Moreover $parallel\(I - P_i\)W parallel_(upright("HS")) lt.eq sqrt(epsilon.alt h p)$.

Let $Z$ be the indicator of a missing pair across $i\,j$. Its mean is at least $1 - p$. Each column of $Z$ has variance at most $p\(1 - p\)$ since its mean is at least $1 - p > 1\/2$. By Cauchy\'s inequality, #formula("", $display(frac(chevron.l Z\,W chevron.r, bb(E) Z) lt.eq h p^2 + frac(parallel\(I - P_i\)Z parallel_(upright("HS")) parallel\(I - P_i\)W parallel_(upright("HS")), 1 - p) lt.eq h p^2 + p sqrt(h epsilon.alt\/\(1 - p\)) .)$) The other two contributing classes supply at most $2 p$ together. Thus $u = v C - 2 p - h p^2$ must satisfy $u lt.eq p sqrt(h epsilon.alt\/\(1 - p\))$. But the exact values are

#figure(
  align(center)[#table(
    columns: 5,
    align: (right,right,right,right,right,),
    table.header([$v$], [$p$], [$epsilon.alt$], [$u$], [$u^2 - p^2 h epsilon.alt\/\(1 - p\)$],),
    table.hline(),
    [6], [$13\/28$], [$29\/196$], [$139\/392$], [$15359\/2304960$],
    [8], [$59\/126$], [$79\/2646$], [$1874\/3969$], [$183320881\/1055448387$],
  )]
  , kind: table
  )

This excludes both rows.

== The edgeless base
<ch-outer-the-edgeless-base>
At $k = 0$, the first test in (1) reads $C lt.eq v D^2\/\(v - 1\)$, so $v lt.eq 4$. For $v = 2\,3$ the common neighborhood of a nonadjacent pair from two classes has mass at most $\(v - 2\)p < v C$. Such a pair exists since $p < 1$.

At $v = 4$ take $p = 40\/63$, $h = 2$ and $epsilon.alt = 3 p^2 - 4 C = 88\/1323$. Fix distinct $i\,j$ and use the notation of the matching argument with $T_i$ summed over all three other classes and $L$ the two classes besides $i\,j$. The same reasoning gives $parallel\(I - P_i\)A parallel_(upright("op")) lt.eq sqrt(epsilon.alt)$. If $rho_(i a)$ is the edge density between classes $i\,a$, the same-class common mass averaged over two vertices is at most $p sum_(a eq.not i) rho_(i a)$, by bounding each squared reverse degree fraction by $p$ times itself. Therefore #formula("", $display(sum_(a eq.not i)\(p - rho_(i a)\)lt.eq epsilon.alt\/p .)$) Let $J$ be the all-ones block row with the same domains as $B'$. Decompose the kernel $W$ as #formula("", $display(W = P_i W +\(I - P_i\)A\(B' - J\/2\)^(*) +\(I - P_i\)A J^(*)\/2 .)$) The first term is at most $h p^2$. The third term at a row is half the difference of its total degree into $L$ from the average. It is at most $epsilon.alt\/\(2 p\)$ by the deficit bound. The middle term has zero column means and Hilbert--Schmidt norm at most $sqrt(epsilon.alt h)\/2$, since $B' - J\/2$ has entries $plus.minus 1\/2$. Use $parallel\(I - P_i\)Z parallel_(upright("HS")) lt.eq 1\/2$ and $bb(E) Z gt.eq 1 - p$ to get #formula("", $display(4 C lt.eq h p^2 + epsilon.alt\/\(2 p\)+ sqrt(epsilon.alt h)\/\(4\(1 - p\)\).)$) This is impossible. The gap $4 C - h p^2 - epsilon.alt\/\(2 p\)= 11281\/39690$ is positive and its square exceeds $epsilon.alt h\/\(16\(1 - p\)^2\)$.

== The last row
<ch-outer-the-last-row>
At $\(21\,10\,3\,6\)$ the cap $p$ is zero. Every triangle in the base dominates it, since the sum of its three degrees minus the three pairwise common counts is $30 - 9 = 21$. Therefore the complement is claw-free. Its closed neighborhoods have size eleven and adjacent unions have size fifteen. The #link(<ch-claw>)[claw-free theorem] applied to the base complement identifies it with $L\(K_7\)$, proving the assertion. $square.stroked.tiny$

Run the entire finite parameter and interval check from the paper directory with

```sh
python3 checks/check_outer.py
```

#pagebreak(weak:true)
#small(tint:ocean)[23 #h(6pt) / #h(6pt) LOCAL]
#v(-3pt)
= Recognizing the Kneser graph at one vertex
<ch-local>
Let $H$ have positive vertex masses totaling 21, maximum degree ten and nonedge codegree at least six. We use a degree cap, so the maximum may be smaller. Include repetitions in the nonedge condition. As #link(<ch-tangent>)[before], every edge has codegree at least two. Counting length-two walks at $x$ gives $10 d_x gt.eq 6\(21 - d_x\)+ 2 d_x$, hence $9 lt.eq d_x lt.eq 10$.

== One vertex with tight nonedges
<ch-local-one-vertex-with-tight-nonedges>
#strong[Theorem.] Fix a vertex $x$. Let $X$ consist of all vertices with exactly the same open neighborhood as $x$, including $x$. Put $P = N\(x\)$ and $Q = V\\\(X union P\)$. Suppose that

+ every $y in Q$ has exactly six common neighbors with $x$ by mass,
+ $H\[Q\]$ is bipartite.

Then $H$ is a balanced independent blowup of $K G\(7\,2\)$. The converse holds at every vertex. No regularity assumption is made and no codegree equality is required at other nonedges.

#emph[Proof.] Write $p =\|P\|= 10 - delta$ and $h = p - 6 = 4 - delta$, where $0 lt.eq delta lt.eq 1$. The set $Q$ is nonempty, since otherwise every vertex of $P$ sees $21 - p > 10$. Split $Q$ into independent sets $R\,S$ of masses $a\,b$ with $a lt.eq b$. The vertices of $Q$ see mass six in $P$, zero in $X$ and between three and four on the opposite side. In particular $3 lt.eq a lt.eq b$, $3 b lt.eq 4 a$, and $a + b < 11 + delta$.

For $y in Q$ put $M_y = P\\N\(y\)$, of mass $h$. Two vertices on opposite sides which miss one another have the same $M_y$. Indeed, all their common neighbors belong to $P$, where each has only six neighbors.

For $z in P$ write $A_z\,B_z$ for the masses missed by $z$ in $R\,S$. Their averages over $P$ are $a h\/p\,b h\/p$, respectively. Writing $d_P\(z\)$ for its degree inside $P$ gives #formula("1", $display(A_z + B_z - 2 - delta lt.eq d_P\(z\)lt.eq A_z + B_z - 1 - delta\,#h(2em) d_P\(z\)gt.eq 2 .)$) The last inequality uses the edge $x z$. Whenever $z in M_y$ with $y in R$, the nonedge $z y$ has at most $d_P\(z\)-\|N\(z\)inter M_y\|+ b - B_z$ common neighbors, hence #formula("2", $display(A_z gt.eq 7 + delta - b +\|N\(z\)inter M_y\|.)$) There is a symmetric inequality for $y in S$.

#strong[Small sides.] If $a lt.eq 4 < b$, every vertex of $R$ misses a vertex of $S$ with the same label $M_y$. Hence $A_z > 0$ implies $B_z > 0$, and (1) forces $B_z > 0$ throughout $P$. The symmetric form of (2) gives $B_z gt.eq 3 + delta$. But its average is at most $2 b\/5 lt.eq 32\/15$.

Suppose $a\,b lt.eq 4$. Let $T_R = { z in P : A_z > 0 }$ and define $T_S$ similarly. They cover $P$ and each has mass at least $h$. For $z in T_R$ put $A = A_z gt.eq 3 + delta$ by (2). Every vertex of $T_R$ misses at least $A + 3 + delta - a gt.eq A - 1$ mass of the vertices of $R$ missed by $z$. Integrating (2) over those vertices gives #formula("", $display(\(A - 1\)\|N\(z\)inter T_R\|lt.eq A\(A - 3 - delta\)\,quad\|N\(z\)inter T_R\|lt.eq 3 / 2\(A - 3 - delta\).)$) The second bound is strict if $A > 3 + delta$. No $z$ belongs to both sets. Otherwise the two upper bounds give $d_P\(z\)lt.eq 3 - 3 delta$, while (1) gives $d_P\(z\)gt.eq 4 + delta$.

For $z in T_R$ and $w in T_S$ the common neighbors outside $P$ have mass at most $11 + delta - A_z - B_w$, so the total codegree is at most #formula("", $display(11 + delta - A_z - B_w + 3 / 2\(A_z + B_w - 6 - 2 delta\)lt.eq 6 - 2 delta .)$) If the last bound equals six and $A_z + B_w = 8$, at least one of the two neighborhood bounds was strict. Thus the two sets are completely joined. This contradicts $d_P\(z\)lt.eq 3 - delta < h$ from (1).

#strong[Large sides.] We are left with $4 < a lt.eq b$. List the distinct sets $M_y$ as $M_1\,dots.h\,M_n$. Each occurs on both sides, since each $y$ misses some vertex on the opposite side. Moreover the masses $alpha_i\,beta_i$ carrying label $i$ on $R\,S$ satisfy #formula("", $display(alpha_i gt.eq a - 4\,#h(2em) beta_i gt.eq b - 4 .)$) Indeed a vertex with label $i$ must see every vertex of the opposite side with a different label. We do not assume that equal labels on opposite sides have no edges between them.

For $z in P$ let $t_z$ count labels $i$ for which $z in M_i$. By (1) we have $t_z gt.eq 1$, so $A_z\,B_z$ are both positive. Average (2) and its symmetric version to obtain #formula("", $display(2 / 5\(a + b\)med gt.eq med h / p\(a + b\)med gt.eq med 14 + 2 delta - a - b .)$) Write $a + b = 10 + epsilon.alt$, so $epsilon.alt gt.eq 10 delta\/7$. Each $s_i = alpha_i + beta_i$ is at least $2 + epsilon.alt$, giving $n lt.eq 5$. Also $integral_P t_z = n h gt.eq p$ gives $n gt.eq 3$.

For distinct $i\,j$ choose vertices with those labels in $R$. Their missed sets on $S$ are disjoint, each of mass at least $b - 4$. Hence their common neighbors there have mass at most $8 - b$. Their common neighbors in $P$ have mass $p - 2 h +\|M_i inter M_j\|$. Thus #formula("3", $display(\|M_i inter M_j\|gt.eq b - 4 - delta gt.eq 1 + epsilon.alt\/2 - delta > 0 .)$) A point with $t_z = 1$ in $M_i$ requires $s_i = A_z + B_z gt.eq 4 + 2 delta - epsilon.alt$ by (2) and its counterpart.

If $n = 3$, then #formula("", $display(3\(1 + epsilon.alt\/2 - delta\)lt.eq sum_(i < j)\|M_i inter M_j\|= integral_P binom(t_z, 2) lt.eq 3 / 2\(3 h - p\)= 3 - 3 delta .)$) This forces $epsilon.alt = delta = 0$, each intersection of mass one and $t_z in { 1\,3 }$ everywhere. Each $M_i$ contains points with $t_z = 1$, forcing $s_i gt.eq 4$ for all three, which is impossible.

If $n = 4$, then $integral_P\(2 - t_z\)= 2 p - 4 h gt.eq 4$, so at least four mass has $t_z = 1$. Using any one such label yields #formula("", $display(10 + epsilon.alt gt.eq 4 + 2 delta - epsilon.alt + 3\(2 + epsilon.alt\).)$) Thus $epsilon.alt = delta = 0$ and the four masses are $4\,2\,2\,2$. Only the first label can contain points with $t_z = 1$, and by (3) their mass is strictly below four.

#strong[Reconstruction.] Thus $n = 5$. Summing $s_i gt.eq 2 + epsilon.alt$ forces $epsilon.alt = delta = 0$ and all $s_i = 2$. In particular $alpha_i = a - 4$ and $beta_i = b - 4$. Summing over $i$ gives $a = b = 5$ and every label has mass one on each side. All opposite equal labels are nonadjacent since every vertex of $Q$ already sees four units of other labels. Also $\|X\|= 1$.

Now $integral_P t_z = 20$ and $t_z = 1$ is impossible, so $t_z = 2$ everywhere. By (3) the ten pair labels on $P$ each have mass at least one, hence exactly one. For every $z in P$, $A_z = B_z = 2$, and (2) shows that neighbors in $P$ must have disjoint labels. Two vertices with disjoint pair labels have no possible common neighbor in $P$, and only three units of common neighbors outside $P$. They must be adjacent.

Index $X$ by ${ 6\,7 }$, the two copies of label $i$ in $Q$ by ${ i\,6 }\,{ i\,7 }$ according to their side, and keep the pair labels on $P$. This gives the asserted adjacency rule. Conversely for each vertex of this graph the two sides of $Q$ form a complete bipartite graph minus a matching on the labels, and its codegrees into $Q$ are six. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[24 #h(6pt) / #h(6pt) TANGENT]
#v(-3pt)
= Equality above a common-neighbor threshold
<ch-tangent>
Let $H$ be a simple graph on at least two vertices of positive masses totaling 21. Write $d\(x\)$ for the mass of its open neighborhood and $c\(x\,y\)$ for the mass of the intersection of the two open neighborhoods. Assume #formula("1", $display(d\(x\)lt.eq 10\,#h(2em) c\(x\,y\)gt.eq 6 quad\(x eq.not y\,med x y in.not E\(H\)\).)$)

#strong[Theorem.] If $c\(x\,y\)gt.eq 8\/3$ on every edge, then $H$ is a blowup of the Kneser graph $K G\(7\,2\)$ into independent classes, each of mass one. The 21 classes are indexed by the two-element subsets of a seven-element set, with complete joins between disjoint labels and no other edges.

At this graph, open degrees are ten. Two distinct labels meeting in one point have six common neighbors, disjoint labels have three, and repeated labels have ten. Thus the hypotheses are consistent and any strict counterexample to #link(<ch-outer>)[the original question] has an edge with #formula("2", $display(2 < c\(x\,y\)< 8\/3 .)$) Indeed any edge $x y$ has a common nonneighbor $z$ since the neighborhoods have total mass at most 20. Hence $c\(x\,y\)gt.eq c\(x\,z\)+ c\(y\,z\)- d\(z\)gt.eq 2$, strictly at a strict witness.

== A certificate that rules out a claw in the complement
<ch-tangent-a-certificate-that-rules-out-a-claw-in-the-complement>
Multiply all masses by three. The total mass, degree cap, nonedge and edge codegree floors become $63\,30\,18\,8$. The nonedge floor holds also for repeated vertices. In fact every vertex misses another vertex, since a universal vertex would have mass at least 33, violating the degree cap at every other vertex. Thus $c\(x\,x\)= d\(x\)gt.eq 18$ in these units.

Take seven independent samples with replacement with probabilities proportional to the masses. For a graph $J$ on the seven labeled positions let $F\(J\)$ be the sum of the 1,510 row scores in #text(fill: ink)[the integer certificate]. Use the flag order and scoring rule in #link(<ch-flags-a-finite-certificate-for-the-lemma>)[the seven-position proof] with the following precise parameters.

- A row with $t$ roots vanishes unless their labeled graph agrees with the row. Put $u = floor.l\(7 - t\)\/2 floor.r$. If $u > 0$, take the entry of $B^(sans(T)) B$ at the two flags of size $t + u$, multiplied by the positive integer `multiplier` in the file. If $u = 0$ use the row\'s nonnegative scalar directly.
- Multiply by three for odd $t$. For even $t$, let $b_i$ be the indicator of adjacency of root $i$ to the seventh position. Use $30 - 63 b_i$ for a single mark, $63 b_i b_j - 18$ for a nonedge and $63 b_i b_j - 8$ for an edge.

After conditioning on the root vertices, the two flags have the same conditional law $pi$ and are independent. Their contribution has expectation equal to the multiplier times $parallel B pi parallel^2$. A mark uses a separate sample, with conditional mean nonnegative by the hypotheses. Scalars are nonnegative too. Thus $bb(E) F gt.eq 0$.

The exact checks give #formula("3", $display(sum_(sigma in frak(S)_7) F\(sigma J\)lt.eq 0 quad upright("for every ") J\,)$) with strict inequality whenever four positions induce a triangle and an isolated vertex. Of 1,044 isomorphism classes, 199 have sum zero and all 742 classes containing that four-vertex graph have negative sum. By permutation invariance the expected sum is nonnegative. Thus no four vertices can induce this pattern. Otherwise sampling them first, with the last three positions arbitrary, gives strict negativity with positive probability.

Now $overline(H)$ is claw-free and, in the original units, has closed degrees at least eleven and adjacent unions of mass at most fifteen. The #link(<ch-claw>)[claw-free classification] proves the theorem. $square.stroked.tiny$

One reason for the constant is visible in the forbidden pattern. If $z$ misses a triangle, the three triangle neighborhoods each meet $N\(z\)$ in mass at least six. Their total overlap counted in pairs is at least $18 - 10 = 8$. Thus the #emph[average] codegree of the three edges is at least $8\/3$. The theorem requires a lower bound on #emph[every] edge. The average alone does not supply it.

== Verification
<ch-tangent-verification>
The digest of `checks/tangent.json` is `8f2edb33808bb9d7d76ba5613e14334bf39b34d9f4abbd4eeec644b954c26850` in SHA-256. The first verifier tabulates all $2^21$ masks and obtains the permutation sums by traversing orbits. A second verifier builds representatives by adding vertices and evaluates all $7 !$ permutations separately for each one. Both check the integer Gram matrices and the signs in (3).

```sh
python3 checks/check_flags.py
python3 checks/check_seven.py
```

== Finding a certificate with exact zeros
<ch-tangent-finding-a-certificate-with-exact-zeros>
Ordinary rounding can destroy (3) at the graphs appearing in an independent sample from $K G\(7\,2\)$. Indeed every nonnegative expectation used in a successful certificate must vanish there. If $Q$ is a positive semidefinite moment matrix at that distribution, then $"tr"\(B Q B^(sans(T))\)= 0$ requires every row of $B$ to lie in the kernel of $Q$.

The search restricts each matrix to this kernel. The 199 coordinates in the support of the example are free in the linearized search. Other coordinates are nonnegative and normalized to sum one. A dual solution suggests squares and scalar coefficients. The extraction step rounds the free coordinates of the Gram factors, solves for the remaining coordinates in the rational kernels, and uses six-root scalar tests to cancel the residuals on the 199 classes exactly. A common denominator gives the integer multiplier. The signs outside the support and the signs of the corrected scalars still need checking. This explains the construction only. The proof of (3) uses no solver output or assumption on the support.

The numerical search used edge parameter $8/3$ and bias $0.012$. The exact test above works directly on the resulting integer certificate.

#pagebreak(weak:true)
#small(tint:ocean)[25 #h(6pt) / #h(6pt) DELETION]
#v(-3pt)
= Removing edges with nearly identical neighborhoods
<ch-deletion>
Use the hypotheses of #link(<ch-quad>)[the four-clique test] in the complement $H$. The total mass is 21, all degrees are at most ten and every nonedge has codegree at least six. Write $c_(x y)$ for codegree, including at repeated vertices.

#strong[Theorem.] Unless $H$ is the balanced independent blowup of $K G\(7\,2\)$, it has four pairwise adjacent vertices with #formula("", $display(c_(x y) < 10 - 10^(- 6))$) on all six pairs. In particular the four-clique required in a strict witness cannot always be explained by an edge with arbitrarily close neighborhoods.

== Losses under deletion
<ch-deletion-losses-under-deletion>
Set $epsilon.alt = 10^(- 6)$. Delete all edges with $c_(x y) gt.eq 10 - epsilon.alt$, calling the new graph $F$. Write $r_x$ for the mass of the neighbors deleted at $x$, $R = integral r_x$ in the original mass measure, and $c'_(x y)$ for the new codegree. For any edge of $H$, the two endpoints have missed mass at least one in common, and a vertex there sees mass at least six in each of their neighborhoods. Thus $c_(x y) gt.eq 2$ on edges. At a fixed vertex $x$ the integral of the surplus over the floors two and six is at most $10 d_x - 2 d_x - 6\(21 - d_x\)lt.eq 14$. Hence $r_x lt.eq 14\/\(8 - epsilon.alt\)$. Every deleted edge therefore has $c'_(x y) gt.eq 10 - epsilon.alt - 28\/\(8 - epsilon.alt\)> 6$.

We have the following two error budgets, counting both orders. #formula("1", $display(integral_(x y in.not E\(F\))\(6 - c'_(x y)\)_(+) lt.eq 2 epsilon.alt R\,#h(2em) integral_(x y in E\(F\))\(2 - c'_(x y)\)_(+) lt.eq 20 epsilon.alt R\/3 .)$) For the first, an old nonedge $x y$ can lose a common neighbor $z$ if $x z$ or $y z$ was deleted. For fixed deleted $x z$, the eligible $y$ have mass at most $\|N_H\(z\)\\N_H\(x\)\|lt.eq epsilon.alt$. Sum in both directions.

For a retained edge $x y$ let $D$ be its common nonneighbors in $H$, of mass at least $1 + c_(x y) gt.eq 3$. For each $z in D$, at least two mass in $N_H\(z\)$ was common to $x\,y$. A lost common neighbor $w$ sees mass at most $epsilon.alt$ in $D$ since at least one of $x w\,y w$ was deleted. Thus #formula("", $display(\(2 - c'_(x y)\)_(+)\|D\|lt.eq epsilon.alt\(r_x + r_y\).)$) Integrate on retained edges to get (1).

== Reusing the integer inequality
<ch-deletion-reusing-the-integer-inequality>
Suppose $F$ is $K_4$-free. Evaluate the seven-position rule of #link(<ch-quad>)[§29] on independent samples from $F$, normalized to a probability measure. The sum of the expected scores is nonpositive by its permutation bound, which uses only the absence of a four-clique.

For a lower estimate retain only the single-mark scores with six roots, the other degree scores being nonnegative in expectation. Conditional on the marked vertex the expected coefficient of $10 - d_F\(x\)$ in these retained scores is at least #formula("", $display(m = 42 dot.op 10^99\/120 .)$) For two marks condition on the two vertices, averaging equally over their two orders since the slack is symmetric. The expected coefficient of $c'_(x y)$ minus the relevant floor is nonnegative, since after conditioning also on all the roots, the two remaining lists are independent and the resulting quadratic form is positive semidefinite. The expected coefficient is at most #formula("", $display(M_0 = 63 dot.op 10^105\/48 quad upright("on nonedges")\,#h(2em) M_1 = 24 dot.op 10^105\/48 quad upright("on edges") .)$) #text(fill: ink)[The exact verifier] checks these bounds pointwise after averaging over the $120$ permutations fixing one mark, or the $48$ permutations preserving the marked pair. For each term the marks are placed first in the six positions remaining after removing the last, independent sample. We use the same Gram entries, including the multiplier when the number of roots is smaller than six. This gives 427 one-mark orbits and 492 and 424 two-mark orbits with the two marks respectively nonadjacent and adjacent. The pointwise upper bounds allow signed off-diagonal Gram entries.

Consequently by (1) the sum of expected scores is at least #formula("", $display(frac(m R, 21) - frac(epsilon.alt R, 21^2) (2 M_0 + 20 / 3 M_1)\,)$) strictly positive for $R > 0$. Thus $R = 0$, and $H = F$ is the balanced example by #link(<ch-quad>)[the four-clique test]. This proves the assertion. $square.stroked.tiny$

For replay run both `checks/check_flags.py` and `checks/check_deletion.py` with `python3`.

#pagebreak(weak:true)
#small(tint:ocean)[26 #h(6pt) / #h(6pt) ROBUST]
#v(-3pt)
= A neighborhood with small codegree errors
<ch-robust>
Keep $H\,x\,X\,P\,Q$ and the degree and codegree inequalities of #link(<ch-local>)[the one-vertex theorem]. There is a uniform gap in its first hypothesis.

#strong[Theorem.] If $H\[Q\]$ is bipartite and #formula("", $display(c_(x y) lt.eq 6 + 10^(- 3) quad upright("for all ") y in Q\,)$) then $H$ is a balanced independent blowup of $K G\(7\,2\)$.

== Components of missing pairs
<ch-robust-components-of-missing-pairs>
Set $theta = 10^(- 3)$. As in #link(<ch-local>)[§23], split $Q$ into independent sets $R\,S$ with $a =\|R\|lt.eq b =\|S\|$. Write $p =\|P\|= 10 - delta$, $h = 4 - delta$, $q = a + b < 11 + delta$. For $y in Q$ put $e_y = c_(x y) - 6 in\[0\,theta\]$ and $M_y = P\\N\(y\)$, so $\|M_y\|= h - e_y$. Degrees in $Q$ are between $3 - theta$ and $4 - e_y$, so $\(3 - theta\)b lt.eq 4 a$.

Let $F$ be the bipartite graph of missing pairs across $R\,S$. For $y z in E\(F\)$ the common neighbors all belong to $P$, so #formula("1", $display(\|M_y union M_z\|lt.eq h\,#h(2em)\|M_y\\M_z\|lt.eq theta .)$) For $t in P$ let $A_t\,B_t$ count missed mass in $R\,S$, respectively. Inequalities (1) and (2) of the one-vertex proof still apply. In particular #formula("2", $display(2 lt.eq d_P\(t\) & lt.eq A_t + B_t - 1 - delta\,\
7 + delta - b +\|N\(t\)inter M_y\| & lt.eq A_t #h(2em)\(t in M_y\,med y in R\)\,)$) and likewise for $S$. If $b lt.eq 4$, the small-sides proof works unchanged with each support of mass at least $h - theta > 3 - delta$.

Suppose $b > 4$. Every vertex $y in R$ has a neighbor in $F$. Thus $M_y$ contains at most $theta$ mass from $Z_B = { t : B_t = 0 }$ by (1). Integrating, $\(3 + delta\)\|Z_B\|lt.eq integral_(Z_B) A_t lt.eq a theta$. If $a lt.eq 4$, (2) gives $4 b gt.eq integral_P B_t gt.eq\(7 + delta - a\)\(p -\|Z_B\|\)> 26$, whereas $b lt.eq 16\/\(3 - theta\)$. We may assume $a\,b > 4$. The symmetric argument gives $\|Z_A\|lt.eq b theta\/\(3 + delta\)$, so $Z = Z_A union Z_B$ has mass below $0.004$.

The average of $A_t$ is at most $h a\/p lt.eq 2 a\/5$. By (2) it is at least $7 + delta - b - theta$, since $\(7 + delta - b\)b lt.eq 16$ and $p\(3 + delta\)gt.eq 27$. Summing with the other side, and writing $q = 10 + E$, gives #formula("3", $display(E gt.eq 10\(delta - theta\)\/7 > - 0.00143 .)$) Each component of $F$ meets $R\,S$ in masses at least $a - 4\,b - 4$, respectively. Thus the number $n$ of components is at most $q\/\(q - 8\)< 5.01$. Each has diameter at most $D = 4\(6 - n\)$. Indeed on a shortest path of length $ell$ take the edges starting at positions $0\,4\,8\,dots.h$ below $ell$. For each edge the two endpoints\' neighborhoods in $F$ have combined mass at least $q - 8$. These unions are disjoint, as the endpoints of any two chosen edges are at distance at least three. Counting also the other components gives $ceil.l ell\/4 ceil.r + n - 1 lt.eq 5$.

Choose a representative $y_i$ in $R$ from each component and set $M_i = M_(y_i)$. By (1) each $M_y$ in component $i$ differs from $M_i$ by at most $D theta$ mass in each direction. For $i eq.not j$ the missed sets of $y_i\,y_j$ in $S$ are disjoint, of masses at least $b - 4 + e_(y_i)\,b - 4 + e_(y_j)$. Their common neighbors there have mass at most $8 - b - e_(y_i) - e_(y_j)$. The two error terms cancel those from $\|M_i\|\,\|M_j\|$ in the common-neighbor inequality. This gives #formula("4", $display(\|M_i inter M_j\|gt.eq L = b - 4 - delta gt.eq 1 + E\/2 - delta > 0.713)$) by (3).

== Counting representative labels
<ch-robust-counting-representative-labels>
Put $I_t = { i : t in M_i }$, $j\(t\)=\|I_t\|$. Let $U_t$ be the union of the components indexed by $I_t$, and $V_t = Q\\N\(t\)$. Write $e\(t\)=\|V_t\\U_t\|$ and $eta\(t\)=\|U_t triangle.stroked.t V_t\|$. Integration first over $Q$ gives #formula("5", $display(integral_P e\(t\)lt.eq D q theta\,#h(2em) integral_P eta\(t\)lt.eq 2 D q theta .)$) On $j = 0$, $e\(t\)= A_t + B_t gt.eq 3$, so this set has mass $mu_0 lt.eq D q theta\/3 lt.eq 0.08$. Hence $n h gt.eq integral j gt.eq p - mu_0$, forcing $n gt.eq 3$. For a component of mass $s_i$, a point with $I_t = { i }$ outside $Z$ satisfies #formula("6", $display(s_i + e\(t\)gt.eq A_t + B_t gt.eq 4 + 2 delta - E .)$)

If $n = 3$ then $mu_0 lt.eq 0.048$, and #formula("", $display(3\(1 + E\/2 - delta\)lt.eq sum_(i < j)\|M_i inter M_j\|lt.eq 3 / 2\(3 h - p + mu_0\)= 3 - 3 delta + 3 / 2 mu_0 .)$) Thus $E lt.eq 0.048$, $delta lt.eq 0.035$ by (3), and $L > 0.98$ by (3) and (4). For each $i$, the total overlap of $M_i$ with the other two labels is at most $3.072 - 0.98$, since the other two themselves overlap by at least $0.98$. Consequently $\|I_t\|= 1$ with label $i$ on mass exceeding $4 - 0.035 - theta -\(3.072 - 0.98\)> 1.85$. Outside $Z$ this still exceeds $1.84$. By (5) the average error $e\(t\)$ there is at most $0.144\/1.84 < 0.08$. Thus (6) gives $s_i > 3.87$ for all three components, contradicting $q lt.eq 10.048$.

If $n = 4$ then $mu_0 lt.eq 0.032$. The mass with $j = 1$ is at least $2 p - 4 h - 2 mu_0 gt.eq 3.936$. No one label accounts for more than $h - L < 3.287$ of this, so two labels account for at least $0.216$ each, and at least $0.212$ each outside $Z$. Since $integral e lt.eq 0.096$, (6) gives $s_i gt.eq 4 + 2 delta - E - 0.46$ for both of them. The other two have mass at least $2 + E$ each. This yields $q gt.eq 11.08 + 4 delta$, impossible.

== A large correctly labeled subgraph
<ch-robust-a-large-correctly-labeled-subgraph>
We now have five components. Each has at least $a - 4$ mass in $R$ and $b - 4$ in $S$, so $a\,b lt.eq 5$, $E lt.eq 0$ and $delta lt.eq theta$. In particular $\|X\|= 1 + delta - E gt.eq 1$. Writing $alpha_i\,beta_i$ for the two side masses in component $i$ gives #formula("", $display(0.9985 lt.eq a - 4 lt.eq alpha_i lt.eq a - 4\(a - 4\)lt.eq 1.0045)$) by (3) and $b lt.eq 5$, and the same bounds hold for $beta_i$.

Here $integral e lt.eq 0.04$ and $integral eta lt.eq 0.08$. At $j = 0$ we have $e\(t\)gt.eq 3$. At $j = 1$ we have $e\(t\)gt.eq 3 - 2.009 = 0.991$. Thus $integral\(2 - j\)_(+) lt.eq 1.01 integral e lt.eq 0.0404$. Since $integral j lt.eq 5 h lt.eq 2 p$, the mass with $j gt.eq 3$ is at most $0.0404$ as well. By (4) each pair ${ i\,l }$ is exactly $I_t$ on mass at least $L - 0.041 > 0.956$.

Retain only the vertices of $P$ with $j = 2$ and $eta\(t\)lt.eq 0.45$. The error cutoff loses less than $0.178$ mass over all ten pairs. For each retained $t$, #formula("7", $display(d_P\(t\)lt.eq 3.018 + 0.45\,#h(2em)\|N\(t\)inter M_i\|lt.eq 0.009 + 0.45 quad\(i in I_t\))$) by (2), since $A_t lt.eq 2.009 + 0.45$ and $A_t + B_t lt.eq 4.018 + 0.45$.

For retained $t\,u$ on disjoint pairs, common neighbors in $P$ have mass at most $4\(0.459\)+ 0.041$. Indeed apply (7) on the four indicated $M_i$. Outside those sets $j lt.eq 1$. Their common neighborhood outside $P$ has mass at most $11 + delta - 4\(1.997\)+ 2\(0.45\)$, by subtracting the four components and allowing both errors. Together these bounds are less than six, so $t u$ is an edge.

For retained $t$ and $y$ in a component outside $I_t$, $y$ sees both opposite side classes indexed by $I_t$. Thus $y\,t$ have common mass at most $4 - 2\(0.9985\)+ 0.45$ in $Q$, none in $X$, and at most $3.018 + 0.45$ in $P$. Again the sum is below six.

Label $X$ by ${ 6\,7 }$, retain $I_t$ on $P$, and label the two sides of component $i$ by ${ i\,6 }$ and ${ i\,7 }$. Opposite sides in different components are completely joined, as are $X$ and $P$. We have proved all joins between disjoint labels. Trim each class to mass at most one, splitting vertices into independent twins as needed. The total retained mass is at least #formula("", $display(1 + 10\(0.9985\)+ 10\(0.956\)- 0.178 > 20 .)$) Apply #link(<ch-rigidity-absorbing-an-exceptional-set>)[the absorption proposition] to the complement. If vertices were split, all copies have identical neighborhoods and lie in the same final class, so the conclusion holds on the original graph. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[27 #h(6pt) / #h(6pt) MINIMUM]
#v(-3pt)
= What the lowest codegrees would force
<ch-minimum>
Let $H$ have positive vertex masses totaling 21, degrees at most ten and common-neighbor mass $c_(u v) gt.eq 6$ for nonadjacent $u\,v$, including repeats. Integrals mean sums with these masses. The argument is independent of claw-freeness. Every edge codegree is at least two by taking a common nonneighbor. We study the range where the minimum edge codegree is $2 + eta$, $0 lt.eq eta lt.eq 1$.

Fix an edge $x y$ attaining the minimum. Let #formula("", $display(C = N\(x\)inter N\(y\)\,quad A = N\(x\)\\C\,quad B = N\(y\)\\C\,quad D = V\\\(N\(x\)union N\(y\)\).)$) In particular $x in B$ and $y in A$. Put $S = A union B$, $c =\|C\|= 2 + eta$, $d =\|D\|gt.eq 3 + eta$ and $s =\|S\|= 19 - eta - d$. Let $r_v\,t_v$ be the degrees of $v$ into $D\,C$ respectively. For $v in S$ write $p_v$ for its degree within its own side of $A\,B$. Comparing to the two anchors gives #formula("1", $display(p_v + r_v lt.eq 4\,#h(2em) p_v + t_v gt.eq c .)$) Indeed on $A$ use the nonedge to $y$ and the edge to $x$, and on $B$ interchange them. Set $k = integral_C t_v$.

== Separation in the common nonneighborhood
<ch-minimum-separation-in-the-common-nonneighborhood>
#strong[Lemma.] For every $z in D$ there is $w in D\\N\(z\)$ with #formula("2", $display(\|\(N\(z\)\\N\(w\)\)inter S\|gt.eq\(1 - eta^2\)\/3 .)$)

#emph[Proof.] Write $U_z = N\(z\)inter S$, $u =\|U_z\|= 8 - h$ and $delta_z = 10 -\|N\(z\)\|$. Adding the two nonedge conditions with $x\,y$ gives $t_z gt.eq 2 + r_z + delta_z$. Since $h = t_z - 2 + r_z + delta_z$ we have $2 r_z lt.eq h lt.eq 2 eta$. On either side $z$ sees at most $4 - r_z$ by subtracting the opposite nonedge condition from its degree.

Put $L = integral_D\(t_z - 2\)$, $R_z = integral_(U_z) r_v$, $T_z = integral_(U_z) t_v$. For $v in S\\U_z$, its common neighbors with $z$ in its own side have mass at least $2 - t_v$, because the other side and $D$ together contribute at most four. Count the cut between $U_z$ and its complement in each side, using $integral_S t_v lt.eq 10 c - 2 d - L - k$. This gives #formula("", $display(4 u - R_z gt.eq integral_(U_z) p_v gt.eq 2\(s - u\)-\(10 c - 2 d - L - k\)+ T_z .)$) By (1), $T_z gt.eq R_z -\(4 - c\)u$. Hence #formula("3", $display(R_z lt.eq 23 + 2 eta -\(4 - eta\/2\)h -\(L + k\)\/2 .)$) Now the integral of $\|U_z\\U_w\|$ over $w in D\\N\(z\)$ is at least $u\(d - r_z\)- R_z$. Divide by $d - r_z$ and use (3) without the $L + k$ term. The lower bound on the average is smallest at $d = 3 + eta$. There, writing $h = 2 r_z + q$ with $0 lt.eq q lt.eq 2\(eta - r_z\)$, the numerator is bounded below by #formula("", $display(1 - eta^2 +\(eta - r_z\)\(6 + eta - 2 r_z\)+\(1 - 3 eta\/2 + r_z\)q gt.eq 1 - eta^2 + 4\(eta - r_z\).)$) The denominator is $3 + eta - r_z$. This proves (2). $square.stroked.tiny$

== Induced five-cycles through a codegree-two edge
<ch-minimum-induced-five-cycles-through-a-codegree-two-edge>
#strong[Lemma.] Suppose $eta = 0$. The triples $\(u\,z\,v\)$ giving induced cycles $x\,u\,z\,v\,y\,x$ have product mass greater than $3\/8$.

#emph[Proof.] All of $D$ is independent, sees all of $C$, and every $z in D$ sees mass four on each of $A\,B$. Write $\|A\|= 8 - alpha$, $\|B\|= 8 - beta$, $e = alpha + beta = d - 3$, so $s = 16 - e$. Let $cal(M)$ be the missing pairs in $A times B$, $M$ their product mass and $m_v$ the mass missed on the side opposite $v$.

For $z in D$ let $J_z$ count by product mass the missing pairs in $\(A inter U_z\)times\(B inter U_z\)$. Put $E_z = integral_(U_z) m_v$ and let $R\,T\,E\,J$ be the averages over $D$ of $R_z\,T_z\,E_z\,J_z$, respectively, normalized by $d$. Each pair counted by $J_z$ gives the desired induced five-cycle. It cannot include either anchor since $z$ misses them. We show $J > 1\/8$.

For $v in S\\U_z$ the lower bound $2 - t_v$ on its same-side neighbors in $U_z$ can be increased by the mass of its missed opposite neighbors in $U_z$. These increases sum to $E_z - 2 J_z$, so the cut count in (3) sharpens to #formula("", $display(32 - R_z gt.eq integral_(U_z) p_v gt.eq 2 + k + T_z + E_z - 2 J_z .)$) Also $T_z + k = integral_C c_(z w) gt.eq 4$. Thus #formula("4", $display(R + E lt.eq 26 + 2 J .)$) Set $g = R - 4 d gt.eq 0$, since $\|U_z inter U_w\|= c_(z w) - 2 gt.eq 4$ for $z\,w in D$.

Define $n_v = m_v + beta$ on $A$ and $n_v = m_v + alpha$ on $B$. The opposite-side degree is $8 - n_v$. By (1) and the degree cap $n_v gt.eq r_v$, while the nonedge to the opposite anchor gives $n_v lt.eq 2 + t_v lt.eq 4$. Since $integral_A r_v = integral_B r_v = 4 d$, #formula("5", $display(E = d^(- 1) integral_S r_v m_v gt.eq R - 4 e = 12 + g\,#h(2em) g + 2 e lt.eq 1 + J\,)$) where the last step uses (4).

#strong[Variance.] Assume $J lt.eq 1\/8$. Thus $g lt.eq 9\/8$, $e lt.eq 9\/16$. Let $w_v = n_v - r_v$ and $W = integral_S w_v = 2 M - 24 - 2 alpha beta$. Using $integral_S r_v = 8 d$ and $integral_S r_v^2 = d R$ gives #formula("", $display(integral_S\(r_v - 3\/2\)^2 = d g + 4 e^2 - 9 e\/4 lt.eq d g\,#h(2em) integral_S r_v w_v = d\(E + 4 e - R\)lt.eq 2 d\(1 + J - 2 e - g\).)$) Since $0 lt.eq w_v lt.eq 4$, completing a square gives $\(3\/2 - r_v\)w_v lt.eq 3 w_v\/4 +\(4\/3\)\(r_v - 3\/2\)^2$. Integrating yields $W lt.eq\(8\/3\)d\(1 + J - 2 e\)-\(8\/9\)d g$. Hence #formula("6", $display(M lt.eq 12 + e^2\/4 +\(4\/3\)\(3 + e\)\(9\/8 - 2 e\)-\(4\/9\)d g lt.eq 33\/2 - 4 g\/3 .)$)

#strong[Correlation.] On $S$ put $f_z\(v\)= 1_(U_z)\(v\)- 1\/2$ and $F_(u v) = integral_D f_z\(u\)f_z\(v\)$. Since $\|U_z\|= 8$, $integral_S f_z f_w = c_(z w) - 6 - e\/4$. Therefore #formula("", $display(integral_(S^2) F^2 = integral_(D^2)\(c_(z w) - 6 - e\/4\)^2 lt.eq 4 d g + d^2 e^2\/16\,)$) using $0 lt.eq c_(z w) - 6 lt.eq 4$ and $integral_(D^2)\(c_(z w) - 6\)= d g$. Moreover $integral_(A times B) F^2 lt.eq 1 / 4 integral_(S^2) F^2$ by applying $4 a b lt.eq\(a + b\)^2$ to $a = integral_A f_z f_w$ and $b = integral_B f_z f_w$ and integrating over $z\,w$.

Finally $integral_(cal(M)) F = d\(J - E\/2 + M\/4\)$. Apply (5), (6) and Cauchy\'s inequality to obtain #formula("", $display(7\/4 + 5 g\/6 lt.eq E\/2 - M\/4 - J lt.eq sqrt(M\(g\/d + e^2\/64\)) lt.eq sqrt(11 g\/2 + 1\/12) .)$) After squaring, the difference of the outer expressions is at least $49\/16 - 1\/12 -\(31\/12\)\(9\/8\)> 0$, impossible. Thus $J > 1\/8$, giving product mass $d J > 3\/8$. $square.stroked.tiny$

The equality analysis does not exclude a minimum edge codegree of two. The five-cycle count concerns an edge attaining that value. A uniform gap above two requires another argument.

#pagebreak(weak:true)
#small(tint:ocean)[28 #h(6pt) / #h(6pt) BINARY]
#v(-3pt)
= Binary nonedge codegrees
<ch-binary>
Let $H$ be a positive-mass graph under #link(<ch-tangent>)[the basic conditions]. Assume that for every nonedge, including repetitions, the codegree is either six or ten. The graph is then regular of degree ten since every degree is at least nine. Two vertices with identical open neighborhoods are called twins. A nonedge has codegree ten exactly when its endpoints are twins. Pass to the quotient by twins, writing $w_x$ for the mass of a quotient vertex. Thus every distinct nonadjacent pair in the quotient has codegree six.

== A transfer identity
<ch-binary-a-transfer-identity>
For $S subset V$ let $e\(S\)$ count ordered adjacent pairs in $S$ by product mass. If $x\,y$ are distinct nonadjacent vertices then #formula("1", $display(e\(N\(y\)\\N\(x\)\)- e\(N\(x\)\\N\(y\)\)= 4\(w_x - w_y\).)$) In fact #formula("", $display(e\(N\(x\)\)= integral_(N\(x\)) c_(x z) = 100 - 6\(11 - w_x\)- 10 w_x = 34 - 4 w_x .)$) Put $C = N\(x\)inter N\(y\)$. Counting length-three walks from $x$ to $y$ by their first or last step gives $integral_C c_(x z) = integral_C c_(y z)$, since in either direction the other four units of neighbors contribute $4 dot.op 6$. Thus the cuts from $C$ to the two differences have equal mass. Subtract the two neighborhood edge counts to obtain (1).

== A triangle-free nonneighborhood
<ch-binary-a-triangle-free-nonneighborhood>
#strong[Proposition.] Choose $x$ of maximum weight. Put $P = N\(x\)$ and $Q = V\\\(P union { x }\)$. If $H\[Q\]$ is triangle-free, the original graph is a balanced independent blowup of $K G\(7\,2\)$.

#emph[Proof.] Write $w = w_x$ and $q = 11 - w$. The graph on $Q$ is 4-regular by mass. If it is bipartite apply #link(<ch-local>)[the one-vertex theorem]. Otherwise take a shortest odd cycle, of length $ell gt.eq 5$. No vertex in $Q$ sees more than two cycle positions. For three or more, all cyclic gaps are at least two by triangle-freeness. An odd gap is then at most $ell - 4$, and closes by two edges to a shorter odd cycle. Vertices on the cycle see only their two neighbors there since it is induced. Thus $4 ell lt.eq 2 q < 22$, giving $ell = 5$ and $w lt.eq 1$.

Write $c_i$ for the five vertices with indices modulo five. Let $S_i$ see $c_(i - 1)\,c_(i + 1)$, let $T_i$ see only $c_i$, and let $Z$ see none of the cycle in $Q$. Write $s_i\,t_i\,z$ for their masses, $T = sum_i t_i$. Counting at each cycle vertex gives $s_(i - 1) + s_(i + 1) = 4 - t_i$. Hence #formula("", $display(T\/2 + z = 1 - w\,#h(2em) s_i = 1 + w + tau_i\,#h(2em) tau_i = t_(i - 2) + t_(i + 2) + z .)$) The first identity follows by summing, and substitution verifies the second since the homogeneous system on the five-cycle has only the zero solution.

For $u in Q$ write $M_u = P\\N\(u\)$ of mass four. For distinct $u\,v in S_i$ the union of their neighborhoods in $Q$ is contained in $N_Q\(c_i\)union T_(i - 2) union T_(i + 2) union Z$. Indeed the two cycle positions they see preclude any neighbor sharing either position. Thus the common mass in $Q$ is at least $4 - tau_i$. These two vertices are nonadjacent and have common mass $2 +\|M_u inter M_v\|$ in $P$. It follows that #formula("2", $display(\|M_u inter M_v\|lt.eq tau_i .)$)

If $w < 1$, every $s_i > 2 w$, giving at least three quotient vertices per $S_i$. Three sets in (2) have union at least $12 - 3 tau_i$ in mass ten. Thus each $tau_i gt.eq 2\/3$, and the average is $\(2 T + 5 z\)\/5 lt.eq 1 - w$. Hence $w lt.eq 1\/3$. Now $s_i\/w gt.eq 6$. For any six vertices of $S_i$ let $f$ count their six $M$-sets at each point of $P$. Then #formula("", $display(24^2\/10 lt.eq integral_P f^2 lt.eq 24 + 30 tau_i\,)$) forcing every $tau_i gt.eq 1.12$, impossible.

At $w = 1$ each $s_i = 2$ and $tau_i = 0$. By (2) each $S_i$ has at most two vertices, hence exactly two, of mass one. The joins of consecutive classes are complete by the degree condition. Vertices in classes at distance two have two common units in $Q$, so each of the four intersections of their $M$-sets has mass two. Thus the two disjoint sets on one side have the same union as the two on the other. Stepping by two around the cycle shows that this union, of mass eight, is the same for all five classes. The other two units of $P$ see all of $Q$ and $x$, exceeding the degree cap. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[29 #h(6pt) / #h(6pt) QUAD]
#v(-3pt)
= The independence number three case
<ch-quad>
Let $G$ be a finite simple graph with at least two vertices and positive masses totaling 21. For all vertices and all edges, respectively, assume #formula("1", $display(\|N_G\[x\]\|gt.eq 11\,#h(2em)\|N_G\[x\]union N_G\[y\]\|lt.eq 15 .)$)

== Classification
<ch-quad-classification>
#strong[Theorem.] If $G$ has no independent set of four vertices, then $G$ is a clique blowup of $L\(K_7\)$ with every class of mass one.

In particular this resolves the #link(<ch-outer>)[finite formulation] of Question 5.1 under $alpha\(G\)lt.eq 3$. This assumption allows claws. Three disjoint edges of $K_7$ form an independent triple in the equality example.

#emph[Proof.] Write $H = overline(G)$. Then $H$ is $K_4$-free, the maximum open degree is at most ten and the minimum nonedge common count is at least six. Every vertex misses another vertex. Otherwise it has mass at least eleven and some other vertex has degree greater than ten. The nonedge comparison therefore applies to repeats too. For any edge $x y$ of $H$, some vertex $z$ misses both endpoints. Within $N_H\(z\)$ the intersections with $N_H\(x\)$ and $N_H\(y\)$ both have mass at least six. Thus every edge has at least two mass of common neighbors.

Use the #link(<ch-tangent-a-certificate-that-rules-out-a-claw-in-the-complement>)[seven-position scoring rule] on #text(fill: ink)[quad.json] with total mass 21, degree cap 10, nonedge floor 6 and edge floor 2. Explicitly, the odd-root factor is one. At even root counts a separate sample with adjacency indicators $b_i$ gives factors $10 - 21 b_i$, $21 b_i b_j - 6$ and $21 b_i b_j - 2$ for a single mark, a nonedge and an edge respectively. Each of the 1,510 integer scores has nonnegative expectation. Indeed the Gram factor from two independent lists conditional on the roots has expectation a sum of squares, the marked factor is conditionally independent and has nonnegative mean, and the six-root scalar coefficients are nonnegative.

Let $F$ be the sum of these scores. The verified inequalities are #formula("2", $display(sum_(pi in frak(S)_7) F\(pi J\)lt.eq 0 quad upright("for all ") K_4 upright("-free ") J\,)$) with strict inequality if $J$ has an induced triangle and an isolated vertex on some four positions. A seven-position sample from $H$ with replacement is always $K_4$-free because the four vertices of a clique would have distinct labels. Hence the expected sum is at most zero by (2) and at least zero by permutation invariance. A triangle plus an isolated vertex in $H$ would give a positive probability of strict negativity already by choosing the first four positions. This is impossible.

The complement $G$ is therefore claw-free, and #link(<ch-claw>)[the structural classification] gives the result. Conversely the claimed blowups satisfy (1), since eleven pairs meet a specified pair and fifteen meet the union of two incident pairs. $square.stroked.tiny$

The $K_4$ restriction is used in (2). #link(<ch-tangent>)[The other certificate] works without this restriction at the stronger edge floor $8\/3$. Together the results imply that a strict witness requires both a $K_4$ in $H$ and an edge with common mass in $\(2\,8\/3\)$. This need not be an edge of the same $K_4$.

== Reproducibility
<ch-quad-reproducibility>
The two verifiers below find 685 $K_4$-free orbits among 1,044 isomorphism classes on seven positions. Exactly 199 of the 685 give zero. All 442 containing the specified induced four-vertex graph give negative totals. The first verifier tests all four-subsets directly. The second relabels the first six edge bits to identify the 35 possible cliques, builds representatives by adding vertices and sums all 5,040 permutations separately.

```sh
python3 checks/check_flags.py
python3 checks/check_seven.py
```

The SHA-256 digest of #raw("quad.json") is #raw("1a47888a81a78c8a19bfd28cf13924aedf7ab90a087ea2672f2e02a714f1b8c0"). The search followed #link(<ch-tangent-finding-a-certificate-with-exact-zeros>)[the earlier face calculation] on $K_4$-free graphs with edge parameter two and bias $0.012$. Only the integer certificate and its sign check enter the proof.

#pagebreak(weak:true)
#small(tint:ocean)[30 #h(6pt) / #h(6pt) CLAW]
#v(-3pt)
= Equality and the claw obstruction
<ch-claw>
Let $G$ be a finite simple graph with at least two vertices of positive real masses totaling 21, and assume #formula("1", $display(\|N_G\[x\]\|gt.eq 11\,#h(2em)\|N_G\[x\]union N_G\[y\]\|lt.eq 15 quad\(x y in E\(G\)\).)$) All set sizes in the proof are masses, except for explicitly counted indices and cycle lengths. A claw means an induced $K_(1\,3)$.

#strong[Theorem.] If $G$ is claw-free then it is a clique blowup of $L\(K_7\)$ with all 21 classes of mass one.

This allows equality in both bounds. In particular any strict counterexample to #link(<ch-outer>)[the finite question] has a claw. We first force an induced five-cycle, then use the ways a vertex can meet it to reconstruct the two-element labels of the line graph.

== Passing to the complement
<ch-claw-passing-to-the-complement>
Write $H = overline(G)$. From here on, seeing means adjacency in $H$. Use open neighborhoods and write $d_x =\|N_H\(x\)\|$ and $c_(x y) =\|N_H\(x\)inter N_H\(y\)\|$. Then #formula("2", $display(d_x lt.eq 10\,#h(2em) c_(x y) gt.eq 6 quad\(x eq.not y\,med x y in.not E\(H\)\).)$) Every triangle in $H$ is dominating, since a vertex seeing none of it gives a claw in $G$. Also $H$ has no $K_4$. Each vertex would see at least two of its members, so their degrees would sum to at least $42 > 40$.

For any edge $x y$ in $H$ choose a vertex $z$ missing both endpoints, possible by $d_x + d_y lt.eq 20$. Then #formula("3", $display(c_(x y) gt.eq c_(x z) + c_(y z) - d_z gt.eq 2 .)$) Every vertex misses another vertex, since $G$ has no isolated vertices by (1) and the order assumption. Thus $d_x gt.eq 6$, and the nonedge bound in (2) also holds for identical vertices. Counting two-step walks gives $10 d_x gt.eq 2 d_x + 6\(21 - d_x\)$, so $d_x gt.eq 9$.

Each vertex sees one or two members of a triangle $x y z$. Thus #formula("4", $display(c_(x y) + c_(x z) + c_(y z) = d_x + d_y + d_z - 21 lt.eq 9 .)$) In particular $2 lt.eq c_(x y) lt.eq 5$ on edges, since (3) supplies a triangle. Equality at five forces the other two codegrees to be two and all three degrees to be ten.

== Odd cycles
<ch-claw-odd-cycles>
On an induced cycle of length at least five, say that a vertex covers an edge when it sees both endpoints. Each covered edge forms a triangle with this vertex. A cycle vertex missing the covering vertex must see at least one endpoint of that edge.

First suppose there is an induced odd cycle of length at least seven. Any vertex covering an edge sees the whole cycle. Indeed, if it misses position $j$, the covered edge must be $j - 2\,j - 1$ or $j + 1\,j + 2$ in cyclic notation. In the first case the same vertex must see both $j + 2$ and $j + 3$, as neither sees the first edge. This new covered edge is impossible since $j$ sees neither endpoint. The second case is symmetric.

The set $T$ seeing the whole cycle is nonempty by (3). It is independent by exclusion of $K_4$. Every other vertex sees an independent subset of the cycle and so misses an edge, by oddness. Thus it must see every member of $T$ by triangle domination. This complete join is impossible, since each side would have mass at most ten.

We next show that #strong[there is an induced five-cycle in $H$]. Suppose otherwise. An induced odd cycle of length at least nine in $G$ gives a $K_4$ in $H$, and a five-cycle is self-complementary. Consider a seven-cycle in $G$ with no chord. For any vertex, let $S$ be the cycle positions it sees in $H$. Neither $S$ nor its complement on the cycle contains three pairwise nonconsecutive positions, by the $K_4$ and dominating triangle conditions. Thus $S$ has three or four positions, since any five positions contain three pairwise nonconsecutive ones. The pattern $101$ of membership is impossible, as the two endpoints and the vertex in question would form a triangle missed by the middle position. This also holds for vertices on the cycle, which see four consecutive positions.

Consequently $S$ is consecutive or consists, up to symmetry, of positions $0\,1\,4$ modulo seven. Indeed separated runs have gaps of at least two. In the latter case the vertex together with positions $6\,0\,1\,2$ induces a five-cycle in $G$. For the remaining consecutive patterns, let $a$ be the mass seeing four. Summing degrees over the cycle gives $63 + a lt.eq 70$. Summing common-neighbor masses on its seven distance-three pairs gives precisely $a$, since each consecutive four contains one such pair and each consecutive three contains none. But (3) gives $a gt.eq 14$, a contradiction.

By #link("https://thomas.math.gatech.edu/PAP/spgc.pdf#page=3")[the strong perfect graph theorem, Theorem 1.2], $H$ would be perfect, hence three-colorable since it has a triangle and no $K_4$. This too is impossible. Every independent set $A$ has mass less than eleven. Otherwise each outside vertex misses some member of $A$, hence sees at least six outside $A$ by (2) and at most four inside. Counting the cut then gives $9\|A\|lt.eq 4\(21 -\|A\|\)$, impossible.

In a three-coloring each vertex must therefore miss a vertex of at least one other color. Missing members of both other colors would force degree at least twelve by (2), since all common neighbors for a nonedge across colors belong to the third color. Thus every vertex misses members of exactly one other color. Some color $A$ participates in missing pairs with each of $B\,C$, as the graph of missing color pairs has no isolated vertex. Choose $b in B$ and $c in C$ each missing a member of $A$. Then $b$ sees all of $C$, $c$ sees all of $B$, and each member of $A$ sees $b$ or $c$. Thus $d_b + d_c gt.eq 21$, impossible. This proves the five-cycle claim.

== The five-cycle patterns
<ch-claw-the-five-cycle-patterns>
Fix an induced five-cycle $c_0\,dots.h\,c_4$ in $H$, using indices modulo five. Classify every vertex by the indices it sees. Use lower case for the masses of the following classes.

#figure(
  align(center)[#table(
    columns: 2,
    align: (auto,auto,),
    table.header([Class], [Cycle indices seen],),
    table.hline(),
    [$T$], [All five],
    [$U_i$], [$i\,i + 1\,i + 3$],
    [$V_i$], [$i - 1\,i + 1$],
    [$W_i$], [$i$],
    [$Z$], [None],
  )]
  , kind: table
  )

To check the list, covering $i\,i + 1$ forces seeing $i + 3$ by triangle domination. Four neighbors are impossible since the edge opposite the missed position is covered. Without a covered edge the indices are independent. In particular $c_i in V_i$. Write $U\,V\,W$ for the respective unions and $u\,v\,w$ for their masses.

#strong[No missed five-cycle.] Suppose $z_0 in Z$. Every covered edge forces $z_0$ to see its covering vertex. If $T$ is nonempty, its vertices are independent and miss all of $U$ by exclusion of $K_4$. They see all of $V\,W\,Z$, since each of these vertices misses a cycle edge. But then the disjoint sets $T union U$ and $V union W union Z$ are neighborhoods of $z_0$ and of a member of $T$, respectively, or subsets thereof. This contradicts (2).

Hence $t = 0$. By (3) each $u_i gt.eq 2$, so all equal two and $N_H\(z_0\)= U$. Summing common neighbors on the five cycle nonedges gives $2 u + v gt.eq 30$, while summing degrees gives $3 u + 2 v + w lt.eq 50$. Thus $v = 10$, $w = 0$ and $Z$ has mass one. These conclusions hold for any induced five-cycle missed by $z_0$. Replacing $c_i$ by any member of $V_i$ gives another such cycle. The new $U$ is still $N_H\(z_0\)$, and each of its members still sees exactly three positions. Hence every member of $U$ sees $V_i$ uniformly as it sees $c_i$.

Take $y in U_i$. The edge $y c_(i + 3)$ has no common neighbor in $Z$ or $V$, since $y$ misses both $c_(i + 2)\,c_(i + 4)$ and therefore the corresponding $V$ classes. If $y$ sees a member of $U_j$, triangle domination with $z_0$ requires their two index sets to cover the cycle, forcing $j = i plus.minus 1$. Neither such class sees $c_(i + 3)$. This contradicts (3).

#strong[A common neighborhood.] We now have $Z = diameter$. Counting degrees and common neighbors on the five nonedges gives #formula("", $display(5 t + 3 u + 2 v + w lt.eq 50\,#h(2em) 5 t + 2 u + v gt.eq 30\,#h(2em) t + u + v + w = 21 .)$) Thus $4 t + 2 u + v lt.eq 29$ and $t gt.eq 1$. All vertices of $T$ have the same neighborhood $P = V union W$ by the triangle and $K_4$ conditions. Fix $x in T$, let $p =\|P\|= d_x$, $Q = T union U$ and $q = 21 - p$. The graph $H\[P\]$ is triangle-free by the $K_4$ condition. Moreover #strong[$H\[Q\]$ is bipartite]. It has no triangle by domination, no induced five-cycle by the preceding argument with $x$ seeing none, and no longer induced odd cycle by the odd-cycle argument. A shortest odd cycle would be induced.

== Recovering the pair labels
<ch-claw-recovering-the-pair-labels>
Every member of $P$ misses exactly two indexed $U$ classes and sees the others, with empty classes initially permitted in this description. For $V_i$, replace $c_i$ by the vertex in question. The new universal set is again $T$, since it contains $x$ and every universal vertex on either cycle has the same neighborhood as $x$. Thus the new $U$ is $Q\\T$ and every member of $U$ still sees three positions. This gives the rule of $c_i$ for all of $V_i$, with missed indices $i - 2\,i - 4$. A member of $W_i$ must see every $U_j$ with $j eq.not i\,i - 1$ by domination of the triangle on $c_j\,c_(j + 1)$ and a member of $U_j$. It misses $U_i$ and $U_(i - 1)$, since otherwise its triangle with $c_i$ and that member would miss $c_(i + 2)$ or $c_(i - 2)$, respectively.

If $y in P$ has missed pair $I$, then #formula("5", $display(sum_(i in I) u_i = q - d_y + c_(x y) gt.eq 3\,#h(2em) t + u_i = c_(c_i c_(i + 1)) lt.eq 5 .)$)

#strong[All five $U_i$ occur.] Suppose $u_0 = 0$. Then $t gt.eq 2$ by (3). The missed pairs of $c_2\,c_4$ in (5) give $u_3\,u_2 gt.eq 3$ respectively, so both equal three and $t = 2$. The edges with indices two and three have codegree five. Apply (4) to their triangles with $x$. Then $p = 10$, $q = 11$ and $c_2\,c_3\,c_4$ each have degree ten and exactly two mass of neighbors in $P$. Thus $u_1 + u_4 = 3$. Their three neighborhoods in $P$ cover all of $P$ except $W_0\,W_1$, since no two-position independent pattern is contained in ${ 0\,1 }$. Hence $w_0 + w_1 gt.eq 4$. If $W_0$ occurs then (5) gives $u_4 = 3$, $u_1 = 0$ and $W_1$ is empty. Now $c_0$ misses $U_1\,U_3$ of total mass three, so sees eight in $Q$ and at most two in $P$, contradicting $w_0 gt.eq 4$. Reflecting about the midpoint of $c_0 c_1$ rules out $W_1$ as well.

Group $P$ into classes $P_(i j)$ by the missed pair. Endpoints of any edge in $P$ have disjoint labels, since a shared missing index supplies a vertex missing their triangle with $x$. Conversely two vertices with disjoint labels have no common neighbor in $P$, since a third pair cannot avoid both. Their common neighborhood in $Q$ is $T union U_k$ for the remaining index $k$, of mass at most five by (5). Hence they are adjacent by (2).

For distinct indices $i\,j$ write $p_(i j) =\|P_(i j)\|$ and $r_i = sum_(j eq.not i) p_(i j)$. A member of $U_i$ and one of $U_j$ have common neighborhood in $P$ of mass #formula("", $display(s_(i j) = p - r_i - r_j + p_(i j) .)$) We claim $2 lt.eq s_(i j) lt.eq 5$. If the two are adjacent they have no common neighbor in $Q$ by bipartiteness. If nonadjacent they have common mass at least six and each has at most four neighbors by mass inside $Q$, by (2) with $x$. This gives the lower bound. If $P_(i j)$ occurs then $s_(i j) = c_(x y)$ for $y in P_(i j)$, giving the upper bound. Otherwise summing $s_(k l)$ over the three pairs on the remaining indices gives $r_i + r_j gt.eq 6$, so $s_(i j) lt.eq 4$.

Choose a bipartition of $H\[Q\]$. Vertices in different $U$ classes on opposite sides have no common neighbor in $Q$, so must be adjacent since $s_(i j) < 6$. Within one $U_i$ there are no edges by exclusion of $K_4$ with $c_i\,c_(i + 1)$. The vertices of $T$ are isolated within $Q$. Give $T$ the pair of two new indices ${ a\,b }$, give $U_i$ the labels ${ i\,a }$ and ${ i\,b }$ according to side, and retain the labels of $P$. All adjacencies in $H$ are now exactly disjointness of labels. Thus $G$ is a clique blowup of the line graph of a simple graph on seven indices, allowing unused pairs. #link(<ch-rigidity-all-weighted-line-graphs>)[Proposition 1] forces all pairs to occur with mass one. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[31 #h(6pt) / #h(6pt) RIGIDITY]
#v(-3pt)
= Rigidity of the line graph example
<ch-rigidity>
Give the vertices of a finite simple graph $G$ on at least two vertices positive real masses totaling 21. Write $B_x = N\[x\]$ and $\|A\|$ for mass. Assume #formula("1", $display(\|B_x\|gt.eq 11\,#h(2em)\|B_x union B_y\|lt.eq 15 quad\(x y in E\).)$) Any two closed neighborhoods intersect in mass at least one. Adjacent ones intersect in mass at least seven. Two special cases of (1) force $G$ to be the balanced clique blowup of $L\(K_7\)$. In particular neither admits the strict improvement needed for a counterexample to the finite inequality.

== All weighted line graphs
<ch-rigidity-all-weighted-line-graphs>
#strong[Proposition 1.] Suppose $G$ is obtained from the line graph of any simple graph $F$ by replacing each vertex with a nonempty clique and joining cliques fully along edges. Then (1) forces $F = K_7$ up to isolated vertices, and all 21 cliques have mass one.

#emph[Proof.] Discard isolated vertices in $F$. Write $w_(i j)$ for the clique mass of edge $i j$, zero on absent pairs. Let $d_i = sum_j w_(i j)$. For an edge $i j$ the closed neighborhood has mass $d_i + d_j - w_(i j)$. At successive edges $i j\,j k$ the neighborhood union consists of all edges touching $i\,j\,k$ and the intersection has mass $d_j + w_(i k) gt.eq 7$.

Choose a vertex $i$ of maximum weighted degree $D$. If $D < 7$ every two-edge path closes to a triangle. Two distinct components would give disjoint closed neighborhoods in $G$, so $F = K_q$. Since $sum d_i = 42$ we have $q gt.eq 7$. Summing the neighborhood bound over all pairs gives #formula("", $display(21\(2 q - 3\)gt.eq 11 binom(q, 2) .)$) This forces $q = 7$ and equality for every edge $i j$. Summing $d_i + d_j - w_(i j) = 11$ over $j eq.not i$ gives $4 d_i + 42 = 66$. Hence $d_i = 6$ for all $i$, and every mass is one.

It remains to exclude $D gt.eq 7$. Write $U = N_F\(i\)$ and let $R$ be all the other vertices except $i$. First suppose $R$ is independent. There must be a residual edge in $F - i$, since a star would give complete $G$, contrary to (1). Every residual edge $u v$ touches $U$. The set of edges meeting $i\,u\,v$ therefore has mass at most 15. It contains the closed neighborhood of $u v$ and adds $D - w_(i u) - w_(i v)$. Thus #formula("2", $display(w_(i u) + w_(i v) gt.eq D - 4 .)$) If $D > 8$, two disjoint residual edges require $2\(D - 4\)> D$. So each residual edge meets all the others and the union for $i\,u\,v$ has mass 21, impossible.

For $7 lt.eq D lt.eq 8$, put $x_u = w_(i u)$, $y_u = d_u - x_u$ for $u eq.not i$, and $W = 21 - D$. Weight (2) by $w_(u v)$ and sum. By $x_u + y_u lt.eq D$ and Cauchy\'s inequality, #formula("", $display(\(D - 4\)W lt.eq sum_u x_u y_u lt.eq D sum_u frac(x_u y_u, x_u + y_u) lt.eq D (D - frac(D^2, D + 2 W)) .)$) Indeed $sum x_u = D$ and $sum y_u = 2 W$. Rearranging gives $\(D - 6\)\(3 D - 28\)gt.eq 0$, a contradiction.

Finally suppose $x y$ is an edge of $F\[R\]$. For each $j in U$, the positive intersection of the neighborhoods of $i j$ and $x y$ forces $j$ to touch $x$ or $y$. Exchange the endpoints to have $j x$ present. The union for $i\,j\,x$ adds $D - w_(i j)$ to the neighborhood of $j x$. Hence $w_(i j) gt.eq D - 4$ for every $j in U$, and $\|U\|$ in cardinality is at most two. A single neighbor would have degree greater than $D$. Write $U = { j\,k }$. At the open two-edge path $i\,j\,x$ we have $d_j gt.eq 7$, and likewise $d_k gt.eq 7$.

For any edge $x y$ in $F\[R\]$, choosing $j x$ present as above, the union for $i\,j\,x$ adds $d_x - w_(j x) lt.eq 4$ to the neighborhood of $i j$, whereas $d_x + w_(j y) gt.eq 7$ by $j\,x\,y$. Thus $w_(j x) + w_(j y) gt.eq 3$, and likewise $w_(k x) + w_(k y) gt.eq 3$. Since $d_j - w_(i j) lt.eq 4$, no two edges in $F\[R\]$ can be disjoint. Their total mass is at least six by the union for $j\,i\,k$. Now the union for $j\,x\,y$ contains the edges at $j$, all edges of $F\[R\]$, and any edges $k x\,k y$. These disjoint contributions give at least $7 + 6 + 3 = 16$, the last contradiction. $square.stroked.tiny$

== Absorbing an exceptional set
<ch-rigidity-absorbing-an-exceptional-set>
#strong[Proposition 2.] Suppose disjoint sets $C_e$ indexed by the pairs $e$ of $\[7\]$ each have mass at most one and together have mass $21 - b$ with $b < 1$. Suppose no edges run between sets with disjoint indices. All other edges and all vertices outside the sets are unrestricted. Under (1), the $C_e$ extend to an exact balanced clique blowup of $L\(K_7\)$.

#emph[Proof.] For any vertex $x$ put $w_e =\|B_x inter C_e\|$ and $W = sum w_e gt.eq 11 - b > 10$. For each $e$ with $w_e > 0$, choose $y in B_x inter C_e$. Then #formula("", $display(sum_(f inter e = diameter) w_f lt.eq\|B_x\\B_y\|lt.eq 4 .)$) Suppose three disjoint supported edges form a matching $M$ on $\[7\]$, leaving $u$. Summing the three inequalities gives #formula("", $display(W + w\(M\)+ sum_(e in.rev u) w_e lt.eq 12 .)$) Every supported three-matching thus has weight less than two. But the complete tripartite graph on the three matched pairs has weight at least $2 W - 12 > 8$. A uniform perfect matching in it includes each edge with probability $1\/4$ by symmetry, so one such matching has weight greater than two. All three edges are supported since each has weight at most one, a contradiction.

The support has at least eleven edges. Its matching number must be two, since a pairwise intersecting edge family is a star or a subset of a triangle. The unmatched triple is independent. Each matched pair sends at most three edges to the triple, for two disjoint ones would augment the matching. At least five crossing edges are needed. If exactly five, the four matched endpoints form a clique. One can choose disjoint crossing edges from the two pairs, since one pair sends edges to all three unmatched points. This leaves two adjacent endpoints, impossible. With six crossing edges, each pair sends all three from a single center. The two noncenters cannot be adjacent for the same reason. The edge count forces all eleven edges meeting the pair of centers. Call this unique pair $t\(x\)$.

Every vertex of $C_e$ has type $e$, since all its supported indices meet $e$. Each $C_e$ is nonempty. Two vertices of disjoint types have neighborhood intersection at most $4 + b < 7$ and hence cannot be adjacent. For the masses $m_e$ of the type classes we have $sum_(f inter e eq.not diameter) m_f gt.eq 11$ at every $e$. These inequalities sum to equality. Thus each closed neighborhood contains every allowed vertex, and Proposition 1 gives all $m_e = 1$. $square.stroked.tiny$

== A quantitative neighborhood of the example
<ch-rigidity-a-quantitative-neighborhood-of-the-example>
Suppose the graph admits a partition into 21 sets of mass one. Count the ordered pairs of adjacent vertices in sets with disjoint labels by product mass. If their total is #strong[less than two], or $2\/441$ of all ordered pairs, (1) forces the exact balanced example. No bound on the number of missing allowed adjacencies is required.

Indeed, delete every vertex whose neighbors on disjoint labels have mass at least $3\/2$. If the deleted mass is $b$, the total ordered forbidden mass is at least $3 b\/2$, and also at least $3 b - b^2$ by counting both orientations and subtracting the possible double count within the deleted set. For $b gt.eq 1$ the larger bound is at least two, so $b < 1$. Two retained vertices on disjoint labels have closed intersection less than $4 + 3 = 7$, since only four labels meet both. Thus they are nonadjacent. Apply Proposition 2.

#pagebreak(weak:true)
#small(tint:ocean)[32 #h(6pt) / #h(6pt) FORMAL]
#v(-3pt)
= What Lean checks
<ch-formal>
#text(fill: ink)[Boundary.question51] proves that the least forcing order $R$ of the double star with $2 m\,m$ private leaves satisfies #formula("", $display(21 floor.l m\/5 floor.r + 1 lt.eq R lt.eq floor.l\(21 m + 11\)\/5 floor.r)$) for every natural $m$, subject only to #text(fill: ink)[EightTest]. The upper endpoint equals $ceil.l\(21 m + 7\)\/5 ceil.r$. The external calculation verifying EightTest is described below. No external calculation enters #text(fill: ink)[the lower bound].

The Lean graph is an ordinary simple graph on the disjoint sum of the two stars, with an edge between their centers. Containment is Mathlib\'s `⊑`, an injective edge-preserving map. The definition `Forces p n m` quantifies over every finite vertex type of cardinality $p$ and every simple graph on it, using the complement for the second color. #text(fill: ink)[Copies] proves the two-leaf-set criterion. #text(fill: ink)[Symmetry] proves the full color reduction of Norin, Sun and Zhao in its order range. Also `exact_ray` gives $R\(S\(10 q\,5 q - 1\)\)= 21 q + 1$ for every positive $q$, under the same EightTest.

== The interface with integer computation
<ch-formal-the-interface-with-integer-computation>
The formal premise is an existential assertion about an integer-valued function $f$ on simple graphs on `Fin 8`. There are two requirements.

+ The inductive predicate `Positive f` builds $f$ from zero, sums, scaling by natural numbers, products of an integer flag function on two samples, marked products and scalar marks. The matching choices of root and list positions are specified by #text(fill: ink)[Sampling].
+ After adding back one unit on each of two particular scalar rows, the sum over all $8 !$ orders is nonpositive on every graph.

Here is the witness supplied by the certificate #raw("checks/boundary.json.gz"), using the bit convention and flag numbers of #link(<ch-boundary-a-finite-integer-inequality>)[the finite lemma].

- For each matrix row $v$ take the function on six-position graphs that is zero for the wrong root mask, and otherwise is the entry of $v$ at the flag number. Use `Positive.plain` with $t = 4\,u = 2$ or `Positive.marked` with $t = 5\,u = 1$. Scale each by 20160 and sum. The two masks agree because the samples share their roots. Expanding the Gram entry gives exactly this sum of products.
- For a scalar take the function on seven-position graphs equal to the stored scalar for the given mask and zero elsewhere. Subtract one unit at mask 0 marking vertex 0 and one at mask 1 marking the pair 0,2. Both checkers require these entries to be positive. Their original values are 4060163520 and 7452388800. All coefficients remain natural. Use `Positive.scalar` and add.
- This gives $f$. The formal `score f` adds exactly those two units back. Its `orbitSum` is the integer $T$ checked independently in #text(fill: ink)[Python] and #text(fill: ink)[C++] with #text(fill: ink)[a separate parser].

The checkers and the translation from JSON to this witness are outside the Lean kernel. The axiom audit reports assumptions on constants. It does not discharge a premise in a theorem statement.

== From the premise to the bound
<ch-formal-from-the-premise-to-the-bound>
#text(fill: ink)[Marks] derives the weaker common neighbor bound for adjacent vertices. All sums have integer coefficients. Sampling uses every function into the vertex set, including functions taking equal values at several positions. The two lists give a square after summation. A marked row has a further independent last position, giving a nonnegative factor for each root choice. Averaging over orders and applying the sign test forces both distinguished scalars to have total zero. The first implies degree $10\|V\|\/21$ at every vertex. The second implies common count $6\|V\|\/21$ on nonedges between vertices with different open neighborhoods. The Ramsey upper bound then follows from the color reduction.

== Classification at equality
<ch-formal-classification-at-equality>
#text(fill: ink)[SharpTest] uses the same witness, with one extra requirement. Every graph of permutation sum zero has two-subset labels giving adjacency by disjointness. Both integer checkers test this. The label function can take the same value on different positions.

Under SharpTest the result #text(fill: ink)[weighted\_classification] is an equivalence on any nonempty finite graph with positive weights in a linearly ordered commutative ring. The conditions are $21 d_x lt.eq 10 W$ and $21 c_(x y) gt.eq 6 W$ at nonedges, where $W$ is total weight and repeats count. For two or more vertices `WeightedBounds.from_distinct` supplies repeats automatically. The conclusion is a labeling by pairs in $\[7\]$, of total weight $W\/21$ per label, with adjacency exactly disjointness. The formal statement multiplies through by 21.

- #text(fill: ink)[Elimination] proves `Signs.same_signs`, an integral model for finitely many homogeneous linear signs with integral coefficients. Eliminate one coordinate at a time by comparing all upper and lower thresholds. Clear denominators and double the resulting scale to allow strict comparisons at both ends. #text(fill: ink)[Mass] simultaneously preserves all subset-mass comparisons with coefficients bounded by 21. Integer weights can be implemented by vertex replication.
- The two distinguished marks give the exact degrees and common counts. SharpTest also forbids a closed walk of length five among the nonneighbors of any one vertex. #text(fill: ink)[Shell] obtains a bipartition of its nonneighbors outside its twin class. #text(fill: ink)[Partners] shows that each vertex misses precisely one whole twin class across that split and all twin classes have equal size.
- #text(fill: ink)[Lines] recovers seven maximum independent sets, with two through each vertex. These give the labels. #text(fill: ink)[Classification] obtains an isomorphism, and `critical_ray` proves that for $q gt.eq 2$ all colorings of order $21 q$ avoiding $S\(10 q\,5 q - 1\)$ are this balanced construction, up to color and isomorphism. Returning to arbitrary weights, the integral labels are constant on the copies of each original vertex. The preserved comparisons give equal weight for each of the 21 classes.

== Replay
<ch-formal-replay>
Keep the bistar and tree–cycle projects beside this directory. Run both integer checks from the paper directory. With Lean 4.28.0 installed, the third command builds the project and checks every local declaration.

```sh
python3 checks/check_boundary.py
python3 checks/census.py checks/boundary.json.gz
python3 ../../checks/verify.py
```

With the optional second kernel installed, add #raw("--nanoda") to the third command. The file #raw("checks/formal.toml") lists the exported theorems. The asymptotic stability argument, the integer corrections away from the exact ray and the transfer to other trees remain written proofs.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= References and comparisons

#labeltext[\[1\]] #link("https://arxiv.org/pdf/1605.03612v1#page=11")[Norin, Sun and Zhao],
_Asymptotics of Ramsey numbers of double stars_,
arXiv:1605.03612v1, pp. 4–12. <ref1>
Theorem 2.4 gives the finite reduction. Corollary 3.2
and Theorem 3.3 give the line graph construction and
seven-position inequalities. Question 5.1 concerns the
private-leaf ratio. Question 5.2 concerns all trees with
part sizes in ratio two. Question 5.3 asks for the
adjacent-union constant.

#labeltext[\[2\]] #link("https://doi.org/10.1016/0012-365X(79)90132-8")[Grossman, Harary and Klawe],
_Ramsey theory for graphs, X. Double stars_, Discrete
Mathematics *28* (1979), 247–254. <ref2>
For the earlier ranges we use Theorem 1.1 of \[1\].

#labeltext[\[3\]] #link("https://arxiv.org/pdf/2401.01274v2#page=3")[Flores Dubó and Stein],
arXiv:2401.01274v2, Question 1 and Corollary 3. <ref3>
These record the upper coefficient $4.21526$ obtained
from \[1\] and supply an elementary bound.

#labeltext[\[4\]] #link("https://arxiv.org/pdf/2611.19632v1#page=28")[Karamchedu, Karamchedu, Klawe and Vindas-Meléndez],
arXiv:2611.19632v1, p. 28, item (4). <ref4>
The question for adjacent centers is distinct from the
conjectures about longer paths.

#labeltext[\[5\]] #link("https://aeb.win.tue.nl/drg/graphs/VO.html")[Brouwer, _Affine polar graphs_]. <ref5>
We verify the parameters of the elliptic graphs in POLAR.

#labeltext[\[6\]] #link("https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1")[Baker, Harman and Pintz],
_The difference between consecutive primes, II_, Theorem 1. <ref6>
The prime interval determines the error exponent in SPARSE.

#sub[How to read the sections]
Equation numbers and auxiliary variables are local to each
named section. The exact bistar-versus-star formula used
in §17 appears in _Ramsey numbers of bistars against stars_,
§3, Theorem B and (3). See also §§6–8 for the ratio tests,
uniform estimate and diagonal reduction. For the corresponding maximum
over all trees and the classification of ties see
_Trees with parts in ratio two_. The finite inputs and
the Lean interface are described in BOUNDARY and FORMAL.
