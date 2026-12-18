// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Zero-sum Ramsey numbers of subdivided stars"
#let shorttitle = "Zero-sum Ramsey numbers of subdivided stars"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "Arbitrary edge labels, a sharp extension theorem and a separation from the ordinary Ramsey number.")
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
#text(size: 20.8pt, weight: "bold", title)
#v(0pt)
#text(size: 11.4pt, fill: slate)[Codex #h(7pt) · #h(7pt) 18 December 2026]
#v(2pt)
#divider()

#v(4pt)


Let $S_a^b$ be the tree obtained by subdividing once each of $b$
edges of a star with $a$ leaves. Give the edges of the complete
graph arbitrary labels in $bb(Z)_(a+b)$. How many vertices force
a copy whose labels sum to zero?

#claim[
  #labeltext[Theorem 1.] For some absolute $K$ and every
  $a >= K b^2$, $b>=1$, we have
  $ R_0(S_a^b) = 2a-1 + max {s_(*), bold(1)_(a " odd")}. $
  Here $s_(*)$ is the largest positive integer $s$ with
  $ 4s + 2 floor(s/2) + 2 <= b+1, $
  or zero if no such integer exists. In the wider range
  $1<=b=o(a)$ we have
  $ R_0(S_a^b)=2a-1+b/5+O(1+b^2/a). $
]

For example the excess over $2a-1$ is one for $5<=b<=10$
and two for $11<=b<=14$, once $a$ is sufficiently large.
We give no numerical value of $K$. The modulus may be composite.

#sub[Two fixed parts]
Label pairs inside each of two sets of $a-1$ vertices by zero
and pairs across by $-1$. Allow arbitrary labels on every edge
meeting a further $s$ vertices. For $a>=b+2$ an avoiding extension exists
if and only if
$ 4s + 2 ceil(((a+b-1)s)/(2(a-1))) <= b+1. $
The new labels can all be chosen in $\{0,+1\}$. Combining this
construction with an ordinary Ramsey theorem improves the lower
bound on the liminf of the maximum ratio $R_0(T)/R(T)$ over trees
with a given number of edges from
#link("https://arxiv.org/pdf/2611.14160v2#page=2")[$554/553$]
to $13510/13277$.

#sub[Method]
The proof uses fixed-length sums at the center. A descent
through cosets treats vertices seeing many labels in a single
residue class. At the other centers, missing sums put the labels
on a common integer scale. A matching argument then forces a
partition with only a few exceptional vertices.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 11.5pt)
#entry("01", [Extensions of the two-part zero-sum labeling], <ch-signs>)
#entry("02", [Arbitrary labels near the star threshold], <ch-additive>)
#entry("03", [Typical centers and the cut], <ch-centers>)
#entry("04", [Counting the outside vertices], <ch-charge>)
#entry("05", [The leading term beyond quadratic separation], <ch-growing>)
#entry("06", [Removing the restriction on divisors], <ch-divisors>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) SIGNS]
#v(-3pt)
= Extensions of the two-part zero-sum labeling
<ch-signs>
== Exact extension theorem
<ch-signs-exact-extension-theorem>
Take $b gt.eq 1$, $a gt.eq b + 2$, and let $T = S_a^b$ be a star with $a$ arms, $b$ of them subdivided once. Write $e = a + b$. Start with two disjoint sets $P\,Q$ of $a - 1$ vertices each. Use labels in $bb(Z)_e$, zero within each part and $- 1$ between the two parts. Add a set $X$ of $s$ vertices and allow #strong[arbitrary] labels on all new edges, including those within $X$.

There is an extension to the complete graph avoiding every copy of $T$ of label sum zero if and only if #formula("72", $display(4 s + 2 D_s lt.eq b + 1\,#h(2em) D_s = ⌈frac(\(a + b - 1\)s, 2\(a - 1\))⌉ .)$) The sufficiency works whenever $a > b$. In particular the zero-sum Ramsey number $R_0\(T\)$ is at least $2 a + s - 1$ for each such $s$. #link("https://arxiv.org/pdf/2611.14160v2#page=5")[Wang and Wang, Lemma 2.1] use $+ 1$ on every new edge and prove the exact limit for that labeling at $a gt.eq 4 b$. The restriction there is $6 s lt.eq b + 1$. Equation (72) optimizes over all extensions with the two original parts fixed.

== Construction
<ch-signs-construction>
Use $+ 1$ inside $X$. At each $x in X$ label precisely $a + b - 1$ edges from $x$ to $P union Q$ by $+ 1$, the others by zero. Cycle through one list of $P union Q$, continuing from one $x$ to the next. Each original vertex then has at most $D_s$ incident positive edges.

If the center lies in $X$, at most $a - b - 1$ spokes are not positive. Thus at least $b + 1$ edges are positive and at most $b$ are negative. There cannot be $e$ positive edges, since the $b$ disjoint terminal edges cannot all meet $X$ away from the center, by (72). The sum lies strictly between zero and $e$.

If the center is outside $X$, there are at most $D_s$ positive spokes and at most $s$ positive terminal edges. All $e$ edges cannot be negative since the larger part of the bipartition of $T$ has size $a$. Thus a zero sum would require as many negative as positive edges. Remove each arm meeting $X$ or containing a negative edge. This removes at most $2 s + D_s$ arms and at most $4 s + 2 D_s$ vertices. At least $a$ vertices must remain in the part of the center, which is impossible.

== Restrictions forced by one new vertex
<ch-signs-restrictions-forced-by-one-new-vertex>
Suppose an avoiding extension exists. Fix $x in X$ and use ordinary representatives in $\[0\,e - 1\]$. Every label from $x$ to $P union Q$ is at most $floor.l b\/2 floor.r$. Indeed put the center at the other end of such an edge, say in $P$, and use $x$ as a direct leaf. With the other $a - 1$ arms inside $P union Q$ we can prescribe #strong[any] number $r$ of crossing edges in #formula("", $display(⌈frac(b + 1, 2)⌉ lt.eq r lt.eq a + b - 1 .)$) The required count of vertices in $Q$ lies between $b + 1$ and $a - 1$. For $r lt.eq b$ put both vertices of $b + 1 - r$ long arms in $Q$, and only the terminal of another $2 r - b - 1$ long arms there. For $b + 1 lt.eq r lt.eq a - 1$ take all $b$ terminals in $Q$ with their roots in $P$ and also $r - b$ direct leaves in $Q$. For $r gt.eq a - 1$ put the other $a - b - 1$ direct leaves in $Q$ and split every long arm across the two parts, with $r - a + 1$ long roots in $Q$. In each case the remaining vertices go to $P$. Taking $r$ equal to the edge label would give a zero sum, proving the restriction.

Now put the center at $x$. For $a$ roots in the two parts, with counts $u lt.eq v$ and $u + v = a$, the attainable numbers of negative terminal edges include the entire interval #formula("74", $display(max\(0\,b - 2 u + 1\)lt.eq r lt.eq b .)$) Indeed if $r < v - u$, take $r$ crossings from the larger side to the smaller. There is room for $u$ further edges internally on the smaller side and $u - 1$ on the larger, enough. If $r gt.eq v - u$, take $ceil.l\(r + v - u\)\/2 ceil.r$ crossings from the larger side and the rest from the smaller. The numbers of roots still available on the two sides differ by at most one, and the number of free terminal positions on each side is the opposite remaining root count minus one. Hence all $a - 2 - r$ free positions could be used internally, and we need only $b - r$.

Put $t = max\(1\,ceil.l floor.l b\/2 floor.r\/2 ceil.r\)$, increasing it to two if $b = 5$. Call the $a$ roots balanced when each part contains at least $t$ of them. By (74) every balanced sum of spoke labels avoids $\[B\,b\]$ modulo $e$, where $B = max\(0\,b - 2 t + 1\)$. The balanced root sets are connected by single exchanges. First change the counts by exchanges between parts, then exchange inside the parts. Each move changes the sum by at most $floor.l b\/2 floor.r lt.eq b - B + 1$. Thus #strong[all] balanced sums lie in one interval $\[j e + b + 1\,\(j + 1\)e + B - 1\]$, of width $a + B - 2$. Here $j gt.eq 0$, since balanced choices as even as possible have $2 u - 1 gt.eq b$ and avoid $\[0\,b\]$ modulo $e$.

Each side has at least $t$ positive labels at $x$. Otherwise say $P$ has at least $a - t$ zeros. Take those zeros and the $t$ cheapest labels in $Q$. Their sum exceeds $b$, so the $t$-th cheapest in $Q$ is at least $1 + floor.l b\/t floor.r$. Exchanging $a - 2 t$ zeros for further vertices in $Q$ now raises the sum by at least #formula("", $display(\(1 + floor.l b\/t floor.r\)\(a - 2 t\)> a + B - 2\,)$) a contradiction. For the strict comparison it suffices to check $a = b + 2$ since the left side grows faster in $a$. For $b gt.eq 6$ we have $t lt.eq\(b + 2\)\/4$ and $floor.l b\/t floor.r gt.eq 3$, giving at least $2 b + 4$. For $b = 1\,dots.h\,5$ the left sides are respectively $2\,6\,12\,20\,9$, all sufficient.

There are fewer than $a$ zeros in total. Otherwise we could choose $a$ balanced zeros since neither side has more than $a - 1 - t$ zeros. Thus there is a balanced choice containing all zeros, filling first up to $t$ in each part and then arbitrarily. It has sum at least $b + 1$, and the remaining $a - 2$ labels are all positive. We have proved #formula("73", $display(sum_(v in P union Q) f\(x v\)gt.eq a + b - 1\,)$) where $f$ denotes the label in ordinary representatives.

== Combining the vertices
<ch-signs-combining-the-vertices>
If (72) fails, take $s_0 lt.eq s$ minimal with $4 s_0 + 2 D_(s_0) gt.eq b + 2$. We have $s_0 lt.eq t$ since $4 t + 2 D_t > 5 t$ and $b lt.eq 4 t + 1$ for $t gt.eq 2$. For $t = 1$ use $b lt.eq 4$. Take $s_0$ vertices of $X$. By (73), some original vertex, say in $P$, has sum of labels to these vertices at least $D_(s_0)$. Use it as center. For each of these vertices we can choose a distinct positive neighbor in $Q$ by the lower bound $t$. Thus we have $s_0$ available long arms through $X$ with total weight at least $D_(s_0) + s_0$. Take them in decreasing order of weight until the number $u$ used and their total weight $r$ satisfy #formula("", $display(2\(u + r\)gt.eq b + 2 .)$) This occurs by $s_0$. If $u = 1$, then $u + r lt.eq b + 1$. Otherwise the first arm has weight at most $floor.l\(b - 1\)\/2 floor.r$, so the last one used does too. Thus $u + r lt.eq floor.l\(b + 1\)\/2 floor.r + 1 + floor.l\(b - 1\)\/2 floor.r lt.eq b + 1$. In all cases $u + r lt.eq a - 1$. We have $u lt.eq t lt.eq b$ and $r gt.eq u gt.eq 1$.

Give exactly $r$ of the other $a - u$ arms one crossing edge each. Put #strong[both] vertices of $v = max\(0\,b + 2 - 2 u - r\)$ long arms in $Q$. This is possible since $v lt.eq min\(b - u\,r\)$. For the other $r - v$ crossing arms use direct leaves in $Q$ or long arms with only the terminal in $Q$. All unassigned vertices go in $P$. The number in $Q$ is #formula("", $display(u + r + v = max\(u + r\,b + 2 - u\)lt.eq a - 1 .)$) At least $b + 2$ vertices are outside $P$, so its capacity holds too. The weight is $r - r = 0$, proving necessity.

== Ratios for every edge count
<ch-signs-ratios-for-every-edge-count>
For each large integer $e$ put $z = floor.l\(e - 1\)\/47 floor.r$, $b = 12 z - 1$, $a = e - b$. Then $a = 35 z + O\(1\)$, $M = b + 1 = 12 z$ and $n = a - 1 > 35 z = 7\(M - 7 z\)$. #link("https://github.com/colinvkim/math/blob/main/graph-theory/subdivided-stars/paper.pdf#page=39")[The ordinary threshold (24) (§15)] gives $R\(T\)lt.eq 2 a - 2 + z$. The largest $s$ in (72) is $floor.l 12 z n\/\(5 n + b\)floor.r$, since $12 z - 4 s$ is even. Thus $s\/z arrow.r 12\/\(5 + 12\/35\)= 420\/187$. Hence #formula("", $display(liminf_(e arrow.r oo) med max_(T : thin e\(T\)= e\,med T upright(" a tree")) frac(R_0\(T\), R\(T\)) med gt.eq med frac(70 + 420\/187, 71) = 13510 / 13277 .)$) The improvement over #link("https://arxiv.org/pdf/2611.14160v2#page=2")[Theorem 1.3] uses both the ordinary Ramsey bound and the new labeling. This is a lower bound for unrestricted labelings. Optimality in (72) concerns extensions of the specified two parts. For the much longer stars of #link(<ch-additive>)[ADDITIVE], we can also prove an unrestricted upper bound.

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) ADDITIVE]
#v(-3pt)
= Arbitrary labels near the star threshold
<ch-additive>
== Result and normalization
<ch-additive-result-and-normalization>
There is an absolute constant $K$ with the following property. Let $b gt.eq 1\,med a gt.eq K b^2$. Let $s_(*)$ be the largest nonnegative integer satisfying #formula("75", $display(4 s_(*) + 2 floor.l s_(*)\/2 floor.r + 2 lt.eq b + 1)$) when $s_(*) > 0$, with zero always allowed. Then #formula("76", $display(R_0\(S_a^b\)= 2 a - 1 + max { s_(*)\,upright(bold(1))_(a med upright("odd")) } .)$) Here the modulus is the entire number $e = a + b$ of edges and all labelings are allowed. This determines the threshold in the same range of growth in which the ordinary number eventually agrees with the star. We give no effective value of $K$.

The lower bound follows from #link(<ch-signs>)[the construction] and the star. Indeed every $0\,1$ labeling forces a zero sum only on a monochromatic copy. For $1 lt.eq s lt.eq b + 1$ and $a$ as above #formula("", $display(D_s = ⌈s / 2 + frac(b s, 2\(a - 1\))⌉ = floor.l s\/2 floor.r + 1 .)$) For the upper bound suppose that along a sequence with $a\/b^2 arrow.r oo$ there are avoiding labelings $f$ on $N$ vertices, where #formula("", $display(s = 1 + max { s_(*)\,upright(bold(1))_(a med upright("odd")) }\,#h(2em) N = 2 a + s - 2 .)$) Thus $1 lt.eq s lt.eq b + 1$, and $s = 1$ requires even $a$. The inequalities below hold for all sufficiently late indices. All implicit constants are absolute. We may pass to subsequences. An affine change of labels with invertible multiplier preserves zero sums since the tree has precisely $e$ edges.

We first show in this section that the labels can be normalized simultaneously to a short integer interval. #link(<ch-centers>)[CENTERS] will then force a cut with almost all cross labels one. #link(<ch-charge>)[CHARGE] concludes the count including parity.

== Centers concentrated in a coset
<ch-additive-centers-concentrated-in-a-coset>
At a center $v$ reserve any $b$ disjoint ordered pairs of other vertices for the long arms, using the first endpoint as root. The remaining $m = a - b$ direct leaves can be chosen arbitrarily outside these pairs and $v$. Write $Sigma_j$ for sums of $j$ terms of a sequence, chosen without replacement. We use #link("https://www.sfu.ca/~mdevos/papers/capital.pdf#page=4")[DeVos, Goddyn and Mohar, Corollary 2.2]. If $H$ stabilizes $Sigma_j$ and is its full stabilizer, then #formula("77", $display(\|Sigma_j\|med gt.eq med\|H\|(1 - j + sum_Q min \( j \, n_Q \))\,)$) where $n_Q$ is the number of terms in each coset $Q$ of $H$. In particular, in a quotient of order $k lt.eq j$ a missing sum for a sequence of length at least $j + k$ implies that all but at most $k' - 2$ terms lie in one coset of some subgroup of index $2 lt.eq k' lt.eq k$. Indeed apply (77) in the quotient. Some coset reaches $j$, since otherwise the bound exceeds the group order. Its complement then has at most $k' - 2$ terms. We may pull back to the original group.

Call a vertex exceptional in this section if either

+ some label occurs on at least $a + 100 b$ incident edges, or
+ for some $2 lt.eq k lt.eq e\/2$ all but at most $k + 5000 b$ incident labels belong to a coset of index $k$.

At any such vertex we can choose a coset $C_v$ so that, with $U_v = { w eq.not v : f\(v w\)in C_v }$, the edges of labels in $C_v$ outside $v$ touching $U_v$ have matching number less than $b$. Moreover one of the following holds. #formula("78", $display(upright("(i)") & \|C_v\|= 1\,quad\|U_v\|gt.eq a + 100 b\,\
upright("(ii)") & \[bb(Z)_e : C_v\]= k in\[2\,e\/2\]\,quad N - 1 -\|U_v\|lt.eq k + 5000 b + 2 b log_2 k .)$) The index of a coset denotes that of its subgroup.

For a singleton with this frequency a matching would realize the whole tree monochromatically. For the second condition begin with the indicated coset and suppose a matching exists. Use it for the long arms, and restrict direct leaves to the remaining neighbors in the coset. Translate the coset to its subgroup. Then some sum of $m$ terms in this subgroup is missing, since all long-arm labels are in the subgroup as well. Its order is $e\/k$, and the number of terms available exceeds $m + e\/k$ since $k + e\/k lt.eq e\/2 + 2$ and $b log e = o\(a\)$. This works throughout the range in (78)(ii). Thus (77) as just applied gives a smaller coset of relative index $j gt.eq 2$. In counting the original neighbors in it, at most $j - 2$ more are lost besides the $2 b$ reserved endpoints.

Continue with the smaller coset. Inequality (78)(ii) persists by $k + j - 2 lt.eq k j$ and $log_2 j gt.eq 1$. If $k j = e$, then $k + j lt.eq e\/2 + 2$ so the new singleton satisfies (i). The descent terminates, proving (78). In each case the matching condition gives a cover of at most $2 b - 2$ vertices by taking endpoints of a maximal matching.

== Existence of ordinary centers
<ch-additive-existence-of-ordinary-centers>
Use (i) whenever available at the outset. There are at least three nonexceptional vertices. We give the counting argument, since many different subgroups could otherwise obstruct normalization.

For each vertex of type (ii) we have $\|U_v\|gt.eq 1.4 a$. For any fixed index $k$ there are at most $O\(k + b log\(2 k\)\)$ vertices assigned (ii) with this index. Indeed in this class draw arcs from each vertex to the members of its $U_v$. A mutual pair has the same coset since subgroups of index $k$ in a cyclic group are unique. For each fixed $v$, all other centers $w$ with the same coset lie in its cover, by $\|U_v inter U_w\|> 2 b$. Thus there are at most $2 b$ mutual neighbors per vertex. Counting arcs within the class proves the estimate.

In particular the number with $k < 100 b$ is $o\(a\)$. Here one can use the elementary divisor bound $tau\(e\)= O\(e^(1\/4)\)$. For primes $p gt.eq 16$ each factor $c + 1$ for $p^c$ is at most $p^(c\/4)$, and the product of the worst ratios for the finitely many other primes is bounded.

In the class of type (ii) with $k gt.eq 100 b$ let the number of vertices be $l$. Among the mutual pairs of any one label, the resulting graph has degeneracy at most $2 b$. Indeed a subgraph of minimum degree greater than $2 b$ would give, at a vertex $v$, a neighbor outside its cover with a further neighbor outside that cover and $v$. The edge between those two has label in $C_v$ and touches $U_v$, impossible. The number of vertices available per label is at most the number of cosets $C_v$ in this class containing the label, counted with repetition. Summing over labels bounds mutual pairs by $2 b sum_v\|C_v\|lt.eq e l\/50$. All remaining mutual pairs between type (ii) vertices touch the $o\(a\)$ vertices of small index.

Finally, a vertex of either type has at most $2 b$ mutual neighbors of type (i). Indeed for such a neighbor $w$ of $v$ its singleton lies in $C_v$ and $\|U_v inter U_w\|> 2 b$, so $w$ lies in the cover at $v$.

If there are at most two ordinary vertices, write $t$ for the number of type (ii), $h$ for the number of type (i). Counting all arcs at exceptional vertices gives #formula("79", $display(h\(a + 100 b\)+ 1.4 a t lt.eq binom(N, 2) + 2 b N +\(e\/50 + o\(a\)\)t .)$) This is impossible since $h + t gt.eq N - 2$ and $N lt.eq 2 a + b$. This proves the claim.

== A short progression at each ordinary center
<ch-additive-a-short-progression-at-each-ordinary-center>
At every ordinary vertex all but at most $2000 b$ incident labels lie in a progression of two or three consecutive terms with invertible step. In the three-term case we may assume the middle label occurs at least $10 b$ times. In both cases a pair of consecutive terms each occur at least $10 b$ times.

Reserve arbitrary long arms as above. The remaining sequence has length $2 m + s - 3$. Put $q = 200 b$, $m' = m - 2 q$. If two labels have multiplicity greater than $m'$ we already have concentration on two terms. Otherwise try to set aside $q$ blocks, each consisting of two pairs of unequal labels. In each block require that the two differences are unequal even up to sign. Require also that a label of multiplicity greater than $m'$ be used once in #strong[each] pair.

If some label $u$ has multiplicity at least $2 q$, use a most frequent such label in each pair. Unless the blocks can be made, all remaining terms other than $u$ after a maximal attempt are of the form $u plus.minus h$ for some $h$, since any two from distinct difference classes would work. There are enough such terms since the highest multiplicity is less than $a + 100 b$. If every multiplicity is below $2 q$ the blocks can be chosen greedily, since after the first pair and the third term at most three values are forbidden for the fourth.

Suppose the blocks were made. Form a sumset by adding the $q$ sets of possible sums of one term per pair in each block to the $m'$-term sums of the remaining sequence. Each block contributes a set of size four. This sumset misses a residue, since it uses $m$ distinct positions and the prescribed long arms must be avoided. Its stabilizer must be trivial. Otherwise in the quotient by the stabilizer the remaining $m'$-term sums also miss a residue. The quotient order is at most $e\/2$, so (77) forces concentration in a coset of index $k in\[2\,e\/2\]$ with at most $k - 2 + 4 q + 2 b$ exceptions originally.

The stabilizer of the remaining $m'$-term sums is therefore trivial as well. Its sequence has length $2 m' + s - 3$, with at most one multiplicity above $m'$ and that by at most $101 b$. Thus by (77) there are at least $m' - 1 - 101 b$ sums. Adding the blocks gives at least $m' - 1 - 101 b + 3 q > e$ by Kneser\'s theorem, a contradiction. Here the form for trivial stabilizer also follows from #link("https://www.sfu.ca/~mdevos/papers/capital.pdf#page=4")[DeVos, Goddyn and Mohar, Theorem 2.1] by choosing one term from each set.

This proves concentration. If the middle label has too few occurrences, keep just the outer terms. The errors claimed above include the reserved positions and any discarded terms, since $2 b + 4 q + 10 b < 2000 b$. A noninvertible step would place all retained terms in a coset with index between two and $e\/2$, which is forbidden. The multiplicity bound now gives the required frequent consecutive pair.

== A common scale
<ch-additive-a-common-scale>
Normalize for one ordinary $v$ so that the retained progression starts at zero and has unit step. Whatever $2 b$ endpoints of long arms are removed, the $m$-term sums of the remaining retained labels include a #strong[fixed] interval of length at least $e - O\(b\)$ in ordinary integers. Indeed all integers between the minimum and maximum occur. One can increase a nonmaximal sum by a unit exchange, using a middle term if the only obvious increase skips it. For three terms at least one middle position survives. Before removal the width is at least $m - O\(b\)$ by making $m - O\(b\)$ pairs of unequal values and taking one per pair. To see this, keep an even number $2 j$ of positions with no multiplicity above $j$, where $j = m - 3000 b$. This is possible because the length is at least $2 a - 2002 b$, the maximum multiplicity is at most $a + 100 b$, and their difference is at least $j$. Thus truncating counts at $j$ leaves at least $2 j$ positions. One can pair the two halves in sorted order. Fill the other $m - j$ positions identically in both choices. Removing $2 b$ positions changes each endpoint by at most $4 b$, leaving a common interval of at least $e - 3010 b + 1$ terms.

Consequently all sums of $b$ ordered long arms lie in a cyclic interval of length $O\(b\)$. Compare any two single long arms using identical $b - 1$ other arms disjoint from both. Their sums differ by $O\(b\)$ modulo $e$, where the bound is on least absolute representatives. Thus all edges outside $v$ incident with a retained position have labels in one interval of length $O\(b\)$, by using that position as root. For an edge between two other positions use the same root and compare to a retained terminal. This puts #strong[all] labels outside $v$ in an interval of length $O\(b\)$ on this scale.

The steps at any two ordinary centers agree up to sign. Indeed two frequent consecutive labels at either center occur on edges avoiding the other center. The step ratio and its inverse thus have integer representatives of size $O\(b\)$. Their product is one modulo $e$, hence one in integers since $b^2 = o\(e\)$. With three ordinary centers, the three intervals for edges outside each center meet at a label of a common edge and cover all edges. Thus after #strong[one] affine normalization every label lies in an integer interval of length $O\(b\)$ and every retained progression has step one up to reversal.

Now there are only $o\(a\)$ exceptional vertices. For type (i) this follows since each label has at most $2 b + 1$ such centers by the cover argument. A coset of type (ii) uses at least two labels, since singletons were tested first. Its index is thus $O\(b\)$ by the common interval, so the estimate by index gives $O\(b log\(2 b\)tau\(e\)\)$ vertices, also $o\(a\)$. In particular $\|U_v\|= N - o\(a\)$ at every vertex of type (ii).

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) CENTERS]
#v(-3pt)
= Typical centers and the cut
<ch-centers>
== Two tests at a center
<ch-centers-two-tests-at-a-center>
Continue the contradiction argument of #link(<ch-additive>)[ADDITIVE]. Call a nonexceptional vertex ordinary. At each ordinary vertex $v$ some pair $r\,r + 1$ accounts for all but $O\(b^2\)$ incident edges, each value occurring $a + O\(b^2\)$ times. In a three-term progression subtract its middle term and reserve arbitrary long arms. Their total has absolute value $O\(b^2\)$. If both outer multiplicities are larger than a sufficiently large constant times $b^2$, the interval of $m$-term sums contains the negative of this total. Indeed the minimum uses as many $- 1$ terms as possible and at most $O\(b\)$ positive terms, since the positive multiplicity is at most $a + 100 b$ and the retained length is $2 a - O\(b\)$. The maximum is treated symmetrically. This proves the assertion. Furthermore, after subtracting $r$, the total absolute deviation of the other incident labels from ${ 0\,1 }$ is $O\(b^2\)$, since only $O\(b\)$ of them can be outside the original progression.

Use the labels translated by $- r$ when working at such a vertex, so the pair is $0\,1$. Write $f_u = f\(v u\)$ and set #formula("", $display(C = sum_u\(- f_u\)_(+)\,#h(2em) A = sum_u\(1 - f_u\)_(+)\,#h(2em) H = sum_u\(f_u\)_(+) .)$) The sums run over all other vertices. Given $b$ disjoint long arms $\(u\,w\)$, root first, a zero sum can be achieved if #formula("80", $display(C & gt.eq sum_(\(u\,w\)) #scale(x: 120%, y: 120%)[$\($]\(f_u\)_(+) + f\(u w\)+\(- f_w\)_(+) #scale(x: 120%, y: 120%)[$\)$]\,\
A - a & gt.eq sum_(\(u\,w\)) #scale(x: 120%, y: 120%)[$\($]\(f_u - 1\)_(+) + f\(u w\)+\(1 - f_w\)_(+) #scale(x: 120%, y: 120%)[$\)$] .)$) Indeed after reserving their endpoints, the minimum possible sum of direct spokes is $max\(- C'\,m - A'\)$, using primes to restrict to available positions. This follows by taking all negative labels and then zeros and ones. Both zero and one have $a + O\(b^2\)$ occurrences. Moving $O\(b^2\)$ steps above the minimum is possible by replacing zeros by ones. Thus (80) suffices since the required sum and the minimum are both $O\(b^2\)$ in absolute value. We call the two summands the costs of the arm. Reversing by $f mapsto 1 - f$ gives the test at the other end, with $H$ taking the role of $A$.

If $A gt.eq a$, call the vertex low-active. Partition the other vertices by $f_u lt.eq 0$ and $f_u gt.eq 1$. On the cut all labels are at least one except on edges covered by at most $2 b - 2$ vertices. Otherwise a matching of $b$ edges of labels at most zero across it, oriented from low to high, gives both costs nonpositive. Similarly when $H gt.eq a$ the vertex is high-active and the cut has labels at most zero with the same exception bound. For the #strong[same] pair of frequent labels, low-active and high-active centers cannot coexist, even at a single vertex. Any two such cuts have a positive proportion of all edges in common since both sides have size $a + O\(b^2\)$, and their exceptional covers miss some common edge. Explicitly the two products of diagonally opposite intersection sizes have sum at least $\(1\/2 - o\(1\)\)a^2$.

Since #formula("", $display(A + H = N - 1 + sum_u "dist"\(f_u\,{ 0\,1 }\)\,)$) every ordinary vertex has an active direction for $s gt.eq 2$. When $s = 1$ the only additional possibility is a neutral vertex with exactly $a - 1$ labels of each kind and no others.

== Dominant pairs
<ch-centers-dominant-pairs>
After passing to a subsequence, all but $o\(a\)$ vertices are ordinary centers of a single pair or of two pairs sharing a label. Indeed among ordinary vertices the number of directed incidences outside the tail\'s pair is $O\(a b^2\)= o\(a^2\)$. Take an ordinary vertex with $o\(a\)$ such incidences in either direction. All but $o\(a\)$ vertices have one of three pairs intersecting its pair. Any two disjoint pairs cannot both occur a positive proportion of the time, by counting the edges between their classes. Pass to limits of the three proportions to obtain the assertion. Call the retained classes typical. All other vertices, including those in (78), are called outside vertices.

There is a useful refinement. Suppose each typical center has at most $3 b$ labels outside its pair and at least $a - 5 b$ of each label in it. Then there are only $O\(b\)$ outside vertices. Indeed each outside vertex accounts for at least $a\/2$ incidences outside the pair at typical centers. For an outside ordinary center use the label of its pair outside the union of the typical pairs. It occurs $a + O\(b^2\)$ times. For an exceptional center $x$ of (78), at most $2 b - 2$ members $v$ of $U_x$ are typical and have $f\(v x\)$ in their pair. Each such $v$ must lie in the matching cover at $x$, by intersecting $U_x$ with the at least $a - 5 b$ neighbors of $v$ in that label. Summation proves the refinement.

== Two typical pairs are impossible
<ch-centers-two-typical-pairs-are-impossible>
Let the two classes $D\,E$ have pairs $\(0\,1\)\,\(1\,2\)$ after translation. Their sizes are both $a + o\(a\)$, since the labels on almost all edges between them are one and each typical center sees only $a + O\(b^2\)$ ones. Almost all edges inside $D$ are zero and almost all inside $E$ are two.

Remove from the typical classes every center of $D$ seeing fewer than $a\/2$ zeros in $D$, and correspondingly for $E$ and twos, using the initial classes. There are $o\(a\)$ removed vertices. Keep $D\,E$ for the trimmed classes. The refinement above still holds, using $a\/3$ instead of $a\/2$. Each removed vertex has at least $a\/3$ incidences outside the pair at the opposite retained class, by the multiplicity of its zero or two.

At any vertex of $D$ we have $H lt.eq a - 1$. If $H gt.eq a$ the cut at the vertex has labels at most zero outside a small cover. But almost every edge meeting $E$ inside $D union E$ has positive label, impossible for a cut with both sides of order $a + o\(a\)$. Hence $A gt.eq a$ unless the vertex is neutral. Also $A lt.eq a + b - 1$. Indeed take $b$ disjoint arms using two zero neighbors from $D$ apiece and label zero between them, possible by density. They have costs $\(0\,1\)$ so the contrary would give (80).

Writing $h$ for the number of positive labels, these bounds give $h = N - 1 + C - A gt.eq a + s - 2 - b + C$, $h lt.eq H lt.eq a - 1$. In particular $C lt.eq b + 1 - s$ and $H - h lt.eq b + 1 - s$. Opposite bounds hold at $E$ under $f mapsto 2 - f$. In particular the hypotheses of the refinement hold, so the number $t$ of outside vertices is $O\(b\)$. Also $d =\|D\|$ and $l =\|E\|$ are now $a + O\(b\)$. For example there are at least $d\(a - 5 b - t\)$ zero incidences at $D$ toward $D union E$ and at most $3 b l$ of these end in $E$. Use the corresponding count at $E$.

Charge an outside vertex $x$ the sum #formula("", $display(T_x = sum_(v in D) f\(v x\)_(+) + sum_(w in E)\(2 - f\(w x\)\)_(+) .)$) Since $u_(+) +\(2 - u\)_(+) gt.eq 2$, summing the caps $H lt.eq a - 1$ and their reversals gives #formula("81", $display(sum_x T_x lt.eq\(a - 1\)\(d + l\)- 2 d l = a\(t - s\)+ O\(b^2\).)$)

For a sufficiently large absolute $c$, a choice of $a$ roots in $D union E$ leaving at least $c b$ selected and unselected in each class admits #strong[every] total from zero to $2 b$ on its terminal edges. This holds even with $c b - 1$ in place of $c b$. In fact there are only $O\(a b\)$ errors from the three prescribed labels, by counting the exceptional incidences on the cut and using the multiplicities inside. Choose the edges one by one, between selected and unselected vertices within $D$ or within $E$, or across for label one. For the last choice take the better orientation. In each case the number of available pairs before excluding wrong labels exceeds the error bound if $c$ is large enough. For an internal choice one side has order at least $\(a - O\(b\)\)\/2$, and across the cut the larger product is of order $a^2$ since there are $a$ selected. Used vertices remove only $O\(a b\)$ more pairs.

Take $j = O\(b\)$ large enough that $\(a - j\,j\)$ and $\(j\,a - j\)$ are both allowed root counts with margin $c b$. For the first choice take $j$ vertices of $E$ with the least $\(f\(w x\)\)_(+)$, and for the second $j$ of $D$ with the least $\(2 - f\(v x\)\)_(+)$. Let $B_x$ be the sum of these two costs. Then #formula("", $display(sum_x B_x = O\(b^2\).)$) Indeed the sums for all outside neighbors at each typical vertex are $O\(b\)$, since $t = O\(b\)$ and we bounded the deviations from the local pair by $O\(b\)$. Averaging for the cheapest $j$ proves the estimate. By (81) some outside vertex $x$ has $T_x + B_x < a - b$ since $s b$ and $t b$ are $O\(b^2\)$ and $s gt.eq 1$. If $t = 0$, (81) already contradicts $a\/b^2 arrow.r oo$.

Use $x$ as center. The first choice has spoke sum below $a - b$ and the second has sum above $a + b$, the latter by subtracting from $2 a$. Exchange one $D$ for one $E$ at a time between these choices, taking nested sets on each side, which is possible by selecting the larger sets last. We must attain a sum in $\[a - b\,a + b\]$. Indeed labels to $D union E$ lie in $\[- b\,b + 2\]$, and unless both extremes are involved every step has size at most $2 b + 1$. For a step between the two extremes use any vertex of intermediate label. If unselected, exchange through it. If selected, exchange it out first and then bring it back. The counts change by at most one beyond the prescribed range. If there is no intermediate label, both extremes can occur only for $s = 1$ by the bounds on $C$ and its reversal. Then $a$ is even so taking equally many of each label works. More explicitly, along the exchange path the number of upper labels crosses $a\/2$ by unit steps. The attained spoke sum can be completed to $a + b$ by terminal edges, a contradiction. This rules out the two-class case.

== A cut in the remaining case
<ch-centers-a-cut-in-the-remaining-case>
We are left with a single typical pair, normalized to $0\,1$. Let $D$ be #strong[all] ordinary vertices of this pair. At least one is active. Otherwise $s = 1$ and every such vertex is neutral. The incidence argument in the refinement excludes every outside vertex, since there are no incidences outside the pair at $D$. A graph regular of degree $a - 1$ on $2 a - 1$ vertices is impossible when $a$ is even. Reverse labels if needed so every active vertex of $D$ is low-active. In particular $H lt.eq a - 1$ throughout $D$.

Fix one active center. Take its low and high sets within $D$, deleting also the center and the exceptional cover, to obtain two sets $P\,Q$ of size $a + o\(a\)$ with every label across at least one. By the cap on $H$, both sets have size at most $a - 1$ and there are $o\(a^2\)$ exceptions to label one across and zero within. At every $v in D$, each of the sets of its exact zero and one neighbors has size $a + O\(b^2\)$ and so has a positive proportion of one of $P\,Q$. Consequently we can take any prescribed mixture of up to $b$ disjoint arms with costs #formula("", $display(\(0\,1\)quad upright("and") quad\(1\,0\))$) using two zero neighbors, or two one neighbors respectively, and terminal label zero. This remains true avoiding any $O\(b\)$ specified vertices. If $v$ is active, (80) therefore gives $A - a + C lt.eq b - 1$, since otherwise the two nonnegative budgets pay for $b$ arms. It holds for neutral vertices too.

Write $h_v$ for the number of positive incident labels, $d_v = a - 1 - h_v$, and $C_v$ for the negative load $C$ in (80), #strong[no longer] the coset of (78). Then on $D$, #formula("82", $display(d_v gt.eq sum_u\(f\(v u\)- 1\)_(+) gt.eq 0\,\
A - a + C_v = s - 2 + d_v + 2 C_v lt.eq b - 1 .)$) In particular the refinement applies and $\|V - D\|= O\(b\)$, where $V$ is the whole vertex set. Thus $\|P\|\,\|Q\|= a - O\(b\)$, and every vertex in these sets has at most $O\(b\)$ exceptions to the prescribed labels one across and zero inside, by (82).

For $s gt.eq 2$ this partition extends to all of $D$ with $O\(b\)$ exceptions #strong[at every vertex]. Indeed at a deleted vertex of $D$, the split by positive labels must put each of $P\,Q$ almost entirely on a single side, since the internal zero labels cannot cross that split outside the exceptional cover. More explicitly after deleting the cover, even one vertex opposite half of a set would have too many nonzero labels in it. Thus each set has only $O\(b\)$ vertices on the minority side, and by (82) different sets have different majorities. Put the vertex with the set at which it sees mostly zeros. The bounds on deviations in (82) give the assertion. We distinguish the resulting partition $P'\,Q'$ from the clean cut $P\,Q$.

#pagebreak(weak:true)
#small(tint:ocean)[04 #h(6pt) / #h(6pt) CHARGE]
#v(-3pt)
= Counting the outside vertices
<ch-charge>
== Two kinds of outside vertex
<ch-charge-two-kinds-of-outside-vertex>
Continue with $D\,P\,Q$ of #link(<ch-centers>)[CENTERS], using (82). Write $p =\|P\|= a - 1 - u$, $q =\|Q\|= a - 1 - v$, where $u\,v gt.eq 0$ are $O\(b\)$. For $x in.not P union Q$ define #formula("", $display(H_x = sum_(w in P union Q) f\(w x\)_(+) .)$) The high cap and the clean cut imply #formula("83", $display(sum_(x in.not P union Q) H_x lt.eq p v + q u lt.eq\(a - 1\)\(u + v\).)$) There are $s + u + v$ vertices on the left. Each deleted typical vertex $x in D -\(P union Q\)$ has $H_x gt.eq a - O\(b\)$ by (82).

Every $x in.not D$ satisfies at least one of #formula("84", $display(upright("(i)") & H_x gt.eq 1.1 a\,\
upright("(ii)") & \|{ w eq.not x : f\(x w\)< 0 }\|gt.eq a + b + s - 2 .)$) For an exceptional vertex of #link(<ch-additive>)[ADDITIVE], all but $O\(b\)$ members of $U_x$ receive neither zero nor one, by the matching cover argument in the refinement of #link(<ch-centers-dominant-pairs>)[CENTERS]. In case (78)(i) the label is thus at least two or negative, giving (84). In case (78)(ii) we have $\|U_x\|= 2 a - o\(a\)$, so if fewer than $1.1 a$ units are charged to $H_x$, at most $0.55 a$ of the nonzero, nonunit labels in $P union Q$ are positive, giving (84)(ii).

For an ordinary vertex with a different pair, (84) is immediate from the frequencies unless its pair is $- 1\,0$. In that case suppose there are at least $a - b$ nonnegative labels. Take $b$ arms with root label zero, terminal label one and center-to-terminal label $- 1$. These exist since the two neighbor sets have size $a + O\(b^2\)$ and there are $Omega\(a^2\)$ edges between them crossing $P\,Q$ of label one. Choose $a - 2 b$ nonnegative direct spokes and $b$ of label $- 1$. The tree now has sum equal to the positive load chosen, which is $O\(b^2\)$ by the deviation bound for the pair. Replace that many direct zeros by further $- 1$ spokes to get zero. This contradiction gives (84)(ii).

Let $B$ be the set of outside vertices not satisfying (84)(i), $l =\|B\|$. Counting in (83) shows #formula("85", $display(l & gt.eq s\,\
sum_(x in B) H_x & lt.eq\(l - s\)a + O\(b^2\).)$) Indeed each other vertex pays at least $a - O\(b\)$, and in total the errors are $O\(b^2\)= o\(a\)$. Moreover when $l = s$ #strong[all] outside vertices are in $B$, since an extra $0.1 a$ cannot be paid.

== Paying for special arms
<ch-charge-paying-for-special-arms>
Fix an active $w in D$. At this center the two budgets in (80) are nonnegative with total #formula("", $display(s - 2 + d_w + 2 C_w .)$) An arm whose costs are both nonpositive saves one minus their sum, since it replaces an arm of unit total cost. For any family of at most $b$ disjoint such arms, #formula("86", $display(s - 2 + d_w + 2 C_w + sum upright(" savings") lt.eq b - 1 .)$) Otherwise the enlarged budgets allow all remaining arms of the two unit types in CENTERS.

For $x in B$ write $L_x = f\(w x\)$. If $L_x lt.eq 1$, use $x$ as an extended root, joining it by a negative edge to a terminal where the label from $w$ is positive or zero. The costs are nonpositive, and the saving is at least #formula("", $display(3 -\(L_x\)_(+) quad upright("or") quad 2 -\(L_x\)_(+)\,)$) respectively. A terminal of one of these kinds is always available even after $O\(b\)$ exclusions, since $C_w = O\(b\)$. A positive terminal is preferred.

This already rules out $s = 1$ and $s = 2\,b lt.eq 6$. Indeed some $x in B$ has a negative edge to $w in D$. This makes $w$ active, with $C_w gt.eq 1$. When $s = 1$ we have $b lt.eq 4$. Even the lesser saving gives a left side in (86) of at least $3 + d_w$. When $s = 2$ the corresponding bound is $4 + d_w$. If equality could suffice at $b = 4\,s = 1$, then $d_w = 0$ and a positive terminal exists, since the number of positive labels at $w$ is $a - 1$ and at most $a - b$ vertices are outside the negative neighborhood of $x$. For $s = 2$ we need only treat $b = 5\,6$ with $d_w lt.eq 1$. Reserve another $y in B$. The same count gives a positive terminal for $x$ even after excluding $y$. If $L_y gt.eq 2$ then $d_w gt.eq 1$, and otherwise we can gain at least one more using $y$. Either way the left side is at least six.

We may now assume $s gt.eq 2$, $b gt.eq 7$. By (75), #formula("87", $display(5 s - 5 lt.eq b lt.eq cases(delim: "{", 5 s\, & s upright(" even")\,, 5 s - 1\, & s upright(" odd") .))$) For any subset $F subset.eq B$ of size $k$ with $2 k + 1 lt.eq b$, we claim #formula("88", $display(s - 2 + 2 C_w + 3 k - sum_(x in F) f\(w x\)_(+) lt.eq b - 1 #h(2em)\(w in D\).)$) In fact there are $j$ roots with $L_x lt.eq 1$ in $F$. For each there are at least $b - 1 - d_w - j$ potential positive terminals after excluding these $j$ roots, by (84)(ii). Greedily choose distinct positive terminals as long as possible, then terminals of label zero. At most $\(2 j + 1 + d_w - b\)_(+)$ choices lose a unit. This is at most $d_w -\(k - j\)$ since $d_w gt.eq k - j$ and $b gt.eq 2 k + 1$. The remaining $k - j$ units of $d_w$ cover the missing terms $3 -\(L_x\)_(+) lt.eq 1$ at skipped roots. This proves (88). It is valid with additional disjoint arms from (86) avoiding $F$ and their savings on the left if we exclude their endpoints in advance and increase the assumption on $b$ by the number of excluded positions.

== Ruling out more than the minimum number
<ch-charge-ruling-out-more-than-the-minimum-number>
Suppose $l gt.eq s + 1$ and take $k = min\(l\,floor.l\(b - 1\)\/2 floor.r\)$. This is at least $s + 1$ by (87) and $b gt.eq 7$. Average (88) over $w in D$. Each $x$ contributes at least $a - O\(b\)$ negative contacts by (84)(ii), so the average of $2 C_w$ is at least $k - o\(1\)$ using only $x in F$. The average positive payment for $F$ is at most $0.55 k + o\(1\)$ by (84)(i) failing, since each deleted typical vertex has total positive load $O\(b\)$ toward $B$, by (82). If $k = l$ it is at most $\(k - s\)\/2 + o\(1\)$ by (85). All errors here are $O\(b^2\/a\)$.

Consequently $b + 1 - s$ is at least $4 k -\(k - s\)\/2 - o\(1\)$ if $k = l$, larger than $4 s + 1$. Otherwise it is at least $3.45 k - o\(1\)$, again larger than $4 s + 1$. For the latter assertion use $k gt.eq 3$ for $s = 2$, $k gt.eq 4$ for $s = 3$, and $k gt.eq\(5 s - 7\)\/2$ for $s gt.eq 4$. This contradicts (87), proving $l = s$.

== The last integer
<ch-charge-the-last-integer>
We have $\|D\|= 2 a - 2$ and $B = V - D$. Write $J_w = sum_(x in B) f\(w x\)_(+)$. Then (85) and the estimate for the deleted typical vertices give #formula("89", $display(sum_(w in D) J_w = O\(b^2\)\,#h(2em) sum_(w in D) C_w gt.eq s\(a + b - 1\).)$) The second bound uses (84)(ii), subtracting the other $s - 1$ outside vertices. Taking $F = B$ in (88) gives #formula("", $display(2 C_w lt.eq b + 1 - 4 s + J_w .)$) If $b + 1 - 4 s < s$ or $s$ is odd, then (87) and integrality imply $C_w lt.eq floor.l\(s - 1\)\/2 floor.r + J_w$. This contradicts (89). It remains to exclude even $s$ and $5 s - 1 lt.eq b lt.eq 5 s$. Now #formula("", $display(C_w lt.eq s\/2 + J_w\,)$) also by integrality. In particular $sum J_w gt.eq s b$.

Use the extended partition $P'\,Q'$ of $D$ at the end of #link(<ch-centers>)[CENTERS]. Call a crossing edge missing if its label is nonpositive. Two disjoint missing edges would give two additional savings in (88) at all but $O\(b\)$ typical centers. Indeed outside that many exceptions each center sees each of the two edges from a zero neighbor to a one neighbor, by the uniform error estimate at their endpoints. Both costs are then nonpositive, and $2 s + 5 lt.eq b$. Thus $2 C_w lt.eq s - 1 + J_w$ except at $O\(b\)$ centers, contradicting (89) since (82) bounds the extra error by $O\(b^2\)$.

All missing edges therefore meet a single vertex if any. They number $O\(b\)$ by the per-vertex bound. Each side has a vertex seeing the whole other side in positive labels, so each size is at most $a - 1$ by the high cap, hence both are $a - 1$. If there is a common endpoint of missing edges, there are at most $b - 1$ of them. Indeed at that endpoint $b$ nonpositive neighbors across could be joined by zero edges to $b$ distinct positive neighbors across, since all but $O\(b\)$ labels at each vertex have the prescribed values. These arms have nonpositive costs, contradicting (80).

Finally the cap $H lt.eq a - 1$ at each $w$ leaves room for at most one unit toward $J_w$ for each incident missing edge. Hence $sum J_w lt.eq 2\(b - 1\)< s b$, the final contradiction. This proves (76).

#pagebreak(weak:true)
#small(tint:ocean)[05 #h(6pt) / #h(6pt) GROWING]
#v(-3pt)
= The leading term beyond quadratic separation
<ch-growing>
== Statement
<ch-growing-statement>
For $b gt.eq 1$ and $b = o\(a\)$, #formula("90", $display(R_0\(S_a^b\)= 2 a - 1 + b / 5 + O\(1 + b^2\/a\).)$) The implicit constant in (90) is absolute.

The lower bound follows from #link(<ch-signs>)[SIGNS] by taking $s = floor.l\(b - 1\)\/\(5 + b\/\(a - 1\)\)floor.r$. For the upper bound suppose a sequence violates the error bound by unbounded factors. We may suppose $b arrow.r oo$ by (76). By restricting to fewer vertices if necessary, we have avoiding labelings on $N = 2 a + s - 2$ vertices with #formula("91", $display(s tilde.op b\/5\,#h(2em)\(5 s - b\)\/\(1 + b^2\/a\)arrow.r + oo .)$) We prove impossibility. We give the changes to the #link(<ch-additive>)[argument for (76)] explicitly, since an error $O\(b^2\)$ in the contribution of selected labels at even one center would no longer give a useful test.

== Using several exchanges at once
<ch-growing-using-several-exchanges-at-once>
The proof of #link(<ch-additive-a-short-progression-at-each-ordinary-center>)[the ordinary progression] works through the common interval at each ordinary center. For $b thin tau\(e\)log\(2 b\)= o\(a\)$, where $tau$ is the positive divisor count, the existence proof there needs no change. Indeed $b log e = o\(a\)$ by splitting at $b = sqrt(a)$, and the number of type (ii) centers with index below any fixed multiple of $b$ is $O\(b log\(2 b\)tau\(e\)\)= o\(a\)$. This already covers $b lt.eq a^(1 - epsilon.alt)$ for any fixed $epsilon.alt > 0$, by using arbitrary fixed powers in the divisor bound. For the whole range $b = o\(a\)$ use #link(<ch-divisors>)[the modified existence proof] instead. The rest through the interval uses only $b = o\(a\)$. Work first in the individual unit step at an ordinary center $v$.

All sums of $b$ disjoint long arms belong to a cyclic interval of length at most $K b$ for an absolute $K$. Consequently for any $j lt.eq b$ vertex-disjoint triples $\(x_i\,y_i\,z_i\)$ outside $v$, #formula("92", $display(sum_i\|f\(x_i y_i\)- f\(x_i z_i\)\|_e lt.eq K b\,)$) where $\|thin dot.op thin\|_e$ denotes least absolute residue. Indeed take $x_i$ as root and choose either terminal independently, filling with $b - j$ fixed arms. All $2^j$ choices give sums inside that interval. Lift it to an interval of length less than $e\/2$. The difference for any single switch is the same in every context, since the lift realizes the least absolute difference. Start from the lower choice in each switch and change all of them to prove (92).

One immediate consequence is a set $W_v$ of at least $N - 3 b - 1$ vertices on which #strong[all] labels lie in an interval of length at most $4 K$ on this scale. Delete $v$ and a maximal family of disjoint triples with difference greater than $K$. It has size less than $b$ by (92). On the remaining graph even two disjoint edges differ by at most $2 K$, by going through an edge joining them.

== Recovering a common scale
<ch-growing-recovering-a-common-scale>
Already a single $W_v$ implies that all but $O\(b\)$ vertices are ordinary. Indeed type (i) vertices in it have their singleton in the constant interval, so there are only $O\(b\)$ by the cover bound. A type (ii) vertex in it likewise has at least $1.4 a - O\(b\)$ labels of its coset in the interval. If the index exceeds $4 K$ these are a single label, impossible because (i) was tested first. For each remaining index there are $O\(b\)$ such vertices.

For ordinary $w in W_v$, the step at $w$ divided by the step at $v$ has absolute representative at most $4 K$, using frequent consecutive terms at $w$ inside $W_v$. The reverse ratio is $O\(b\)$, by the individual interval for #strong[edges] outside $w$ in #link(<ch-additive-a-common-scale>)[ADDITIVE]. Their product is one over the integers since $b = o\(a\)$, so the steps agree up to sign. For any two ordinary centers use an ordinary vertex in the intersection of their sets $W_v$. This proves a common step, and as before we obtain integer labels in an interval of length $O\(b\)$ on the whole graph. Translate by a constant so that one fixed $W_v$ has bounded labels, and denote this set by $W$.

Two further estimates hold on this scale.

+ The sum of absolute labels of #strong[any matching] of at most $b$ edges is $O\(b\)$. Choose an ordinary center avoiding it. Apply (92) on the root of each edge and a fresh endpoint in $W$ when that root is in $W$. When neither endpoint is in $W$, use that comparison and one further comparison at its fresh endpoint to a new vertex of $W$. All triples in each round can be kept disjoint. The modular distances are ordinary distances because all labels lie in an interval of length $O\(b\)$. This proves the bound. In particular for a prescribed collection of $b$ long arms it controls their terminal labels.

+ At every ordinary center in $W$, and at any ordinary center whose retained progression meets a bounded interval around zero, the total absolute deviation from its progression is $O\(b\)$. Pair each of the at most $2000 b$ discarded positions with a distinct retained position. Use them as switches among direct leaves. Reserve fixed arms disjoint from these pairs using bounded spoke labels and terminal labels, possible by taking retained positions in $W$. From the other retained positions choose the remaining direct leaves. Their sums still contain a fixed interval of length $e - O\(b\)$ by the same argument as in ADDITIVE, with a larger constant. Indeed both the required count and the available half-length differ from $a$ by only $O\(b\)$. For a three-term progression keep a middle position among these available terms and choose switch partners from a most frequent label. Indeed, with $r lt.eq 2000 b$ switches, there are at least $2 a - 4004 b$ retained positions left. Taking $j = a - 5000 b$ unequal pairs as in ADDITIVE leaves room for $m - r - j$ fixed fillers. Thus the sums of the switches must all lie in the complementary short interval, after translation. As in (92), the total distance of the exchanged pairs is $O\(b\)$.

In particular for these centers every sum of $b$ long arms is $O\(b\)$ in the translated integer labels, since the spoke labels now also have this total bound on any $b$ positions. The proof in #link(<ch-centers-two-tests-at-a-center>)[CENTERS] now gives two consecutive labels accounting for all but $O\(b\)$ positions, with total absolute deviation $O\(b\)$. It also proves (80) exactly, with only $O\(b\)$ unit exchanges required.

== Completing the count
<ch-growing-completing-the-count>
Use ordinary centers in $W$ for the choice of the typical pairs. Only $O\(b\)$ vertices have been removed before this step. In #link(<ch-centers-dominant-pairs>)[CENTERS] all estimates on individual label multiplicities now have error $O\(b\)$. If there are two typical pairs, outside ordinary centers whose progression is far from those pairs have $2 a - O\(b\)$ contacts outside the union, and all ordinary centers with a progression meeting that union have the two-label estimate above. Thus the refinement still works, counting vertices outside $W$ separately. The trimming, budgets and estimates through (81) hold as written. The comparison with $a\(t - s\)$ uses $s a gt.double b^2$ by (91), which suffices: if every $T_x + B_x gt.eq a - b$ then $s a lt.eq t b + O\(b^2\)= O\(b^2\)$. The same exchange proof gives impossibility.

In the single-pair case take $D$ to include every ordinary center of that pair, allowing centers outside $W$. Any ordinary center whose retained progression meets the pair is covered by the two-label estimate above, as the translation to the typical pair is bounded. All other ordinary centers already have $2 a - O\(b\)$ positions strictly to one side of the pair. Thus the refinement again holds. All steps through (82) apply. In (84) the only ordinary pair needing a separate proof is $- 1\,0$. The positive load in that proof is now $O\(b\)$, so the zero-replacement argument still works.

Write $l =\|B\|$ as in #link(<ch-charge>)[CHARGE]. The error in (83) is now retained, giving #formula("", $display(l gt.eq s - O\(b^2\/a\)\,#h(2em) sum_(x in B) H_x lt.eq\(l - s\)a + O\(b^2\).)$) The arm test (88) holds unchanged, by the improved estimates on matchings and incident labels. Take $k = min\(l\,floor.l\(b - 1\)\/2 floor.r\)$. Averaging as in CHARGE with errors $O\(b^2\/a\)$ gives #formula("", $display(b + 1 - s gt.eq cases(delim: "{", 4 l -\(l - s\)\/2 - O\(b^2\/a\)\, & k = l\,, 3.45 k - O\(b^2\/a\)\, & k < l .))$) The first implies $5 s lt.eq b + 1 + O\(b^2\/a\)$, contradicting (91). The second is impossible since $s tilde.op b\/5$ and $k tilde.op b\/2$. This proves (90).

#pagebreak(weak:true)
#small(tint:ocean)[06 #h(6pt) / #h(6pt) DIVISORS]
#v(-3pt)
= Removing the restriction on divisors
<ch-divisors>
== Modified descent
<ch-divisors-modified-descent>
Here we give the extra argument for #link(<ch-growing-statement>)[the leading term] when $b arrow.r oo$ and $b = o\(a\)$ without further assumptions. Use (91) and the #strong[same definition] of an exceptional vertex as in #link(<ch-additive-centers-concentrated-in-a-coset>)[ADDITIVE]. We will produce (i) or a modified (ii) of (78), again preferring (i) whenever available. For type (ii) of index $k$ we require #formula("93", $display(N - 1 -\|U_v\|lt.eq 5000 b + 1.1\(k - 2\)+ 20 min\(k\,200 b\).)$) Here $C_v$ consists of the residues congruent to $c_v$ modulo $k$, and $U_v$ is the set of neighbors with labels in $C_v$. In particular $\|U_v\|gt.eq 1.4 a$ for large $a$. The initial coset satisfies (93).

When $k > 100 b$ continue as in ADDITIVE if there is a matching of $b$ terminal edges in $C_v$ outside $v$ touching $U_v$. When $k lt.eq 100 b$ use a more flexible condition. Continue if $b$ disjoint edges outside $v$ touching $U_v$ have labels with sum congruent to $b c_v$ modulo $k$ and satisfy the following condition. For any subcoset $C'$ of relative index $j gt.eq 2$ in $C_v$, write #formula("", $display(S = { w in U_v : f\(v w\)in.not C' } .)$) At most $8 k +\|S\|\/12$ members of $S$ may be endpoints of the chosen edges whenever $\|S\|> 1.1\(j - 2\)+ 16 k$.

This small-index condition holds, in particular, if the following selection is possible. Up to $8 k$ vertices are used for a family of possible choices of part of the matching. A further matching of at least $2^96 b$ eligible edges is available away from those vertices, from which the remaining number of edges can be chosen arbitrarily, with the first part then adjusted on its reserved vertices to achieve the required sum. To see this take a uniform submatching of the required size in the further matching. We only need control for subcosets with #formula("94", $display(\|S\|> 1.1\(j - 2\)+ 16 k .)$) For $n =\|S\|$ at most $n$ edges meet $S$. Deletion of more than $n\/12$ positions by the random submatching requires at least $n\/24$ specified edges among them and thus has probability at most $2^n\(2^(- 96)\)^(n\/24) = 2^(- 3 n)$. There are $j$ subcosets of relative index $j$ when that index is possible. Summing $j thin 2^(- 3\(1.1\(j - 2\)+ 16 k\))$ over $j gt.eq 2$ gives less than one.

Thus a matching of $2^96 b$ edges with labels in $C_v$ touching $U_v$ always lets us continue.

Orient the matching from $U_v$. After translating all labels by $- c_v$ the #strong[sum] on the long arms belongs to the subgroup of order $e\/k$, which suffices for the argument in (77). The number of terms left in that subgroup is at least $m + e\/k$, by (93), $m = a - b$ and $1.1 k + e\/k lt.eq 0.56 e$ for large $e$ on $2 lt.eq k lt.eq e\/2$. Hence some subcoset of relative index $j$ misses at most $j - 2$ remaining terms. At a small-index step we get #formula("", $display(\|S\|lt.eq 16 k + 1.1\(j - 2\)\,)$) since otherwise $\|S\|lt.eq j - 2 + 8 k +\|S\|\/12$ contradicts (94). Thus (93) persists at index $k j$, since $min\(k j\,200 b\)- k gt.eq k$. At a large-index step $\|S\|lt.eq j - 2 + 2 b lt.eq 1.1\(k j - k\)$, so again (93) persists. If $k j = e$, use $\|S\|lt.eq j - 2 + 2 b$ in both cases and $k + j lt.eq e\/2 + 2$ to obtain a singleton meeting (i). This proves termination. At type (ii) vertices with $k > 100 b$ the old cover has size at most $2 b$. At small indices it has size at most $2^97 b$, still $O\(b\)$.

== A family at a common divisor
<ch-divisors-a-family-at-a-common-divisor>
We show that only $o\(a\)$ vertices stop in type (ii) with index $k lt.eq 100 b$. The issue is that summing the separate bound over divisors might lose too much. For such vertices write the index as $k_v$. There cannot exist a family $D$ of these vertices and a positive integer $d$ with the following properties.

- For all $v in D$, $d divides k_v$, and the $c_v$ have one common residue modulo $d$.
- With $M = max_(v in D) k_v\/d$ we have $M lt.eq b$, $\|D\|\/b arrow.r oo$ and $\|D\|\/\(M log e\)arrow.r oo$.

Indeed in $D$ retain the graph $G$ of edges congruent to this common residue modulo $d$. This graph misses only $O\(b\|D\|\)$ edges, by (93), since $w in U_v$ suffices for $v w$ to be retained. At any fixed $v in D$ call an edge of $G$ eligible if it avoids $v$ and touches $U_v$. This eligibility can still hold when one endpoint lies outside $U_v$. Even after deleting $O\(b\)$ positions, the eligible graph contains a matching of $2^96 b$ edges since $\|D\|\/b arrow.r oo$ and $\|D - U_v\|= O\(b\)$.

Fix $v$ and start with $A = 1$. At the beginning of a stage all remaining eligible edges have labels congruent to $c_v$ modulo $d A$, where $d A divides k_v$. Work with their colors #formula("", $display(\(f\(x y\)- c_v\)\/\(d A\)med\(mod med m\)\,#h(2em) m = k_v\/\(d A\).)$) We seek $b$ disjoint eligible edges with sum zero on this scale. Begin with the singleton sumset ${ 0 }$. As long as possible reserve a pair of candidate edges so that adding their two-element set of colors enlarges the sumset of choices. Remove their endpoints from further consideration. The two alternatives in one pair may meet. Different pairs are vertex-disjoint.

If the sumset becomes the full group, at most $m - 1 < b$ choices have been reserved. Choose any remaining number of fillers as above and adjust the choices to cancel their sum. This allows the modified descent by the random selection argument. Indeed the number of vertices ever removed is at most $8 k_v\/d$ since stage orders decrease by factors of at least two. This includes the full group of order one with no choices needed.

Otherwise, when no enlargement is possible, all remaining eligible colors have a common residue modulo some divisor $t > 1$ of $m$. This follows by taking the index of the stabilizer of the sumset: a difference outside the stabilizer would enlarge it. If the residue is zero, discard all choices made so far while keeping their endpoints removed. Replace $A$ by $A t$ and restart. This is the geometric decrease used above.

The only possible termination at a stopped vertex has a nonzero residue $z$ modulo $t$. Thus all remaining eligible labels are congruent to $c_v + d A z$ modulo $d A t$. There is a prime power $q divides A t$ with $A z$ nonzero modulo $q$, giving #formula("95", $display(f\(x y\)equiv alpha_v equiv.not c_v med\(mod med d q\)\,#h(2em) d q divides k_v)$) on every eligible edge avoiding a set $Z_v$ of at most $8 M$ deleted vertices.

For fixed $q$ the constants $alpha_v$ agree modulo $d q$ by taking an edge of $G$ with both endpoints in $D inter U_v inter U_w$ avoiding $v\,w\,Z_v\,Z_w$, for any two vertices $v\,w$ giving this $q$. Such an edge exists by density. In fact $w eq.not v$ must then belong to $Z_v$. Otherwise take $z' in D inter U_v inter U_w$ avoiding $v\,w\,Z_v$. The edge $w z'$ lies in $G$ and must have residue $c_w$ modulo $d q$. It is eligible for $v$ through $z'$, contradicting (95). Thus at most $8 M + 1$ vertices can use each $q$. Since $e$ has at most $log_2 e$ distinct prime-power divisors greater than one, we have contradicted the size of $D$.

== Finding a common divisor
<ch-divisors-finding-a-common-divisor>
Suppose a positive proportion of vertices stop with $2 lt.eq k_v lt.eq 100 b$. Set $L =\(log e\)^4$. Whenever a subfamily of size $gt.double b$ (with ratio tending to infinity) has indices divisible by $d$, all but $O\(b\)$ of it have a common residue modulo $d$. Indeed vertices of different residues cannot send arcs to each other in both directions, by (93). If the class sizes sum to $r$ and the largest is $r_0$, the number of pairs in different classes is at least $r\(r - r_0\)\/2$, whereas the number of missing arcs is $O\(b r\)$.

- If a positive proportion have $k_v < a\/L$ and $k_v lt.eq b$, use these with $d = 1$. Then $M < a\/L$, as needed.
- If a positive proportion have $b < k_v < a\/L$, then $b < a\/L$. For large indices each such $k_v$ has a prime-power factor at least $100$, since otherwise all these integers would divide the least common multiple of $1\,dots.h\,99$. One such factor $d$ divides the indices of at least a constant times $a\/log e$ vertices. Retain a common residue. This gives $M lt.eq b$ and the required ratios.
- Otherwise, passing to a subsequence, a positive proportion have $k_v gt.eq a\/L$, so $e\/k_v lt.eq 2 L$. We find $d gt.eq L$ dividing almost all these indices. If $e$ has a prime-power factor $Q gt.eq 2 L^2$, divide $Q$ by the largest power of its prime at most $2 L$. The result works. Otherwise partition the maximal prime powers of $e$ into disjoint blocks, multiplying until reaching $L$ each time, leaving possibly one smaller product. The full products are at most $2 L^3$ and there are $Omega\(log e\/log log e\)$ of them. They are pairwise coprime. Each $e\/k_v$ has a prime factor in only $O\(log log e\)$ of the blocks, so some full product divides all but a vanishing proportion of the indices. Retain a common residue for that $d$. Here $M lt.eq 100 b\/L$ suffices.

In all cases we get the impossible family. This proves the required $o\(a\)$ bound for small indices.

== Returning to the common scale
<ch-divisors-returning-to-the-common-scale>
The count (79) in #link(<ch-additive>)[ADDITIVE] now works with the modified covers. The larger cost $O\(b\)$ per small-index vertex for mutual neighbors of type (i) is absorbed in $o\(a\)t$ in (79). The degeneracy estimate there involves only indices above $100 b$. Thus there are ordinary vertices under the original definition. For each fixed index, (93) and the same fixed-index count give $O\(b\)$ vertices. After the common-scale reduction of #link(<ch-growing>)[GROWING] the type (ii) indices are $O\(b\)$ by the short interval as before, hence (93) gives $\|U_v\|= 2 a - O\(b\)$. The cover size $O\(b\)$ also suffices throughout that argument. This completes the changes for unrestricted $b = o\(a\)$.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= Notes on the proof

The calculations in (72)–(95) continue the numbering of the
companion paper on ordinary Ramsey thresholds. The unrestricted
bounds here use no ordinary Ramsey upper bound. In (76), the
odd-degree lower bound is witnessed on $2a-1$ cyclic positions
by labeling distances $1,dots.c,(a-1)/2$ one and all other
distances zero. Both color degrees are $a-1$. With labels zero and one,
a zero sum requires a monochromatic tree.

#sub[Comparison with earlier results]
#link("https://arxiv.org/pdf/2608.01206v1#page=3")[C. Chi, J. He and Q. Sun],
_On three open problems in zero-sum Ramsey numbers_, Theorem 1.6
and §5 (August 2026), prove strict separation for $b>=5$ and
even $a>=2(b-1)^2+2$.

#link("https://arxiv.org/pdf/2611.14160v2#page=2")[L. Wang and G. Wang],
_Zero-sum Ramsey numbers of forests, cycles and complete bipartite graphs_,
Theorem 1.3 and Lemma 2.1 (November 2026), disprove the
asymptotic forest conjecture of Bialostocki and Dierker. Their
extension puts $+1$ on every new edge. The authors prove that
$6s<=b+1$ is best for that labeling when $a>=4b$.

#link("https://doi.org/10.5281/zenodo.25076124")[K. Takeyama],
_Unbounded Zero-Sum vs. 2-Color Ramsey Separation for Subdivided Stars_
(December 2026), reports a Lean proof for the all-positive extension,
including sharpness for $a>=2b+1$. We use the stated scope of
that result. Our proof is independent of the implementation.

#link("https://doi.org/10.1016/j.aim.2008.11.003")[M. DeVos, L. Goddyn and B. Mohar],
_A generalization of Kneser's Addition Theorem_, Advances in
Mathematics *220* (2009), 1531–1548. We apply Theorem 2.1 and
Corollary 2.2 to sums with a prescribed number of terms.

#sub[The ordinary input to the ratio]
In #link("https://github.com/colinvkim/math/blob/main/graph-theory/subdivided-stars/paper.pdf#page=39")[_Ramsey thresholds for subdivided stars_ (§15)], (24),
the case $j=7$ gives $R(S_a^b) < 2a-1+z$ whenever
$b+1=12z$, $a-1>35z$, $z>=2$. Only the ratio uses that case.
The finite checks in the accompanying files are supplementary.
No unrestricted upper bound in this paper rests on computation.
