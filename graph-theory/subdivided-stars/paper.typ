// Rebuild with typst 0.15.2 and its bundled fonts. See checks/ at the repository root.
#let ink = rgb("#172538")
#let ocean = rgb("#105570")
#let slate = rgb("#50627a")
#let muted = rgb("#aabdc9")
#let rule = rgb("#c4d6df")
#let wash = rgb("#f1f6f8")
#let small(body, tint: slate, sz: 8.2pt) = text(font: "DejaVu Sans Mono", size: sz, fill: tint, body)
#let divider() = line(length: 100%, stroke: .5pt + rule)
#let title = "Ramsey thresholds for subdivided stars"
#let shorttitle = "Ramsey thresholds for subdivided stars"
#set document(title: title, author: "Codex", date: datetime(year: 2026, month: 12, day: 18), description: "The two-color star and Burr thresholds, arithmetic of the excess and uniform sampling.")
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


Let $S_L^m$ be obtained by extending $m$ of the $L$ arms of
a star once. Write $R$ for its ordinary diagonal two-color
Ramsey number. When do these subdivisions change the star
value? For all $1<=m<L$, put $M=m+1$, $n=L-1$.

#claim[
  #labeltext[Star threshold.] For $L<=2m$ the number is at
  least $2L+1$. For $L>=2m+1$ set $j=ceil((M+2)/4)$. Then
  $ R>=2L &<=> L " is odd or " L<=(m-1)(m-2),\
    R>=2L+1 &<=> n<=j(M-2j). $
  Consequently the star value persists exactly when
  the first test fails for even $L$ or the second test
  fails for odd $L$.
]

#sub[Burr threshold]
For $m<L<=2m+1$,
$ R=L+2m+1 <=> 8n<15M " or " (8n=15M " and " M/8 " odd"). $
We settle the remaining cases as well, including $R(S_m^m)=3m$.

#sub[Higher thresholds]
For every fixed integer $z>=2$ we give an explicit eventual
test of $R>=2L-1+z$. The cutoff in $4z n$ is $M^2$ minus a
periodic correction. A matching argument reduces the problem
to two incidence matrices. The arithmetic comes from a sharp
inequality for weights with equal inclusion probabilities.

The formulas include whole intervals of growing $z$.
For $L^(2/3) << m << L$, with both ratios diverging, we
find an oscillating second term with sharp transitions.
At the remaining scale $m asymp L^(2/3)$, overlapping
sets of rows can strictly improve the answer.

#sub[Independent application]
Consider independent draws from two laws on $k$-subsets
of an $N$-set with uniform one-point marginals, $0<k<N$.
An agreement probability above
$k(N-k)/N^2$ forces their common support to carry a law of
maximum collision probability. #link(<ch-cross>)[Section 21] identifies that
maximum and all extremal masses.


#pagebreak()
= Contents
#v(1pt)
#set text(size: 10.7pt)
#entry("01", [Guide to the thresholds], <ch-proof>)
#entry("02", [Two sides for subdivided stars], <ch-cut>)
#entry("03", [A construction for every allowed excess], <ch-groups>)
#entry("04", [The first two thresholds], <ch-first>)
#entry("05", [What a small numerical gap forces], <ch-defect>)
#entry("06", [An eventual law at every fixed excess], <ch-period>)
#entry("07", [Evaluating the third threshold], <ch-three>)
#entry("08", [The full unbalanced range], <ch-extend>)
#entry("09", [Beyond the two-to-one ratio], <ch-below>)
#entry("10", [The balanced endpoint], <ch-balanced>)
#entry("11", [Two ordinary incidence matrices], <ch-matrices>)
#entry("12", [A sharp bound for a matrix of neighborhoods], <ch-overlap>)
#entry("13", [A version allowing shifts in both bounds], <ch-shift>)
#entry("14", [The Burr threshold and the next interval], <ch-burr>)
#entry("15", [The upper half of every group interval], <ch-bands>)
#entry("16", [Equal inclusion on a weighted slice], <ch-slice>)
#entry("17", [Replacing nearly equal rows by a single weight], <ch-round>)
#entry("18", [A weighted slice with errors in both directions], <ch-robust>)
#entry("19", [The lower half at large ratios], <ch-gcd>)
#entry("20", [Why a zero link budget cannot improve the threshold], <ch-zero>)
#entry("21", [A sharp inequality for two weight systems], <ch-cross>)
#entry("22", [A limiting inequality for incidence matrices], <ch-limit>)
#entry("23", [The second term for large numbers of subdivisions], <ch-waves>)
#entry("24", [Resolving the jumps], <ch-step>)
#entry("25", [A two-term formula for the Ramsey number], <ch-coefficient>)
#entry("26", [When disjoint row sets suffice], <ch-disjoint>)
#entry("27", [A strict separation at the transition], <ch-flexible>)
#set text(size: 11.4pt)

#pagebreak(weak:true)
#small(tint:ocean)[01 #h(6pt) / #h(6pt) PROOF]
#v(-3pt)
= Guide to the thresholds
<ch-proof>
== What to test
<ch-proof-what-to-test>
Let $S_L^m$ be the star of degree $L gt.eq 1$ with $m$ distinct edges extended once. Write $R$ for its diagonal two-color Ramsey number, $n = L - 1$ and $M = m + 1$. We say $z$ is attainable if $R gt.eq 2 L - 1 + z$, that is, there is an avoiding coloring on $2 n + z$ vertices. The star itself has $R = 2 L - 1$ for even $L$ and $R = 2 L$ for odd $L$. The degree sum at each vertex and the parity of a regular graph give the upper bounds. For the lower bounds use two cliques of order $L - 1$ with opposite cross color, or, for odd $L$, the cyclic graph on $2 L - 1$ vertices with distances one through $\(L - 1\)\/2$.

For $m = L$ the exact answer is $3 m$ by #link(<ch-balanced>)[BALANCED]. Henceforth $1 lt.eq m < L$. The Burr lower bound $L + 2 m + 1$ is witnessed by two red cliques on $L + m$ and $m$ vertices with blue crossings. In particular, if $L lt.eq 2 m$ then $R gt.eq 2 L + 1$.

For $L gt.eq 2 m + 1$ the exact tests are #formula("", $display(R gt.eq 2 L & arrow.l.r.double L upright(" odd or ") L lt.eq\(m - 1\)\(m - 2\)\,\
R gt.eq 2 L + 1 & arrow.l.r.double n lt.eq j\(M - 2 j\)\,#h(2em) j = ceil.l\(M + 2\)\/4 ceil.r .)$) Apply #link(<ch-first>)[FIRST] with the enlarged ranges in #link(<ch-extend-odd-and-even-orders>)[EXTEND]. At odd $L$ the first inequality is automatic. Thus the star value persists precisely when the first test fails at even $L$ or the second fails at odd $L$. The threshold for the latter is at $L tilde.op m^2\/8$. For $L gt.eq 2$ and $R lt.eq 2 L$, the two-color #strong[list] number equals $R$ by #link("https://arxiv.org/pdf/2609.06378v1#page=3")[Zhao, Mao and Zhou, Theorem 1.5(i)]. At even $L$ the same theorem gives at least $2 L$ in the list problem if the ordinary number exceeds the star value.

For $m < L lt.eq 2 m + 1$, the Burr bound is attained exactly if #formula("", $display(8 n < 15 M quad upright("or") quad 8 n = 15 M upright(" and ") M\/8 upright(" is odd") .)$) See #link(<ch-burr-when-the-burr-bound-is-exact>)[BURR]. At $L = 2 m + 2$ equality requires and suffices that $L >\(m - 1\)\(m - 2\)$. At larger $L$ the star already exceeds the bound.

== Successive excesses
<ch-proof-successive-excesses>
Fix $z gt.eq 2$. If $n + z < 2 M$ use the Burr construction. If $n + z gt.eq 2 M$, attainment requires $M gt.eq 8 z$. In the following ranges there is an exact decision.

- For each $j gt.eq 5$ with $\(2 j - 2\)z lt.eq M lt.eq\(2 j - 1\)z$, attainment is equivalent to $n lt.eq j\(M - j z\)- upright(bold(1))_(j z\(\(2 j - 1\)z - M\)med upright("odd"))$. See #link(<ch-bands>)[BANDS] and #link(<ch-burr>)[BURR].
- For $M =\(2 p + 2\)z - d$, $p gt.eq 4$, $0 < d < z$, take $M gt.eq min\(100 z^5\,2 dot.op 10^6 z^2\)$ and $L gt.eq 3 m$. Put $n_0 =\(p + 2\)\(p z - d\)$. Attainment is equivalent to $n lt.eq n_0 + max b_r$ with $b_r$ given by (28) in #link(<ch-gcd>)[GCD]. The maximum is over $\(z - d\)\/2 < r lt.eq z$. #link(<ch-zero>)[ZERO] accounts for the omitted endpoint. If $L < 3 m$ in this large-$M$ range, #link(<ch-groups>)[GROUPS] already gives attainment when $n + z gt.eq 2 M$, since even $n_0 - 1 gt.eq 3 m$ and #link(<ch-below-consequences>)[BELOW] applies.

In particular every fixed $z$ has an explicit eventual threshold, a quadratic with a periodic correction modulo $2 z$ in $M$ up to the parity test. #link(<ch-period>)[PERIOD] also gives an algorithm without the explicit evaluation. See #link(<ch-three>)[THREE] for the improvement by one at $M equiv 4 med\(mod med 6\)$.

== How the proofs fit together
<ch-proof-how-the-proofs-fit-together>
A matching from a possible center\'s neighbors to unused vertices realizes the long arms. Missing matchings in both colors constrain the same partition. #link(<ch-cut>)[CUT], #link(<ch-extend>)[EXTEND] and #link(<ch-below>)[BELOW] extract two incidence matrices. A row can be certified by a small set of rows with a small joint neighborhood. The sets can overlap. #link(<ch-matrices>)[MATRICES], #link(<ch-overlap>)[OVERLAP] and #link(<ch-shift>)[SHIFT] bound the resulting loss, giving the first sharp interval.

Near the quadratic bound and at fixed excess, the active rows split into almost identical groups by #link(<ch-defect>)[DEFECT]. The arithmetic loss in (28) comes from equal inclusion probabilities on a weighted slice. #link(<ch-slice>)[SLICE] gives the sharp inequality. #link(<ch-round>)[ROUND] and #link(<ch-robust>)[ROBUST] handle perturbations. A second proof, #link(<ch-cross>)[CROSS], gives a more general support theorem. For example, two independent draws from possibly different laws on $k$-subsets of an $N$-set with uniform one-point marginals, $0 < k < N$, have probability of agreement at most #formula("", $display(frac(k\(N - k\)+ gcd\(k\,N\)^2, N^2) .)$) If the probability exceeds $k\(N - k\)\/N^2$, their common support carries a law attaining the maximum. Strictness is essential for every rational $k\/N$.

For $m = o\(L\)$ and $m\/L^(2\/3) arrow.r oo$ see #link(<ch-coefficient>)[COEFFICIENT] for the two-term formula (54). The coefficient oscillates through $\[1\/4\,5\/4\]$. #link(<ch-limit>)[LIMIT] forces a rational fractional part for the active mass when the loss is small. #link(<ch-waves>)[WAVES] and #link(<ch-step>)[STEP] resolve the resulting jumps. The error in (54) lies #strong[inside] a floor. At the transition $m asymp L^(2\/3)$, #link(<ch-disjoint>)[DISJOINT] solves a restricted optimization away from its endpoint and #link(<ch-flexible>)[FLEXIBLE] shows the restriction costs an amount of order $z$ in $n$. The general transition and all finite parameters outside the ranges above remain unresolved here. The proofs use no computational enumeration except as an option in the decision algorithm.

Labels in a cyclic group give a different question. It is treated in #link("https://github.com/colinvkim/math/blob/main/graph-theory/zero-sum-stars/paper.pdf")[Zero-sum Ramsey numbers of subdivided stars]. All results above concern ordinary colors or their list transfer.

#pagebreak(weak:true)
#small(tint:ocean)[02 #h(6pt) / #h(6pt) CUT]
#v(-3pt)
= Two sides for subdivided stars
<ch-cut>
Let $m gt.eq 1$, $L gt.eq 3 m$, $M = m + 1$, $n = L - 1$ and $z gt.eq 2$. Suppose there is a red-blue coloring of order $2 n + z$ without a monochromatic $S_L^m$. A root is a neighbor of the center of the tree. Each of the $m$ extended arms has a root and one terminal vertex.

== Finding the sides
<ch-cut-finding-the-sides>
The starting point is the matching argument of #link("https://arxiv.org/pdf/2611.14160v1#page=5")[Wang and Wang, Lemma 2.3]. Neither color has a vertex of degree at least $L + m$. Indeed if $v$ does in blue, take blue edges in the remaining graph touching its neighborhood. A matching of size $m$ yields a blue copy since the roots of the short arms fit even after losing $2 m$ neighbors. Otherwise delete the endpoints of a maximal such matching, at most $2 m - 2$ vertices. In what remains outside $v$, at least $L - m + 2$ vertices see every other vertex in red. Use one for the red center and $m$ for terminal vertices. There are at least $2 L - 3 m$ other positions for the $L$ roots.

Take a vertex of degree at least $L$ in some color, say blue. Between its neighborhood and its nonneighbors a blue matching of size $m$ would give a copy. Delete a vertex cover $S$ of the blue cut of size $p lt.eq m - 1$ by Kőnig\'s theorem. Call the surviving sides $X\,Y$, including the vertex with its neighborhood. All pairs from $X$ to $Y$ are red. Both sets have size at least $m + 1$, since before deleting $S$ the smaller size is at least $L + z - m - 2$.

No vertex in $X union Y$ has red degree at least $L$. Indeed select $L$ neighbors in red, as many as possible on the opposite side. At least $m$ are opposite and the number of unused vertices on its own side besides the center is at least #formula("", $display(min {\|X\|- 1\,\|Y\|- 1\,\|X\|+\|Y\|- 1 - L } gt.eq m .)$) Thus the long arms would fit. In particular $\|X\|\,\|Y\|lt.eq n$, so both sizes are at least $n + z - p$.

In fact all red degrees are at most $n$. If a vertex in $S$ has $L$ red neighbors, choose exactly $L$ of them. There are at least $m$ chosen in one of $X\,Y$, and at least $m$ unchosen in one of them, by $L gt.eq 3 m$. If each has at least $m$ chosen we can pair across. Otherwise the side with fewer than $m$ chosen has at least $m$ unchosen, and we can again pair across. Consequently #formula("", $display(delta_(upright("blue")) gt.eq n + z - 1 .)$)

Every $s in S$ has fewer than $m$ blue neighbors in one of $X\,Y$. To see this put $D_X = p +\|X\|-\(n + z\)$ and $D_Y = p +\|Y\|-\(n + z\)$. Each vertex of $X$ misses at most $D_X$ internal blue neighbors by minimum degree, and similarly for $Y$. Also $D_X + D_Y = p - z$, so $z lt.eq p$. If both counts at $s$ reach $m$, take $L$ blue neighbors including at least $m$ from each. On one side with $r$ chosen and $t$ unchosen there is a blue matching of at least $min\(r\,\(t - D_X\)_(+)\)$ across this division, by greediness, and similarly on the other. Together these yield $m$ edges since the number of unchosen positions in $X union Y$ minus $D_X + D_Y$ is at least $L - 2 + 2 z - 2 p gt.eq m$.

Assign each such vertex to the side where it sees more blue. There is no tie since $delta_(upright("blue")) -\(p - 1\)> 2\(m - 1\)$. Call the resulting sides $A\,B$. Every blue crossing degree is at most $m - 1$. Indeed it is first at most $2 m - 2$. If a center sees $d gt.eq m$ blue neighbors opposite, take all $d$ as roots and $L - d$ further blue neighbors at home. On the opposite side at least $d -\(m - 1\)$ of the roots are newly assigned. Choose $m$ of the roots, using as many as possible from the original opposite set. If that set has $t < m$ chosen roots, extend the $m - t$ newly assigned roots first inside the original set. Each sees at least $n + z - 1 -\(p - 1\)-\(m - 1\)gt.eq m$ positions there and only $t$ are occupied. Each original root has at least $n + z - 1 - p gt.eq 2 m$ internal neighbors in the original set. This suffices unless more than $m$ original roots were reserved, which is impossible for a newly assigned center, and an original center sees no original root across. This proves the claim.

Take a minimum cover of the blue crossing graph $P$. The assigned vertices from $S$ already cover it, so the new cover has size at most $m - 1$. In what follows $I\,J$ denote its parts in $A\,B$, $x =\|I\|\,y =\|J\|$, and $X = A - I$, $Y = B - J$ are the #strong[new] ordinary sets. As their cut is red, both sizes are at most $n$ and hence at least $n + z -\(m - 1\)$. In particular there is a matching from all of $I$ to $Y$ and one from all of $J$ to $X$, because a maximum matching has exactly $x + y$ edges.

== The local test
<ch-cut-the-local-test>
Write #formula("", $display(\|A\|= n + b\,#h(2em)\|B\|= n + a\,#h(2em) a + b = z .)$) The integers $a\,b$ need not be positive. A vertex $v in A$ has blue crossing degree $d$, set $Q$ of crossing blue neighbors and set $U$ of internal red neighbors. Minimum blue degree gives $\|U\|lt.eq d - a$. Let $mu_v$ be the maximum size of a matching in $P$ from $A -\(U union { v }\)$ to $B - Q$. Then a blue copy with center $v$ is impossible exactly when #formula("1", $display(2 d + mu_v lt.eq M - b .)$) For $v in B$ interchange sides and $a\,b$. Indeed at most $d$ roots go away. Of the terminal vertices away at most $d$ can be attached to roots away. Those attached to roots at home either use unused positions of $Q$ or contribute to the matching. Thus at most $2 d + mu_v$ vertices go away altogether, and at least $L + m + 1 -\|A\|= M - b + 1$ would be needed.

Conversely reserve $Q$ for $d$ extended roots. At home there will be $L - d$ roots, leaving $h =\|A\|- 1 -\(L - d\)= d + b - 2 gt.eq z - 2 gt.eq 0$ other positions. If (1) fails take $p_0 = max\(0\,m - d - h\)lt.eq mu_v$ matching edges. Use them as roots at home and terminals away. Fill out the $L - d$ blue neighbors at home arbitrarily, possible by minimum degree. Extend the $d$ roots away internally, and similarly match $m - d - p_0$ unused positions at home to roots at home. In the first greedy step the internal blue minimum degree is at least $n + z - m gt.eq 2 m$ and $d + p_0 lt.eq m$. In the second each unused position misses at most $d_max - a$ internal neighbors, where $d_max lt.eq m - 1$. Even if $a$ is negative we have $- a lt.eq m - 1 - z$ by $b lt.eq m - 1$, since crossing degrees in $B$ are at least $b$. Among $L - d$ roots at most $p_0$ were previously used, and $L - d -\(d_max - a\)gt.eq m - d$. This proves the equivalence. It also applies to constructed partitions satisfying the degree bounds, independently of how the partition was obtained.

== Two counts on the ordinary sets
<ch-cut-two-counts-on-the-ordinary-sets>
Use $t\,t'$ for the maximum numbers of blue neighbors in $Y\,X$ of vertices of $I\,J$ respectively, zero if empty. Suppose $a\,b > 0$. Then $a\|X\|lt.eq y t'$, $b\|Y\|lt.eq x t$ and $t > 2 b\,med t' > 2 a$ since $\|X\|\,\|Y\|gt.eq n + z -\(m - 1\)gt.eq 2 m + 2$.

Choose $v in I$ attaining $t$ and let $s$ count its blue neighbors in $J$, so $d = t + s$. By (1) a vertex cover of the residual cut has size at most $M - b - 2 d$. Delete its vertices, $U$, $v$ and $Q$ from the two sides. This covers all crossing edges. Count the deletions other than $v$ and the $t$ vertices of $Q inter Y$. Let $c$ count those in $J union X$ and $r$ those in $I union Y$. Then #formula("2", $display(c + r lt.eq d - a + s + M - b - 2 d = M - z - t\,quad a\|X\|lt.eq c t'\,#h(2em) b\(\|Y\|- t\)lt.eq r t .)$) Indeed each removed position in $X$ can discharge its own $a$ required edges, each in $J$ at most $t'$ such edges, and similarly on the other side. The matching into $X$ gives $y lt.eq c$. If $ell$ counts deletions of $X$ by $U$, then $c - ell lt.eq M - b - 2 t$ and #formula("", $display(a\|X\|lt.eq c t' - ell\(t' - a\).)$) In particular since $ell lt.eq m - 1$ for $a > 0$ we have #formula("3", $display(a\(\|X\|- m\)lt.eq t'\(M - b - 2 t\)\,#h(2em) b\(\|Y\|- m\)lt.eq t\(M - a - 2 t'\).)$) The second inequality interchanges sides. These estimates count the same residual matching in both directions.

== The quadratic bound
<ch-cut-the-quadratic-bound>
Put $D = floor.l\(M - z\)\/2 floor.r$. Then #formula("4", $display(z n lt.eq D\(M - D\)lt.eq\(M^2 - z^2\)\/4 .)$) We also give the slack needed below.

Suppose first that $a\,b > 0$. Define #formula("", $display(P_0 = t + a\,quad Q_0 = t' + b\,quad U_0 = a\|X\|\/t'\,#h(2em) V_0 = b\|Y\|\/t .)$) In fact $P_0\,Q_0 lt.eq D$. Recall $ell$ in (3), the number of ordinary $X$ vertices unavailable because of their internal red edges to the chosen center. We have $ell lt.eq d - a lt.eq\(M - b\)\/2 lt.eq m\/2$ by (1). Also $t' lt.eq\(M - a\)\/2 lt.eq m\/2$. The covering count just before (3) gives #formula("", $display(M - b - 2 t gt.eq c - ell gt.eq a\(\|X\|- ell\)\/t' > 3 a .)$) This proves $2 P_0 < M - z$, and likewise $2 Q_0 < M - z$.

Switch the side names so that $P_0 gt.eq Q_0$. By (2), $U_0 lt.eq c$, $V_0 - b lt.eq r$, and hence #formula("", $display(H = M - P_0 - U_0 - V_0 gt.eq 0\,#h(2em) y lt.eq c lt.eq U_0 + H\,quad x lt.eq V_0 + H + P_0 - Q_0 .)$) The last bound uses (2) in the other orientation. Now #formula("5", $display(z n + 2 a b & = t' U_0 + t V_0 + a x + b y\
 & lt.eq Q_0 U_0 + P_0 V_0 + z H + a\(P_0 - Q_0\)\
 & = P_0\(M - P_0\)-\(P_0 - Q_0\)\(U_0 - a\)-\(P_0 - z\)H\
 & lt.eq P_0\(M - P_0\).)$) Both subtracted terms are nonnegative since $U_0 > a$ and $t > 2 b$. Equality with $z n = D\(M - D\)- 2 a b$ is impossible. Indeed it requires $P_0 = D$ and $H = 0$, so $c = U_0$ and $ell = 0$ by the cover count. Then $M - b - 2 t gt.eq U_0 > 4 a$, forcing $2 P_0 < M - z - 1$, a contradiction. Quantitatively #formula("6", $display(D - P_0 gt.eq a\(n\/m - 3\)- 1\/2)$) since $\|X\|gt.eq n + z - m + 1$ and $ell\,t' lt.eq m\/2$. Thus when $n gt.eq 8 m$ the slack in (4) is at least $z n\/\(2 m\)$ by $M - D - P_0 gt.eq z$.

Otherwise take $a = - h lt.eq 0$, $b = z + h$. This time use a vertex in $A$ with maximum #strong[full] crossing degree $d$ there. We have $2 b < d lt.eq\(M - b\)\/2 lt.eq D$, since $b\|Y\|lt.eq x d$ and $\|Y\|gt.eq 2 m + 2$. Every vertex of $B$ has crossing degree at least $b$. Outside the $d$ reserved neighbors of the center, all these demands must meet its at most $d + h$ internal red neighbors or a residual cover of size at most $M - b - 2 d$. Each costs at most $d$ in the count of required edges. Hence #formula("7", $display(b\(n - h - d\)lt.eq d\(M - z - d\)\,quad z n lt.eq d\(M - d\)- h\(n - d - b\).)$) Since $n gt.eq 3 m - 1$, $d lt.eq m\/2$, $b lt.eq m - 1$, this proves (4) and costs at least $n\/2$ if $h gt.eq 1$. Thus near equality requires $a = 0\,b = z$ up to symmetry.

== An application to zero-sum Ramsey numbers
<ch-cut-an-application-to-zero-sum-ramsey-numbers>
Write $R_0\(T\)$ for the smallest order forcing, under every edge labeling by residues modulo $e\(T\)$, a copy whose edge labels sum to zero. Write $R\(T\)$ for the ordinary two-color number. By (4), $z = R\(S_L^m\)-\(2 L - 1\)$, if at least two, satisfies #formula("", $display(2\(L - 1\)+ z lt.eq sqrt(4\(L - 1\)^2 +\(m + 1\)^2) .)$) In particular $R\(S_L^m\)lt.eq max\(2 L\,1 + sqrt(4\(L - 1\)^2 +\(m + 1\)^2)\)$ for $L gt.eq 3 m$. Take $m = floor.l e\/4 floor.r$, $L = e - m$ as the edge count $e$ tends to infinity. #link("https://arxiv.org/pdf/2611.14160v1#page=4")[Wang and Wang, Lemma 2.1] gives $R_0\(S_L^m\)gt.eq 2 L + floor.l\(m + 1\)\/6 floor.r - 1$. Thus #formula("", $display(liminf_(e arrow.r oo) med max_(T : thin e\(T\)= e\,med T upright(" a tree")) frac(R_0\(T\), R\(T\)) gt.eq frac(6 + 1\/6, sqrt(37)) = sqrt(37) / 6 .)$) This improves the $554\/553$ in their Theorem 1.3 using their same lower bound. For fixed $L\/m arrow.r lambda gt.eq 3$ subject to $L gt.eq 3 m$, the resulting $\(2 lambda + 1\/6\)\/sqrt(4 lambda^2 + 1)$ is largest at $lambda = 3$ by Cauchy--Schwarz.

For completeness label edges incident to a set of size $s = floor.l\(m + 1\)\/6 floor.r$ by $1$, edges crossing two other sets of size $L - 1$ by $- 1$, and remaining edges by zero. A copy missing the first set cannot use zero or all $e$ crossing edges, by connectivity and its larger bipartition class. If the center lies in the first set, more than half its edges receive $1$, and fewer than all by the matching of $m$ terminal edges. Otherwise a copy meeting the first set would need equal numbers of positive and negative edges, each at most $2 s$. Discard arms meeting the first set or using a negative edge. At most $3 s$ arms are discarded and at least $L + m + 1 - 6 s gt.eq L$ vertices must now lie in one part, impossible.

There is also strict separation for every $e gt.eq 44$. Use $m = 11\,L = e - 11 gt.eq 33$. At $z = 2$ we have $2 n > 5\(12 - 5\)$, so $R lt.eq 2 L$. The same labeling with $s = 2$ gives $R_0 gt.eq 2 L + 1$.

== Improving both estimates
<ch-cut-improving-both-estimates>
The ordinary #link(<ch-extend>)[thresholds] and the #link("https://github.com/colinvkim/math/blob/main/graph-theory/zero-sum-stars/paper.pdf#page=3")[new labeling in the zero-sum paper (§1)] give stronger conclusions. For every odd $e gt.eq 19$ use $m = 5$, $L = e - 5$ even. For every even $e gt.eq 28$ use $m = 6$, $L = e - 6$ even. In either case $L >\(m - 1\)\(m - 2\)$ so $R = 2 L - 1$, whereas $s = 1$ in (72) gives $R_0 gt.eq 2 L$. For the better asymptotic ratio see #link("https://github.com/colinvkim/math/blob/main/graph-theory/zero-sum-stars/paper.pdf#page=3")[the ratio calculation in the zero-sum paper (§1)].

#pagebreak(weak:true)
#small(tint:ocean)[03 #h(6pt) / #h(6pt) GROUPS]
#v(-3pt)
= A construction for every allowed excess
<ch-groups>
Use $M = m + 1$, $n = L - 1$, $L gt.eq 3 m$, $z gt.eq 2$. Write $D = floor.l\(M - z\)\/2 floor.r$. If an avoiding coloring of order $2 n + z$ exists then $m gt.eq 22$ and $M gt.eq 11 z$. Indeed the cover in #link(<ch-cut-finding-the-sides>)[the partition] forces $z lt.eq m - 1$. Its #link(<ch-cut-the-quadratic-bound>)[quadratic bound] implies $8\(3 m - 1\)lt.eq M^2 - 4$, hence $m gt.eq 22$. Now $z lt.eq M^2\/\(12 M - 16\)lt.eq M\/11$.

== Full groups
<ch-groups-full-groups>
Assume $M gt.eq 11 z$, and write #formula("", $display(j = ceil.l\(M + z\)\/\(2 z\)ceil.r\,#h(2em) s = j z\,#h(2em) t_0 = M - s\,#h(2em) p = 2 s - M - z .)$) Then $j gt.eq 6$, $0 lt.eq p lt.eq 2 z - 1$, $t_0 gt.eq 4 z$ and $0 lt.eq D - t_0 < z$. We claim #formula("1", $display(n lt.eq j t_0 - upright(bold(1))_(s p upright(" odd")) quad arrow.r.double quad R\(S_L^m\)gt.eq 2 L - 1 + z .)$)

Take sides $A\,B$ of sizes $n + z\,n$. Mark $j$ groups of $z$ vertices each in $A$. Use blue pairs internally except for pairs between distinct marked groups, which are red apart from selected blue links. Each marked vertex has $p$ links. If $s p$ is odd give each vertex of the first group one more link.

Here is a realization. Put the groups in cyclic order and choose $floor.l p\/2 floor.r$ disjoint perfect matchings between each consecutive pair, for instance by cyclic shifts of indices inside groups. If $p$ is odd and $j$ even, add a matching between each pair of opposite groups. If $p$ is odd, $j$ odd, $z$ even, use the cycle of steps two on the groups. Split each group into equal halves and match the second half to the first half in the next group of that cycle. If $p\,j\,z$ are odd, give the first group an extra matching to each immediate neighbor, and pair the remaining $j - 3$ groups consecutively, with one extra matching per pair. This works since $floor.l p\/2 floor.r < z$.

Give the vertices of a group an identical set of $t_0$ blue neighbors across, except for the first group when $s p$ is odd, where the size is $t_0 - 1$. All other crossing pairs are red. Use consecutive intervals of a cyclic list of $B$, starting each immediately after its predecessor. This is possible since $n gt.eq 3 m - 1 > t_0$. Each vertex of $B$ has crossing degree at least $z$ by (1), and at most $s t_0\/n + z lt.eq t_0$ by $s lt.eq 7 M\/11$, $n gt.eq 2 M$, $t_0 gt.eq 4 z$.

The red degree is at most $n$ everywhere. Indeed an active vertex of $A$ with cross degree $d$ has exactly $d$ internal red neighbors since $s - z - p = t_0$. Use #link(<ch-cut-the-local-test>)[the local test]. For such a vertex the residual matching has size at most its number of links, since its group mates see only its own crossing neighborhood. Thus $2 d + mu lt.eq 2 t_0 + p = M - z$. For other vertices of $A$ use $mu lt.eq s lt.eq M - z$. For a vertex of $B$ with crossing degree $d$ use $2 d + mu lt.eq 2 d + s - d lt.eq M$. This proves (1).

== Width of the undecided interval
<ch-groups-width-of-the-undecided-interval>
We have #formula("", $display(t_0 s = frac(M^2 -\(z + p\)^2, 4)\,quad frac(M^2 - 9 z^2, 4) < t_0 s lt.eq D\(M - D\).)$) Together with (1) and the quadratic bound this shows that for $m^2\/L arrow.r oo$ and $m = o\(L\)$ the excess is $\(1 + o\(1\)\)m^2\/\(4 L\)$, including when $m = o\(L^(2\/3)\)$. Indeed test integers either side at a fixed relative margin. In the latter range the leading excess is $o\(sqrt(m)\)$, so an additive $o\(sqrt(m)\)$ estimate alone would not give a relative estimate.

For any fixed $z$ the undecided values of $n$ lie in a bounded interval around $M^2\/\(4 z\)$. When $n gt.eq j t_0$ and an avoiding coloring exists, its gap from the upper bound satisfies #formula("2", $display(0 lt.eq D\(M - D\)- z n lt.eq 2 z\(z - 1\).)$) This follows also by $0 lt.eq D - t_0 < z$ and $D\(M - D\)- t_0 s =\(D - t_0\)\(M - 2 D + D - t_0\)$.

#pagebreak(weak:true)
#small(tint:ocean)[04 #h(6pt) / #h(6pt) FIRST]
#v(-3pt)
= The first two thresholds
<ch-first>
Write $m gt.eq 1$, $L gt.eq 3 m$, $n = L - 1$, $M = m + 1$. Then #formula("1", $display(R\(S_L^m\)gt.eq 2 L & arrow.l.r.double quad L upright(" odd or ") L lt.eq\(m - 1\)\(m - 2\)\,\
R\(S_L^m\)gt.eq 2 L + 1 & arrow.l.r.double quad n lt.eq j\(M - 2 j\)\,#h(2em) j = ceil.l\(M + 2\)\/4 ceil.r .)$) Thus the number agrees with the star Ramsey number exactly when the first test fails for even $L$, or the second test fails for odd $L$. In particular, the odd threshold is $L tilde.op m^2\/8$. The earlier sufficient condition uses $L tilde.op m^2\/2$. The second test also decides between $2 L$ and a larger value for even $L$ where the first test holds.

== Excess two
<ch-first-excess-two>
We use #link(<ch-groups>)[the full groups] at $z = 2$. If either avoidance or $n lt.eq j\(M - 2 j\)$ holds, then $4 z n lt.eq M^2 - z^2$ and consequently $m gt.eq 22$ as there. Here $s_0 = 2 j$ is even, so the construction works all the way up to $n = j\(M - 2 j\)$.

Conversely assume avoidance with $n > j\(M - 2 j\)$. Since $t_0 = M - 2 j$ differs from $D$ by at most one, necessarily $t_0 = D - 1$ and #formula("", $display(D\(M - D\)- 2 n lt.eq M - 2 D + 1 - 2 lt.eq 2 .)$) By strictness in #link(<ch-cut-the-quadratic-bound>)[the bound (5)] and the loss for a negative deficit, we have $a = 0\,b = 2$ up to symmetry, with maximum crossing degree from $A$ equal to $t = D$. Consequently $s = M - D = 2 j - 1$ is odd, $t gt.eq 10$ and $G lt.eq 2$. Use the #link(<ch-defect-components-of-the-rows>)[component partition]. Every component has size at most two. There must be a singleton, and every singleton costs at least one unit of defect. Thus there is exactly one. Its row is incident to at least $t - G gt.eq 8$ columns. At most $3 G lt.eq 6$ columns are exceptional, so an ordinary column contains the singleton and is a union of components of total size two. That requires another singleton, a contradiction.

== The first excess for even degree
<ch-first-the-first-excess-for-even-degree>
Two blue cliques of size $L - 1$ with a red cut give the baseline $2 L - 1$. The star alone gives $2 L$ for odd $L$ using cyclic distances $1$ to $\(L - 1\)\/2$ on $2 L - 1$ vertices in one color. For even $L$, the star has number $2 L - 1$ since a regular graph of degree $L - 1$ on $2 L - 1$ vertices is impossible.

Let $L$ be even with $L lt.eq\(m - 1\)\(m - 2\)$. Take the smallest positive integer $p$ with $p\(p - 1\)gt.eq L - 1$. We have $p lt.eq m - 1$ and $p\(p - 1\)lt.eq 2\(L - 1\)$ by minimality and $L gt.eq 3 m$. Take two blue cliques $X\,Y$ of sizes $L - p\,L - 1$ and a red clique $S$ of order $p$. Color $X\,Y$ pairs red, $X\,S$ pairs blue, and from each vertex of $S$ take $p - 1$ blue neighbors from a cyclic list of $Y$, starting immediately after the preceding interval. Complete in red.

Only a vertex of $Y$ with two blue neighbors in $S$ can be a center, in blue. It must use its whole blue neighborhood. At most two long roots lie in $S$ and all the other long roots must use distinct terminal positions among the $p - 2$ unused vertices of $S$, impossible.

== Forcing the first excess to vanish
<ch-first-forcing-the-first-excess-to-vanish>
Suppose $L$ is even with $L gt.eq\(m - 1\)\(m - 2\)+ 2$ and we have an avoiding coloring on $2 L - 1$ vertices. We first justify #link(<ch-cut-finding-the-sides>)[the partition argument] up to the red degree cap, for $z = 1$. Parity guarantees a vertex of degree at least $L$ in some color. The argument excluding a degree of at least $L + m$ works as written if $L gt.eq 3 m + 1$. At $L = 3 m$ it is short by one position only when the maximal matching has exactly $m - 1$ edges. Here $m gt.eq 2$ by parity. There must be a red edge from a surviving blue neighbor to a matching endpoint, since otherwise one matching edge could be replaced by two using distinct surviving neighbors. Use that red edge as one short arm with its center at the surviving vertex. The remaining positions now suffice.

The two sets $X\,Y$ with complete red cut after deleting a cover of size $p lt.eq m - 1$ have sizes at least $m + 1$, except possibly one of size $m$ when $L = 3 m$. In that case the other has size at least $2 L - 1 -\(m - 1\)- m = L + m$, contrary to the degree bound. Thus the red cap follows as before. In particular the blue minimum degree is $L - 1$.

Write $\|X\|= L - a$, $\|Y\|= L - b$, so $a + b = p + 1$, $1 lt.eq a\,b lt.eq p$. We have $p gt.eq 2$ since $p = 1$ would force the unique cover vertex to be adjacent in blue to both sets in full. Any cover vertex $v$ of blue degree at least $L$ sees at most #formula("", $display(H = cases(delim: "{", m - 1 & p lt.eq m - 2\,, m - 2 & p = m - 1))$) blue neighbors in one set. The bound $m - 1$ follows by the two internal matchings of CUT, since $L - 2 + 2 z - 2 p gt.eq m$. If $p = m - 1$ and $v$ sees exactly $p$ in $Y$, take all these as long roots, completing their arms inside $Y$ since the internal blue minimum degree there is at least $L - 1 - p$. Fill the remaining $L - p$ root positions from $X$ and the cover. Any unused vertex of $X$ could supply the final terminal as it misses at most $p - a$ internal blue neighbors and there are at least $L - p -\(p - 1\)> p - a$ roots in $X$. If there is none unused, $a = p$, all roots outside $Y$ are in $X$ and all vertices of $X$ see the whole cover in blue. Use a cover vertex other than $v$ as the last terminal. This proves the claim in both orientations.

At most $a - 1$ cover vertices see at most $H$ blue neighbors in $Y$. Otherwise, since $p - a = b - 1$, each vertex of $Y$ needs a blue edge from the indicated $a$ vertices. But then $L - b lt.eq a H$ and $b + a H lt.eq 1 + p H lt.eq 1 +\(m - 1\)\(m - 2\)$. Similarly at most $b - 1$ cover vertices see at most $H$ in $X$. Count blue edges from the cover, using $H + 1 gt.eq p$. #formula("", $display(a\(L - a\)+ b\(L - b\)lt.eq p\(L - 1\)+\(a - 1\)\(H + 1 - a\)+\(b - 1\)\(H + 1 - b\).)$) Indeed the baseline contribution per vertex is at most $L - 1$ unless its blue degree is higher, in which case it contributes at most $L - a + H$ or $L - b + H$. Simplifying gives $L lt.eq\(p - 1\)\(H + 1\)+ 1 lt.eq\(m - 1\)\(m - 2\)+ 1$, the contradiction.

#pagebreak(weak:true)
#small(tint:ocean)[05 #h(6pt) / #h(6pt) DEFECT]
#v(-3pt)
= What a small numerical gap forces
<ch-defect>
Use #link(<ch-cut>)[the two sides] with $a = 0\,b = z$. Call the vertices of $A$ the rows and those of $B$ the columns. The blue crossing graph has $n$ columns of degree at least $z$ and maximum row degree $t lt.eq D = floor.l\(M - z\)\/2 floor.r$. Write #formula("", $display(s = M - t\,quad p = M - z - 2 t\,quad G = t s - z n gt.eq 0 .)$) Here $s\,p$ refer to the actual $t$. We suppose #formula("1", $display(t > 2 z\,#h(2em) G < t\/4 .)$) For an active row $i$, meaning one with positive degree, write $N_i$ for its set of columns and $delta_i = t -\|N_i\|$. An inactive row has no internal red neighbors by the degree bound.

== The number of active rows
<ch-defect-the-number-of-active-rows>
There are exactly $s$ active rows. Consequently #formula("2", $display(sum_i delta_i + sum_c\(deg\(c\)- z\)= G\,)$) where $i$ runs over active rows and $c$ over columns, and only crossing edges count for the column degrees.

To prove this take a row $v$ of degree $t$. Delete its internal red neighbors and take a minimum vertex cover of the remaining crossing graph outside $N_v$, as in #link(<ch-cut-the-local-test>)[the local test]. Including the internal red neighbors, the total cover size is at most $t + p = s - z$. Every covered column serves at most $z$ units of demand and every covered row at most $t$. The total to be served is $z\(n - t\)= t\(s - z\)- G$. By (1) there are exactly $s - z$ active rows in the cover and no columns. Write $C_v$ for the selected rows. Then #formula("3", $display(sum_(i in C_v)\(delta_i +\|N_i inter N_v\|\)lt.eq G .)$) As $s - z gt.eq t$, we can choose a full row $w$ in $C_v$ with $N_w$ disjoint from $N_v$.

Write the number of active rows as $s + e$, where $e gt.eq 0$ by the column count and $G < t$. Outside $C_v$ there are $z + e$ active rows supported entirely on $N_v$, and likewise for $w$. These two sets of rows are disjoint. Thus the column excess on $N_v union N_w$ is at least $2 e t - sum_i delta_i$. Its total over all columns is $e t + G - sum_i delta_i$, so $e = 0$. This proves (2).

== Components of the rows
<ch-defect-components-of-the-rows>
The active rows admit a partition into sets of size $a lt.eq z$ with the following properties.

+ Every row in such a set has $delta_i gt.eq z - a$.
+ All rows in one set share at least $t - G$ columns.
+ Except for at most $\(z + 1\)G$ columns, column neighborhoods are unions of these sets with total size exactly $z$.

For any active row $i$ take the same cover as before. With $C_i$ the chosen rows, including the internal red neighbors, and $q_i$ chosen columns, the local test gives #formula("", $display(\|C_i\|+ q_i lt.eq\(t - delta_i\)+ p + 2 delta_i = s - z + delta_i .)$) The demand $z\(n -\|N_i\|\)$ gives $q_i\(t - z\)lt.eq G + delta_i\(t - z\)$, so $q_i lt.eq delta_i$. Join $i$ to each active row $j$ outside $C_i$, ignoring loops. The resulting undirected graph has the desired sets as components. In fact the component at $i$ has order at least $z - delta_i + q_i$. For each new edge we have #formula("", $display(\|N_j\\N_i\|lt.eq q_i lt.eq delta_i\,#h(2em)\|N_i\\N_j\|lt.eq delta_j .)$) Starting with a row and taking a spanning tree of its component, each newly reached row removes from the common intersection at most its own defect. This proves the second assertion by (2). A component with more than $z$ rows would therefore give column excess at least $t - G > G$, impossible. For the third assertion, any column separating a component belongs to a symmetric difference on a spanning tree edge. These sizes sum to at most $\(z - 1\)G$ over the forest, since each defect is counted at most $z - 1$ times. At most $G$ other columns have degree greater than $z$.

== Identical groups
<ch-defect-identical-groups>
All but $3 z G$ active rows split into clean groups of $z$ identical full rows, each supported on $t$ columns disjoint from every row outside the group. Indeed at most $G$ components contain a defective row. In any other component there are $z$ identical full rows. Exclude such a component if any of its columns has excess degree. For a column of excess $e > 0$ the number of such components through it is at most $1 + e\/z lt.eq 2 e$, so at most $2 G$ more need be excluded.

Each clean group is internally blue. Each clean row sees exactly $p$ active rows outside its group in blue. Indeed for a full row, the cover giving (3) must use all $t$ internal red neighbors and exactly $p$ further rows. Every row outside the clean group meets the complement of its columns. This accounts for all $s - z$ covered rows, proving both statements.

#pagebreak(weak:true)
#small(tint:ocean)[06 #h(6pt) / #h(6pt) PERIOD]
#v(-3pt)
= An eventual law at every fixed excess
<ch-period>
Fix $z gt.eq 2$. Let $S_L^m$ be the star with $L$ arms, $m$ of them extended once. Put $n = L - 1$ and $M = m + 1$.

== Theorem
<ch-period-theorem>
There is an effectively computable periodic function $c_z\(M\)$ on integers, taking values in $\[0\,9 z^2\]$, such that for every sufficiently large $m$ and every $L gt.eq 3 m$, #formula("1", $display(R\(S_L^m\)gt.eq 2 L - 1 + z quad arrow.l.r.double quad 4 z n lt.eq M^2 - c_z\(M\).)$) There is also a uniform decision algorithm on $L gt.eq 3 m$ with running time $f\(z\)$ times a polynomial in the bit lengths of $m\,L$. The function $f$ is computable. The proof gives no practical bound on it for large $z$.

== Reduction to one side
<ch-period-reduction-to-one-side>
Use #link(<ch-groups>)[the full groups] and their parameters $D\,j\,s_0 = j z\,t_0 = M - s_0$. It suffices to take $M gt.eq 11 z$. Above $D\(M - D\)\/z$ the decision is negative. Below $j t_0$ it is positive. Thus we need only consider #formula("", $display(j t_0 lt.eq n lt.eq D\(M - D\)\/z .)$) We may assume $M gt.eq 1000 z^2$. For the smaller $M$ in the undecided interval, the upper bound on $n$ leaves only boundedly many vertices in terms of $z$, so one may enumerate all colorings and test all injections.

In the indicated interval $n gt.eq M^2\/\(5 z\)gt.eq 8 m$ and $D\(M - D\)- z n lt.eq 2 z\(z - 1\)$. By #link(<ch-cut-the-quadratic-bound>)[the slack estimates] only $a = 0\,b = z$ up to symmetry is possible, since $z n\/\(2 m\)$ and $n\/2$ both exceed this allowance. The maximum crossing degree $t$ in $A$ is in $\[t_0\,D\]$ by (7) there and strict increase of $r\(M - r\)$ for $r lt.eq D$. In particular #formula("", $display(s = M - t\,quad p = M - z - 2 t in\[0\,2 z - 1\]\,quad G = t s - z n in\[0\,2 z\(z - 1\)\]\,quad t > 4 G + 2 z .)$) The #link(<ch-defect>)[small gap structure] applies.

There are $s$ active rows, with at most $3 z G$ exceptional ones. In the blue crossing graph every column has degree at least $z$. By the defect identity no degree exceeds $z + G < t$. We can use blue throughout $B$. Indeed with those column degrees the red cap holds, and a center in $B$ satisfies $2 d + mu lt.eq 2 d + s - d lt.eq M$ since all crossing pairs touch active rows. Likewise any inactive row satisfies the local test since $s lt.eq M - z$. Only the active rows remain.

== The finite data
<ch-period-the-finite-data>
Guess the number $e lt.eq 3 z G$ of exceptional rows, their defects $delta_i gt.eq 0$ with sum at most $G$, the coloring among them and a number $k_i$ of external blue links from each to clean rows. Require $s - e$ to be a nonnegative multiple of $z$. The clean rows are partitioned into groups of $z$ with disjoint sets of $t$ identical columns per group. Those columns have no other neighbors. Write #formula("", $display(n_(*) = n -\(s - e\)t\/z =\(e t - G\)\/z .)$) The $n_(*)$ remaining columns use only the $e$ exceptional rows. We describe the checks for all the data, including these column neighborhoods. They are necessary and suffice.

+ For each exceptional row require its number of red neighbors among all active rows to be at most $t - delta_i$. The clean rows all have exactly $p$ blue links outside their own groups. The test for realizing the blue links is given below.
+ For each exceptional row $i$ require $k_i lt.eq p + 2 delta_i$. Choose a set $Z_i$ of the exceptional rows other than $i$ and a set $Q_i$ of exceptional columns with #formula("", $display(k_i +\|Z_i\|+\|Q_i\|lt.eq p + 2 delta_i .)$) A column with neighborhood $F$ not containing $i$ and outside $Q_i$ must have no member of $F - Z_i$ blue-adjacent to $i$ internally. Every column, including each named one below, must have at least $z$ neighbors. Require row $i$ to appear exactly $t - delta_i$ times in the exceptional column list.
+ There are only $2^e$ possible neighborhoods. Name all columns in the union of the $Q_i$, at most $e p + 2 G$ of them, allowing a name to serve several sets. Choose the neighborhoods for those columns explicitly. For all others use nonnegative integer counts for permitted neighborhoods. Require the total, including the named ones, to equal $n_(*)$. All the column conditions are then finite choices and linear equations and inequalities.

The second test uses #link(<ch-cut-the-local-test>)[the local matching criterion]. In the residual cut for $i$, the clean neighbors can all be matched since $t gt.eq z$ and their groups have disjoint columns. The contribution from them is exactly $k_i$, independent of the exceptional graph. The remaining residual matching has size at most $p + 2 delta_i - k_i$ exactly under the cover test by Kőnig\'s theorem. At a clean row, the other rows of its group have no edges left outside the reserved neighborhood, and at most $p$ external blue neighbors can contribute. Conversely, given passing data, color inactive incident internal pairs blue, all pairs of $B$ blue, the groups blue internally and complete the chosen links and columns as specified. Unchosen links are red, as are all crossing pairs outside the column lists. The red degree cap holds by the row test and the column minima. The column excess sums to $G - sum_i delta_i$, so each column degree is at most $z + G$ as used above. The local test thus precludes any blue center.

== Realizing the links
<ch-period-realizing-the-links>
There are at most $K = e p + 2 G$ required links from exceptional to clean rows. Enumerate the groups touched by these links, at most $min\(K\,\(s - e\)\/z\)$, the distinct pairs realizing them and their incidences. All untouched groups are interchangeable. Require the remaining prescribed degrees $d_i$ for the clean rows to be nonnegative, where $d_i$ is $p$ minus the already specified incident links. We need a simple graph on those rows avoiding edges inside any group. Write $F = sum_i d_i$, including $p$ for every row of every untouched group.

Require $F$ even. If $p = 0$ the check is finished. When $F lt.eq 4 p\(z + p\)$ there are at most $F$ rows of positive remaining degree. Enumerate their graphs, using that the number of untouched rows is at most $F\/p$. When $F > 4 p\(z + p\)$ parity suffices. Order the $F$ half-edges in consecutive blocks by vertex and pair opposite positions, obtaining a loopless multigraph since $p < F\/2$. For a forbidden edge or a duplicate $u v$, the groups of $u\,v$ and their neighbors contain at most $2\(z + p\)$ vertices, incident with fewer than $F\/2$ edges. Choose $x y$ outside this set and replace $u v\,x y$ by $u x\,v y$. These are legal new simple edges. This reduces the number of forbidden edges plus excess multiplicities and proves existence.

== Periodic correction
<ch-period-periodic-correction>
For fixed $z$ only finitely many values of #formula("", $display(h = M - 2 t\,#h(2em) G = t s - z n)$) need be considered in the undecided interval. Here $z lt.eq h < 3 z$ and $0 lt.eq G lt.eq 2 z\(z - 1\)$. The offset $c = M^2 - 4 z n = h^2 + 4 G$ is at most $9 z^2$ since $n gt.eq j t_0$. Fix this offset, $h\,G$ and $M$ modulo $4 z$. Then $t\,s$ are affine in $M$ and $n_(*) =\(e t - G\)\/z$ is affine as well. Conditions on $n$ to be in the undecided interval and integral are constant in this residue class, since $M - 2 t_0$ and $M - 2 D$ are constant there. The finite data therefore leave only a finite disjunction of systems of linear inequalities and congruences in integer variables with parameter $M$.

For clarity, these give effective eventual periodicity by elementary elimination. To remove one integer variable, split it and the remaining variables into residue classes modulo a common multiple of all moduli, clearing congruences. Each inequality involving the variable gives a rational affine lower or upper bound on its new quotient. Split the remaining variables further modulo common denominators so the ceilings and floors are affine on each class. Existence of the quotient says just that every lower bound is at most every upper bound, with the empty comparison allowed. Continue until just the parameter remains. Linear tests in a single parameter are eventually constant on each remaining residue class. The whole elimination cost and the resulting coefficients are bounded in terms of $z$. Evaluation thus has the claimed bit complexity.

Finally there are no holes in the admissible interval for large $M$. For fixed $z$ we have unboundedly many clean groups as $M$ grows. To reduce $n$ by one, merge two columns from distinct clean groups, taking the union of their disjoint neighborhoods, and remove one inactive row. All row degrees remain fixed. No residual matching at a row can increase since a matching can be lifted by choosing preimages, and a column whose image is reserved is never used. The merged column has degree $2 z lt.eq t$ so still cannot give a blue center. The red degree conditions and inactive row test persist. A bounded number of these operations suffices to reach below the undecided interval. All smaller allowed $n$ work by #link(<ch-groups>)[the full groups].

Select the smallest feasible offset on each eventual residue class, including the offset of $n = j t_0 - 1$ as a fallback. The latter is $\(M - 2 t_0\)^2 + 4 z lt.eq\(3 z - 1\)^2 + 4 z lt.eq 9 z^2$. This gives exactly (1). $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[07 #h(6pt) / #h(6pt) THREE]
#v(-3pt)
= Evaluating the third threshold
<ch-three>
Here is an explicit instance of #link(<ch-period>)[the periodic law]. There are exceptional rows even at excess three.

== The formula
<ch-three-the-formula>
Assume $L gt.eq 3 m$, $M = m + 1 gt.eq 150$, $n = L - 1$ and put #formula("", $display(j = ceil.l\(M + 3\)\/6 ceil.r\,quad s_0 = 3 j\,quad t_0 = M - 3 j\,quad p_0 = 6 j - M - 3\,quad n_0 = j t_0 .)$) Then $R\(S_L^m\)gt.eq 2 L + 2$ if and only if #formula("1", $display(n lt.eq cases(delim: "{", n_0 + 1\, & M equiv 4 med\(mod med 6\)\,, n_0 - upright(bold(1))_(s_0 p_0 upright(" odd"))\, & upright("otherwise") .))$) The second line is the #link(<ch-groups>)[full-group construction].

== Excluding other cases
<ch-three-excluding-other-cases>
It suffices to test avoidance with $n gt.eq n_0$. Here $n_0 gt.eq M^2\/15$ since $\(M - 2 t_0\)^2 < 81$. In particular $n gt.eq 8 m$ and $3 n\/\(2 m\)> 12$. The upper slack at $D = floor.l\(M - 3\)\/2 floor.r$ is at most 12 by #link(<ch-groups-width-of-the-undecided-interval>)[the gap bound]. Hence the #link(<ch-cut-the-quadratic-bound>)[two-side count] forces $a = 0\,b = 3$ up to symmetry with $t_0 lt.eq t lt.eq D$ the maximum degree on the row side. We have $t gt.eq 72$ for $M = 150$ and $t gt.eq\(M - 8\)\/2 gt.eq 71$ throughout. Write $s = M - t$, $G = t s - 3 n$, $p = M - 3 - 2 t$. Use the #link(<ch-defect-components-of-the-rows>)[component partition] since $G lt.eq 12$.

If $G lt.eq 7$, then $3 divides s$. Indeed there are at most three components smaller than three, since each costs at least two in row defects. Each row meets more than $t\/2$ columns which are unions of components of total size three, since $t - G - 4 G > t\/2$. In such columns a two-row component must be paired with a singleton. Two two-row components cannot use the same lone singleton, nor can two singletons use the same lone pair, since they would need more than $t$ incidences at a row. Thus small components are either one pair and one singleton, or three singletons, or absent.

At $t = t_0$ only $n = n_0$ is possible, giving $G = 0$. All rows then occur in full triples with $p_0$ exterior blue links per row, so $s_0 p_0$ must be even. At $t = t_0 + i$ for $i = 1\,2$ we have $3 divides.not s$ and #formula("", $display(G = i\(3 + p_0 - i\)- 3\(n - n_0\).)$) When $i = 1$ this is at most seven. When $i = 2$ we must have $p_0 = 4$ or $5$. With $p_0 = 4$ and $n > n_0$ it is at most seven. With $p_0 = 5$ and $n > n_0 + 1$ it is at most six. Finally $p_0 = 5$ is precisely $M equiv 4 med\(mod med 6\)$. These exclusions give the upper bound of (1).

== Four exceptional rows
<ch-three-four-exceptional-rows>
Suppose $M = 2 D + 4$ with $3 divides D$. At $n = n_0 + 1$ we have #formula("", $display(n =\(D^2 + 4 D\)\/3 - 3\,#h(2em) s = D + 4\,quad p = 1 .)$) Use sides $n + 3\,n$ as in #link(<ch-period-reduction-to-one-side>)[the one-sided test]. Of the $D + 4$ active rows, put $D$ in triples on disjoint sets of $D$ columns. All pairs within a triple are blue. The four exceptional rows are internally blue and use only the remaining $4 D\/3 - 3$ columns.

For $D$ even use one column of degree four and the others of degree three, omitting each row $D\/3 - 1$ times. Thus each row has defect two. For $D$ odd use all triples, omitting the first row $D\/3$ times and each other one $D\/3 - 1$ times, so the defects are $3\,2\,2\,2$. Give each exceptional row as many blue links to ordinary triples as its defect, choosing all $8$ or $9$ endpoints distinct. Pair the remaining even number of ordinary rows between different triples by linking opposite halves in a list consecutive by triple. The half-length exceeds three, so the pairs are permitted. Complete as in the one-sided test.

A row of defect $delta$ among the four has internal red degree $D - delta$ and residual matching size at most $3 + delta lt.eq 1 + 2 delta$. Ordinary rows have one link and satisfy the test as usual. Thus the construction works. If $n = n_0$ is also needed, merge one column from each of two different ordinary triples into one, and delete an inactive row, as in #link(<ch-period-periodic-correction>)[the periodicity proof]. This finishes (1).

#pagebreak(weak:true)
#small(tint:ocean)[08 #h(6pt) / #h(6pt) EXTEND]
#v(-3pt)
= The full unbalanced range
<ch-extend>
Let $1 lt.eq m lt.eq L$, $n = L - 1$, $M = m + 1$, $z gt.eq 1$. Here we assume #formula("", $display(L gt.eq 2 m + 1\,#h(2em) L + z gt.eq 2 m + 3 .)$) At $z = 1$ require $L$ even. We consider an avoiding coloring on $N = 2 n + z$ vertices. This strengthens the partition and quadratic bound in #link(<ch-cut>)[CUT]. The key is that even after reserving an arbitrary list of $L$ roots we can recognize both sides of the original partition.

== The degree cap
<ch-extend-the-degree-cap>
First neither color has a vertex of degree at least $L + m$. If $v$ does in blue, take a #strong[maximum] matching among the blue edges outside $v$ touching its neighborhood. A matching of size $m$ would give a copy as in #link(<ch-cut-finding-the-sides>)[CUT]. Otherwise write $r < m$ for its size. At least $L - m + 2 gt.eq m + 3$ blue neighbors remain unmatched. Call them $W$. They see all other unmatched vertices outside $v$ in red. From each matching edge restore one endpoint with at most one blue neighbor in $W$. Such an endpoint exists or we could augment by two edges in place of one. Now take as red center a vertex of $W$ with no blue edge to the $r$ restored endpoints. Use $m$ other members of $W$ for terminals. There are at least $L$ other positions since $N - 1 - r gt.eq L + m + 1$. All are red neighbors of the center. Each terminal has at most $r$ forbidden positions for its root, so the arms fit greedily.

Some vertex $v$ has degree at least $L$ in one color, say blue, by averaging or, at $z = 1$, by parity. Write its degree as $L + s$ with $0 lt.eq s lt.eq m - 1$. Let $U\,V$ be its blue neighbors and nonneighbors outside $v$. The blue cut from $U$ to $V$ has a maximum matching of size $r < m$, since $m$ edges give a copy. Delete a cover $S$ of size $r$ by Kőnig\'s theorem. Write $X = { v } union\(U - S\)$ and $Y = V - S$. Their cut is red.

We claim $\|X\|\,\|Y\|gt.eq m + 1$. Only $Y$ needs proof. We have $\|V\|= L + z - 3 - s gt.eq 2 m - s$, hence $\|Y\|gt.eq 2$. If $\|Y\|lt.eq m$, put $q = m - r lt.eq s$ and $j = m + 1 -\|Y\|lt.eq s + r - m + 1$. The unmatched members of $U$ lie in $X$ since every cover vertex meets a matching edge. There is no blue matching of size $q$ among them. Together with the original $r$ edges it would consume $m + q lt.eq m + s$ positions in $U$, allowing the short arms as well. Deleting the endpoints of a maximal matching there gives a red clique of size at least #formula("", $display(L + s - r - 2\(q - 1\)gt.eq s + r + 3 gt.eq 2 j .)$) Use a vertex of $Y$ as red center, the other $m - j$ vertices of $Y$ as terminals and $j$ edges inside the clique for the remaining long arms. There is room for all $L$ roots in $X$ since $\|X\|gt.eq L + j$. This proves the claim.

No vertex of $X union Y$ has red degree at least $L$. Take as many roots as possible opposite to such a center as in CUT. At least $m$ are opposite and at least $m$ positions remain at home since $\|X\|+\|Y\|- 1 - L gt.eq m$. Thus $\|X\|\,\|Y\|lt.eq n$. For a center in $S$ take any $L$ red neighbors if possible. There are at least $L - r$ chosen and at least $N - L - r$ unchosen positions in $X union Y$. Both counts are at least $m$. In the complete cut the maximum number of disjoint chosen--unchosen pairs is the minimum of the two counts and $\|X\|\,\|Y\|$, by summing the two directional minima. This gives a red copy as well. Consequently #formula("", $display(Delta_R lt.eq n\,#h(2em) delta_B gt.eq n + z - 1 .)$)

== Comparing separations
<ch-extend-comparing-separations>
A separation is a pair of disjoint nonempty sets with no blue edge between them. Its order is the number of omitted vertices. Fix one of minimum order $p lt.eq m - 1$, calling its sides $X\,Y$ again and its omitted set $S$. In any separation of order $q lt.eq m$ each side has size between $n + z - q$ and $n$, by the two degree bounds. In particular $p gt.eq z$.

For any other such separation $D\,E$ of order $q lt.eq m$, after possibly reversing it, #formula("8", $display(\|X inter D\|\,med\|Y inter E\|gt.eq n + z - q > n\/2 .)$) Indeed in the two-by-two array of intersections no row or column is empty since every side has size greater than $m$. Orient to make the two indicated corners nonempty. Write $T$ for the omitted set of the second separation. The external blue neighborhood of $X inter D$ lies in $\(X inter T\)union\(S inter D\)union\(S inter T\)$, and similarly for $Y inter E$. The two bounds sum to $p + q$. Both neighborhoods have size at least $p$ by minimality, since the opposite corner survives. Each therefore has size at most $q$. Minimum degree proves (8).

For #strong[each] vertex $w$ of blue degree at least $L$, repeat the neighborhood cut above, deleting a cover of size at most $m - 1$ and adjoining $w$ to its surviving neighbors. The other side survives by the degree cap $L + m - 1$. By (8), $w$ has at least $n + z - m > n\/2$ blue neighbors in one fixed side, say $X$. It has at most $m - 1$ in $Y$. Indeed every $y in Y$ sees at least $n + z - 1 - p > n\/2$ vertices of $Y$ in blue, so no such $y$ can survive with $w$ opposite the large corner in $Y$. This also proves uniqueness of the side selected by $w$.

For $z gt.eq 2$ every vertex selects a side. Let $A\,B$ be the resulting partition, with $X subset.eq A\,Y subset.eq B$. In #strong[every] separation of order at most $m$, oriented as in (8), we have $D subset.eq A\,E subset.eq B$. A surviving vertex on the wrong side would see more than $n\/2$ blue neighbors in a fixed side containing an opposite corner larger than $n\/2$, impossible. In particular the neighborhood separation of each vertex gives blue crossing degree at most $m - 1$. The crossing graph has a cover of size at most $m - 1$ from $S$.

== The local test with arbitrary roots
<ch-extend-the-local-test-with-arbitrary-roots>
For $z gt.eq 2$ we have the exact #link(<ch-cut-the-local-test>)[test (1)] on these sides, including negative deficits. Use its notation. The argument counting vertices away holds without any extra hypotheses and will also be used for constructions.

Conversely suppose $2 d + mu_v > M - b$ for $v in A$. Take all $d$ blue neighbors in $B$ as roots, and $L - d$ blue neighbors at home including the home endpoints of $p_0 = max\(0\,m - d - h\)$ edges of the residual matching, where $h = d + b - 2 gt.eq z - 2$ is the number of unused home positions. This is possible since $mu_v gt.eq p_0$, $L - d gt.eq m + 2$, and the blue degree is at least $L$.

No matching of size $m$ joins the roots to the unused vertices in blue. Delete a cover of size at most $m - 1$ between these sets, #strong[also omitting $v$]. Both sets survive since the unused count is $N - 1 - L gt.eq m$. This is a separation of order at most $m$. A home root survives, so (8) and the side selection imply all surviving roots are at home and all surviving unused vertices away. The cover must include the $d$ away roots and the $h$ unused home vertices, besides hitting all $p_0$ disjoint edges from home roots to unused away vertices. Its size is at least $d + h + p_0 gt.eq m$, the contradiction.

== Paying for the smaller sets
<ch-extend-paying-for-the-smaller-sets>
Suppose $z gt.eq 2$. We prove the same bound as CUT, #formula("9", $display(z n lt.eq D\(M - D\)lt.eq\(M^2 - z^2\)\/4\,#h(2em) D = floor.l\(M - z\)\/2 floor.r .)$) With $a\,b > 0$ we get $z n + 2 a b lt.eq D\(M - D\)$, strictly when $z = 2$. If $a = - h lt.eq 0$ and $b = z + h$, we get $z n + h n\/2 lt.eq D\(M - D\)$.

As in CUT replace the cover of the crossing graph by a minimum one $I\,J$ of sizes $x\,y$ and put $X = A - I$, $Y = B - J$, reusing the letters for the ordinary sets. For positive $a\,b$, the counts #link(<ch-cut-two-counts-on-the-ordinary-sets>)[\(2) and (3)] still apply. Indeed $\|Y\|= n + a - y gt.eq m + 1 + a + x > 2 x$, so $t > 2 b$, and likewise $t' > 2 a$. With $P_0 = t + a gt.eq Q_0 = t' + b$ after switching if necessary, $U_0 = a\|X\|\/t'$, $V_0 = b\|Y\|\/t$ and $H = M - P_0 - U_0 - V_0$, the identical count leading to #link(<ch-cut-the-quadratic-bound>)[\(5)] gives $H gt.eq 0$, $x lt.eq M - Q_0 - U_0$ and #formula("10", $display(z n + 2 a b lt.eq P_0\(M - P_0\)-\(P_0 - Q_0\)\(U_0 - a\)-\(P_0 - z\)H .)$) This time $P_0$ might exceed $D$. But $t' lt.eq m\/2$ by the local test, so #formula("", $display(\|X\|gt.eq n + b - M + Q_0 + U_0 gt.eq 3 t' + 1 + U_0 .)$) Write $rho = a\/t' < 1\/2$ and take $ell$ as in (3). Then #formula("", $display(H gt.eq c - U_0 gt.eq\(1 - rho\)ell\,#h(2em) M - b - 2 t gt.eq U_0 - rho ell\,#h(2em) U_0 - 3 a gt.eq\(1 + U_0\)rho .)$) If $P_0 > D$, we have #formula("", $display(2 lt.eq 2\(P_0 - D\)lt.eq 1 -\(U_0 - 3 a\)+ rho ell .)$) For $rho lt.eq 1\/3$ this gives $rho ell gt.eq 1$, hence $2\(P_0 - D\)lt.eq 2 rho ell lt.eq H$. For $rho > 1\/3$, we have $\(1 + U_0\)rho > 1$ since $U_0 > 3 a$, and again $2\(P_0 - D\)lt.eq H$. Now $P_0 - z = t - b > b$ and $P_0 - z gt.eq t' - a > a$. Thus #formula("", $display(\(P_0 - z\)H > z\(P_0 - D\)gt.eq P_0\(M - P_0\)- D\(M - D\)\,)$) proving strictness in this case.

For $P_0 lt.eq D$ the result follows directly from (10). Equality in the strengthened bound requires $P_0 = Q_0 = D$ and $H = 0$, so $ell = 0$ in both orientations. Hence $U_0 lt.eq M - b - 2 t lt.eq 3 a + 1$ and $V_0 lt.eq 3 b + 1$. For $z = 2$ this gives $M - D lt.eq 8$. But (9) at $n gt.eq 2 m$ implies $16 m lt.eq M^2 - 4$, hence $m gt.eq 15$ and $M - D gt.eq 9$.

If $a = - h lt.eq 0$, use the maximum full crossing degree $d$ on $A$ as in #link(<ch-cut-the-quadratic-bound>)[\(7)]. Here $b lt.eq x lt.eq m - 1$ since $Y$ is nonempty, and $d > b$ since $\|Y\|= n - h - y gt.eq m + 1 - h + x > x$. Each covered column can therefore still discharge at most $d$ units of demand. Thus $z n lt.eq d\(M - d\)- h\(n - d - b\)$. As $2 d lt.eq M - b$ we have $d + b lt.eq m lt.eq n\/2$, as required.

== Odd and even orders
<ch-extend-odd-and-even-orders>
For $z = 1$, $L$ even, the proof of the first excess in #link(<ch-first-forcing-the-first-excess-to-vanish>)[FIRST] now works for $L gt.eq 2 m + 2$. Use the minimum separation above, with $\|X\|= L - a$, $\|Y\|= L - b$, $a + b = p + 1$ as there. We have $p gt.eq 2$ since $p = 1$ would give blue degree $2 L - 2$ at the omitted vertex. A high omitted vertex $v$, meaning blue degree at least $L$, sees at most $m - 1$ neighbors in one side by (8). We give the extra saving when $p = m - 1$.

If $v$ sees exactly $p$ blue neighbors in $Y$, take all of them for long roots and then take $L - p$ further roots from $X$ and $S$, favoring $X$. The number $r_X$ taken in $X$ is at least $n + 1 - m = L - m gt.eq m + 2$, by the side selection. If some vertex of $X$ is unused it can extend an $X$ root, as it misses at most $p - a$ blue neighbors internally. Otherwise $a = p$, the remaining roots are exactly $X$ and every vertex of $X$ is blue to the whole cover. Use any member of $S - { v }$ for this last terminal. Each $Y$ root has at least $r_X - 1$ unused blue neighbors before this last terminal is excluded, by minimum degree $L - 1$ and the red cut to $X$. Hence all $p$ can be extended greedily. This proves the bound $H$ of FIRST. The final edge count there uses no further size assumption. In the construction for $L lt.eq\(m - 1\)\(m - 2\)$, minimality gives $p\(p - 1\)lt.eq 2\(L - 1\)$ for $L gt.eq 2 m + 2$ as well.

For $z gt.eq 2$ under (9) we have $M gt.eq 16$ and $z lt.eq M^2\/\(8 m\)lt.eq M\/7$. The #link(<ch-groups-full-groups>)[construction] needs only $M gt.eq 7 z$ and $n gt.eq 2 m$. Indeed $j gt.eq 4$, $p lt.eq 2 z - 1$, $t_0 gt.eq 2 z$ and $s lt.eq 5 M\/7$, so $s\/n < 1\/2$ and $s t_0\/n + z lt.eq t_0$. When $j$ is odd it is at least five, as needed for the step-two cycle. The hypotheses follow also from $n lt.eq j t_0$.

In particular take $z = 2$. The proof in #link(<ch-first-excess-two>)[FIRST] carries over with $m gt.eq 15$, $t = D gt.eq 7$ and $G lt.eq 2$, using the strict positive-deficit bound above. In #link(<ch-defect>)[DEFECT] the proofs only need $G < t\/2$ and $t > 2 z$, since then $G < t - z$ and $t - G > G$. The spanning forest count there gives at most $z G$ exceptional columns. Thus the singleton is incident to at least $t - G gt.eq 5 > 2 G$ columns and has to meet an ordinary column. This proves both tests of FIRST under the present hypotheses.

#pagebreak(weak:true)
#small(tint:ocean)[09 #h(6pt) / #h(6pt) BELOW]
#v(-3pt)
= Beyond the two-to-one ratio
<ch-below>
Write $M = m + 1$, $n = L - 1$. Here $L gt.eq m + 1$ and #formula("1", $display(N = 2 n + z gt.eq L + 2 m + 1\,#h(2em) z gt.eq 2 .)$) Equivalently $n + z gt.eq 2 M$. The proof also works at $z = 1$ through the red cap and comparison of separations if $L$ is even. The ordinary Burr construction gives $R\(S_L^m\)gt.eq L + 2 m + 1$. Thus (1) starts at the first possible order for testing whether this bound is sharp in the range $L lt.eq 2 m + 1$.

== A separating set
<ch-below-a-separating-set>
Suppose there is an avoiding coloring. A blue separation of order $p$ consists of nonempty disjoint $X\,Y$ with all pairs between them red and $p$ vertices outside them. #strong[Every blue or red separation of order at most $m$ has both sides of size at least $m + 1$.]

Indeed suppose $\|X\|= k lt.eq m$ in a blue separation and put $j = m + 1 - k$. Then $\|Y\|gt.eq L + j$. In $H = V\(K_N\)- X$ consider only the red edges with an endpoint in $Y$. If these contain a matching of size $j$, take any $x in X$ for a red center and one endpoint in $Y$ from each edge for a root. There is room in $Y$ for all $L$ roots even after reserving the other endpoints as terminals. The remaining $k - 1$ terminals go in $X - { x }$. This gives a red copy.

Otherwise let a maximum such matching have size $r lt.eq j - 1$, with $e$ edges meeting $H - Y$. Write $W$ for the uncovered vertices of $H$ and $q = m - r$. Then #formula("", $display(\|W\|gt.eq L + m + j - 2 r gt.eq L + q + 1\,#h(2em)\|W inter Y\|gt.eq L + j - 2 r + e gt.eq q + 2 + e .)$) Each matching edge has an endpoint with at most one neighbor in $W$ in the red graph under consideration. Otherwise we could replace it by two disjoint edges. Restore one such endpoint per edge. In $W inter Y$ take a blue center and $q$ terminals. Choose $L$ further vertices of $W$ as roots, including at least $e + 1$ in $Y$. All roots are blue to the center and to the $q$ terminals by maximality. The restored vertices serve as the other $r$ terminals. For those outside $Y$, at most $e$ of them, take distinct blue roots in $Y$ greedily. Each misses at most one candidate. Those in $Y$ miss at most one candidate among all $L$ roots, so take distinct blue roots for them next. There are still enough roots for the $q$ original terminals. This proves the assertion by contradiction. In particular neither color has degree at least $L + m$. Otherwise restrict to $L + 2 m + 1$ vertices including that singleton and $L + m$ neighbors in one color. These sets give a separation of order $m$ in the opposite color. The preceding matching argument uses only $N gt.eq L + 2 m + 1$ and applies to this restriction.

There cannot be separations of order at most $m$ in opposite colors. In their two-by-two array of intersections each row and column is nonempty, since no side fits inside an omitted set. Two diagonally opposite entries are therefore nonempty. Every edge joining them would have to be both colors.

A vertex of blue degree at least $L$ gives a blue separation of order at most $m - 1$. Between its blue neighbors and the other vertices outside it there is no blue matching of size $m$, as these would be the extended arms. Delete a cover of size at most $m - 1$ by Kőnig and retain the vertex with its neighbors. The other side survives since there were at least $m + 1$ nonneighbors, by the degree bound just proved. Some color has such a vertex by averaging, or by parity at $z = 1$ and $L$ even. Name it blue. A red degree of at least $L$ would similarly give a red separation, impossible. Thus #formula("", $display(Delta_R lt.eq n\,#h(2em) delta_B gt.eq n + z - 1 .)$)

== Reduction to the crossing graph
<ch-below-reduction-to-the-crossing-graph>
Use #link(<ch-extend-comparing-separations>)[comparison of separations]. The proof only needs $n + z - m > n\/2$ and $n + z - m > m$, both immediate from $n + z gt.eq 2 M$ and $z gt.eq 1$. In particular a minimum separation has order at most $m - 1$ and at least $z$.

For $z gt.eq 2$ the crossing graph has maximum degree at most $m - 1$ and a cover of size at most $m - 1$. The #link(<ch-extend-the-local-test-with-arbitrary-roots>)[local test with arbitrary roots] is unchanged with two small observations. First $p_0 lt.eq m - d lt.eq L - d$. Second, among the surviving roots after the cover deletion there must be a home root. The separation has both sides of size greater than $m$ by the lemma, and at most $d < m$ roots are away.

== Quadratic bound
<ch-below-quadratic-bound>
The whole conclusion of #link(<ch-extend-paying-for-the-smaller-sets>)[the refined count] remains valid under (1): #formula("2", $display(z n lt.eq D\(M - D\)lt.eq\(M^2 - z^2\)\/4\,#h(2em) D = floor.l\(M - z\)\/2 floor.r .)$) Here are the changes in detail. For ordinary sets $X\,Y$, with $x + y lt.eq m - 1$ positions in the minimum crossing cover, #formula("", $display(\|Y\|= n + a - y gt.eq M + 2 - b + x\,#h(2em)\|X\|gt.eq M + 2 - a + y .)$) For $a\,b > 0$, each position in $Y$ has crossing degree at least $b$ and each in $X$ at least $a$, so $b lt.eq x\,a lt.eq y$. Initially $\|Y\|> x\,\|X\|> y$ give $t > b\,t' > a$, sufficient for #link(<ch-cut-two-counts-on-the-ordinary-sets>)[\(2) and (3) of CUT]. These give $y lt.eq M - P_0 - V_0 < M - a$ and $x lt.eq M - Q_0 - U_0 < M - b$, so in fact $\|Y\|> 2 x$ and $\|X\|> 2 y$. Now $t > 2 b\,t' > 2 a$ as needed. Also #formula("", $display(\|X\|gt.eq n + b - M + Q_0 + U_0 gt.eq M + b - a + t' + U_0 gt.eq 3 t' + 1 + U_0)$) since $2 t' lt.eq M - a$. Thus the slack argument applies. At $a = - h lt.eq 0$ we still have $d > b$ since $\|Y\|> x$ and $b lt.eq x$. Hence $3 b < M$ from $2 d lt.eq M - b$, and $d + b lt.eq\(M + b\)\/2 lt.eq n\/2$ as $n gt.eq 2 M - z$ and $z lt.eq b$. This completes (2). At $z = 2$ the strictness argument uses $m gt.eq 15$, again true since $n gt.eq 2 M - 2$.

== Consequences
<ch-below-consequences>
Combining (2) with $n gt.eq 2 M - z$ gives #formula("3", $display(z\(8 M - 3 z\)lt.eq M^2\,#h(2em) M gt.eq\(4 + sqrt(13)\)z .)$) For $m < L lt.eq 2 m + 1$ take $z = 2 M - n$ to test the Burr order. In particular #formula("", $display(n < frac(2 + sqrt(13), 3) M quad arrow.r.double quad R\(S_L^m\)= L + 2 m + 1 .)$) The upper endpoint $2 m + 1$ on $L$ matters for small orders. When $L = 2 m + 2$ the test at the Burr order has $z = 1$ and uses the separate parity criterion.

The #link(<ch-groups-full-groups>)[full groups] work under (1) when $M gt.eq 7 z$, since $n gt.eq 2 M - z$ still gives $s\/n < 1\/2$ there. For $L gt.eq m + 1$ the fixed-$z$ decision algorithm of #link(<ch-period>)[PERIOD] applies. If $n < 2 M - z$ the Burr construction gives avoidance at once. Otherwise use (3) and the construction until the undecided interval, where either bounded enumeration applies or $n gt.eq 8 m$. Thus the same periodic threshold extends to the whole range. For $L = m$ the lower bound $3 m$ suffices for fixed $z$ and large $m$, and $m$ is bounded in terms of $z$ otherwise. The same argument extends the explicit third threshold of #link(<ch-three>)[THREE] to all $L gt.eq m$ there.

#pagebreak(weak:true)
#small(tint:ocean)[10 #h(6pt) / #h(6pt) BALANCED]
#v(-3pt)
= The balanced endpoint
<ch-balanced>
For every $m gt.eq 1$, #formula("", $display(R\(S_m^m\)= 3 m .)$) Take two red cliques of orders $2 m$ and $m - 1$ with blue cross edges for the lower bound. For the upper bound suppose we have an avoiding coloring of order $3 m$.

== A cut of order at most $m - 1$
<ch-balanced-a-cut-of-order-at-most-m-1>
There are sets $X\,Y$ joined completely in red, with $\|X\|\,\|Y\|gt.eq 1$ and $S$ their complement of size at most $m - 1$, after possibly switching colors. In fact, take any vertex $v$. If one neighborhood has size less than $m$, use it as $S$ and take the singleton ${ v }$ against the other neighborhood. Otherwise take the cut from its blue to its red neighbors. A blue matching of size $m$ across it gives the tree centered at $v$. Delete a vertex cover of size at most $m - 1$ and retain $v$ with its surviving blue neighbors.

If both sides have at least $m$ vertices, one has at least $m + 1$ since their sizes sum to at least $2 m + 1$. Take center and terminals on that side and roots on the other. Thus we can suppose $k =\|X\|lt.eq m - 1$. Move into $Y$ every member of $S$ with no blue neighbor in $X$ and put $j = m + 1 - k$. Now $\|Y\|gt.eq m + j$.

== Choosing the center last
<ch-balanced-choosing-the-center-last>
In $H = Y union S$ take a maximum matching of red edges touching $Y$. If there are at least $j$ edges, a vertex of $X$ gives a red center, using the matching for $j$ long arms and $X$ for the remaining terminals. The roots fit in $Y$.

Otherwise let $r lt.eq m - k$ be the matching size, $e$ the number of its edges touching $S$, $q = m - r gt.eq k$ and $W$ the uncovered set of $H$. Then #formula("", $display(\|W\|= m + 2 q - k gt.eq m + q .)$) For each matching edge restore one endpoint with at most one neighbor in $W$ in the red graph considered. There is such an endpoint by maximality of the matching size. All pairs in $W$ touching $Y$ are blue.

Suppose $h =\|W inter S\|gt.eq 1$. Discard surplus vertices of $W inter Y$ to leave $m + q$ vertices in $W$. Choose $q - 1$ of its vertices in $Y$ as terminals, in addition to the $r$ restored vertices. Of these $m - 1$ terminals at least $m - 1 - e gt.eq h$ are in $Y$, since $h + e =\|S\|$. Match $h - 1$ of the latter in blue to distinct roots in $W inter S$, possible since each misses at most one. Use the last root of $W inter S$ with a terminal in $X$, which exists by our choice of $S$. For the remaining $m - h$ terminals there are $m + 1 - h$ available root positions in $W inter Y$. Each terminal misses at most one. Match greedily and use the last remaining vertex of $W inter Y$ as center. This gives a blue copy.

Finally suppose $W subset.eq Y$, so it is a blue clique. If $\|W\|gt.eq m + q + 1$, match the $r$ restored terminals to distinct vertices of $W$ in blue. The unused clique vertices supply a center and $q$ more arms.

In the tight case $q = k$ and $\|W\|= m + k$. If even one unrestored matching endpoint has a blue neighbor in $W$, choose that edge first and then match all $r$ restored terminals greedily into $W$. This works since $r + 1 lt.eq m <\|W\|$. There are $2 k - 1$ remaining clique vertices, enough for the center and the other $k - 1$ arms. If no such edge exists, the $r$ unrestored vertices and the $k$ vertices of $X$ are all red-complete to $W$. This gives a red $K_(m\,m + 1)$ and finishes the proof.

#pagebreak(weak:true)
#small(tint:ocean)[11 #h(6pt) / #h(6pt) MATRICES]
#v(-3pt)
= Two ordinary incidence matrices
<ch-matrices>
These are further necessary conditions at $z gt.eq 2$, $n + z gt.eq 2 M$ and $L > m$. Use #link(<ch-below>)[the partition] and #link(<ch-cut>)[the crossing graph] with a minimum vertex cover $I\,J$ of sizes $x\,y$ and ordinary sets $X\,Y$ of sizes $n + b - x\,n + a - y$. Set #formula("", $display(r = x + y\,#h(2em) beta = M - z - r .)$) The ordinary matrices are the blue pairs $I\,Y$ and $J\,X$. Fix matchings from all of $I$ to $Y$ and from all of $J$ to $X$. They exist since a maximum matching of the crossing graph uses each cover vertex exactly once. Write $Y_0\,X_0$ for the unmatched ordinary vertices.

== Loss in the two directions
<ch-matrices-loss-in-the-two-directions>
For $i in I$ write $t_i$ for its degree into $Y$ and $s_i$ for its degree into $J$. Write $U_i$ for its internal red neighbors, $ell_i =\|U_i inter X\|$. Suppose that deletion of $U_i inter X$ from the second matrix lowers its matching number by $k_i$. Put $v_i = ell_i - k_i gt.eq 0$. Let $N_i$ be the blue neighborhood in $Y$ and let $nu_i$ be the matching number from $I$ to $Y - N_i$. Then #formula("1", $display(t_i + nu_i & lt.eq beta + x - v_i\,\
\|N_i inter Y_0\| & lt.eq beta - v_i\,\
2 t_i + s_i & lt.eq M - b - y + k_i .)$) In the residual matching of #link(<ch-cut-the-local-test>)[the local test] we can take at least $y - k_i - s_i$ edges of the second matrix, and at least $nu_i -\(t_i + s_i - a - ell_i\)$ of the first. The row $i$ itself is isolated outside $N_i$. Substitution gives the first inequality. Using the fixed matching to bound $nu_i gt.eq x -\|N_i - Y_0\|$ gives the second. Ignoring the first matrix in the residual matching gives the third.

If $a\,b > 0$ then $beta gt.eq 0$ and #formula("2", $display(L_I & = x beta - b\|Y_0\|med gt.eq med sum_(i in I) v_i\,\
L_J & = y beta - a\|X_0\|med gt.eq med sum_(j in J) v_j\,\
L_I + L_J & = r\(M - r\)- z n - 2 a b .)$) Here $v_j$ has the symmetric definition. This follows by counting demands of $b$ or $a$ at unmatched vertices.

For each $i in I$, Hall\'s theorem with deficiency gives a set $F subset.eq J$ of size $u gt.eq k_i$ with $\|N_X\(F\)- U_i\|= u - k_i$. Its entire neighborhood has size at most $u + v_i$, so it meets $X_0$ in at most $v_i$ positions by the fixed matching. As all $a$ units of demand outside these positions must be supplied from $J - F$, (1) gives $a\(\|X_0\|- v_i\)lt.eq\(y - u\)beta$. Thus #formula("", $display(beta k_i lt.eq L_J + a v_i .)$) For $beta > 0$, summing (1) therefore yields #formula("3", $display(x\(beta + 2 b - a - x\)lt.eq\(2 + a\/beta\)L_I +\(x\/beta\)L_J\,)$) and similarly with $I\,J$ and $a\,b$ switched. Use $sum t_i gt.eq b\|Y\|= x\(beta + b\)- L_I$.

== Sets of rows with small neighborhoods
<ch-matrices-sets-of-rows-with-small-neighborhoods>
For every $i in I$ there is $F_i subset.eq I$ containing $i$ with #formula("4", $display(\|N_Y\(F_i\)\|lt.eq min { thin beta +\|F_i\|- v_i\,med M - b - y + k_i - s_i - t_i thin } .)$) To see this take a minimum vertex cover of the full residual cut of $i$. Write $c$ for the number of its positions in $I$ and $q$ the number in $Y$. Then $c + q lt.eq M - b - 2\(t_i + s_i\)-\(y - k_i - s_i\)$ by (1)\'s proof. Delete from $I$ the $c$ positions and $U_i inter I$. All remaining rows, including $i$, have their $Y$ neighbors within $N_i$ and the $q$ positions. Since $\|U_i inter I\|lt.eq t_i + s_i - a - ell_i$, we obtain (4).

In the one-sided case $a = 0$, $b = z$, one may instead take all active rows for $I$, provided a matching saturates them, and $Y = B$ with $J$ empty. The bounds then give #formula("", $display(\|N_Y\(F_i\)\|lt.eq min\(beta +\|F_i\|\,M - z - t_i\).)$) The covering assertion itself does not need Hall, only the assertions about the uncovered columns do.

== Why a degree cap alone fails
<ch-matrices-why-a-degree-cap-alone-fails>
The target is to exclude avoidance at $n = 2 M - z$ when $M < 8 z$. Keeping just $2 t_i lt.eq M - z$ and the first bound on $\|N\(F_i\)\|$ does not suffice. At $z = 1000\,med M = 7999$ take $x = 4300$, $beta = 2699$ and four disjoint blocks of 1075 rows and 3750 columns each. Give each column 1000 consecutive rows cyclically, continuing after the preceding interval. Each row has degree 3488 or 3489. A matching saturates the rows by counting and each block satisfies $3750 lt.eq 2699 + 1075$. But the column count is 15000, exceeding $2 M - z = 14998$. The second bound in (4) fails for the blocks. This matrix is no counterexample to the Ramsey statement.

#pagebreak(weak:true)
#small(tint:ocean)[12 #h(6pt) / #h(6pt) OVERLAP]
#v(-3pt)
= A sharp bound for a matrix of neighborhoods
<ch-overlap>
Use a common positive unit of mass for rows and columns, so we can divide the counts by any common scale. Integrals are sums with these weights. Thus the measure of an edge set is the sum of the products of the endpoint weights. We allow splitting weights for accounting. All the sets and graphs here are finite.

== Matrix lemma
<ch-overlap-matrix-lemma>
Let $0 lt.eq epsilon.alt < 2\/5$, $gamma gt.eq 0$. Suppose a bipartite graph has $x$ rows by mass, each matched to a distinct column, and $Y = 15 - 2 epsilon.alt - gamma$ columns by mass with $Y > x$. Every column sees at least one unit of rows. Write #formula("", $display(D =\(7 - epsilon.alt\)\/2\,#h(2em) beta = 7 - x - epsilon.alt - gamma .)$) For every row $i$ of degree $d_i$ suppose some row set $F_i$ containing it satisfies #formula("1", $display(\|N\(F_i\)\|lt.eq min { beta +\|F_i\|\,2 D - d_i } .)$) Then $epsilon.alt = gamma = 0$.

Here #link(<ch-matrices-sets-of-rows-with-small-neighborhoods>)[the two estimates] have different roles. The second controls the support of a set containing a row of high degree. In particular $d_i lt.eq D$. We will not assume disjointness of the sets $F_i$.

We argue by contradiction assuming $epsilon.alt + gamma > 0$.

== Parameters
<ch-overlap-parameters>
At most $beta$ of each row\'s neighbors are unmatched, by (1). Thus $beta > 0$, $x gt.eq 1$, and $Y lt.eq x\(1 + beta\)$. In particular $x > 2$, since $x\(8 - x\)lt.eq 12$ for $1 lt.eq x lt.eq 2$ while $15 - 2 epsilon.alt > 14$. Write #formula("2", $display(u = x - 4\,#h(2em) B = 7 - x = 3 - u\,#h(2em)\(x - 2\)epsilon.alt +\(x - 1\)gamma lt.eq 1 - u^2 .)$) This gives $x gt.eq 3$, $gamma lt.eq 1\/2$. As $x D gt.eq Y = 4 D + 1 - gamma$, we get $1\/7 lt.eq u < 1$ (strict at the lower end). In particular #formula("", $display(epsilon.alt + gamma lt.eq\(1 - u^2\)\/\(2 + u\)lt.eq min\(1\/2\,1 - u\)\,#h(2em) beta gt.eq 2 .)$)

A label is a row set $H$ with $\|N\(H\)\|lt.eq beta +\|H\|$. Its support is its set of neighboring columns. In a specified family of labels, select greedily by greatest mass of #strong[new] rows, writing $H_i$ for the labels selected, $A_i$ for their new rows, $a_i =\|A_i\|$ and $A^(\(k\)) = sum_(i lt.eq k) a_i$. Pad with empty labels. In particular $a_i$ decreases weakly, and after $k$ selections a label adds at most $a_(k + 1)$.

When deleting a set of rows for accounting, also delete at least the columns matched to those rows. Project labels by dropping the rows, and supports by dropping the columns. A projected support can still contain neighbors of a dropped row. Its size is at most $beta$ plus the remaining label mass, by the fixed matching. This observation also applies when dropping rows from the labels but retaining their edges for the purposes of demand.

Write $s = a_4$, $b = a_5$. We will have #formula("3", $display(A^(\(4\)) lt.eq x - 1\,#h(2em) R = x - A^(\(4\)) = 1 + delta\,#h(2em) s lt.eq\(3 + u\)\/4 < 1 .)$) Indeed it suffices that some column lies outside the first four supports. When $u + gamma > 1\/3$ take the family of #strong[all] labels. Their first four supports have union of size at most $4 beta + A^(\(4\))$ by projection and $4 beta + x < Y$. For $u + gamma lt.eq 1\/3$ we choose the family below.

== Two prices from matching
<ch-overlap-two-prices-from-matching>
First suppose the labels cover all rows. Pay one on the columns matched to the first three groups of new rows. On the other columns each of these three supports has size at most $beta$, each other support at most $beta + s$. Charge the incidences of the rows there, obtaining #formula("", $display(Y lt.eq A^(\(3\)) + beta x + s\(x - A^(\(3\))\)lt.eq\(1 + B\)x -\(1 - s\)\(1 + s\)-\(epsilon.alt + gamma\)x .)$) Consequently #formula("4", $display(s^2 - u^2 gt.eq\(x - 2\)epsilon.alt +\(x - 1\)gamma\,#h(2em) s > u .)$)

Here is a second price, also for a possibly incomplete family. Assume $b > 1\/2$. Take $1 lt.eq lambda lt.eq 1\/\[2\(1 - b\)\]$. After paying for the same matched columns, pay #formula("", $display(p_i = 1 - lambda\(1 - a_i\)gt.eq 1\/2)$) on each remaining column of support $i$, for $i = 1\,dots.h\,5$. Pay $lambda$ per remaining incidence of the rows outside the five labels. Assume each such row has degree at most $beta + s$ on the remaining columns. This is automatic if the family covers the rows. The payments cover each column. If two labels occur this follows from $p_i gt.eq 1\/2$. If just one occurs, at most $a_i$ of its demand can come from the first five groups. If none occurs use $lambda gt.eq 1$. Writing $P = sum_(i = 1)^5 p_i + lambda\(x - A^(\(5\))\)gt.eq 5\/2$, this gives #formula("", $display(Y lt.eq A^(\(3\)) + beta P + s #scale(x: 120%, y: 120%)[$\($] p_4 + p_5 + lambda\(x - A^(\(5\))\)#scale(x: 120%, y: 120%)[$\)$] .)$) Since $\(epsilon.alt + gamma\)P > 2 epsilon.alt + gamma$, substituting $B$ for $beta$ makes this an upper bound strictly above $15$. Using $P = x -\(lambda - 1\)\(1 - u\)$ and (3) yields #formula("5", $display(0 < s^2 - u^2 -\(lambda - 1\)#scale(x: 120%, y: 120%)[$\($]\(3 - u\)\(1 - u\)+ s\(1 - s\)#scale(x: 120%, y: 120%)[$\)$] +\(lambda s - 1\)delta .)$)

== Few rows
<ch-overlap-few-rows>
Let $u + gamma lt.eq 1\/3$. The total row degree deficit from $D$ is at most #formula("", $display(d = x D - Y lt.eq 7 / 2 u - 1 + gamma lt.eq 1 / 6 .)$) In particular $u gt.eq 4\/15$ since $gamma lt.eq 1\/3 - u$. For this case only, select greedily from the witnesses (1) for the rows of deficit less than $\(1 - gamma\)\/4$. Each of their supports has size less than $D +\(1 - gamma\)\/4$. Four such supports cannot cover $Y$, proving (3).

Let $h$ count the columns outside the first four supports. Then $h gt.eq R + 3 u - 1 + 2 epsilon.alt + 3 gamma$. Write $d_0\(v\)$ for the degree of a row $v$ there and $eta_v = D - d_v$. Set #formula("", $display(K = min {\(1 - gamma\)\/4\,D - beta - b } .)$) We first prove $K lt.eq u - 2\/15$. Suppose the opposite, so $K > 0$. Let $Delta$ be the total deficit among the first four groups. For any remaining row $v$ with $eta_v < K$, its chosen witness includes at least $K - eta_v$ of these earlier rows since the witness has mass at least $d_v - beta$ and adds at most $b$. Each such earlier row has degree at most $D + eta_v - d_0\(v\)$ by (1), since the $d_0\(v\)$ positions are outside the earlier supports. Thus #formula("", $display(Delta gt.eq K d_0\(v\)-\(K + h\)eta_v)$) for every remaining row, including when $eta_v gt.eq K$. Integrating over them gives #formula("", $display(d gt.eq min { K h\/R\,K h\/\(K + h\)} .)$) With $w = u + gamma in\[2\/7\,1\/3\]$ we have $h\/R gt.eq 3 w$, $h gt.eq 3 w$, $d lt.eq\(7\/2\)w - 1 -\(5\/2\)gamma$. Therefore #formula("", $display(K lt.eq max {frac(d, 3 w) \, frac(3 w d, 3 w - d)} lt.eq w - 2 / 15 - gamma = u - 2 / 15 .)$) Indeed both expressions drop by at least $gamma$ when the numerator parameter $d$ drops by $5 gamma\/2$. At $d =\(7\/2\)w - 1$, clear denominators on $\[2\/7\,1\/3\]$. This contradiction proves the claim.

Since $\(1 - gamma\)\/4 > u - 2\/15$, this forces $b gt.eq 19\/30$. Apply (5) with $lambda = 15\/11$. Any uncovered row has degree at most $D -\(1 - gamma\)\/4 lt.eq beta + s$ since $D - beta - b lt.eq u - 2\/15$. We have $s lt.eq 5\/6$ and $\(15 s\/11 - 1\)delta lt.eq\(15\/11\)\(5\/6 - 11\/15\)^2$ by $delta lt.eq 4\(5\/6 - s\)$. But #formula("", $display(\(5\/6\)^2 -\(4\/15\)^2 - 4 / 11 dot.op 8 / 3 dot.op 2 / 3 + 15 / 11\(5\/6 - 11\/15\)^2 < 0 .)$) This contradicts (5).

== Small fourth group
<ch-overlap-small-fourth-group>
Now $u + gamma > 1\/3$ and we use all labels, so (4) applies. Suppose $u < s lt.eq 1\/2$. Set $L = B + s$ and $E = 3 - epsilon.alt - gamma$. Peel off sets of remaining rows having remaining neighborhood smaller than $E$ times their mass, deleting that neighborhood too. Stop when all remaining sets expand by a factor of at least $E$. Only the three previously selected labels are used as the first three in the following estimates. We do not reselect them. Write $A$ for their remaining union mass, $H$ for their remaining support union. Each projected witness outside still adds at most $s$ new rows.

We can continue to use the projection bounds with the #strong[original] matching. Paying also for remaining columns originally matched to any of these $A$ rows, the first price from matching gives #formula("", $display(Y lt.eq\(L - epsilon.alt - gamma\)x +\(1 - s\)A .)$) Here $E lt.eq L - epsilon.alt - gamma$. This forces $A > 1 + u$ since $15 - L x gt.eq 1 + u\/2 + u^2 >\(1 - s\)\(1 + u\)$, so fewer than three units of rows lie outside. We get the strict estimate #formula("6", $display(15 < L x +\(1 - s\)A .)$)

Set $L' = L - 3 epsilon.alt\/8 - gamma\/4$. Pay $1\/4$ on all columns of $H$, and also charge remaining incidences at rate $3\/4$ in $H$, one outside. The first payment costs at most $\(3 beta + A\)\/4$. A projected witness outside the first three groups has mass at most $s + r$ where $r$ is its overlap with their remaining rows. Let $h'$ be the size of its remaining support in $H$. By expansion $h' gt.eq E r$. If its defining row has remaining degree $d$ of which $q$ is in $H$, then #formula("", $display(d - q\/4 lt.eq beta + s + r - h'\/4 .)$) Indeed the support contains $h'$ in $H$ and at least $d - q$ outside it. If $d - q\/4 > L'$ its excess is at most $\(1 - E\/4\)r lt.eq 3 r\/8$. Also $q < 4\(D - L'\)$, and (1) gives #formula("", $display(h' lt.eq 2 D - 2 d + q < 4\(D - L'\)lt.eq 2 - epsilon.alt\/2 .)$) The last step uses $s - u gt.eq 3 gamma$ by (4). Every one of the $r$ earlier rows therefore saves at least $9\/8$ from its budget $3 D\/4$. As the outer row mass is less than three these savings pay all the excesses. Peeled rows cost at most $E lt.eq L'$ each, so #formula("", $display(Y lt.eq L' x + 3 beta\/4 +\(3 D\/4 + 1\/4 - L'\)A .)$) Here $x - A gt.eq 1 + s$. Moving $epsilon.alt\,gamma$ terms across and using $x > 4$ yields #formula("7", $display(15 < L x + 3 B\/4 +\(3.5 - L - 2.5\/4\)A .)$) With $v = 1\/2 - u in\(0\,3\/8\)$, the lesser of (6) and (7) is maximized at $A_(*) = 3 B\/\(2.5 + 4 v\)$, where they cross. But $L x +\(1 - s\)A_(*) lt.eq 15$ since #formula("", $display(\(1 + u\)\(s - u\)lt.eq\(1.5 - v\)v lt.eq frac(9 v\(1 - s\), 2.5 + 4 v) =\(1 - s\)\(3 - A_(*)\).)$) The middle inequality follows from $4.5 -\(1.5 - v\)\(2.5 + 4 v\)=\(.5 - v\)\(1.5 - 4 v\)gt.eq 0$. This contradiction disposes of the case.

== Four large groups
<ch-overlap-four-large-groups>
We may now suppose #formula("", $display(s > max\(1\/2\,u\)\,quad b_0 = max\(b\,1\/2\)\,quad t = min\(1\,1\/2 + u\)\,quad B' = B - epsilon.alt\/2\,quad D' = B' + t .)$) The following estimate is the main step: #formula("8", $display(Y med lt.eq med sum_(i = 1)^4 { s\(beta + a_i\)+ D'\(a_i - s\)} + D' R -\(t - b_0\)_(+) +\(epsilon.alt + gamma\)\/2 .)$) We give the proof, including the accounting for overlaps.

Choose the greedy labels inclusion-maximal, possible since enlarging a label cannot reduce its new mass. Intersections of two distinct such labels are labels. Indeed $\|N\(H\)\|-\|H\|$ is submodular and the union is not a label.

When $u > 1\/2$ first pay for and delete the supports of the initial groups with $a_i > 1$, dropping those rows. Each costs at most $beta + a_i$, which fits (8) since $t = 1$. Project the remaining labels and witnesses as above. The four groups in the following argument mean those of the four which have not been dropped. When $u lt.eq 1\/2$ drop none. The last $R$ rows, called the tail, are unchanged. All remaining degrees are at most $D'$ since for $u > 1\/2$ every remaining row belongs to a projected label of mass at most one.

In $A_i$ let $m_i$ be the mass of rows also in a later one of the four labels, called shared rows. The remaining $l_i = a_i - m_i$ are exclusive. Pay one per column matched to a shared row and still present, and delete those columns. Keep the shared rows for column demands, but drop them in projecting labels. The support $P_i$ left from label $i$ has mass at most $beta + l_i$. Each shared row now has degree at most $beta$ by applying projection to the intersection of two original maximal labels containing it. If $d = a_i - s$, then $m_i lt.eq 3 d$. More precisely, bucket each shared row by any one later label containing it. The mass of each bucket for $j$ is at most $a_i - a_j lt.eq d$ by greediness when $H_i$ was chosen.

Let $h$ be the mass of columns outside the four original supports. None has been deleted. In particular #formula("", $display(h gt.eq Y - 4 beta - A^(\(4\)) gt.eq R)$) since $u + gamma > 1\/3$. For a tail row $v$ let $d'_v$ be its remaining degree, $d_0\(v\)$ its degree among these $h$ columns. Let $S$ be the total budget for the first four groups in (8), #strong[plus] $integral_(upright("tail")) d'_v$ and #strong[minus] $Y$. We will show #formula("9", $display(S gt.eq 0\,#h(2em) S gt.eq g min\(d_0\(v\)\,R\)- g\(epsilon.alt + gamma\)\,quad g =\(d'_v - B' - b_0\)_(+) .)$) The second estimate is for every tail row. Since $0 lt.eq g lt.eq K =\(t - b_0\)_(+) lt.eq 1\/2$, it implies (8). Indeed put $d_(*) = min\(d_0\(v\)\,R\)$. We have $integral d_(*) gt.eq R$ by $integral d_0 gt.eq h$ and $h gt.eq R$. Writing $e_v = D' - d'_v$ and integrating $S +\(epsilon.alt + gamma\)\/2 gt.eq\(K - e_v\)d_(*)$ gives $S +\(epsilon.alt + gamma\)\/2 gt.eq K - integral e_v$, as desired.

== Paying for a tail row
<ch-overlap-paying-for-a-tail-row>
Suppose $g > 0$ in (9). Project its witness $F$ from (1), writing $q$ for the mass of its tail rows and $r_i$ for its remaining exclusive mass from group $i$. Set #formula("", $display(f = q + sum_i r_i\,#h(2em) Q = N\(F\)inter union.big_i P_i\,#h(2em) T = B + f - d_(*)\,#h(2em) c_i =\|P_i inter Q\|.)$) Use only columns still present. Then $\|Q\|lt.eq T$, since the support includes $d_0\(v\)$ positions outside the union. We have $q lt.eq b$, $g lt.eq f - b_0$ and $q + sum_(j gt.eq i) r_j lt.eq a_i$ at each retained label $i$. Choose masses $z_i$ from the $r_i$ in earliest order until $sum z_i = g$. In particular, if $z_i > 0$ then #formula("", $display(f - a_i lt.eq sum_(j < i) z_j .)$) Also for every retained $i$, #formula("10", $display(T - g gt.eq B + b_0 - R gt.eq a_i + 3 s + b_0 - 1 - 2 u gt.eq a_i .)$)

Call a label good if $T - c_i < g$. If at least two are good, let $k$ be the earliest good one and let $O$ be the part of $Q$ in both $P_k$ and one other good support. Thus $\|O\|gt.eq T - 2 g$. Otherwise take $O$ empty and omit expressions involving $k$. We claim #formula("11", $display(S gt.eq sum_i z_i\(beta + a_i - c_i\)+\(g - z_k\)\(a_k - s\).)$) If this holds then #formula("", $display(sum_i z_i\(f - a_i\)lt.eq g sum_(i med upright("not good")) z_i +\(g - z_k\)\(a_k - s\).)$) Indeed for a good $i gt.eq k$ with $z_i > 0$ use $f - a_i lt.eq sum_(j < k) z_j + a_k - a_i$. Indeed, before any index with $z_i > 0$ we have taken all the preceding $r_j = z_j$. For other terms use the sum over all preceding indices. The resulting products $z_i z_j$ have at least one index not good and each unordered pair is counted at most once. If there is only one good label the first term still pays for every product. Since each label not good has $T - c_i gt.eq g$, (11) gives $S gt.eq g\(d_(*) - epsilon.alt - gamma\)$ as needed.

== Checking all payments
<ch-overlap-checking-all-payments>
We prove (11), including the payments for deleted columns. For $S gt.eq 0$ use the same proof with $g = z_i = 0$ throughout and $Q\,O$ empty.

Pay each remaining tail incidence at rate one. In label $i$, choose $min\(l_i\,s\)$ exclusive rows, making sure to include those of mass $z_i$ chosen above. Their neighbors from the $z_i$ lie in $Q$. Pay $s$ per column in $P_i inter Q$ and $s - z_i$ on the rest of $P_i$. This covers all the chosen incidences and leaves an extra $\(s - l_i\)_(+)$ on each such column. The cost is at most #formula("12", $display(s\(beta + l_i\)- z_i\(beta + l_i - c_i\).)$) The unchosen exclusive rows and the shared rows are paid as detailed below. There is no need to pay any of their incidences on a column with three or more labels, as $3 s - g gt.eq 1$. Nor are they needed on $O$, since $2 s gt.eq 1$. Any remaining incidence of a shared row therefore needs payment only on a column with exactly two labels.

For brevity write $a = a_i$, $l = l_i$, $m = m_i$, $z' = z_i$, $d = a - s$, and let $w = g - z_k$ for the label $k$ of $O$, zero otherwise. The unchosen exclusive rows cost at most $\(D' - w\)\(l - s\)_(+)$. Indeed each needs at most $D'$ and, for label $k$, the number of available positions outside $O$ is at most $beta + l -\|O\|lt.eq beta + g$ by (10). Use $t gt.eq 2 g$.

The shared rows cost at most #formula("13", $display(\(D' - w\)min\(m\,d\)-\(thin t - w thin\)m .)$) For $m lt.eq d$ just use their projected degree bound $beta$. For $m > d$ put $e = m - d = s - l$. On a column with precisely labels $i\,j$, only the bucket for $j$ can contribute from the shared rows assigned to $i$. Use the extra $e$ in (12). If the bucket has mass $m_j > 0$, this covers a fraction at least $min\(1\,e\/m_j\)$ of its incidences on those columns. The remaining cost is at most #formula("", $display(beta sum_j\(m_j - e\)_(+) lt.eq beta\(d - e\)_(+) .)$) If at least two terms are positive subtract $2 e$ from the total $d + e$, and otherwise use $m_j lt.eq d$. Since $e lt.eq 2 d$, $beta gt.eq 2$ and $t lt.eq 1$, we have $beta min\(d\,e\)gt.eq t e$, which proves (13).

There were at most $m$ matched columns deleted for this group. Add that cost to (12), (13) and the unchosen exclusive cost. Use $\(l - s\)_(+) + min\(m\,d\)= d$ and $s + t - 1 - z' - w gt.eq s + t - 1 - g gt.eq s + b_0 - 1 gt.eq 0$ for $g > 0$, or $s + t - 1 gt.eq 0$ for zero $g$. The total is at most #formula("", $display(s\(beta + a\)+ D'\(a - s\)- z'\(beta + a - c_i\)- w\(a - s\).)$) Each surviving column receives at least its demand, and this proves (11).

== Incompatible bounds on the fifth group
<ch-overlap-incompatible-bounds-on-the-fifth-group>
Use $A^(\(4\)) = 3 + u - delta$, $K =\(t - b_0\)_(+) gt.eq t - b_0$ in (8). In replacing $beta\,B'$ with $B$ we save $4 s\(epsilon.alt + gamma\)+\(x - 4 s\)epsilon.alt\/2$ before the $\(epsilon.alt + gamma\)\/2$ correction. The net saving exceeds $2 epsilon.alt + gamma$, so #formula("14", $display(b_0 > b_(*) + s delta\,#h(2em) b_(*) = 3 + u + u^2 -\(s + t\)\(3 + u\)+ 4 s t = cases(delim: "{", 3\/2 - 5 u\/2 +\(3 u - 1\)s\, & u lt.eq 1\/2\,, u^2 +\(1 - u\)s\, & u gt.eq 1\/2 .))$) In our range $b_(*) gt.eq 1\/2$ and $b_(*) gt.eq u$. For the first line check the endpoints $s = 1\/2\,\(3 + u\)\/4$, and for the second use $s gt.eq u$. Thus $b = b_0 > 1\/2$.

Use (5) with $lambda = 1\/\[2\(1 - b\)\]$ and multiply by $1 - b$: #formula("15", $display(0 < 1 / 2\(s^2 - u^2\)-\(b - 1 / 2\)\(3 - 4 u + s\)+\(b + s\/2 - 1\)delta .)$) If $b gt.eq 7\/10$ use $delta lt.eq 3 + u - 4 s$ and $b + s\/2 - 1 lt.eq b - 1\/2$. The right side is at most $\(s - u\)\(\(s + u\)\/2 - 5\(b - 1\/2\)\)< 0$.

If $b < 7\/10$, then $u < b$ and $3 - 4 u + s > 1\/2$. Since $b + s\/2 - 1 lt.eq s\/2$, (14) bounds (15) above by #formula("", $display(1 / 2\(s^2 - u^2\)-\(b_(*) - 1\/2\)\(3 - 4 u + s\).)$) This is nonpositive. In fact its negative is concave in $s$ on $\[max\(1\/2\,u\)\,\(3 + u\)\/4\]$, and nonnegative at the left endpoint by substitution. At the right endpoint it is #formula("", $display(frac(3\(2 v + 1\)\(30 v^2 - 5 v + 2\), 64) quad\(v = 1\/2 - u\,med u lt.eq 1\/2\)\,quad upright("or") quad frac(3 v\(30 v^2 - 35 v + 12\), 32) quad\(v = 1 - u\,med u gt.eq 1\/2\).)$) Both quadratics are positive. This final contradiction proves the matrix lemma. $square.stroked.tiny$

#pagebreak(weak:true)
#small(tint:ocean)[13 #h(6pt) / #h(6pt) SHIFT]
#v(-3pt)
= A version allowing shifts in both bounds
<ch-shift>
Here we give the parameter changes in the #link(<ch-overlap>)[matrix lemma]. The shifted statement handles a minimum cover meeting both sides of the crossing graph. In this section $x\,beta\,Y$ are the parameters of the #strong[normalized matrix], not of the full crossing graph.

== Statement
<ch-shift-statement>
Keep the matching, unit column demand and witness hypothesis (1) of #link(<ch-overlap>)[OVERLAP]. Suppose #formula("", $display(x = 4 + u\,quad 1\/8 < u lt.eq 1\,#h(2em) B = 3 - u\,quad beta = B + Delta gt.eq 2\,\
D = 7\/2 + Delta + sigma\,#h(2em) Y = 15 + x Delta + G .)$) Then the following joint conditions are #strong[impossible]: #formula("16", $display(& G > 0\,#h(2em) 0 lt.eq 3 sigma lt.eq G\,#h(2em) G > 5 / 2 sigma + 1 / 2\(- Delta\)_(+)\,\
 & G +\(x - 5\/2\)Delta > 0\,#h(2em)\(2 - u\)Delta + 3\(1 + u\)sigma lt.eq 4 G quad upright("if ") u lt.eq 1\/2 .)$) For the case $u + Gamma lt.eq 1\/3$ only, where $Gamma =\(G + u Delta\)\/3$, also require #formula("17", $display(sigma lt.eq Gamma\,#h(2em) x sigma - G lt.eq Gamma .)$)

== The first cases
<ch-shift-the-first-cases>
Use the same labels and notation as in OVERLAP. We have $G lt.eq 1 - u^2$ by the unmatched-column count. In particular $u < 1$, and $Gamma > 0$. Four supports have union of size at most $4 beta + A^(\(4\))$, leaving at least $R + 3 u - 1 + 3 Gamma$ columns. Thus the same choice for (3) works with $Gamma$ in place of $gamma$. For (4) we obtain $s^2 - u^2 gt.eq G > 0$ when the labels cover. For (5), $5\/2 lt.eq P = x -\(lambda - 1\)\(1 - u\)lt.eq x$ gives $Y > 15 + P Delta$ by (16). This proves (5) unchanged.

When $u + Gamma lt.eq 1\/3$, #link(<ch-overlap-few-rows>)[the few-row proof] applies throughout with $Gamma$ in place of $gamma$. Indeed #formula("", $display(x D - Y = 7 / 2 u - 1 + x sigma - G lt.eq 7 / 2 u - 1 + Gamma\,#h(2em) Y - 4 D = 1 + 3 Gamma - 4 sigma gt.eq 1 - Gamma\,#h(2em) D - beta gt.eq 1 / 2 + u .)$) These are exactly the three comparisons used in addition to the support union bound.

Otherwise suppose $s lt.eq 1\/2$. Follow #link(<ch-overlap-small-fourth-group>)[the small-group proof], now with expansion threshold $E = 3$, and $L = L' = beta + s > 3$ since $s - u gt.eq G > - Delta$. The matched estimate yields $Y lt.eq L x +\(1 - s\)A$, giving (6) with $B + s$ in place of $L$. In particular $A > 1 + u$ as before. For the second estimate #formula("", $display(D - 4\(D - L\)= 1.5 + Delta - 3 sigma + 4\(s - u\)gt.eq 1.5 .)$) Thus a row in the overlap of an excessive witness still saves at least $9\/8$, enough to pay for the excess. The resulting bound on $Y$ is $L x + 3 beta\/4 +\(3 D\/4 + 1\/4 - L\)A$. After subtracting $x Delta$, the extra term relative to (7) is #formula("", $display(1 / 4\(3 - A\)Delta + 3 / 4 A sigma < G\,)$) by linearity in $A$. At $A = 1 + u$ this is at most $G$ by (16), and at $A = 3$ at most $3 G\/4$. We have $1 + u < A lt.eq x - 1 - s < 3$. Thus (7) again contradicts (6).

== Four large groups
<ch-shift-four-large-groups>
Put $t = min\(1\,1\/2 + u\)$ as before, but set #formula("", $display(B' = beta + sigma\,#h(2em) D' = B' + t .)$) Use (8) with correction $\(- Delta\)_(+)\/2$ instead of $\(epsilon.alt + gamma\)\/2$. The payment proof of #link(<ch-overlap-four-large-groups>)[OVERLAP] is unchanged with $T = max\(B\,beta\)+ f - d_(*)$ in place of $B + f - d_(*)$. Indeed $D'$ still bounds degrees after dropping groups of mass greater than one if $u > 1\/2$, while $B' gt.eq beta$, $beta gt.eq 2$, and (10) is no weaker. Thus (11) gives $S gt.eq g\(d_(*) -\(- Delta\)_(+)\)$, which suffices by integration.

Subtract $x Delta$ from (8). The remaining extra cost is #formula("", $display(\(x - 4 s\)sigma +\(- Delta\)_(+)\/2 lt.eq\(5\/2\)sigma +\(- Delta\)_(+)\/2 < G)$) since $s > max\(1\/2\,u\)$. This proves (14) strictly. The rest of the #link(<ch-overlap-incompatible-bounds-on-the-fifth-group>)[contradiction] uses just (3), (5) and (14).

== The unshifted equality case
<ch-shift-the-unshifted-equality-case>
If $G = Delta = sigma = 0$, then $u = 1\/2$ or $u = 1$. Indeed redo the proof with non-strict estimates (4)--(7), (14) and (15). The few-row case still gives a strict contradiction. For $s lt.eq 1\/2$, when $s gt.eq u$ the two affine bounds (6), (7) are incompatible if $u < 1\/2$: the endpoint estimate at $A_(*)$ is strict since $0 < 1\/2 - u < 3\/8$. In using those bounds when $s = u$ the expansion and degree estimates work with equality.

For $s > 1\/2$, suppose $u eq.not 1\/2\,1$. The same proof of (8) applies if $s = u$. We have $b_(*) > 1\/2$ and $b gt.eq b_(*)$, so (15) holds weakly. If $s = u$ then $b = s$, $delta = 0$ by (14), and (5) fails for $lambda > 1$. For $s > u$ the final comparison for $b gt.eq 7\/10$ is strict. For $b < 7\/10$ the two endpoint evaluations of the concave quadratic are both strictly positive: at $s = u > 1\/2$ this uses $u < 1$, and at $s = 1\/2 > u$ direct substitution gives $\(1\/2 - u\)\(1 + 9\(1\/2 - u\)\/2\)$. Hence this case fails too.

If $u = 1$, (3) and the matched estimate (4) give $s = 1$ and the first four masses are all one. There are at least $15 - 4\(2 + 1\)= 3$ columns outside their supports. Every remaining row must see all of them, since the remaining mass is one. By projection its witness has at most $2 + b$ columns outside, so $b = 1$. The five labels are disjoint since $a_1 = 1$. Their five supports must be disjoint and of mass three each, with every column seeing its whole group.

#pagebreak(weak:true)
#small(tint:ocean)[14 #h(6pt) / #h(6pt) BURR]
#v(-3pt)
= The Burr threshold and the next interval
<ch-burr>
Let $1 lt.eq m < L$, $n = L - 1$, $M = m + 1$. Let $z gt.eq 2$ be an integer. We ask for a red-blue coloring on $2 n + z$ vertices avoiding the star with $L$ arms, $m$ extended once.

== The result
<ch-burr-the-result>
If $n + z < 2 M$, the #link(<ch-burr-when-the-burr-bound-is-exact>)[Burr construction] gives such a coloring. For $n + z gt.eq 2 M$ we have #formula("18", $display(M < 8 z & upright("no such coloring")\,\
8 z lt.eq M lt.eq 9 z & upright("a coloring exists iff ") quad n lt.eq 5\(M - 5 z\)- upright(bold(1))_(5 z\(9 z - M\)med upright("odd")) .)$) The positive part follows from #link(<ch-groups-full-groups>)[full groups] and #link(<ch-below-consequences>)[the extended range]. Here $j = 5$ and the link degree is $9 z - M$. We prove the converse.

== Normalization
<ch-burr-normalization>
Suppose an avoiding coloring exists in the range in question. For this proof only divide every size and degree by $z$, including $M\,n$ and all the sizes in #link(<ch-matrices>)[MATRICES], denoting the new variables by the same letters. Counts of incidences and the losses $L_I\,L_J$ are divided by $z^2$. By #link(<ch-below-consequences>)[the quadratic bound], #formula("", $display(4 + sqrt(13) lt.eq M lt.eq 9\,quad h =\(M - 8\)_(+)\,quad e =\(8 - M\)_(+)\,quad n gt.eq N = 2 M - 1 + 3 h .)$) Indeed when $M gt.eq 8$ we need only consider $n gt.eq 5\(M - 5\)$. Set $a lt.eq b$ by interchanging sides, so $a + b = 1$. Recall $I\,J$ are the parts of a minimum crossing cover, $x\,y$ their sizes, $r = x + y$, $beta = M - 1 - r$. We will apply #link(<ch-shift>)[the shifted matrix lemma] to the ordinary matrix on $I$ and the opposite uncovered vertices. We may retain just $N + a - y$ columns, preserving the matching of the rows. This size exceeds $x$, as $N + a - r = M + beta + a + 3 h > 0$. Indeed $r < M$ and if $a lt.eq 0$ we have $3 b < M$ by #link(<ch-below-quadratic-bound>)[BELOW]. Each column needs at least $b$ neighbors among the $x$ rows. The witness inequality #link(<ch-matrices-sets-of-rows-with-small-neighborhoods>)[\(4) in MATRICES] survives column deletion. It implies $beta > 0$ by the unmatched-column count.

== Restrictions if both sides are positive
<ch-burr-restrictions-if-both-sides-are-positive>
This section assumes $a > 0$. Use #formula("", $display(I_0 = x beta - b\(M + a + beta + 3 h\)\,#h(2em) J_0 = y beta - a\(M + b + beta + 3 h\).)$) They are upper bounds on the nonnegative losses of #link(<ch-matrices-loss-in-the-two-directions>)[MATRICES], since $n gt.eq N$. Their sum is $r\(M - r\)- N - 2 a b$. In particular $2 lt.eq V = beta - h lt.eq 4$. For $M lt.eq 8$ use #formula("", $display(0 lt.eq\(M - 2\)beta - beta^2 - M - 2 a b lt.eq 1 -\(beta - 3\)^2 - 2 a b)$) where the first bound implies $beta > 1$. For $M gt.eq 8$ use $\(5 - r\)\(r -\(M - 5\)\)gt.eq 2 a b$ and $V = 7 - r$.

The directional estimate (3) of MATRICES simplifies to #formula("19", $display(x / b gt.eq frac(\(M + a + beta + 3 h\)\(2 beta + a\), \(M - 3 b\)beta -\(M + b + 3 h\)a)\,)$) with the other direction obtained by switching $a\,b$ and $x\,y$. The denominator is positive by the same inequality before division. Both lower bounds are still valid with $M$ replaced by $8$, $h$ by zero and $beta$ by $V$. For $M < 8$ the right side decreases with $M$ when $h = 0$. Indeed the derivative has the sign of $- V^2 - 3 b V + 2 a^2 - a < 0$. For $M > 8$ compare by cross multiplication. Write $q = V - 2 in\[0\,2\]$. The numerator times the new denominator minus the new numerator times the denominator, divided by $h$, is #formula("", $display(& - 2 q^3 +\(57 - 35 b\)q^2 +\(255 - 178 b + 35 b^2\)q + 46 + 32 b + 50 b^2 - 8 b^3\
 & #h(2em) + h\[- 2 q^2 +\(53 - 27 b\)q + 25 + 26 b + 9 b^2\]> 0 .)$) The new denominator is positive since $\(8 - 3 b\)V -\(8 + b\)a gt.eq 10 - 9 > 0$. These comparisons use only $0 lt.eq a\,b lt.eq 1$, so apply to the switched inequality as well.

Set $P_0 = a b$. Adding the two bounds at $8\,V$, with weights $b\,a$ and using $r lt.eq 7 - V$, gives after clearing denominators #formula("20", $display(8 V\(V - 1\)\(19 - 7 V\)med gt.eq med P_0 { 824 V - 151 V^2 - 3 V^3 - 568 -\(40 - V\)P_0 } .)$) The braces are positive by concavity on $\[2\,4\]$ using $P_0 lt.eq 1\/4$. Thus $V lt.eq 19\/7$. On this shorter interval the braces exceed $440$, again by the endpoints. The left side is $80 + 8 q - 128 q^2 - 56 q^3 < 81$. Consequently $P_0 < 81\/440$, $a < 1\/4$ and $19\/7 - V gt.eq 440 P_0\/261 > 5 a\/4$. In the switched bound at $8\,V$ we now have #formula("21", $display(y\/a > 615\/112 > 5.49 .)$) Indeed the numerator less $615\/112$ times the denominator decreases with $V$ on this range (its derivative is $4 V + 1509 a\/112 - 349\/14$). At $V = 19\/7 - 5 a\/4$ it is $a\(17944 - 57099 a\)\/3136 > 0$.

Also $21\/5 lt.eq x\/b < 5$. The upper bound follows from $r lt.eq 5$ and (21). Write $M_0 = min\(M\,8\)$. By $I_0 gt.eq 0$ we have $x\/b gt.eq 1 + M_0\/V$, using $\(8 + 4 h\)\/\(V + h\)gt.eq 8\/V$ if $h > 0$. By (19) we also have $x\/b gt.eq 2\(M_0 + V\)\/\(M_0 - 3\)$ since $3 V lt.eq M_0 + b$. For $V lt.eq 5\/2$ the maximum of these two bounds is at least their common value $3 + 3\/V$ at $M_0 = 2 V + 3$. For $V gt.eq 5\/2$ the second at $M_0 lt.eq 8$ is at least $21\/5$.

== The normalized ordinary matrix
<ch-burr-the-normalized-ordinary-matrix>
In all cases divide the ordinary matrix counts once more, now by $b$. Write #formula("", $display(A = a\/b\,quad P = y\/b\,quad H = h\/b\,quad E = e\/b\,quad X = x\/b\,quad u = X - 4\,quad Delta = 7 A - P + H - E .)$) This is the setting of SHIFT with row mass $X$ and #formula("22", $display(beta\/b = 7 - X + Delta\,#h(2em) Y =\(N + a - y\)\/b = 15 + 16 A - P + 5 H - 2 E\,\
G = Y - 15 - X Delta =\(16 - 7 X\)A +\(X - 1\)P +\(5 - X\)H +\(X - 2\)E .)$) From (4) of MATRICES the witness required by SHIFT exists with the degree parameter at most $3.5 + eta$, where #formula("", $display(eta = cases(delim: "{", 4 A + H\/2 - E\/2\, & A lt.eq 0\,, \(89\/38\)A + H\/2 - 7 E\/16\, & A > 0 .))$) For $a lt.eq 0$ just use $k_i lt.eq y$. For $a > 0$ use $k_i lt.eq J_0\/beta + a = y - a\(M + b + 3 h\)\/beta$ since $v_i lt.eq beta$ by (1) there. Now $\(8 + b + 4 h\)\/beta gt.eq 63\/19$ by the bound on $V$. Indeed $\(8 + b\)\/V gt.eq 63\/19$ since $b = 1 - a$ and $V lt.eq 19\/7 - 5 a\/4$. Also $a\/\(2 beta\)lt.eq 1\/16$. This proves the stated bound for $eta$. Take $sigma =\(eta - Delta\)_(+)$, increasing the degree parameter to $D = 3.5 + Delta + sigma$ as needed.

For $A lt.eq 0$ we verify the range of $X$ separately. Here $Y = 4\(3.5 + eta\)+ 1 + 3 H - P$, and $P lt.eq 7 + 7 A + H - E - X$ by $beta > 0$. Using $X\(3.5 + eta\)gt.eq Y > X$ gives #formula("", $display(X gt.eq frac(8 + 9 A + 4 H - E, 2.5 + 4 A + H\/2 - E\/2) gt.eq 3.2 .)$) The denominator is positive. By the unmatched-column count $G lt.eq 1 - u^2$. If $X > 5$, then (22) gives $G gt.eq\(5 - X\)H > 1 - u^2$ since $0 lt.eq H lt.eq 1$ here. Thus $X lt.eq 5$. We now have $P lt.eq 1\/\(X - 1\)< 1$ and hence $X > 4$. Further $3.5 u gt.eq 1 - P$ and $P lt.eq\(1 - u^2\)\/\(3 + u\)$ give $u > 1\/8$.

== Verifying the shifts
<ch-burr-verifying-the-shifts>
By (22), $G > 0$ unless $A = P = E = 0$ and $\(5 - X\)H = 0$. For $A > 0$ use $P > 5.49 A$ by (21) and $X < 5$. If $G > 0$ we verify the hypotheses of #link(<ch-shift>)[SHIFT]. First #formula("", $display(G +\(X - 5\/2\)Delta = - 1.5 A + 1.5 P + 2.5 H + 0.5 E > 0 .)$) Thus $beta\/b gt.eq 2$, since $- Delta < G\/\(X - 5\/2\)lt.eq\(1 - u^2\)\/\(1.5 + u\)< 1 - u$. Write $eta_0\,Delta_0\,G_0$ for the same expressions with $H = 0$, keeping all other variables including $X$ fixed. It suffices to check #formula("", $display(G_0 gt.eq 3\(eta_0 - Delta_0\)\,#h(2em) G_0 gt.eq\(5\/2\)\(eta_0 - Delta_0\)- Delta_0\/2 .)$) Indeed $eta - Delta$ decreases with $H$ and $G$ increases weakly. The second bound is strict for $H > 0$, and both are strict when $A\,P\,E$ do not all vanish. The case $sigma = 0$ follows directly from $G > 0$ and $G +\(X - 5\/2\)Delta > 0$.

For $A lt.eq 0$ the two differences are #formula("", $display(\(25 - 7 X\)A +\(X - 4\)P +\(X - 3.5\)E\,quad\(27 - 7 X\)A +\(X - 4\)P +\(X - 3.75\)E .)$) For $A > 0$ they are #formula("", $display(\(37 - 7 X - c dot.op 89\/38\)A +\(X - 4\)P +\(X - l\)E)$) with $\(c\,l\)=\(3\,59\/16\)\,\(5\/2\,125\/32\)$ respectively. These are positive by $4.2 lt.eq X lt.eq 5$ and (21).

When $u lt.eq 1\/2$ we have $Delta_0 lt.eq G_0\/2$, since for $A > 0$ the difference $G_0 - 2 Delta_0$ is at least $\(2 - 7 X + 5.49\(X + 1\)\)A + X E > 0$ on $X lt.eq 4.5$. Hence $\(2 - u\)Delta_0 + 3\(1 + u\)\(eta_0 - Delta_0\)_(+) lt.eq 4 G_0$. Increasing $H$ adds at most $\(2 - u\)H lt.eq 4\(1 - u\)H$ on the left. This proves (16).

Finally $Gamma =\(G + u Delta\)\/3 = P - 4 A + H\/3 + 2 E\/3$ is nonnegative and $eta - Delta lt.eq Gamma$ by direct substitution. We have $X\(eta - Delta\)- G lt.eq Gamma$, since after multiplying the difference by three it is #formula("", $display(3 X eta - 36 A - 16 H + 4 E lt.eq 0)$) by the two formulas for $eta$ and $4 < X lt.eq 5$. This proves (17). Thus $G > 0$ is impossible.

== Equality and parity
<ch-burr-equality-and-parity>
We are left with $a = y = e = 0$ and either $M = 8$ or $X = 5$. In fact $n = N$. An additional column mass would give a positive $G$ by using the original matrix. If $X = 5$ this already contradicts the unmatched-column bound. Otherwise $M = 8$, $Delta = sigma = 0$ and the hypotheses of SHIFT would again hold.

For $M = 8$ the #link(<ch-shift-the-unshifted-equality-case>)[equality analysis] gives $X = 4.5$ or $5$. The first is impossible if $z$ is odd by integrality of the number of cover rows before normalization. If $z$ is even, the parity condition in (18) is automatic anyway.

When $X = 5$, write $h = M - 8 gt.eq 0$. We have $Y = 15 + 5 h$, $beta = 2 + h$. The first four labels of #link(<ch-overlap-parameters>)[OVERLAP] have union of supports of size at most $4 beta + 5 < Y$. Thus $s = a_4 lt.eq 1$. Matching away the first three groups as in (4) gives #formula("", $display(Y lt.eq\(1 + beta\)5 -\(1 - s\)\(1 + s\).)$) This forces $s = 1$. The first four labels have unit mass each and are disjoint, since the first one is largest. At least $3 + h$ columns remain outside their supports. All remaining rows must see all those columns. By projecting a witness at one of them, $beta + a_5 gt.eq 3 + h$, so $a_5 = 1$ too. All five labels are therefore disjoint and of unit mass. Their supports have mass $3 + h$ each and are disjoint by summation. Every column sees its entire group.

Return now to the #strong[original integer units]. The $5 z$ rows in the cover are precisely the active rows. Each has $t = M - 5 z$ crossing neighbors and at most $t$ internal red neighbors. Thus each has at least $4 z - t = 9 z - M$ internal blue neighbors in the other four groups. These can all be matched in the residual test, since their groups use disjoint sets of $t gt.eq z$ columns disjoint also from the reserved ones. By the #link(<ch-extend-the-local-test-with-arbitrary-roots>)[local test] there are at most $M - z - 2 t = 9 z - M$ of them. Summing these degrees counts each link twice. This proves the parity condition and completes (18).

== When the Burr bound is exact
<ch-burr-when-the-burr-bound-is-exact>
For every $m < L$, two red cliques of sizes $L + m$ and $m$ with all crossing edges blue avoid the tree. Indeed the cliques are too small and even the smaller bipartition class of the tree has size $m + 1$. This gives $R\(S_L^m\)gt.eq L + 2 m + 1$.

For $1 lt.eq m < L lt.eq 2 m + 1$ we have the following exact answer: #formula("23", $display(R\(S_L^m\)= L + 2 m + 1 quad arrow.l.r.double quad \{8\(L - 1\)< 15\(m + 1\)\,med upright("or")\
8\(L - 1\)= 15\(m + 1\)med upright("and") med\(m + 1\)\/8 med upright("is odd") .)$) Indeed at the Burr order $z = 2 M - n gt.eq 2$. If $M < 8 z$ or $M = 8 z$ with $z$ odd, (18) proves equality. For $M = 8 z$ with $z$ even the groups give avoidance. For every $M > 8 z$ we have $j = ceil.l\(M + z\)\/\(2 z\)ceil.r gt.eq 5$, and #formula("", $display(j\(M - j z\)- n =\(j - 2\)M -\(j^2 - 1\)z gt.eq 1 .)$) For $j = 5$ the difference is $3\(M - 8 z\)$. For $j gt.eq 6$ use $M >\(2 j - 3\)z$ and $j^2 - 7 j + 7 > 0$. Hence #link(<ch-groups-full-groups>)[the groups] work even allowing the parity correction. These are all cases since $M - 8 z = 8 n - 15 M$.

For $L = 2 m + 2$ use the #link(<ch-extend-odd-and-even-orders>)[first excess] instead: the Burr value is then $2 L - 1$, so is attained exactly for $L >\(m - 1\)\(m - 2\)$. For $L gt.eq 2 m + 3$ the star already gives a strictly larger lower bound.

#pagebreak(weak:true)
#small(tint:ocean)[15 #h(6pt) / #h(6pt) BANDS]
#v(-3pt)
= The upper half of every group interval
<ch-bands>
== Exact thresholds
<ch-bands-exact-thresholds>
Take integers $m < L$, $z gt.eq 2$ and $j gt.eq 5$. Put $M = m + 1$, $n = L - 1$. Whenever #formula("", $display(\(2 j - 2\)z lt.eq M lt.eq\(2 j - 1\)z\,)$) we have #formula("24", $display(R\(S_L^m\)gt.eq 2 L - 1 + z quad arrow.l.r.double quad n lt.eq j\(M - j z\)- upright(bold(1))_(thin j z\(\(2 j - 1\)z - M\)med upright("odd")) .)$) In particular this handles growing $z$, with no dependence of a lower cutoff for $m$ on $z$. The family in #link(<ch-three-four-exceptional-rows>)[THREE] shows why simply removing the lower endpoint would give a false statement.

The lower bound is given by #link(<ch-groups-full-groups>)[the groups] in the range of #link(<ch-below-consequences>)[BELOW], or, if $n + z < 2 M$, by the Burr construction. Indeed $j\(M - j z\)-\(2 M - z\)gt.eq\(j - 1\)\(j - 5\)z$, so this latter range is included in the right side of (24). For $j = 5$ see #link(<ch-burr>)[the first interval]. For the upper bound suppose there is an avoiding coloring on $2 n + z$ vertices and $n gt.eq j\(M - j z\)$.

== Matrix estimate for larger intervals
<ch-bands-matrix-estimate-for-larger-intervals>
We first give the needed extension of the #link(<ch-overlap>)[overlap argument]. Put $p = j - 2 gt.eq 4$. Let a matrix with row mass $X$ and column mass $Y$ satisfy the matching, unit demand and two witness hypotheses of #link(<ch-overlap-matrix-lemma>)[the matrix lemma] with parameters #formula("25", $display(X = p + 1 + u\,quad 0 < u lt.eq 1\,quad B = p - u\,quad beta = B + Delta gt.eq p - 1\,quad D = p + 1\/2 + Delta + sigma\,\
Y = p\(p + 2\)+ X Delta + G\,#h(2em) G gt.eq\(p + u\)sigma gt.eq 0\,#h(2em) G +\(p\/2 + u\)Delta gt.eq 0 .)$) Then $G = 0$. If $Delta = 0$ as well, $u in { 1\/2\,1 }$. When $u = 1$ all rows form $j$ disjoint unit groups on disjoint supports of mass $beta + 1$ each, with all the incidences within each block present.

Indeed the unmatched-column bound gives $G lt.eq 1 - u^2$, and $X D gt.eq Y$ gives #formula("", $display(\(p + 1\/2\)u gt.eq\(p - 1\)\/2 + G - X sigma gt.eq\(p - 1\)\/2 - 1\/p .)$) Hence $u > 1\/p$ for $p gt.eq 4$. Use all labels as in #link(<ch-overlap-parameters>)[OVERLAP], always taking maximal ones. Write #formula("", $display(s = a_(p + 1)\,quad b = a_(p + 2)\,quad R = X - A^(\(p + 1\)) = 1 + delta .)$) The number of columns outside the first $p + 1$ supports is at least #formula("", $display(R + p u - 1 + G + u Delta > R .)$) Thus $R gt.eq 1$, $s lt.eq\(p + u\)\/\(p + 1\)$, and $delta lt.eq p + u -\(p + 1\)s$. #link(<ch-overlap-two-prices-from-matching>)[The matched prices], this time matching away the first $p$ groups, give #formula("26", $display(s^2 - u^2 & gt.eq G\,\
0 & lt.eq s^2 - u^2 -\(lambda - 1\){\(p - u\)\(1 - u\)+ s\(1 - s\)} +\(lambda s - 1\)delta)$) where the second estimate uses $b > 1\/2$, $1 lt.eq lambda$, $lambda\(1 - b\)lt.eq 1\/2$. Indeed the total price coefficient of $beta$ is $P = X -\(lambda - 1\)\(1 - u\)in\[j\/2\,X\]$, hence $G +\(X - P\)Delta gt.eq 0$.

If $u = 1$ then $s = 1$ and the first $p + 1$ labels are disjoint unit sets. The same proof as #link(<ch-burr-equality-and-parity>)[at five groups] works: there are at least $beta + 1$ outside columns, forcing the last unit of rows to form a label too, and the support sum forces the claimed form. This proves that case.

== Small last group
<ch-bands-small-last-group>
Suppose $s lt.eq 1\/2$. Let $v = 1\/2 - u$, $L = beta + s$. Then $G lt.eq s - u lt.eq v$, $sigma lt.eq v\/p$ and $L gt.eq p$. If $v = 0$ we have $G = 0\,u = 1\/2$ as required. Suppose $v > 0$.

Freeze the first $p$ labels and peel sets expanding by less than $L$ as in #link(<ch-overlap-small-fourth-group>)[the small fourth group]. Let $A$ be their remaining union mass. As before #formula("", $display(Y lt.eq L X +\(1 - s\)A .)$) Pay $1\/L$ on the union of their supports, at most $\(p beta + A\)\/L$, then pay $1 - 1\/L$ per incidence there and one elsewhere. Each remaining outside row costs at most $L$. Indeed its projected witness meeting the $A$ rows in mass $r$ has support at most $L + r$, of which at least $L r$ is among the earlier supports by expansion. Thus #formula("", $display(Y lt.eq L X + p beta\/L + #scale(x: 120%, y: 120%)[$\($]\(1 - 1\/L\)D + 1\/L - L #scale(x: 120%, y: 120%)[$\)$] A .)$) The coefficient of $A$ is negative since $D < 1 + L$. The lesser of the two affine bounds is maximized at their intersection $A_(*)$, where #formula("", $display(p - A_(*) = frac(p\(v - sigma\), 1 +\(1 - s\)\/\(L - 1\)+ v - sigma) .)$) The estimate $Y lt.eq L X +\(1 - s\)A_(*)$ implies #formula("", $display(\(1 - s\)\(p - A_(*)\)+ G lt.eq\(1 + u\)\(s - u\).)$) Increasing $v - sigma$ to $v$ in the displayed fraction costs at most $p sigma lt.eq G$ on the left. As $L gt.eq p gt.eq 4$ and $1 - s lt.eq 1\/2 + v$, we obtain #formula("", $display(frac(2 v, 1 +\(1\/2 + v\)\/3 + v) lt.eq\(1.5 - v\)v .)$) This is impossible: $\(1.5 - v\)\(7 + 8 v\)= 10.5 + 5 v - 8 v^2 < 12$.

== Large last group
<ch-bands-large-last-group>
Let $s > 1\/2$ and $u < 1$. Take #formula("", $display(t = min\(1\,1\/2 + u\)\,#h(2em) b_0 = max\(1\/2\,b\)\,quad B' = beta + sigma\,quad D' = B' + t .)$) Apply #link(<ch-overlap-four-large-groups>)[the four-group argument] with $p + 1$ distinguished groups. We spell out all parameter changes. We obtain #formula("27", $display(Y lt.eq sum_(i lt.eq p + 1) { s\(beta + a_i\)+ D'\(a_i - s\)} + D' R -\(t - b_0\)_(+) +\(- Delta\)_(+)\/2 .)$) As in (8), groups with $a_i > 1$ can be removed first if $u > 1\/2$. All remaining degrees are at most $D'$. The outside mass exceeds $R$, so (9) still integrates, with error $g\(- Delta\)_(+)$. In the #link(<ch-overlap-paying-for-a-tail-row>)[proof for a tail row] use $T = max\(B\,beta\)+ f - d_(*)$. Then (10) becomes $T - g gt.eq a_i + p s + b_0 - 1 - 2 u gt.eq a_i$. This gives (11) with the same proof and the claimed error in (9). For #link(<ch-overlap-checking-all-payments>)[the payments] there are at most $p$ later labels, so now $m lt.eq p d$ and $e lt.eq\(p - 1\)d$. Thus $beta gt.eq p - 1$ gives $beta min\(d\,e\)gt.eq t e$, the only change to (13). This proves (27).

The extra cost in (27) after removing $X Delta$ is at most #formula("", $display(\(X -\(p + 1\)s\)sigma +\(- Delta\)_(+)\/2 lt.eq\(p + 2\)sigma\/2 +\(- Delta\)_(+)\/2 lt.eq G\,)$) strictly below $G$ if $G > 0$, by (25) and $\(p + 2\)\/\(2\(p + u\)\)+ 1\/\(p + 2 u\)< 1$. Use (14) with #formula("", $display(b_0 gt.eq b_(*) + s delta\,#h(2em) b_(*) = p + u + u^2 -\(s + t\)\(p + u\)+\(p + 1\)s t .)$) The first inequality is strict if $G > 0$. This $b_(*)$ is at least the value for $p = 3$ since $\(1 - s\)\(1 - t\)gt.eq 0$. In particular $b_(*) gt.eq max\(u\,1\/2\)$: for $u gt.eq 1\/2$ use $s gt.eq u$, for $1\/3 lt.eq u < 1\/2$ use $s > 1\/2$, and for $u < 1\/3$ the $p = 3$ expression at $s = 1$ is $\(1 + u\)\/2$.

We must rule out $G > 0$ or $u eq.not 1\/2$. In either case $b = b_0 > 1\/2$. If $s = u$ we have $delta = 0$, $b = s$, contradicting (26) for $lambda > 1$. For $s > u$ use $lambda = 1\/\[2\(1 - b\)\]$ there ($b lt.eq s < 1$). This gives #formula("", $display(0 lt.eq 1 / 2\(s^2 - u^2\)-\(b - 1\/2\)\(p -\(p + 1\)u + s\)+\(b + s\/2 - 1\)delta .)$) For $b gt.eq 7\/10$ use $delta lt.eq p + u -\(p + 1\)s$ as before. The right side is at most $\(s - u\)\(\(s + u\)\/2 -\(p + 2\)\(b - 1\/2\)\)< 0$. For $b < 7\/10$ we have $u < 7\/10$, and as in (15) we would need #formula("", $display(0 lt.eq\(s^2 - u^2\)\/2 -\(b_(*) - 1\/2\)\(p -\(p + 1\)u + s\).)$) Its right side is convex in $s$ since $u > 1\/p$ and the coefficient of $s$ in $b_(*)$ is $1 - u$ for $u gt.eq 1\/2$ and $p u -\(p - 1\)\/2$ otherwise, in either case at most $1\/2$. At $s = max\(1\/2\,u\)$ the right side is strictly negative unless $u = 1\/2$, in which case it is zero. For $s = 1$ and $u gt.eq 1\/3$ it suffices to use $p = 3$: at $1\/3 lt.eq u lt.eq 1\/2$ the bound is $\(1 - u\)\(1 - 3 u\)\/2 lt.eq 0$, and at $u gt.eq 1\/2$ it is $-\(1 - u\)\(1.5 - 4.5 u + 4 u^2\)< 0$. For $u < 1\/3$, $b_(*)\(1\)=\(1 + u\)\/2$, so at $s = 1$ we obtain $\(1 - u\)\(1 - p u\)\/2 < 0$. Since $s < 1$ and $s > max\(1\/2\,u\)$, this proves the contradiction and finishes the matrix estimate.

== Reduction to the larger ordinary matrix
<ch-bands-reduction-to-the-larger-ordinary-matrix>
Normalize the assumed avoiding coloring by $z$ as in #link(<ch-burr-normalization>)[BURR], again using the same letters after rescaling. Write #formula("", $display(M = 2 p + 2 + d\,quad 0 lt.eq d lt.eq 1\,quad N = p\(p + 2\)+\(p + 2\)d\,quad n gt.eq N\,quad a + b = 1\,quad a lt.eq b .)$) To distinguish the two normalizations, in this section write $V = M - 1 - r$ for the parameter called $beta$ in MATRICES, where $x\,y$ are the two cover sizes and $r = x + y$. Retain $N + a - y$ columns of the ordinary matrix on the $x$ rows covering that side, including the matched columns. As in #link(<ch-burr-normalization>)[BURR] we have $N + a - y > x$ and $V > 0$. Set #formula("", $display(A = a\/b\,quad P = y\/b\,quad H = d\/b\,quad X = x\/b = p + 1 + u\,quad Delta =\(2 p + 1\)A + H - P .)$) After dividing by $b$ we have #formula("", $display(beta = V\/b & = p - u + Delta\,\
Y & = p\(p + 2\)+\(p + 1\)^2 A +\(p + 2\)H - P\,\
G & = Y - p\(p + 2\)- X Delta = p^2 A +\(p + 1\)H -\(p + u\)Delta .)$) By the matching, $G lt.eq 1 - u^2$. Choose $D$ by #formula("", $display(D = p + 1\/2 + Delta + sigma\,#h(2em) sigma =\(eta - Delta\)_(+))$) where $eta$ will ensure (1) of OVERLAP.

=== One nonpositive side
<ch-bands-one-nonpositive-side>
If $a lt.eq 0$, take $eta =\(p + 1\)A + H\/2$ by #link(<ch-matrices-sets-of-rows-with-small-neighborhoods>)[MATRICES (4)], using $k_i lt.eq y$. Put $D_0 = p + 1\/2 + eta$. Then $X D_0 gt.eq Y > X$ and $P lt.eq\(2 p + 1\)\(1 + A\)+ H - X$. Thus #formula("", $display(\(D_0 - 1\)X gt.eq p^2 - 1 + p^2 A +\(p + 1\)H > p\(D_0 - 1\)\,)$) since the difference is $p\/2 - 1 - p A +\(p\/2 + 1\)H > 0$. So $X > p$. In particular $G gt.eq\(p + 2 - X\)H +\(X - 1\)P$. As $H lt.eq 1$, $X > p + 2$ would contradict $G lt.eq 1 - u^2$. Hence $P lt.eq 1\/\(X - 1\)< 1$, and #formula("", $display(Y -\(p + 1\)D_0 =\(p - 1\)\/2 +\(p + 3\)H\/2 - P > 0)$) proves $u > 0$.

Now $G gt.eq\(p + u\)sigma$, since when $sigma > 0$ #formula("", $display(G -\(p + u\)sigma =\(p^2 -\(p + u\)\(p + 1\)\)A +\(p + 1 -\(p + u\)\/2\)H gt.eq 0 .)$) Also $G +\(p\/2 + u\)Delta =\(p\/2\)\(P - A\)+\(p\/2 + 1\)H gt.eq 0$. This implies $beta gt.eq p - 1$ by $G lt.eq 1 - u^2$. So (25) applies.

=== Two positive sides
<ch-bands-two-positive-sides>
For $a > 0$ use the upper estimates on the losses in #link(<ch-matrices-loss-in-the-two-directions>)[MATRICES] #formula("", $display(I = x V - b\(N + a - r\)\,#h(2em) J = y V - a\(N + b - r\))$) as $n gt.eq N$. Write $h = V - p$ and $Q = 1 - h^2 - d\(1 - h\)$. Then #formula("", $display(0 lt.eq I + J = Q - 2 a b lt.eq b Q\,quad Q =\(1 - d + h\)\(1 - h\)> 0\,quad d - 1 < h < 1\,#h(2em) r = p + 1 + d - h .)$) In particular $beta > p - 1$. Both $X > p$ and $y\/a > p$ since #formula("", $display(X = 1 + frac(p^2 +\(p + 1\)d - b + I\/b, V)\,#h(2em) y\/a = 1 + T + J\/\(a V\)\,#h(2em) T = frac(p^2 +\(p + 1\)d - a, V) .)$)

First $h < 0$. Indeed the directional inequality (3) of MATRICES gives #formula("", $display(1 + 2 h - d + y - 3 a = V + 2 b - a - x lt.eq\(2 + a\/V\)I\/x + J\/V lt.eq 3 I\/\(4 b\)+ J\/\(2 b\)lt.eq 3 Q\/4 .)$) Here $p gt.eq 4$, $x > p b$, $V > p - 1$. Since $y > 3 a$ and $1 + 2 h - d = Q + h\(2 - d + h\)$, this forces $h < 0$.

Next $u > 0$. Otherwise the identity $V u = - p h +\(p + 1\)d - b + I\/b$ gives $I\/b lt.eq 1 + p h$. But the same directional inequality gives #formula("", $display(1 + h lt.eq 1 + h +\(p - 2\)a - b u lt.eq 3 I\/\(4 b\)+ J\/\(2 b\)lt.eq 1\/2 +\(1 + p h\)\/4 < 1 + h .)$) For the last strict inequality use $p gt.eq 4$ and $h < 0$.

We also have $y > a r$. Otherwise $J lt.eq a\(a - h^2 - d\(1 - h\)\)$ and the reverse direction of (3) gives, using $y > 3 a$ and $I lt.eq b$, #formula("", $display(2 - a +\(1 + a\)h - a d lt.eq V + 3 a - 1 - y lt.eq\(5\/6\)\(a - h^2 - d\(1 - h\)\)+ b\/2 .)$) The difference left minus right is at least $3\/2 - 4 a\/3 +\(1 + a\)h + 5 h^2\/6 gt.eq\(5\(1 + h\)^2 - h\)\/6 > 0$. This is impossible. Thus $u < r - p - 1 = d - h < 1$ and $y > a X$. Consequently #formula("", $display(b G =\(p + u\)y - a\[p^2 + p +\(2 p + 1\)u\]+\(1 - u\)d > a u^2 +\(1 - u\)d > 0 .)$)

Take $eta =\(p + 1 - T\/2\)A + H\/2$. Indeed $k_i lt.eq a + J\/V = y - a T$ by MATRICES, proving the required witness bound. Now $V\(T - p\)= p\(d - h\)+ d - a > p u - a$, so $T > p + u - a\/\(p - 1\)$. If $sigma > 0$ then #formula("", $display(b\(G -\(p + u\)sigma\)= a\[p^2 -\(p + u\)\(p + 1 - T\/2\)\]+\[p + 1 -\(p + u\)\/2\]d > 0 .)$) The square bracket multiplying $a$ exceeds $p^2\/2 - 9\(p + 1\)\/8 > 0$, using $a\/\(p - 1\)< 1\/4$. Finally $G +\(p + u\)Delta = p^2 A +\(p + 1\)H > 0$, so (25) again applies.

== Reading off the equality cases
<ch-bands-reading-off-the-equality-cases>
The matrix estimate gives $G = 0$. In the one nonpositive case this forces $a = y = 0$ and either $d = 0$ or $u = 1$. Indeed the coefficient of $A$ in $G$ after expanding $Delta$ is strictly negative since $X > p$. The two-positive case was strictly excluded. There can be no columns beyond those retained: an increase of $Y$ would put the matrix back in (25) with $G > 0$.

If $d = 0$ we have $Delta = sigma = 0$. Then $u = 1\/2$ would require $z$ even by integrality of the original number of rows. In that case the parity restriction is automatic. Otherwise $u = 1$, giving $j$ full groups on disjoint supports. In integer units each group has $z$ rows and $t_0 = M - j z$ columns. As in #link(<ch-burr-equality-and-parity>)[the five-group parity argument], each marked row needs at least $\(j - 1\)z - t_0$ exterior blue links to the other groups by the red cap. All these links contribute to its residual matching, so it has at most $M - z - 2 t_0 =\(j - 1\)z - t_0$. Their degree sum must be even. This proves (24).

#pagebreak(weak:true)
#small(tint:ocean)[16 #h(6pt) / #h(6pt) SLICE]
#v(-3pt)
= Equal inclusion on a weighted slice
<ch-slice>
== The inequality
<ch-slice-the-inequality>
Take finitely many positive weights $a_i$ of sum $S$ and suppose $S\,z$ are integers with $0 < z < S$. Put $g = gcd\(S\,z\)$. Suppose there is a distribution on sets of weight exactly $z$ such that each index has inclusion probability $z\/S$. Then #formula("1", $display(sum_i a_i\(z - a_i\)med gt.eq med z^2 - g^2 .)$) Equivalently $sum_i a_i^2 lt.eq z\(S - z\)+ g^2$. The weights need not be integral.

The unique extremal multiset is obtained as follows. Start with $\(h\,l\)=\(z\,S - z\)$. Until $h = l$, take one weight $min\(h\,l\)$ and subtract it from the larger entry. At $\(g\,g\)$ take two weights $g$. To realize this multiset, start with the two equally likely singletons. Reversing a subtraction of $h$ from $l$, use the new singleton on an interval of length $h$ and the old choices in their original proportions in the remaining length $l$. To deal with $l < h$, complement the choices and interchange the entries, using the swapped pair for the recursion and complementing on return. This gives total time $S$, total selected weight $z$ at every point, each weight selected for time $z$. Every subtraction accounts for the decrease in $h l$ by the square of the weight taken, so equality holds.

== Deleting a large weight
<ch-slice-deleting-a-large-weight>
We give the proof with two pairs of variables. The first pair $\(h\,l\)$ will be the two lengths of time for which an index is present and absent. The second pair $\(X\,Y\)$ gives the selected and omitted total weights. Both pairs start at $\(z\,S - z\)$. Use a finite collection of weighted columns for time, so that points of zero mass play no role.

Suppose #formula("", $display(Pi_0 = sum_i a_i^2 - z\(S - z\)med gt.eq med g^2 .)$) For the surviving weights let $Pi = sum_i a_i^2 - X Y$. We keep a threshold $r$, initially zero. Only weights strictly greater than $r$ must have the two prescribed durations. We will prove there is always at least one such weight. In particular the largest remaining weight is at most $min\(X\,Y\)$, since it occurs and is omitted.

Stop at $h = l$. Otherwise if $Y < X$ complement the selections in all remaining columns and swap the two entries of each pair. This preserves $Pi$. With $Y gt.eq X$, delete a largest weight $w$ and all columns containing it. Write $e = X - w$. Make the updates #formula("", $display(\(X\,Y\)arrow.l\(X\,Y - w\)\,#h(2em) r arrow.l max\(r\,min\(w\,e\)\)\,#h(2em) K arrow.l K + w e .)$) Here $K$ starts at zero and $Pi = Pi_0 + K$, since $X w - w^2 = w e$. Every other weight occurring in a deleted column is at most $min\(w\,e\)$.

=== Survival
<ch-slice-survival>
We verify that a weight above the updated threshold $r'$ remains. Otherwise #formula("", $display(Pi' lt.eq r' X -\(Y - w\)\(X - r'\)\,#h(2em) Y - w gt.eq X - w = e .)$) If $r' = min\(w\,e\)$, then $w e = r'\(X - r'\)$, $e gt.eq r'$ and $X gt.eq 2 r'$. Consequently $Pi' - K' lt.eq\(r'\)^2 - e\(X - r'\)lt.eq 0$, impossible.

In the other case $r' = r > 0$. Let $Z$ be the selected weight when this threshold was first set. At that step the payment was $r\(Z - r\)$ and the deleted weight was at most $Z - r$. Thus $K gt.eq r\(Z - r\)$ and $w lt.eq Z - r$ by the choice of a largest weight at every step. It follows that #formula("", $display(Pi' - K' lt.eq r\(r - Z + X\)-\(X - w\)\(X - r + w\)lt.eq 0)$) since $X - w gt.eq r - Z + X$, $X - w gt.eq 0$ and $X - r + w gt.eq r$. Again this contradicts $Pi_0 > 0$.

=== Comparing the two pairs
<ch-slice-comparing-the-two-pairs>
A surviving weight above threshold avoids all the columns just deleted. It still occurs for time $h$ in the remaining time $l$, so $l gt.eq h$. As we did not stop, $l > h$. For all weights above threshold the new durations are therefore $\(h\,l - h\)$, both positive. In particular every subtraction has the correct direction in the time pair. The algorithm terminates with $\(h\,l\)=\(g\,g\)$.

Write $R = min\(X\,Y\)$ at termination, $a$ for the largest remaining weight and $E$ for the sum of the $e$ over deletions. We claim #formula("2", $display(R lt.eq g + E\/2 .)$) Track $m = min\(X\/h\,Y\/l\)$. It starts at one and is unchanged by a swap. At a deletion, before updating the variables, #formula("", $display(Y / l = h / l X / h + frac(l - h, l) frac(Y - w, l - h) - e / l .)$) Hence the new minimum is at most $m + e\/l$. Now $l > h$ at every deletion and both are multiples of $g$, so $l gt.eq 2 g$. The terminal minimum is $R\/g$, proving (2).

Finally $K gt.eq a E$ by the order of deletion. With $H = max\(X\,Y\)$ we have $a lt.eq R$ and #formula("", $display(g^2 lt.eq Pi_0 lt.eq a\(R + H\)- R H - a E lt.eq a\(R - E\)lt.eq a\(2 g - R\)lt.eq R\(2 g - R\)lt.eq g^2\,)$) where positivity forces $2 g - R > 0$. Hence $R = g$, $a = g$, $E = 0$ and all remaining weights equal $g$. No threshold was ever positive, the two pairs were identical throughout, and there are two weights left. This proves (1) and the uniqueness assertion.

== Other units and approximate inclusion
<ch-slice-other-units-and-approximate-inclusion>
For real $0 < z < S$ the condition implies $S\/z$ is rational. Indeed if $H$ is the column-by-index incidence matrix then $H x = upright(bold(1))$ with $x_i = a_i\/z$ and $H^top y = upright(bold(1))$ with $y$ given by the probabilities multiplied by $S\/z$. For every solution of the first system $sum x_i = sum y_c = S\/z$, and a rational solution exists by elimination. Scale so that $S\,z$ become integers. Thus if $S\/z = q\/p$ in lowest terms then $g$ in (1) can always be read as $z\/p$.

For a quantitative version keep the integer units. Suppose columns still have exact weight $z$, but the actual lengths of inclusion and exclusion for each index are within $A\,B$ of $h T\,l T$ respectively, where initially $h = z\,l = S - z$. For (1) and its necessary equality conditions it suffices that #formula("3", $display(h B + l A < g^2 T .)$) Here $T$ is a common positive scale. Continue to use $\(h\,l\)$ as target durations in these units. Swap $A\,B$ on complementation. After a removal use $\(A\,B + A\)$, since the deleted columns had length within $A$ of $h T$ and are disjoint from the support of every weight above the new threshold. The quantity $h B + l A$ is invariant. In particular $A + B < g T$, so every weight above threshold still occurs and is omitted. At a removal the survival proof applies without change. A surviving weight above threshold omits all the deleted columns, forcing $l T + B gt.eq h T - A$, hence $l gt.eq h$ as before. This proves the assertion.

== Integer columns for the extremal multiset
<ch-slice-integer-columns-for-the-extremal-multiset>
Take the Euclidean multiset for $\(z\,S - z\)$. For each weight prescribe an integer number $d_i$ of occurrences with $\|d_i - t\|lt.eq b$ for some $t > 0$. Suppose #formula("4", $display(N = frac(sum a_i d_i, z) med upright("is an integer")\,#h(2em) t > 2 S z b\/g^2 .)$) Then $N$ columns of weight $z$ realizing these counts exist. Also any multiple of $g$ between $0$ and $S$ is the weight of a subset of the multiset.

Indeed set $T = t\/z$ and use $A = b$, $B = b + S b\/z$ initially on the proposed counts $d_i\,N - d_i$. Thus (3) holds. Complement a proposed solution by replacing $d_i$ by $N - d_i$ and $z$ by $S - z$ when required by the Euclidean algorithm. To remove a full weight allocate its prescribed number of singleton columns, subtracting it from $N$ and keeping all other occurrence counts. At every stage the weighted count identity holds for the current selected total and the number of remaining columns. The same error updates as above keep all counts and complementary counts positive. The two final weights use singleton columns by the identity. Reversing the steps proves (4). For the subset assertion start with the two weights $g\,g$. Each weight added in reverse is a multiple of $g$ at most the sum of all previous weights, so there can be no gap in the list of attainable multiples.

=== Affine counts
<ch-slice-affine-counts>
When $z < S lt.eq 2 z$, a useful alternative to the size condition in (4) is #formula("", $display(d_i = t - z + a_i + eta_i\,#h(2em)\|eta_i\|lt.eq 2\,#h(2em) t gt.eq z\(10 + 10 log z\).)$) Again assume $N = sum a_i d_i\/z$ is integral. At a stage with pair $\(h\,l\)$ write $m_(*) = N\/\(h + l\)$ for the #strong[current] $N$. The current counts have the form $B + sigma a_i + xi_i$ with a common sign $sigma = plus.minus 1$ and $\|xi_i\|lt.eq 2$. Indeed removing a full weight does not change the other counts, and complementation reverses the sign and the errors. Since the weighted sum stays $h N$, the weighted mean is $h m_(*)$. All weights are at most $min\(h\,l\)$, so #formula("", $display(\|d_i - h m_(*)\|=\|N - d_i - l m_(*)\|lt.eq min\(h\,l\)+ 4 .)$) Complementation preserves $m_(*)$. Deleting weight $h < l$ changes it by at most $\(h + 4\)\/l lt.eq 5 h\/l$. Sum this bound using $h\/l lt.eq 2 log\(\(h + l\)\/l\)$. The total change is at most $10 log\(S\/\(2 g\)\)lt.eq 10 log z$, while $m_(*)$ starts at least $\(t - z - 2\)\/z$. Thus $m_(*) > 5$ throughout, so all counts and their complementary counts stay positive, justifying the same reversal.

== Collision probability
<ch-slice-collision-probability>
For a law on the $k$-subsets of an $N$-set, $0 < k < N$, suppose every element has marginal $k\/N$. The maximum probability that two independent samples agree is #formula("", $display(frac(k\(N - k\)+ gcd\(k\,N\)^2, N^2) .)$) Take the positive atom probabilities multiplied by $N$ as weights. A uniform element selects the atoms containing it, so (1) gives the upper bound. Conversely take the Euclidean multiset for $\(k\,N - k\)$ with $N$ unit columns from the equality construction. Each weight determines a $k$-subset of columns, to which we give that weight divided by $N$ as probability. Its marginals are $k\/N$. A repetition would increase the collision probability on merging the atoms, impossible by the bound. In particular the positive atom masses of any maximizer are determined.

#pagebreak(weak:true)
#small(tint:ocean)[17 #h(6pt) / #h(6pt) ROUND]
#v(-3pt)
= Replacing nearly equal rows by a single weight
<ch-round>
Here is a strengthening of #link(<ch-defect>)[the component reduction]. Retain its hypotheses, with $S = M - t$ active rows and $G = t S - z n$. We may assume $t > 4 G + 2 z$. There is a refinement of its components into groups of sizes $a_i$, with one representative per group, for which #formula("56", $display(P & = sum a_i\(z - a_i\)lt.eq G\,#h(2em) H = G - P\,\
sum_i a_i #scale(x: 120%, y: 120%)[$\|$] d_i -\(t - z + a_i\)#scale(x: 120%, y: 120%)[$\|$] & lt.eq 500 H\,\
sum_c lr(|sum_(i : thin c in A_i) a_i - z|) & lt.eq 500 H .)$) Here $A_i$ is the crossing neighborhood of the representative, $d_i =\|A_i\|$. At $H = 0$ no components were split. Controlling the errors by the #strong[unused] defect will let us handle the entire regime $t gt.double z^2$.

== Shortening the sets of rows
<ch-round-shortening-the-sets-of-rows>
For each active row $j$ put $h_j =\|N_j\|-\(t - z\)$, possibly negative. In the proof of #link(<ch-defect-components-of-the-rows>)[the partition] the set $F_j$ of active rows outside $C_j$ includes $j$ and satisfies #formula("", $display(\|N\(F_j\)\|lt.eq\|N_j\|+ q_j lt.eq t - z +\|F_j\|.)$) Mark every set as long initially, including singletons. Sets count with multiplicity, one per defining row.

Delete a row $j$ with $h_j < 0$ if $- h_j gt.eq 4 m_j$, where $m_j$ counts current long sets containing it. Set it aside as a separate singleton group and discard its own set. Delete $j$ from all other long sets. When at least half the original members of a long set have been deleted, replace it by the singleton of its defining row and drop its long mark. Repeat until no deletion applies. For each row $i$ surviving at the end write $k_i$ for the number of deletions in its set while marked long. Thus #formula("", $display(sum_(upright("deleted"))\(- h_j\)gt.eq 4 sum k_i .)$) Write $F'_i$ for the final sets and $h'_i = min\(h_i\,\|F'_i\|\)$ on the surviving rows. Then $\|F_i\\F'_i\|lt.eq 2 k_i$ and $0 lt.eq h_i - h'_i lt.eq 2 k_i$.

Form the graph in which every $F'_i$ is a clique and there are no other edges. Its connected components give the remaining groups. For a row $i$ in a group of size $a$ put $r_i = a - h'_i gt.eq 0$. By the defect identity #formula("", $display(H = sum_c\(deg\(c\)- z\)+ sum_(upright("deleted"))\(1 - h_j\)+ sum_(upright("surviving"))\(a - h_i\).)$) In particular it dominates #formula("", $display(sum_c\(deg\(c\)- z\)+ 1 / 2 sum_(upright("deleted"))\(1 - h_j\)+ sum r_i .)$) It also dominates $sum k_i + sum r_i$. With no deletions and $H = 0$ we have $h_i = a$ throughout and no row with $h_i lt.eq 0$, so the groups coincide with the original components.

== Errors within a group
<ch-round-errors-within-a-group>
Use distance $d\(i\,j\)=\|N_i triangle.stroked.t N_j\|$. A group of size $a$ has diameter at most $24 a$. Indeed when $i\,j$ are in a common surviving long set $F'_v$ their distance is at most #formula("", $display(4\|F'_v\|+\(- h_i\)_(+) +\(- h_j\)_(+) .)$) Along a shortest path, choose such a set for each edge. Nonconsecutive chosen sets are disjoint, or there would be a shorter path through their intersection. Thus their total size is at most $2 a$. Also no long set contains more than two vertices of this path. The sum of $m_j$ on the path is at most $2 a$ since there are at most $a$ long sets here. Use $\(- h_j\)_(+) lt.eq 4 m_j$ to get the claimed bound.

Put $R = sum r_i$ over the group. If $R gt.eq a^2\/8$, any representative has total distance at most $192 R$. Otherwise call rows with $r_i < a\/4$ good. More than half the rows are good. Choose a good representative $v$ minimizing $r_v + 2 k_v$. Each good $i$ has more than $3 a\/4$ rows in $F'_i$. Thus $F'_i$ and $F'_v$ meet in a row $j$ with $r_j lt.eq 2 R\/a$. We have #formula("", $display(d\(i\,v\)lt.eq r_i + 2 k_i + r_v + 2 k_v + 2 r_j .)$) Indeed the original support of a set still marked long has size at most $t - z + a + k_i$ for its defining row $i$. A singleton needs no distance estimate to its one member. For at most $4 R\/a$ other rows use the diameter bound. Consequently total distance to the representative is at most $200\(R + sum k_i\)$ in either case.

Summing this inequality gives at most $200 H$ changed incidences when each row gets its representative\'s neighborhood. This gives the column estimate in (56). For the row estimate add this same error to $sum\|a - h_i\|lt.eq sum r_i + 2 sum k_i + sum_(upright("deleted"))\(1 - h_j\)$. This proves (56).

== A cut after shortening
<ch-round-a-cut-after-shortening>
Assume the link budget $M - z - 2 t$ is zero. Consider any union of the new groups containing all deleted rows. Let $W$ be its order, $P_(*)$ the sum of $a\(z - a\)$ over its groups, $Delta$ its total row defect and $k = sum k_i$ over #strong[all] surviving rows. Then #formula("", $display(3 P_(*) + W\(z - W\)lt.eq 2 G .)$) Indeed $Delta - P_(*) gt.eq 4 k - 2 k = 2 k$ by the deletion rule. For each row $i$ outside, every blue neighbor across the cut is either in the row part of its residual cover, or in $F_i\\F'_i$. This gives at most $2 delta_i + 2 k_i$ such neighbors. Conversely each row inside has at least $S - W -\(t - delta_i\)= z - W + delta_i$ blue neighbors across the cut by its internal red degree cap. Hence #formula("", $display(W\(z - W\)+ Delta lt.eq 2\(G - Delta\)+ 2 k\,)$) which proves the claim. With no shortening the same bound holds on any union of the original components, with $k = 0$.

#pagebreak(weak:true)
#small(tint:ocean)[18 #h(6pt) / #h(6pt) ROBUST]
#v(-3pt)
= A weighted slice with errors in both directions
<ch-robust>
== Statement
<ch-robust-statement>
Let positive integer weights $a_i lt.eq z$ sum to $S > 2 z$. Use $n$ columns, in each of which some of the weights are selected. Write $d_i$ for the number of occurrences of weight $i$, and $f_c$ for the sum selected in column $c$. Put #formula("", $display(P = sum a_i\(z - a_i\)\,#h(2em) G = t S - z n\,#h(2em) H = G - P .)$) Suppose $P lt.eq G lt.eq z^2$, $b gt.eq 1$, $t gt.eq 1000 b z^2$, and #formula("57", $display(sum a_i\|d_i -\(t - z + a_i\)\|lt.eq b H\,#h(2em) sum\|f_c - z\|lt.eq b H .)$) Then $G gt.eq z^2 - gcd\(z\,S\)^2$. In case of equality $H = 0$ and the multiset of weights is the #link(<ch-slice>)[Euclidean one].

In the proof we will also use this slightly more general implication. Suppose $0 lt.eq G lt.eq 2 z^2$, $g = gcd\(S\,z\)$, $A = z^2 - P > 0$, $\|G - z^2\|lt.eq A$. If (57) holds with $b A$ in place of $b H$ under the same assumption on $t$, then $A lt.eq g^2$, with equality only for the Euclidean multiset.

Unlike the exact slice problem, we can lose entire columns to a deviation from the required sum. Treating every such column as unusable would give a much worse dependence on $z$.

== Algebra independent of the columns
<ch-robust-algebra-independent-of-the-columns>
Prove the more general implication first. Use the #link(<ch-slice-deleting-a-large-weight>)[deletion algorithm] on the weights, and simultaneously complement and restrict the columns in the same way. Both pairs $\(X\,Y\)$ and $\(h\,l\)$ start at $\(z\,S - z\)$. The former describes the target selected and omitted weights, the latter the ideal times in units of $T = t\/z$. At each stage orient both pairs by swapping if necessary so $X lt.eq Y$. Stop when $h = l$, #strong[after] checking that the largest remaining weight $w$ fits, i.e. $w lt.eq X$. For a deletion set $e = X - w$, remove the weight $w$ and its columns, and do #formula("", $display(Y arrow.l Y - w\,#h(2em) l arrow.l l - h\,#h(2em) K arrow.l K + w e .)$) The account $K$ starts at zero, and #formula("", $display(Pi = sum_(upright("remaining")) a_i^2 - X Y = A + K .)$) We will justify the fit and $h < l$ at every deletion inductively. Call a stage valid for the following calculations if both times are positive, $w$ fits and all earlier deletions were justified. At a valid stage #formula("", $display(0 < A + K lt.eq w\(X + Y\)- X Y = w^2 -\(X - w\)\(Y - w\)\,#h(2em) X\/2 < w lt.eq X .)$) Write $E = sum e_i$ over preceding deletions, with subscripts indicating their values at deletion. By decreasing order $w E lt.eq K < w^2$.

=== Relating times and weights
<ch-robust-relating-times-and-weights>
We need #formula("58", $display(w lt.eq h + l\,#h(2em) h lt.eq 6 w\,#h(2em)\|h Y - l X\|lt.eq sum_(i med upright("earlier")) h_i e_i .)$) For the first, suppose $w > h + l$. Then $X - h\,Y - l$ are positive with sum greater than $w > E$. In reverse, a swap interchanges the differences. An inverse deletion replaces one by their sum minus the corresponding $e_i$. Thus both stay positive and the sum stays greater than the remaining total of errors, impossible at the start. The determinant bound holds because a swap negates it and a deletion changes it by $h e$.

The larger of $X\/h\,Y\/l$ is at least one, by reversing the nonnegative linear maps with the errors subtracted. If $h > X$, then $Y gt.eq l$ and $\(h - X\)Y lt.eq h Y - l X$. Consequently at each valid stage #formula("", $display(h\/w lt.eq 2 + sum_(i med upright("earlier"))\(h_i\/w_i\)thin w_i e_i\/w^2 .)$) The same inequality with this fixed denominator $w^2$ holds throughout its prefix since $w_i gt.eq w$. Successive substitution gives $h\/w lt.eq 2 product_i\(1 + w_i e_i\/w^2\)lt.eq 2 exp\(K\/w^2\)< 6$.

=== Before the next weight is known to fit
<ch-robust-before-the-next-weight-is-known-to-fit>
After a valid deletion, take $r$ to be the largest $e_i$ so far, and write $v$ for the next largest weight. It exists since $Y gt.eq X > w\/2$ and $X + Y - w gt.eq X$. In terms of the quantities just #strong[before] the deletion, #formula("59", $display(v - r gt.eq A\/\(8 w\).)$) Indeed the survival calculation in SLICE gives $r\(X + Y - w\)- X\(Y - w\)-\(K + w e\)lt.eq 0$, since $r$ is its updated threshold. Thus $\(v - r\)\(X + Y - w\)gt.eq A$. This suffices if $X + Y - w lt.eq 4 X$. Otherwise, writing $K' = K + w e gt.eq r^2$, we have #formula("", $display(X - v lt.eq frac(X^2 - K' - A, X + Y - w) lt.eq\(X - r\)\/2 .)$) Also $A lt.eq X^2 - r^2$ if $r$ was already set, since then $K gt.eq r^2$. If $r = e$, use $X - r = w$. This proves (59). The estimates still hold if $v$ turns out not to fit.

We record another bound for a possible first failure of fit. Write $R$ for the smaller target weight at that new stage, $U$ for the larger one and $h'$ for the time paired with $R$. Assume $v > R$ and $h'\,l' > 0$ there. Then #formula("60", $display(A lt.eq 3 z\(v - R\)h' .)$) Before the first swap the smaller target stays $z$ until the other entry drops below $z$. Thus at a failure both targets are at most $z$. Denote all payments and errors up to the new stage by $K'\,E'$. We claim $K' gt.eq R\(R - h'\)$. This is immediate if $E' gt.eq R$ since $K' gt.eq v E'$.

Otherwise reconstruct both pairs in reverse from the new stage, beginning with $\(R\,U\)$ and $\(h'\,l'\)$. Carry the column vector $\(0\,1\)$ through the same linear swaps and additions as the time pair. At an inverse deletion adding the first coordinate to the second, let $c_i$ be the vector\'s first coordinate. The determinant of the difference of the pairs with this vector starts at $R - h'$ and ends at zero. A swap negates it and the inverse deletion changes it by $e_i c_i$, in absolute value. Thus $\|R - h'\|lt.eq sum e_i c_i$.

At each such reverse step $w_i gt.eq R c_i$. To see this take the weight pair minus $R$ times the carried vector. Its entries start at $R\,U - R gt.eq 0$. A swap exchanges them. Each new entry formed by addition is the sum of the entries minus $e_i$, so it is at least $R$ minus all errors spent to that point, and both stay nonnegative. This holds inductively since at least one entry has this lower bound. If $c_i gt.eq 2$, the first entry has been formed by addition, so before the step it is at least $e_i$. This says $X_i - e_i = w_i gt.eq R c_i$. For $c_i lt.eq 1$ use $w_i gt.eq v > R$. This proves the claim. Finally #formula("", $display(A lt.eq v\(R + U\)- R U - K' lt.eq\(v - R\)\(R + U\)+ R h' lt.eq 3 z\(v - R\)h')$) by integrality of the positive factors.

== Actual durations
<ch-robust-actual-durations>
Use a sign $sigma$, initially $+ 1$, and reference durations $B\,C$, initially $t - z\,n - t + z$. On complementation swap $B\,C$ and reverse the sign. The actual length of selection of each remaining weight $v$ is written #formula("", $display(B + sigma v + xi_v .)$) At a deletion of $w$ subtract its actual length $d$ from $C$ alone. In particular $B + C$ counts the remaining columns. An error $xi_v$ is negated on complementation and decreases by the number of its overlaps with a deleted weight. The absolute load error on every retained column is unchanged by either operation since the weights still sum to the two targets combined.

=== Controlling all selected errors
<ch-robust-controlling-all-selected-errors>
At any valid stage, count the errors $xi_i$ at each preceding deletion, including also the present error of $w$. Then #formula("61", $display(sum_i w_i\|xi_i\|lt.eq 3 b\(A + K\)lt.eq 3 b w^2 .)$) The starting errors contribute at most $b A$. Consider a column of absolute error $d_0$ removed at an earlier deletion $j$. The sum of all later weights now counted in (61) that then occurred on it is at most $e_j + d_0$. If it is nonzero, take one such weight $w_i$. Then $d_0 gt.eq w_i - e_j > 0$, since at its own valid stage $w_i^2 gt.eq A + K_i gt.eq A + e_j^2$, where $K_i$ is the account before deletion $i$. If $w_i gt.eq 2 e_j$, the total on the column is at most $2 d_0$. Otherwise $A lt.eq w_i^2 - e_j^2 lt.eq 3 e_j d_0$, so $e_j lt.eq\(3 K\/A\)d_0$. Summing over disjoint removed columns using (57) gives (61).

Just after a deletion, for the new maximum $v$ even before checking fit, (59) gives #formula("62", $display(\|xi_v\|lt.eq 16 b w .)$) Indeed its initial error is at most $b A\/v$. Every lost occurrence of $v$ had load error at least $v - r$, so their total is at most $b A\/\(v - r\)$.

=== Drift of the reference times
<ch-robust-drift-of-the-reference-times>
At a valid stage the identity #formula("63", $display(sigma\(l B - h C\)= G - z^2 - 1 / 2 (h Y + l X + sum_(i med upright("earlier")) h_i e_i) + sum_(i med upright("earlier")) sigma_i h_i xi_i)$) holds. Initially both sides are $G - z S$. Swapping preserves both sides, and at a deletion each side increases by $h w + sigma h xi_w$. This identity accounts for the dependence of the prescribed duration on the weight.

Put $m_(*) =\(B + C\)\/\(h + l\)$. By (58), (61), (63) we have #formula("", $display(\|sigma\(l B - h C\)\|lt.eq l X +\(7 + 18 b\)w^2 .)$) Indeed $\|z^2 - G\|lt.eq A$, $\|h Y - l X\|lt.eq 6 K$ and $h_i lt.eq 6 w_i$. Divide by $h + l gt.eq w$ to obtain #formula("", $display(\|B - h m_(*)\|=\|C - l m_(*)\|lt.eq 27 b w\,#h(2em)\|d - h m_(*)\|lt.eq 32 b w .)$) At a justified deletion the change of $m_(*)$ is therefore at most $32 b w\/l$.

Before the first swap, $h = z$, $B = t - z$ and the actual deletion lengths are $t - e_i + xi_i$. Through any such deletion $sum e_i lt.eq z$ since $K + w e < w^2 + w\(z - w\)= w z$ and earlier weights are at least $w$. Also $sum\|xi_i\|lt.eq 3 b w$ by (61). Using $\|n - S T\|lt.eq 2 z$, this gives $\|B + C -\(h + l\)T\|lt.eq 8 b z$ up to the first swap. At that swap the weight sum is at most $2 z$. All subsequent deleted weights therefore sum to at most $2 z$, and the total target duration $h + l$ after a deletion is the preceding $l$, never increasing. Thus, summing the changes of $m_(*)$ from the first swap, #formula("", $display(\(h + l\)\|m_(*) - T\|lt.eq 72 b z .)$) At every valid stage $\|B - h T\|\,\|C - l T\|lt.eq 100 b z$ and the deletion length, if needed, differs from $h T$ by at most $110 b z$.

== Induction and endpoint
<ch-robust-induction-and-endpoint>
The initial stage fits. At a valid stage with $h eq.not l$ perform the deletion on weights and columns. The next largest weight is selected in the remaining columns for time $B + sigma v + xi_v$, with the updated error. Thus this duration differs from $h T$ by at most $120 b z$ by (62). The actual remaining time $C + B - d$ differs from $l T$ by at most $310 b z$. Consequently $l > h$, since $h\,l$ are distinct integers and $T gt.eq 1000 b z$. This justifies the new positive time pair.

Before any swap the new maximum\'s omitted duration therefore differs from $\(l - h\)T$ by at most $430 b z$. In either orientation both of its durations are at least half the corresponding target times in units of $T$. If the new maximum did not fit, we would have #formula("", $display(\(v - R\)h' T\/2 lt.eq b A lt.eq 3 b z\(v - R\)h')$) by (60) and the retained load errors. This contradicts the choice of $T$. Thus all steps are justified.

We reach $\(h\,l\)=\(g\,g\)$. Apply the #link(<ch-slice-comparing-the-two-pairs>)[minimum-ratio comparison], which uses only fit, the two numerical updates and $l > h$ at each deletion. It gives $A lt.eq g^2$ and the stated equality condition.

For the main assertion suppose $G lt.eq z^2 - g^2$. Then $A = z^2 - G + H gt.eq g^2 + H$, so $\|G - z^2\|lt.eq A$ and $H lt.eq A$. The general implication gives $A = g^2$, $H = 0$ and equality throughout, as claimed.

#pagebreak(weak:true)
#small(tint:ocean)[19 #h(6pt) / #h(6pt) GCD]
#v(-3pt)
= The lower half at large ratios
<ch-gcd>
Put $M = m + 1$, $n = L - 1$, $z gt.eq 2$. Write the interval as #formula("", $display(M =\(2 p + 2\)z - d\,quad p gt.eq 4\,quad 0 < d < z\,#h(2em) n_0 =\(p + 2\)\(p z - d\).)$) All parameters are integers. Assume $M gt.eq min\(100 z^5\,2 dot.op 10^6 z^2\)$ and $L gt.eq 3 m$. For each integer $\(z - d\)\/2 < r lt.eq z$ put #formula("28", $display(t & =\(p + 1\)z - d - r\, & S & = M - t =\(p + 1\)z + r\,\
rho & = M - z - 2 t = 2 r - z + d\, & g & = gcd\(z\,r\)\,\
F_r & = d\(z - r\)- r^2 + g^2\,\
b_r & = ⌊frac(F_r - upright(bold(1))_(S rho med upright("odd")), z)⌋ .)$) Then the threshold is #formula("29", $display(R\(S_L^m\)gt.eq 2 L - 1 + z quad arrow.l.r.double quad n lt.eq n_0 + max_r b_r .)$) The proof for $rho > 0$ follows. The endpoint $rho = 0$, which is excluded from the maximum, is addressed in #link(<ch-zero>)[ZERO]. At $r = z$ this gives exactly the #link(<ch-groups>)[full groups] including the parity correction. Together with #link(<ch-bands>)[BANDS] this gives an explicit formula in place of the elimination in #link(<ch-period>)[PERIOD] for sufficiently large $M$.

== Upper bound for a given maximum degree
<ch-gcd-upper-bound-for-a-given-maximum-degree>
By the #link(<ch-period-reduction-to-one-side>)[one-sided reduction] it suffices to consider $n gt.eq n_0$, since $r = z$ is included. For clarity, the size assumption $M gt.eq 1000 z^2$ there can be reduced to $M gt.eq 800 z^2$, as needed at $z = 2$. Indeed $n_0 gt.eq\(M^2 - 9 z^2\)\/\(4 z\)gt.eq M^2\/\(5 z\)gt.eq 8 m$, $z n_0\/\(2 m\)gt.eq M^2\/\(10 m\)> 2 z\(z - 1\)$ and $p z - d gt.eq\(M - 3 z\)\/2 > 8 z\(z - 1\)+ 2 z$. If avoidance is possible then the maximum row degree $t$ lies between $p z - d$ and $floor.l\(M - z\)\/2 floor.r$. Thus it gives an integer $r$ as above, now allowing $2 r = z - d$. There are $S$ active rows. By #link(<ch-defect>)[DEFECT] and the gap bound there, or #link(<ch-groups>)[GROUPS], we have #formula("", $display(0 lt.eq G = t S - z n = z^2 - r^2 + d\(z - r\)- z\(n - n_0\)lt.eq 2 z\(z - 1\).)$) We claim #formula("30", $display(G gt.eq z^2 - g^2\,)$) and in case of equality each row in an original component of order $a$ has defect exactly $z - a$.

=== The quadratic size condition
<ch-gcd-the-quadratic-size-condition>
When $M gt.eq 2 dot.op 10^6 z^2$, we have $t gt.eq 750000 z^2$. Use #link(<ch-round>)[ROUND] and its refinement of the components. For $G lt.eq z^2 - g^2$ its estimates (56) are the hypotheses of #link(<ch-robust>)[ROBUST] with $b = 500$. This proves (30), with equality forcing $H = 0$. Thus all original components are intact, and every row has its minimum defect.

=== The alternative size condition
<ch-gcd-the-alternative-size-condition>
For $M gt.eq 100 z^5$ here is a shorter argument, also useful for small $z$.

We check the error in using #link(<ch-slice>)[the slice inequality]. The case $r = z$ is immediate. Suppose $r < z$. Discard the $B lt.eq\(z + 1\)G$ columns not composed of whole components with total weight $z$. Write $T = t\/z$ and $C =\(z + 2\)G$. Each component now occurs between $t - C$ and $t$ times, and the number of columns differs from $S T$ by $B + G\/z lt.eq C$. A direct use of the approximate inequality would depend on $S$. We give the uniform estimate.

Components of size at most $z\/2$ have total mass at most $2 G\/z < 4 z$. Start the algorithm of SLICE by deleting the $p - 4$ heaviest components, each heavier than $z\/2$, leaving at least one more such component. These deletions require no swap: the remaining weight is always at least $5 z + r$. The threshold stays below $z\/2$, and all surviving weights above threshold avoid all previously deleted columns. The total shortfall from $t$ in the occurrences of the deleted components is at most $2\(B + G\/z\)$. Indeed after weighting each shortfall by its component size, even the sum over all components is just $z B + G$.

We now have target durations $\(h\,l\)=\(z\,4 z + r\)$ in units of $T$. The actual remaining time differs from $\(5 z + r\)T$ by at most $3 C$, and for each weight above threshold the occurrence count differs from $t$ by at most $C$. Thus $A = C$, $B' = 4 C$ suffice as inclusion and omission errors. They give #formula("", $display(h B' + l A lt.eq 9 z C < T lt.eq g^2 T)$) by $t gt.eq\(M - 3 z\)\/2$ and $M gt.eq 100 z^5$. The rest of #link(<ch-slice-other-units-and-approximate-inclusion>)[the proof] applies with no changes. The first deletions are included in $K\,E$ and in the minimum-ratio comparison. This proves $sum a_i\(z - a_i\)gt.eq z^2 - g^2$ for the original components. Since $delta_i gt.eq z - a$ in every component of order $a$, (30) and its equality claim follow.

=== Exact defect and parity
<ch-gcd-exact-defect-and-parity>
For a row of defect $delta_i$ in a component of order $a$, all its blue neighbors in other active components are in the row part of its residual cover, by the definition of the components. Thus their number is at most $rho + 2 delta_i$. The red degree bound gives the lower estimate #formula("", $display(S - a -\(t - delta_i\)= rho + z - a + delta_i .)$) If $G = z^2 - g^2$, every row has $delta_i = z - a$ by (30). The two estimates agree and the sum of the exterior degrees must be even. Thus $S rho$ is even. Substitution in $G$ proves $n lt.eq n_0 + b_r$ for each $r$ with $rho > 0$.

== Realization for every positive link budget
<ch-gcd-realization-for-every-positive-link-budget>
The case $r = z$ follows from #link(<ch-groups>)[GROUPS]. Fix $r < z$ with $rho > 0$ and $b_r gt.eq 0$, and first take $n = n_0 + b_r$. Use the #link(<ch-cut-the-local-test>)[two sides] of orders $n + z\,n$. Among $S$ active rows take $p$ full groups of $z$ rows each. Each has a separate set of $t$ columns. The remaining $z + r$ rows form groups whose sizes are the Euclidean multiset for $\(z\,r\)$ in #link(<ch-slice>)[SLICE]. All rows of any one group will have identical neighborhoods of columns. The total of $a\(z - a\)$ over these groups is $z^2 - g^2$.

Write $epsilon.alt = upright(bold(1))_(S rho med upright("odd"))$ and $kappa = F_r - z b_r$. We have $epsilon.alt lt.eq kappa < z + epsilon.alt$, and $g$ divides $kappa$. In each residual group of size $a$ prescribe defect $delta = z - a$. When $epsilon.alt = 1$, $g$ is odd since it divides $S$. Increase the prescribed defect in one group of size $g$ by one. The total excess of the prescribed incidences over demand is now #formula("", $display(eta = kappa - epsilon.alt g\,#h(2em) 0 lt.eq eta < z .)$) By #link(<ch-slice-integer-columns-for-the-extremal-multiset>)[the subset assertion] choose residual groups with total size $eta$. Put them also on one column of a full group, creating degree $z + eta$ there. Thus on the $n - p t$ remaining columns prescribe each residual group $t - delta$ occurrences, less one if it was chosen. These counts have the form $t - z + a + eta_i$ with $- 2 lt.eq eta_i lt.eq 0$. Their weighted sum is $z\(n - p t\)$. The #link(<ch-slice-affine-counts>)[affine counts lemma] therefore gives integer columns meeting all demands with equality.

=== Internal colors
<ch-gcd-internal-colors>
Make every group a blue clique. All pairs inside the column side and all pairs incident to an inactive row inside the row side are blue. Between distinct active groups color all pairs red except for blue links. For a row of group size $a$, give it exactly #formula("31", $display(rho + z - a + delta)$) links, taking $delta = 0$ in full groups. The sum is even: it is $S rho + 2\(z^2 - g^2\)+ epsilon.alt g$. There are fewer than $2 z$ residual rows and each requests at most $4 z$ links. Give them all to distinct full-group rows. This is possible since $rho gt.eq 1$ and there are $p z$ such rows. The full-group rows have even remaining degree sum at least $p z - 8 z^2 > 4 rho\(z + rho\)$ and maximum degree at most $rho$. Use #link(<ch-period-realizing-the-links>)[the pairing and switching argument] on the full groups.

The red degree cap holds. Indeed each active row has internal red degree exactly $t - delta$ by (31), and all columns have crossing degree at least $z$. For the #link(<ch-cut-the-local-test>)[local matching test] at an active row, only the links can contribute since group mates have identical crossing neighborhoods. There are at most $rho + 2 delta$ links. Thus $2\(t - delta\)+ mu lt.eq M - z$. An inactive row has $mu lt.eq S lt.eq M - z$. At a column of degree $c$ we have $2 c + mu lt.eq S + c lt.eq M$ since $c < 2 z < t$. This proves avoidance.

To obtain any intermediate $n$ down to $n_0$, merge columns from disjoint pairs of full groups away from the one used for the excess, deleting one inactive row per merge, as in #link(<ch-period-periodic-correction>)[PERIOD]. There are enough groups since $b_r lt.eq d < z$. All smaller allowed $n$ follow from the case $r = z$.

#pagebreak(weak:true)
#small(tint:ocean)[20 #h(6pt) / #h(6pt) ZERO]
#v(-3pt)
= Why a zero link budget cannot improve the threshold
<ch-zero>
We finish the proof of #link(<ch-gcd>)[the formula] for its missing endpoint. Throughout, $rho = 0$, $d = z - 2 r > 0$, $1 lt.eq r < z\/2$, $g = gcd\(z\,r\)$. The case requires $z gt.eq 3$. Every larger integer $i lt.eq z$ has even positive budget $2\(i - r\)$, so there is no parity deduction. Suppose #formula("", $display(n gt.eq n_0 + 1 + b\,#h(2em) b = max_(r < i lt.eq z) ⌊frac(d\(z - i\)- i^2 + gcd\(z\,i\)^2, z)⌋ med gt.eq 0 .)$) We show this is impossible. The defect budget satisfies #formula("32", $display(z^2 - g^2 lt.eq G & lt.eq C = z^2 + d\(z - r\)- r^2 - z\(1 + b\)\,\
C & lt.eq z^2 + min\(z - 1\,r^2\).)$) Indeed $i = r + 1$ gives $C < z^2 + z + 1 - gcd\(z\,r + 1\)^2$ and $C equiv r^2 med mod med z$. Also $r < 2 z\/5$. Otherwise $g lt.eq z\/5$ and $C < 2 z^2 - 3 z r + r^2 lt.eq 24 z^2\/25$.

== Making the column sums exact
<ch-zero-making-the-column-sums-exact>
Take groups as follows. If $M gt.eq 100 z^5$, use the components of #link(<ch-defect>)[DEFECT], discarding $B lt.eq\(z + 1\)G$ columns as in #link(<ch-gcd-the-alternative-size-condition>)[GCD]. Otherwise $t gt.eq 750000 z^2$. Use the refined groups and representatives of #link(<ch-round>)[ROUND]. In the notation there #formula("", $display(H lt.eq 3 r^2 .)$) Indeed if $H > 3 r^2$, then $A = z^2 - P = H + z^2 - G > 2 H\/3$. Thus $A > g^2$, $\|G - z^2\|lt.eq A$ and $500 H lt.eq 750 A$. This contradicts the #link(<ch-robust-statement>)[general implication] with $b = 750$. Discard the $B lt.eq 500 H$ columns whose representative loads are not exactly $z$.

In either case all remaining columns consist of groups of total size $z$. Each group occurs at least $t - G - B$ and at most $t$ times, since its representative has defect at most $G$ and the original components have at least $t - G$ columns in common. We have #formula("", $display(B + G\/z < r t\/z\,#h(2em) 10\(B + G\)< t\/5 .)$) These follow from $G lt.eq 2 z^2$, using $t gt.eq\(100 z^5 - 3 z\)\/2$ in the first case and $B lt.eq 1500 r^2$ in the second.

== The remaining groups
<ch-zero-the-remaining-groups>
Remove the largest $p$ groups and all their occurrences. Each is heavier than $z\/2$. Otherwise the total weight at most $z\/2$ is at least $2 z + r$ and costs at least $z^2 + z r\/2 > C$ in $P$. Write the removed weights as $z - e_i$ and put #formula("", $display(x = max e_i\,quad D = sum e_i\,quad K = sum\(z - e_i\)e_i\,quad R = r + D\,quad W = z + R .)$) Thus $0 lt.eq x < z\/2$, $D gt.eq x$ and $K gt.eq D\(z - x\)$. Let $U$ be the sum of the squares of the remaining weights. By $P lt.eq G$ and #link(<ch-round-a-cut-after-shortening>)[the cut bound] on the remaining groups, which include every deleted singleton, #formula("33", $display(K + z W - U lt.eq G\,#h(2em) 3\(z W - U\)- W R lt.eq 2 G .)$)

The removed occurrences are disjoint. Their total shortfall from $p t$ is at most $2\(B + G\/z\)$, since the sum of shortfalls weighted by group size over #strong[all] groups is $z B + G$. So the number of remaining columns is between $\(z + r\)t\/z - B - G\/z$ and $\(z + r\)t\/z + 2\(B + G\/z\)$. This exceeds $t$ and is less than $3\(t - G - B\)\/2$ by $r < 2 z\/5$. Thus every remaining group is omitted somewhere, and has size at most $R$. Any two or three weights greater than $x$ have a common occurrence, as none occurred with any removed weight. If $a gt.eq b' gt.eq c$ are the three largest remaining weights, padded by zeros, this gives #formula("34", $display(a lt.eq A_0 = min\(R\,z - x\)\,#h(2em) a + b' lt.eq z\,#h(2em) c > x med arrow.r.double med a + b' + c lt.eq z .)$) Indeed if $b' lt.eq x$ the middle inequality uses $a lt.eq z - x$.

== An integer upper bound for the extra defect
<ch-zero-an-integer-upper-bound-for-the-extra-defect>
We have #formula("35", $display(C - z^2 lt.eq r\(ceil.l z\/2 ceil.r - r\)\,)$) strictly except possibly at $\(z\,r\)=\(7\,2\)\,\(11\,3\)$. Indeed $r < z\/4$ is immediate from (32). Take $r gt.eq z\/4$. When $z$ is even use $i = z\/2$ in $b$, giving $C - z^2 < d^2\/2 - r^2 lt.eq r d\/2$ since $d lt.eq 2 r$.

When $z$ is odd we have $d < 2 r$. For $d gt.eq 7$ the right side is at least $4 r > z$. When $d = 5$ it is $3 r$, enough for $r gt.eq 5$. At $r = 4$, $C - z^2$ is at most $16 med mod med 13 = 3$ by (32), leaving only $r = 3$ for this $d$. When $d = 3$, $C - z^2 lt.eq r + 6 - r^2 < 2 r$ for $r gt.eq 3$, leaving $r = 2$. For $d = 1$ even $b = 0$ would give $C - z^2 < 0$. At both remaining pairs $r^2$ gives (35).

== Incompatible real bounds
<ch-zero-incompatible-real-bounds>
Normalize lengths by $z$ and quadratic quantities by $z^2$, so now $z = 1$ and we reuse the other letters. Write $u$ for the reciprocal of the original $z$. Put $theta = 0$ for even original $z$, $theta = u\/2$ for odd. Thus $0 lt.eq theta lt.eq r\/2$, and $\|R - 1\/2\|gt.eq theta$ by integrality. Let $E = C - 1$. From (33) and (35), #formula("36", $display(R + D\(1 - x\)- U & lt.eq E lt.eq r\(1\/2 - r + theta\)\,\
1 + 2 R - R^2 - 3 U & lt.eq 2 E .)$) We seek a contradiction. Write $y = b'$.

#strong[If $c > x$], then #formula("", $display(U lt.eq max\(\(1 + R\)\/3\,R\).)$) For $a lt.eq 1\/3$ this is immediate. Otherwise use (34) to get #formula("", $display(U lt.eq a^2 + y^2 + min\(y\,1 - a - y\)\(1 + R - a - y\).)$) In $0 lt.eq y lt.eq min\(a\,1 - a\)$ this increases to $\(1 - a\)\/2$ and is convex afterwards. Consider $y =\(1 - a\)\/2$ or $y = min\(a\,1 - a\)$. Both expressions are convex in $a$ on each side of $1\/2$. At $a = 1\/3$ and, when admissible, $1\/2$ both satisfy the bound. At the upper endpoint $a = min\(R\,1\)$ the case $R gt.eq 1$ is immediate. For $1\/3 lt.eq R lt.eq 1\/2$ the differences from $\(1 + R\)\/3$ are $\(3 R - 1\)\(2 R - 1\)$ times $1\/6$ and $2\/3$. For $1\/2 lt.eq R < 1$ the values are $R^2 +\(1 - R\)\/2$ and $R^2 +\(1 - R\)^2$, both at most $R$.

For $R gt.eq 1\/2$ this gives $E gt.eq D\(1 - x\)>\(1\/2 + theta - r\)r$. For $R < 1\/2$ we get $2 E gt.eq R\(1 - R\)gt.eq r\(1 - r\)$ by (36), enough since $2 theta lt.eq r$. At the two exceptional pairs of (35), $2 theta < r$.

#strong[If $c lt.eq x$], maximize $a\(a - x\)+ y\(y - x\)$ subject to $a\,y lt.eq A_0$ and $a + y lt.eq 1$. We may bound a term with argument below $x$ by zero, since $x lt.eq A_0 lt.eq 1 - x$. Convexity on the edge $a + y = 1$ gives #formula("", $display(U lt.eq cases(delim: "{", 2 R^2 + x\(1 - R\)\, & R lt.eq 1\/2\,, A_0^2 +\(1 - A_0\)^2 + x R\, & R gt.eq 1\/2 .))$) For $R lt.eq 1\/2$, (36) now gives #formula("", $display(E gt.eq R\(1 - 2 R\)+ D - x + x r gt.eq R\(1 - 2 R\)+\(R - r\)r gt.eq r\(1\/2 - r\)+ r\(1\/2 - R\).)$) The last bound is the chord on $\[r\,1\/2\]$, strict inside. This contradicts (35), also at the two exceptional pairs, where $1\/2 - r > theta$.

For $R gt.eq 1\/2$ we get #formula("", $display(E gt.eq H =\(1 - x\)\(2 R - r\)- A_0^2 -\(1 - A_0\)^2 .)$) Put $v = 2 R - 1 gt.eq 2 theta$ and $w = 1 - 2 x > 0$. Then $v + w gt.eq 2 r$ since $x lt.eq D$, and $2 A_0 = 1 + min\(v\,w\)$. Directly #formula("", $display(2\(H - r\(1\/2 - r + theta\)\)=\(1 - r\)\(v + w - 2 r\)+ min\(v\,w\)\|v - w\|+ r\(v - 2 theta\)gt.eq 0 .)$) At an exceptional pair equality would force $0 < v = 2 theta < r$ and $w = 2 r - v > v$, making the middle term strictly positive. This final contradiction completes the proof of (29).

#pagebreak(weak:true)
#small(tint:ocean)[21 #h(6pt) / #h(6pt) CROSS]
#v(-3pt)
= A sharp inequality for two weight systems
<ch-cross>
== Theorem
<ch-cross-theorem>
Let a random subset $J$ of a finite set have the same inclusion probability $p in\(0\,1\)$ for every index. Give index $i$ two nonnegative weights $x_i\,y_i$. Suppose #formula("64", $display(x\(J\)lt.eq 1\,#h(2em) y\(J^c\)lt.eq 1 quad upright("almost surely") .)$) For coprime positive integers $h\,l$ with $p = h\/\(h + l\)$, #formula("65", $display(x dot.op y lt.eq 1 + frac(1, h l) .)$) For irrational $p$ the bound is one. Equality in (65) is attainable on a sufficiently large ground set. It requires #formula("", $display(h x = l y = b)$) where the positive entries of $b$ are the #link(<ch-slice-the-inequality>)[Euclidean multiset] for $\(h\,l\)$. Conversely these weights give equality whenever feasible.

In fact if $x dot.op y > 1$ then $p$ is rational and there is a vector $b$ of that form, supported where #strong[both] weights are positive, such that for #strong[all] subsets $A$ #formula("66", $display(x\(A\)lt.eq 1 med arrow.r.double med b\(A\)lt.eq h\,#h(2em) y\(A\)lt.eq 1 med arrow.r.double med b\(A\)lt.eq l .)$) Thus $b\(J\)= h$ on the support. Even when the bounds in (64) are not tight, the same support admits an exact weighting of Euclidean form. Moreover every distribution with equal inclusion probabilities satisfying (64) for these weights has this same $p$, by taking expectations of $b\(J\)$.

== Finding the exact weighting
<ch-cross-finding-the-exact-weighting>
We prove (66) by induction on the number of indices. By interchanging the weights and complementing $J$ we may suppose $p lt.eq 1\/2$. Write $T = sum y_i lt.eq 1\/\(1 - p\)$. Since every index occurs and is omitted, $x_i\,y_i lt.eq 1$.

For $0 < t < 1\/2$ put #formula("", $display(H = { i : x_i > 1 - t }\,#h(2em) L = { i : x_i lt.eq t } .)$) There exists such a $t$ with #formula("67", $display(y\(H\)+ T - y\(L\)> 2\,)$) since the integral of the left side over this interval is $sum x_i y_i > 1$. In particular $H$ is nonempty. Its $k$ members have disjoint occurrence events, and a member of $H$ cannot occur with any other index outside $L$.

If there are no other indices outside $L$, then $y\(H\)> 1$. Every set in the support meets $H$ exactly once, so $p = 1\/k$. Take $b = 1$ on $H$ and zero elsewhere. Every $i in H$ has $y_i > 0$, since $H\\{ i }$ is omitted when $i$ occurs. This proves (66).

Otherwise $\(k + 1\)p lt.eq 1$ and $T lt.eq\(k + 1\)\/k$. It follows from (67) that $y\(H\)> k thin y\(L\)$. Indeed #formula("", $display(y\(H\)- y\(L\)> 2 - T gt.eq frac(k - 1, k + 1) T gt.eq frac(k - 1, k + 1)\(y\(H\)+ y\(L\)\).)$) Choose $i in H$ with $y_i > y\(L\)$ and retain just the indices $j eq.not i$ with $x_j > 1 - x_i$. The discarded indices other than $i$ belong to $L$, so #formula("68", $display(sum_(upright("retained")) x_j y_j > 1 - x_i y_i -\(1 - x_i\)y_i = 1 - y_i .)$) No retained index occurs with $i$.

If $p = 1\/2$, all retained indices occur whenever $i$ does not, so the sum of their $x_j$ is at most one. By (68) some retained $j$ has $y_j > 1 - y_i$. This gives (66) using just $i\,j$ with weights one. Here $y_i > 0$ and $y_j > 0$ by construction.

If $p < 1\/2$, condition on the absence of $i$. The retained indices have common inclusion probability $p' = p\/\(1 - p\)$ and satisfy (64) with $x_j$ unchanged and $y_j$ replaced by $y_j\/\(1 - y_i\)$. The denominator is positive because some retained index has $y_j > 0$ by (68) and it is omitted with $i$ with positive probability. By induction $p'$ is rational and hence so is $p = h\/\(h + l\)$. The smaller problem has pair $\(h\,l - h\)$. Extend its vector by $b_i = h$, putting zero on all other discarded indices. This is the Euclidean recursion. A set obeying the $x$ constraint that contains $i$ misses all retained indices. A set obeying the $y$ constraint that contains $i$ has at most $1 - y_i$ left on the retained indices. For sets missing $i$ the $x$ assertion is inherited, and the $y$ assertion uses only that the remaining total of $b$ is $l$. This proves (66).

== From the exact weighting to the sharp bound
<ch-cross-from-the-exact-weighting-to-the-sharp-bound>
Fix the distribution. All feasible $x$ and all feasible $y$ form two compact polytopes, since every coordinate lies in $\[0\,1\]$. Maximize $x dot.op y$ on their product. Only a maximum greater than one requires proof. First take a maximizing pair of vertices, which exists by maximizing one linear functional at a time. Take $b$ from (66) at this pair. Then $b\/h$ is feasible for the first polytope, and it agrees with every tight inequality at $x$. Indeed $b\(J\)= h$ throughout the support, and $b_i = 0$ wherever $x_i = 0$. Thus $x = b\/h$ by extremality. Likewise $y = b\/l$. The sum of the squares of the Euclidean multiset is $h l + 1$ by telescoping the decrease in the product, proving (65). The construction with equality is the one in SLICE.

For any maximizing pair with this value, decompose both vectors as convex combinations of vertices with positive coefficients. Every pair in the product of the two decompositions must then attain the same maximum. Each such pair satisfies $h x = l y$, so both decompositions are trivial. This gives the full equality assertion.

== Two consequences
<ch-cross-two-consequences>
Taking $x_i = a_i\/z$ and $y_i = a_i\/\(S - z\)$ gives the exact slice inequality and all its equality cases. This is another proof independent of the two-pair argument in #link(<ch-slice>)[SLICE]. That argument also gives error bounds.

For two probability laws $mu\,nu$ on the $k$-subsets of an $N$-set with common uniform one-point marginals, use the union of their atoms as indices and let a uniform point select all atoms containing it. Then $x_A = N mu\(A\)\/k$ and $y_A = N nu\(A\)\/\(N - k\)$ satisfy (64). If the probability that two independent draws agree exceeds $k\(N - k\)\/N^2$, the two supports contain a #strong[common] Euclidean design. More precisely, some law supported on their intersection has uniform one-point marginals and collision probability $\(k\(N - k\)+ gcd\(k\,N\)^2\)\/N^2$. This follows by normalizing $b$ in (66) by $h + l$. In particular a single such law above the threshold can always be reweighted to attain the sharp bound after possibly discarding atoms.

=== Sharpness of the strict threshold
<ch-cross-sharpness-of-the-strict-threshold>
For every coprime pair $\(h\,l\)$ there is an example at $N = 3\(h + l\)$, $k = 3 h$ with $mu = nu$ meeting the threshold exactly and no such reweighting possible. Use the Euclidean recursion but at $\(1\,1\)$ take four half-weights on the vertices of $K_4$. The six columns are its edges, selecting the two endpoints. Reverse each subtraction of $a$ by adding $3 a$ columns selecting just the new weight $a$. Use complementation as before. Every weight occurs in $3 h$ columns, every column has load $h$, and the sum of squares is $h l$ since the initial value is one. Normalize by $h + l$ to form the law on subsets of columns.

The weights are uniquely forced even allowing zeros. Each singleton addition fixes its weight, complementation is reversible with the prescribed total mass and at the base the equations on all pairs force four halves. Thus this law has no Euclidean design in its support. In particular the strict inequality in (66)\'s hypothesis is essential for every rational marginal.

#pagebreak(weak:true)
#small(tint:ocean)[22 #h(6pt) / #h(6pt) LIMIT]
#v(-3pt)
= A limiting inequality for incidence matrices
<ch-limit>
== Compression theorem
<ch-limit-compression-theorem>
All matrices here have a common positive unit of mass for rows and columns. Use incidence mass equal to the product of their masses. The unit may vary along a sequence. Assume

- row mass $X arrow.r oo$, column mass $Y$, and a matching of the rows into the columns,
- column degrees at least $1$, row degrees at most $V + O\(1\)$ with $V arrow.r oo$,
- for each row $i$ a set $F_i$ containing it whose support has mass at most $V +\|F_i\|$,
- $P = X\(1 + V\)- Y = O\(1\)$.

Suppose $X - N arrow.r u in\[0\,1\]$ for integers $N$. Define $gamma\(u\)= 1\/k$ for a rational of reduced denominator $k$, and $0$ for an irrational. Then #formula("37", $display(liminf P gt.eq 1 - gamma\(u\)^2 .)$) In particular a limiting loss strictly less than one forces a rational limiting fractional part with bounded denominator. The argument pays for any overlaps of row sets using the matching, then uses #link(<ch-slice>)[equal inclusion] in a limit where even the number of large weights could diverge.

== Concentration on the unmatched columns
<ch-limit-concentration-on-the-unmatched-columns>
Fix the matching. Rescale the #strong[unmatched] columns to time by dividing their masses by $V$. Row $i$ has support $A_i$ in this time space of length $1 - b_i\/V$. Indeed $b_i gt.eq 0$, since $\|F_i\|$ matched columns are already in its set\'s support. Counting gives #formula("", $display(P = integral b_i thin d i + integral_(upright("unmatched"))\(deg\(c\)- 1\)thin d c\,)$) where $d c$ is original column mass. Thus time has total length $X - P\/V$ and load at least one, with integrated excess $O\(1\/V\)$.

Call a row good if $b_i lt.eq sqrt(V)$, and put $epsilon.alt = V^(- 1\/2)$. Bad rows have mass $O\(epsilon.alt\)$. Use distance $d\(i\,j\)=\|A_i triangle.stroked.t A_j\|$ in time. For good rows write $i tilde.op j$ if #formula("", $display(V d\(i\,j\)lt.eq b_i + b_j .)$) Every good member $j$ of $F_i$ satisfies $i tilde.op j$ since the unmatched support of $F_i$ has length at most one. Call the good rows related to $j$ its predecessors and write $w_j$ for their mass. Then #formula("38", $display(integral_(upright("good"))\(1 - w_j\)_(+) thin d j lt.eq P + O\(epsilon.alt\).)$) Indeed for any row $i$, at most $b_i$ of its matched neighbors are matched outside $F_i$. A bad row has at most $b_i + O\(1\)$ matched neighbors in total. Charge against the unit demands at columns matched to good rows.

We have #formula("39", $display(i tilde.op j med arrow.r.double med d\(i\,j\)lt.eq\(b_i + b_j\)\/V lt.eq 2 epsilon.alt .)$) A ball of radius $s < 1 - epsilon.alt$ among good rows has mass at most $\(1 + O\(1\/V\)\)\/\(1 - epsilon.alt - s\)$. Indeed each such row uses at least $1 - epsilon.alt - s$ of the support of the central row. Use the integrated excess on this support.

== Choosing the groups
<ch-limit-choosing-the-groups>
We partition the good rows into groups. Each will be represented by the support of one member. We require #formula("40", $display(sum a\(1 - a\)lt.eq P + o\(1\)\,#h(2em) sum_(upright("groups")) integral_(upright("group")) d\(i\,i_(*)\)thin d i = o\(1\)\,)$) where $a$ denotes group mass and $i_(*)$ its representative. The second estimate is over a diverging total mass.

Call a good row a core row if $w_j gt.eq 4\/5$. The other good rows have bounded total mass by (38). Two core rows at distance at most $1\/10$ have common predecessors of mass at least $2\/5$, since both predecessor sets lie in a ball of radius $1\/10 + 2 epsilon.alt$ of mass less than $6\/5$ for large $V$. Their distance is thus at most $4 epsilon.alt$ by (39).

Let $tau = sqrt(epsilon.alt)$. On good rows with $w_j gt.eq tau$ join pairs at distance at most $4 epsilon.alt$. For each connected component form a group by including also all good rows within $2 epsilon.alt$ of any of its vertices. These enlargements are disjoint. Put all other good rows in singletons. Thus each good row with $w_j gt.eq tau$ is grouped with all its predecessors, and the remaining rows have bounded mass. Integrating $1 - a lt.eq\(1 - w_j\)_(+)$ on the former and $1 - a lt.eq\(1 - w_j\)_(+) + tau$ on the latter gives the first part of (40).

Every group has diameter $o\(1\)$, uniformly. Indeed on a shortest path of the component, nonconsecutive vertices are at distance greater than $4 epsilon.alt$, hence have disjoint predecessor sets. At most $O\(1\/tau\)$ path vertices have no core predecessor, by the total mass off the core. For each other vertex mark a core predecessor. Successive marks along the path are at distance $O\(epsilon.alt\/tau\)= o\(1\)$. Thus all marks are within $4 epsilon.alt$ of the first, by the core distance property and induction. Even an unmarked portion of the path has length $O\(epsilon.alt\/tau\)$ in the metric. The same estimate holds for the enlarged groups.

In each group with core rows choose a core representative $i_(*)$ minimizing $b_(i_(*))$. For any core row $j$ there, average (39) over their common predecessors, all in the group. We get #formula("", $display(V d\(j\,i_(*)\)lt.eq 2 b_j + 5 integral_(upright("group")) b_i thin d i .)$) Group masses are bounded by the ball estimate, so integration over all core rows costs $O\(1\/V\)$ in distance. For the other good rows use their bounded mass and the diameter estimate, taking an arbitrary member if there is no core row. This proves (40).

== Passing to bounded total weight
<ch-limit-passing-to-bounded-total-weight>
Treat each group as a single weight $a$, selected during $A_(i_(*))$ for its representative. If the selection load is $f$, then #formula("", $display(integral\|f - 1\|= o\(1\)\,#h(2em) sum a\(1 -\|A_(i_(*))\|\)= o\(1\).)$) These follow from (40), the mass of bad rows and the initial error estimates. We may cap each $a$ at one. Indeed $sum\(a - 1\)_(+)\(1 - epsilon.alt\)lt.eq integral\(f - 1\)_(+)$ by integrating over active weights. The total removed is $o\(1\)$, which preserves all the estimates including (40).

Work along a subsequence attaining the lower limit in (37). It suffices to consider $0 < u < 1$ and $P arrow.r P_(*) < 1$. Pass further so #formula("", $display(sum a\(1 - a\)med arrow.r med P_0 lt.eq P_(*) .)$) The total weight is $N + u + o\(1\)$. The weights at most $3\/4$ have total mass at most $4 P_0 + o\(1\)$. Remove the largest $N - 6$ weights and all time when any of them is selected. Each exceeds $3\/4$ and there are still such weights left. Removed weights are written $1 - e_i$. Pass to a subsequence on which #formula("", $display(max e_i arrow.r x\,#h(2em) sum e_i arrow.r D\,#h(2em) sum e_i\(1 - e_i\)arrow.r K .)$) These are bounded since $1 - e_i > 3\/4$. The remaining time has length $6 + u + o\(1\)$. To see this, the sum of shortfalls from one among the removed durations is $o\(1\)$, and their overlap counted with multiplicity is $o\(1\)$, since whenever $k gt.eq 2$ are present, $f - 1 gt.eq 3 k\/4 - 1 gt.eq\(k - 1\)\/2$.

== The limiting deletion argument
<ch-limit-the-limiting-deletion-argument>
We give the details of a finite-subsequence argument for using the #link(<ch-slice>)[slice bound]. The target durations at this point are $\(h\,l\)=\(1\,5 + u\)$. Put $W = 6 + u + D$, the limiting remaining weight after removing $\(N - 6\)- sum e_i$ from the total $N + u + o\(1\)$. Pass to the limit of the two weights bounding selection and omission, initially $\(X'\,Y'\)=\(1\,W - 1\)$, with threshold $x$. At the finite stages use the actual remaining total in place of $W$ in this pair. The initial limiting value of the potential is #formula("", $display(Pi = lim sum_(upright("remaining")) a^2 -\(W - 1\)= 1 - P_0 + K .)$) Every remaining weight is at most $1 - x + o\(1\)$, some weight exceeds $3\/4$, and $K gt.eq x\(1 - x\)$.

The selected and omitted loads have integrated absolute errors $o\(1\)$ from the corresponding finite entries of this pair, by restriction to the remaining time. For every fixed $delta > 0$ all weights above $x + delta$ are present and absent for lengths $h + o\(1\)$ and $l + o\(1\)$ uniformly. Indeed they could overlap the removed weights for only $o\(1\)$ time, by the integrated excess.

Iterate the following operations, extracting subsequences for scalar limits as needed. The limiting largest weight $w$ is strictly above the current threshold. Initially this is true by $x lt.eq 1\/4$. It follows that $w lt.eq min\(X'\,Y'\)$ by its positive limiting durations and the error bounds. If $h = l$ stop. Otherwise swap the pairs by complementation if $Y' < X'$, then delete a largest weight and its occurrences, exactly as in SLICE. Subtract its actual weight from the second finite entry. The integrated error estimates persist by restriction. In the limit replace $Y'$ by $Y' - w$ and increase both $Pi$ and $K$ by $w\(X' - w\)$, so that $Pi - K = 1 - P_0 > 0$ throughout.

The limiting largest remaining weight must be strictly above the updated threshold. Indeed otherwise the bound on the sum of remaining squares by threshold times remaining weight holds in the limit, and the #link(<ch-slice-survival>)[survival calculation] gives a contradiction. For the inherited threshold use $Z = 1$. Every weight exceeding the new threshold by a fixed positive amount overlaps the deleted support for at most $o\(1\)$ time, by the integrated error bound, or there are no such weights by maximality. This gives the duration updates, forcing $l gt.eq h$, hence $l > h$ at a deletion.

The sum of remaining squares in the limit is always at least $1 - P_0$, so the largest limiting weight is at least $\(1 - P_0\)\/W$. Thus only finitely many steps are possible. We must reach equal target durations, so $u$ is rational by reversing the integer additions and swaps. The common terminal value is $g = gamma\(u\)$. Since the minimum ratio starts at one, #link(<ch-slice-comparing-the-two-pairs>)[the terminal comparison] gives $1 - P_0 + K_(upright("initial")) lt.eq g^2$, using just the payments since reaching bounded total weight. This proves (37).

#pagebreak(weak:true)
#small(tint:ocean)[23 #h(6pt) / #h(6pt) WAVES]
#v(-3pt)
= The second term for large numbers of subdivisions
<ch-waves>
== The limiting intervals
<ch-waves-the-limiting-intervals>
Put $n = L - 1$, $M = m + 1$. As in #link(<ch-gcd>)[GCD] let #formula("", $display(M =\(2 p + 2\)z - d\,#h(2em) 0 < d < z\,#h(2em) n_0 =\(p + 2\)\(p z - d\).)$) Consider $p\,z arrow.r oo$ with $d\/z arrow.r theta in\[0\,1\]$. If $R\(S_L^m\)gt.eq 2 L - 1 + z$ then #formula("41", $display(limsup frac(n - n_0, z) lt.eq f\(theta\)= cases(delim: "{", theta\(1 - 1\/q\)\, & theta < 1\,quad q = floor.l 2\/\(1 - theta\)floor.r\,, 2\, & theta = 1 .))$) At $theta = 1$ the upper bound 2 is just the quadratic bound. If also $p = o\(z\)$, the converse holds with a strict margin at every point of continuity: a limsup strictly below $f\(theta\)$ suffices for all sufficiently large indices. At $theta = 1 - 2\/q$ for an integer $q gt.eq 3$ this lower conclusion holds with the left limit $theta\(1 - 1\/\(q - 1\)\)$. At $theta = 1$ the left limit is one.

This contrasts with #link(<ch-gcd>)[the gcd formula] when $z$ is small compared with $p$. For example in the interior of a step with $q gt.eq 2$, a prime $z$ and $M gt.eq 100 z^5$ give a maximum normalized gain tending to $max\(0\,theta -\(1 - theta^2\)\/4\)$, strictly below $f\(theta\)$. Indeed all $r < z$ in (28) have gcd one, so take the least permitted $r$ or use $r = z$. In (41) the reciprocal $1\/q$ can be approached by rounding the group sizes because $p = o\(z\)$.

== Reduction to an ordinary matrix
<ch-waves-reduction-to-an-ordinary-matrix>
For the upper bound it suffices to consider $n gt.eq n_0$. Then $L gt.eq 3 m$ eventually. Divide all sizes by $z$ in this section, still using the same variable names. Write $M = 2 p + 2 - d$, $n = p\(p + 2\)-\(p + 2\)d + w$. By #link(<ch-cut-the-quadratic-bound>)[the quadratic bound], $w = O\(1\)$. Pass to limits as needed. Write $a lt.eq b$ for the shifts with $a + b = 1$, $x\,y$ for the cover sizes, $r = x + y$, $V = M - 1 - r$. Use #link(<ch-matrices>)[the two matrices], with losses #formula("", $display(I = x V - b\(n + a - r\)\,#h(2em) J = y V - a\(n + b - r\).)$) If $a lt.eq 0$, (7) of CUT gives $- a = O\(1\/p^2\)$ by comparing with $M^2\/4$ and using $n asymp p^2$. Then $I gt.eq 0$ by matched columns, $V > 0$ and $J gt.eq 0$ is immediate. When $a > 0$ the two losses are nonnegative as well. Write $r = p + 1 + u$. Then #formula("", $display(0 lt.eq I + J = r\(M - r\)- n - 2 a b = 1 - u^2 + d\(1 - u\)- w - 2 a b .)$) Thus $u = O\(1\)$, $I\,J = O\(1\)$, $V = p - d - u$, $x = b r + O\(1\/p\)$ and $y = a r + O\(1\/p\)$.

If $a > 0$, (3) of MATRICES gives #formula("", $display(1 - d - 2 u + a\(p - 2 + u\)= V + 2 b - a - x + O\(1\/p\)lt.eq O\(1\/p\).)$) In particular $a = O\(1\/p\)$. For $a lt.eq 0$ compare the average degree at least $V + b - I\/x$ in the first matrix with its maximum at most $\(M - b\)\/2$ by the local test. This gives $1 - d - 2 u - 3 a lt.eq O\(1\/p\)$. In both cases, writing $u_(*)$ for a subsequential limit, we have #formula("", $display(\(1 - theta\)\/2 lt.eq u_(*) lt.eq 1 .)$)

Divide the first ordinary matrix by $b$, so that the column demand is one and the witness allowance is $V\/b$ by (4) of MATRICES. The row mass is $x\/b = p + 1 + u + O\(1\/p\)$, the maximum degree is at most $\(M - b\)\/\(2 b\)= V\/b + O\(1\)$, and the loss is $I\/b^2$. Thus #link(<ch-limit>)[the compression theorem] gives #formula("42", $display(liminf I gt.eq 1 - gamma\(u_(*)\)^2\,#h(2em) limsup w lt.eq theta\(1 - u_(*)\)- u_(*)^2 + gamma\(u_(*)\)^2 .)$) These statements are along the given subsequence.

== Maximizing over rationals
<ch-waves-maximizing-over-rationals>
At $theta = 1$ the bound $w lt.eq 1 - u^2 + d\(1 - u\)- 2 a b$ already gives the assertion since $u_(*) gt.eq 0$. For $theta < 1$ we have $1\/\(q + 1\)<\(1 - theta\)\/2 lt.eq 1\/q$. If $u_(*) gt.eq 1\/q$ use $gamma\(u_(*)\)lt.eq u_(*)$. If $u_(*) = h\/k < 1\/q$ in lowest terms, then $k = q h + i$, $1 lt.eq i lt.eq h - 1$. Hence #formula("", $display(q\(h^2 - 1\)> theta i k\,)$) since $theta <\(q - 1\)\/\(q + 1\)$ and $k <\(q + 1\)h$. This is precisely the strict inequality needed in (42). For irrational $u_(*) < 1\/q$ use $theta\/\(q + 1\)+\(1\/\(q + 1\)\)^2 > theta\/q$. This proves (41) for $theta < 1$.

== Matching lower bounds
<ch-waves-matching-lower-bounds>
In the original integer units let $p = o\(z\)$. Fix an integer $k gt.eq 2$ such that $theta > 1 - 2\/k$. Then for $n_0 lt.eq n lt.eq n_0 +\(1 - 1\/k\)d - O_k\(p\)$ there is an avoiding coloring. In fact take $p$ full groups of size $z$ and $k + 1$ more of size $a = ceil.l z\/k ceil.r$. Put #formula("", $display(S = p z +\(k + 1\)a\,quad t = M - S\,quad rho = M - z - 2 t .)$) Then $rho\/z arrow.r theta - 1 + 2\/k > 0$. Use $t$ separate columns per full group. On the other columns let exactly one of the $k + 1$ remaining groups be omitted, in cyclic order, so the demand is met and column degrees are at most $z + k < t$. We may use up to #formula("", $display(n_(*) = p t + ⌊frac(k + 1, k) \( t - z + a - 1 \)⌋ = n_0 +\(1 - 1\/k\)d + O_k\(p\))$) columns in total. Each remaining row then has defect $delta gt.eq z - a + 1$. For $n_0 lt.eq n lt.eq n_(*)$ all defects are $O_k\(z\)$.

Use #link(<ch-gcd-internal-colors>)[the internal coloring]. In each nonfull group give a row $rho + z - a + delta$ links to full-group rows. Increase this by one at one row if necessary for even total link degree. There is room since $rho + z - a + delta + 1 lt.eq rho + 2 delta$. Assign the requested endpoints successively around a cyclic list of the $p z$ full-group rows. Each request is $O_k\(z\)$, so no pair is repeated, and each full-group row receives $O_k\(1 + z\/p\)= o\(rho\)$ links. Complete their degrees to $rho$ by #link(<ch-period-realizing-the-links>)[pairing and switching]. The red cap and matching test hold as before. Smaller $n$, down to $n_0 - 1$ and below, follow by #link(<ch-groups>)[GROUPS] or the Burr construction when the order is below its bound.

At $theta = 0$ use just the full groups. At $theta = 1$ take arbitrarily large fixed $k$. In fact on this end one can also use $p + 1$ full groups of size $z$ and $t' = floor.l\(M - z\)\/2 floor.r$ columns per group with no links. The internal red degree $p z$ is at most $t'$. The local test holds since $2 t' lt.eq M - z$ and $\(p + 1\)z + t' lt.eq M$. This yields a limiting gain of $2 - lambda\/2$ if $p\(1 - d\/z\)arrow.r lambda < oo$. To attain all intermediate orders in a strict margin, merge columns from two different groups using disjoint pairs of columns as in #link(<ch-period-periodic-correction>)[PERIOD]. The change in $n$ is $O\(z\)$ and $t'\/z arrow.r oo$. Thus the value 2 in (41) is attained on some sequences with $theta = 1$. At every other jump $1 - 2\/q$, sequences attaining the right-hand value can be obtained by diagonal selection from the interiors of the steps.

#pagebreak(weak:true)
#small(tint:ocean)[24 #h(6pt) / #h(6pt) STEP]
#v(-3pt)
= Resolving the jumps
<ch-step>
== Statement
<ch-step-statement>
Continue the notation of #link(<ch-waves>)[WAVES]. Suppose $p\,z arrow.r oo$ and $p = o\(z\)$. At each jump we give the sharp threshold $w_(*)$ for $w =\(n - n_0\)\/z$. Avoidance implies $limsup w lt.eq w_(*)$. Conversely if $limsup w < w_(*)$ there is an avoiding coloring at every sufficiently large index. The upper bounds hold even without $p = o\(z\)$.

- If $d\/z arrow.r 1$ and $p\(1 - d\/z\)arrow.r Lambda in\[0\,oo\]$, then #formula("", $display(w_(*) = max\(1\,2 - Lambda\/3\).)$)
- Take $q gt.eq 3$, $g = 1\/q$ and $theta = 1 - 2 g$. If $d\/z arrow.r theta$ and $p\(d\/z - theta\)arrow.r eta$ in the extended reals, put #formula("", $display(W_0 = 1 + g\,quad L_0 = W_0 theta\,quad A = theta\(1 - 1\/\(q - 1\)\)\,quad B = theta\(1 - g\)\,quad Delta = B - A = g^2\(q - 2\)\/\(q - 1\).)$) For $0 lt.eq s lt.eq Delta$ define $t\(s\)$ to be the #strong[smaller] solution of $t\(2 + g - t\)= 2 s$, and $F\(s\)= W_0 t\(s\)$. Then #formula("43", $display(w_(*) = B - min #scale(x: 120%, y: 120%)[$\($] { Delta } union { s in\[0\,Delta\]: med eta + 2 s + F\(s\)gt.eq L_0 } #scale(x: 120%, y: 120%)[$\)$] .)$) The interpolation in (43) uses the internal color of a small subset of a full group. Requiring every group to be a blue clique loses this option.

== Common upper-bound setup
<ch-step-common-upper-bound-setup>
Use the normalization of #link(<ch-waves-reduction-to-an-ordinary-matrix>)[WAVES] in all upper bounds: $z = 1$, $d$ denotes $d\/z$ of the statement, $w = n -\(p + 2\)\(p - d\)$. Work along a subsequence where $w$ has a limit above the left limit of the step. Then #formula("", $display(u arrow.r g\,#h(2em) p a = o\(1\)\,quad y = o\(1\)\,)$) using $g = 0$ at the last jump. Indeed for the last jump (42) forces $u_(*) = 0$. For a finite $q$, (42) with $u_(*) > g$ gives at most $A$ by #link(<ch-waves-maximizing-over-rationals>)[the rational maximization] with $q - 1$ in place of $q$, since the comparison for $h\/k$ still holds at this endpoint. Now use the directional inequality or $- a = O\(1\/p^2\)$ and $y = a r + O\(1\/p\)$.

For the first ordinary matrix, in the further units after dividing by $b$, write #formula("", $display(X = x\/b\,quad Y =\(n + a - y\)\/b\,quad beta = V\/b\,quad T = beta + 1\,quad P = X T - Y = I\/b^2\,quad D_(*) =\(M - b\)\/\(2 b\).)$) Thus $D_(*) = T + o\(1\)$ and $X - T = 1 + o\(1\)$. Use #link(<ch-limit-choosing-the-groups>)[the groups of good rows]. Delete the columns matched to bad rows, of mass $o\(1\)$. For each good row $i$ take the witness of #link(<ch-matrices-sets-of-rows-with-small-neighborhoods>)[\(4) in MATRICES] and discard its bad rows. Write $F_i$ for the projected set, $f_i =\|F_i\|$, $U_i$ for its support size in the remaining columns, $d_i$ for the row degree there, and $c_i$ for the mass of blue neighbors of $i$ among good rows outside $F_i$. We have #formula("44", $display(d_i lt.eq U_i lt.eq beta + f_i\,#h(2em) U_i + d_i + c_i lt.eq 2 D_(*) .)$) The first inequality uses the deleted matched columns. For the second keep the cost of the rows in the residual cover in the proof of (4) of MATRICES. It includes every one of the neighbors counted by $c_i$, and $k_i lt.eq y$ in that proof. The set $F_i$ itself contains only $i$ and blue neighbors.

Write $delta_i = T - d_i$. We have #formula("45", $display(integral_(upright("good"))\(delta_i\)_(+) lt.eq P + o\(1\).)$) Indeed every retained column needs one unit and the bad rows have degree at most $D_(*)$. This gives (45) with signed deficits. By (39) of LIMIT, when $f_i gt.eq tau$ the entire projected set belongs to the group of $i$. Thus $\(d_i - T\)_(+) lt.eq\(a_j - 1\)_(+)$ for group mass $a_j$, and the sum of the positive parts on the right over groups is $o\(1\)$ by #link(<ch-limit-passing-to-bounded-total-weight>)[the group cap]. This proves (45).

== The last jump
<ch-step-the-last-jump>
Put $N = p + 1$. Then $X = N + o\(1\)$ and $P lt.eq 2 - w + o\(1\)$ is bounded strictly below one. From $N$ different groups we can choose witnesses with $f_i gt.eq tau$ such that the sum of their positive row deficits is at most $P + o\(1\)$. Indeed call rows with $delta_i lt.eq 1 - tau$ eligible. Their mass is at least $N - P - o\(1\)$ by (45), and $f_i gt.eq tau$ for each. Thus they meet at least $N$ groups since the sum of the excesses over unit mass is $o\(1\)$. Take the cheapest row of each eligible group, then the $N$ cheapest of these representatives, with cost $\(delta_i\)_(+)$. Assign cost $1 - tau$ to groups without eligible rows. Capping each group mass at one loses $o\(1\)$ total mass, so the sum of the $N$ cheapest costs is at most the weighted total plus $o\(1\)$, since the total mass is $N + o\(1\)$. This proves the claim, breaking ties in favor of eligible groups.

The witnesses are disjoint and cover at least $N - P - o\(1\)$ rows. Hence their supports cover all remaining columns. Use (44) first with $U_i lt.eq beta + f_i$, then with $U_i lt.eq 2 D_(*) - d_i$. This gives #formula("", $display(Y lt.eq N T + o\(1\)\,#h(2em) Y lt.eq N\(2 D_(*) - T\)+ P + o\(1\).)$) But #formula("", $display(Y - N D_(*) = #scale(x: 120%, y: 120%)[$\($] w - 2 +\(p + 3\)\(1 - d\)\/2 + a - y - N a\/2 #scale(x: 120%, y: 120%)[$\)$]\/b .)$) Hence $Lambda$ must be finite and $2\(w - 2 + Lambda\/2\)lt.eq 2 - w + o\(1\)$, proving the upper bound.

== Realizing the last jump
<ch-step-realizing-the-last-jump>
For $Lambda < 3$, restore integer units, put $h = z - d$ and set #formula("", $display(N = p + 1\,quad e = floor.l h\/3 floor.r\,quad A' = ceil.l 2 e\/N ceil.r\,quad l = e - A'\,quad T' = p z + e + l .)$) Take $N$ groups of $z$ rows on $T'$ separate columns each, and $e$ extra rows. In a group each row omits $l$ of the columns, cycling through the column list continuously. In the first two groups leave $2 z$ columns apiece free of omissions, cycling through the rest. Thus each column has at most $l lt.eq e$ holes since $T' - 2 z gt.eq z$ for large $p$. Fill these with extra rows, in cyclic order through all holes, column by column. Extra degrees $d_j$ differ by at most one and are at most $\(p - 1\)z$, since $N z l lt.eq e\(p - 1\)z$. If $e = 0$ there are no extra rows.

Use blue inside each group and among the extra rows. Make the other pairs of active rows red except for $N z - d_j$ blue links from each extra row to group rows. Their total is $N z A'$, so cycling through the group rows gives $A'$ links to each, with no repeated pair. Complete the two sides as in #link(<ch-groups>)[GROUPS]. The red cap holds. Each group row has crossing degree $p z + e$, and residual matching at most $l + A' = e$, which suffices as $3 e lt.eq h$. At an extra row $2 d_j + mu lt.eq d_j + N z + e - 1 lt.eq 2 p z + h$. The column and inactive tests hold since $N z + e + z lt.eq M$ and each column has degree $z$.

Now $\(N T' - n_0\)\/z arrow.r 2 - Lambda\/3$ since $N A'\/z = o\(1\)$, and $N T' - n_0 lt.eq 2 z$. Merge pairs of the reserved columns from different groups to reach all intermediate values down to $n_0$, as in #link(<ch-period-periodic-correction>)[PERIOD]. For the bound one use #link(<ch-waves-matching-lower-bounds>)[WAVES].

== Finite jumps and the large groups
<ch-step-finite-jumps-and-the-large-groups>
Assume $q gt.eq 3$, $w arrow.r B - s > A$. Then $0 lt.eq s < Delta$. Write $C_0 = 1 - g^2$. All subsequent estimates on the upper bound are asymptotic. Pass to convergent subsequences for bounded real quantities as needed. For clarity, in identities between their #strong[limits] we omit $o\(1\)$. In particular #formula("46", $display(P + J = C_0 + s + o\(1\))$) by the loss identity in WAVES. Recall that $I\,J$ are in the first normalization.

Take the largest $p$ groups from LIMIT and call them the large groups. Write their masses as $a_j = 1 - e_j$, $D = lim sum e_j$, $K = lim sum a_j e_j$. Capping them at one or not does not affect these limits. The remaining good rows have limiting mass $W = W_0 + D$ and will be called the remaining rows. We record the following facts. #formula("47", $display(0 lt.eq D < min\(0.06\,g^2\)\,#h(2em) D\(1 - D\)lt.eq K lt.eq s\,\
upright("every remaining group has mass at most ") g + D + o\(1\)\,\
upright("any ") q upright(" remaining groups have total mass ") lt.eq 1 + o\(1\).)$)

To see this continue the #link(<ch-limit-the-limiting-deletion-argument>)[limiting deletion proof] until exactly $p$ weights have been deleted. This takes five further deletions since $N = p + 1$ in (37). Each subtracts duration one with no swap since the omitted weight is at least the target omitted duration. Each deleted limiting weight exceeds $1\/2$, or the new threshold would equal the deleted weight and no larger one could survive. Thus $K gt.eq D\/2$. At this point the weight and duration pairs are $\(1\,g + D\)$ and $\(1\,g\)$. Their minimum ratio is one. The same terminal comparison with only the subsequent payments now gives #formula("", $display(1 - P_0 + K lt.eq g^2\,#h(2em) P_0 lt.eq lim P lt.eq C_0 + s\,)$) where $P_0$ is the limiting group cost in LIMIT. Thus $K lt.eq s$, $D lt.eq 2 s$ and $D\(1 - D\)lt.eq K$. Here $Delta lt.eq 1\/18$ and $Delta < g^2\(1 - g^2\)$, so $D < 0.06$ and $D < g^2$. Every limiting weight above the threshold, which is at most $D$, is omitted for time $g$. This proves the individual bound of (47). Any $q$ such weights occur together for positive time, since $q g = 1 < 1 + g$. Use the integrated error bound to conclude that their sum is at most one. If one weight is at most $D$ then use $\(q - 1\)\(g + D\)+ D lt.eq 1$. This proves (47) uniformly, by extracting the largest remaining weights.

=== Defects on both sides of the cut
<ch-step-defects-on-both-sides-of-the-cut>
Use signed deficits and denote their limiting integrals over large groups and remaining rows by $H$ and $C_0 + Z$. We have #formula("48", $display(K lt.eq H\,#h(2em) Z gt.eq\(1 - g\)D\,#h(2em) H + Z + J lt.eq s .)$) In a group of mass $b'$ every projected witness has $f_i lt.eq b'$ unless $f_i < tau$. Only bounded mass lies in groups smaller than $tau$ by (38) and the grouping rule. Thus by (44) a collection of groups has integrated deficit at least its total mass minus the sum of the squares of its masses, up to $o\(1\)$. This gives $H gt.eq K$. For the remaining groups use their masses $b_j$ in decreasing order and write $v = lim b_q$ (padding with zeros). Their limiting sum of squares is at most #formula("", $display(v W +\(g + D\)\(1 - q v\) & = g + D + v { g -\(q - 1\)D }\
 & lt.eq g + g^2 + g D .)$) Indeed $v lt.eq g$ by (47), and we have bounded each of the first $q$ contributions in excess of $v b_j$ by $\(g + D\)\(b_j - v\)$ in the limit. This proves the bound on $Z$. The last inequality in (48) follows from (45) and (46).

== Paying for the columns
<ch-step-paying-for-the-columns>
In each large group of mass $a_j$ call a row regular if $f_i gt.eq a_j\/2$. Put #formula("", $display(L_j = integral_j\(beta + a_j - d_i\)thin d i\,#h(2em) S_j = max_(i med upright(r e g u l a r med i n) med j)\(beta + a_j - U_i\)\,#h(2em) S_(*) = lim sum S_j .)$) The integrands are nonnegative since every $f_i lt.eq a_j$ here. Their integrals sum to $H - K + o\(1\)lt.eq s + o\(1\)$, so every large group has regular rows, by $a_j > 0.93$ and (44). For a regular row its projected witness lies entirely within the group, and all rows there in its witness have degree at most $U_i$. Thus $S_j a_j\/2 lt.eq L_j$. In particular #formula("49", $display(\(g + D\)S_(*) lt.eq\(1 - D\)S_(*)\/2 lt.eq H - K .)$)

Choose in each large group a regular witness attaining $S_j$. Its mass is at least $a_j - S_j$. In each remaining group choose a witness of largest mass among those with $f_i gt.eq tau$, using the empty set if necessary. Call these latter masses $l_j$ in decreasing order, padding with zeros. The corresponding group masses $b_j$ are now indexed in this order. Each $l_j lt.eq b_j$. We claim that #formula("50", $display(liminf\(l_q + l_(q + 1)\)> g + D + S_(*) .)$) Indeed $liminf sum b_j l_j gt.eq W - C_0 - Z$ by (44), since the remaining total mass is bounded. In view of (48) this gives #formula("", $display(liminf sum b_j l_j > g + D + g^2\/\(q - 1\)+ H .)$) If (50) failed, pass to a subsequence witnessing failure. In the limit $sum_(j lt.eq q + 1) l_j lt.eq 1 + q D + S_(*)$ by (47). Bounding $b_j$ by $g + D$ for the terms in excess of $l_(q + 1) b_j$, we get #formula("", $display(limsup sum b_j l_j lt.eq\(g + D\)\(1 + q D + S_(*)\)lt.eq g + D + H +\(q + 1\)D^2 .)$) Here $W lt.eq\(q + 1\)\(g + D\)$ and we used (49) and $K gt.eq D - D^2$. But $\(q + 1\)D^2 <\(q + 1\)g^4 < g^2\/\(q - 1\)$, proving the claim.

Every retained column now either meets a chosen large-group witness or meets at least $q$ of the first $q + 1$ chosen remaining witnesses. Otherwise by (50) its entire available mass is less than one, since the total row mass outside the chosen large-group witnesses is at most $1 + g + D + S_(*) + o\(1\)$. By (47) the first $q + 1$ remaining witnesses have total mass at most $1 + g + o\(1\)$. Pay for their supports at rate $1\/q$, and for the chosen large-group supports at rate one. We obtain #formula("", $display(Y lt.eq p T - D - S_(*) +\(1 + g\)\(beta + g\)+ o\(1\)=\(p + 1 + g\)T - C_0 - D - S_(*) + o\(1\).)$) Now #formula("", $display(X - r = frac(a I - b J - a b\(2 b - 1\), b V) = - J\/p + o\(1\/p\).)$) Consequently #formula("51", $display(p\(u - g\)lt.eq s - D - S_(*) + o\(1\).)$) Indeed $\(X - p - 1 - g\)T lt.eq P - C_0 - D - S_(*) + o\(1\)$ and $T = p + O\(1\)$.

== Counting the links
<ch-step-counting-the-links>
If $eta = + oo$ the desired upper bound is already (41). Otherwise write $Q = 2 D_(*) - 2 T$, so #formula("", $display(Q =\(2 u - 1 + d + 3 a\)\/b = o\(1\).)$) Count blue links between the large groups and the remaining good rows. By (51), $p Q$ is bounded above. The total is bounded by integrating $c_i lt.eq Q + 2 delta_i$ over the large groups and adding the links to remaining rows inside $F_i$. The latter contribute $o\(1\)$ since only rows with $f_i < tau$ can need them and these rows have bounded total mass by (45). Pass to a subsequence with limiting total $L$. From a remaining row at most $d_i + o\(1\)$ internal red neighbors are permitted, by the degree bound, $a\,y = o\(1\)$ and the deleted column mass. Since $X - T = 1 + o\(1\)$ this gives #formula("52", $display(L gt.eq W\(1 - W\)+ C_0 + Z = L_0 -\(1 + 2 g + D\)D + Z .)$) We show the complementary estimate, first with $p Q$ at the finite indices, #formula("53", $display(L lt.eq p Q + F\(H\)+ D\(1 + t\)+ 2 S_(*) + o\(1\)\,)$) where $t$ is the limiting mass of #strong[exceptional] rows, meaning the nonregular rows in the large groups.

Write $h_i$ for the links from a row in a large group to remaining good rows. For regular rows $h_i lt.eq c_i$. If $H_R$ is their limiting integrated deficit, (44) gives for their total #formula("", $display(integral_(upright("regular")) h_i thin d i lt.eq p Q + H_R + D + S_(*) + o\(1\).)$) We used $T - U_i lt.eq 1 - a_j + S_j$, $a_j lt.eq 1 + o\(1\)$ and $sum\(a_j - 1\)_(+) = o\(1\)$. Negative deficits have negligible total, so $H_R gt.eq 0$.

For an exceptional row, $f_i lt.eq 0.13$ for large indices. Indeed if $f_i gt.eq tau$ then $L_j gt.eq f_i\(a_j - f_i\)$ by the same support argument as in (49). Thus $f_i lt.eq 2 L_j\/a_j lt.eq 2\(s + o\(1\)\)\/\(1 - D - o\(1\)\)< 0.13$. Every member of its projected witness, including itself, has $delta gt.eq 1 - f_i gt.eq 0.87$. Write $H_E = H - H_R$, so $0.87 t lt.eq H_E$.

At most $W t$ exceptional links to the remaining rows are possible in the limit. To apply (44) again we must also count links to regular rows in the same large group. Of at least $\(1 - D - t\)t$ potential pairs, those red have mass at most $S_(*)$. Indeed a regular row in group $j$ has at most $a_j - f_i lt.eq S_j$ red neighbors within that group. Pairs included in the exceptional row\'s projected witness cost at most $t H_R\/0.87$, by the degree observation. Exceptional witnesses reaching outside the group have mass less than $tau$ and hence their uncharged links contribute only $o\(1\)$. Since $c_i lt.eq Q + 2 delta_i$ we have in the limit #formula("", $display(integral_(upright("exceptional")) h_i thin d i lt.eq D t + S_(*) + t H_R\/0.87 + min { W_0 t\,thin 2 H_E -\(1 - t\)t } .)$) The minimum is at most $F\(H_E\)$: on $0 lt.eq t lt.eq s\/0.87 < 1\/2$ the two branches increase and decrease respectively. Moreover $F'\(v\)gt.eq 2\(1 + g\)\/\(2 + g\)$ and $t\/0.87 lt.eq Delta\/0.87^2 lt.eq g\/\(2 + g\)$ since $Delta lt.eq g^2\(1 - g\)$ and $g lt.eq 1\/3$. This gives (53) on adding the two bounds.

By (51),(53), $p Q$ is bounded above and below, excluding $eta = - oo$. For finite $eta$ use $p Q = 2 p\(u - g\)+ eta + o\(1\)$. Combining (51)--(53) gives #formula("", $display(L_0 lt.eq eta + 2 s + F\(H\)+\(2 g + D + t\)D - Z lt.eq eta + 2 s + F\(s\).)$) For the last inequality, $F\(s\)- F\(H\)gt.eq Z$ by (48), $Z gt.eq\(1 - g\)D$ and $2 g + D + t < 2\(1 - g\)$. This is the upper half of (43).

== A construction at a finite jump
<ch-step-a-construction-at-a-finite-jump>
The left limit $A$ follows from WAVES. If $w_(*) > A$, choose $0 < s < Delta$ with #formula("", $display(eta + 2 s + F\(s\)> L_0 .)$) It is enough to attain gain $B - s$ for every such $s$. Return to the original integer units and put $t = t\(s\)$ as defined in (43). We have $0 < t < theta$, $t\(2 + g - t\)\/2 = s$. In fact $t < g$, since $2 s < 2 g^2 < 2 g$ and $g\(2 + g - g\)= 2 g$, and we took the smaller root. Take

- $p$ main groups of $z$ rows, with $k = floor.l t z floor.r$ rows distinguished in the first one,
- $q + 1$ remaining groups of $a' = ceil.l z\/q ceil.r$ rows each, with total $W' =\(q + 1\)a'$,
- a set of $l$ additional rows, specified below.

The distinguished rows will have defect #formula("", $display(h = ⌈frac(z - k + W', 2)⌉ .)$) Choose the least positive integer $l$ such that with $S = p z + W' + l$ and $T' = M - S$ one has $l\(T' - z\)gt.eq k h$. Then $T' tilde.op p z$ and $p l\/z arrow.r s$. Indeed $k h\/z^2 arrow.r s$, so testing $l$ of size $\(s plus.minus epsilon.alt\)z\/p$ suffices, since $p = o\(z\)$. Set $rho = M - z - 2 T'$. Thus #formula("", $display(p rho\/z med arrow.r med eta + 2 s > L_0 - F\(s\)> 0\,#h(2em) rho\/z arrow.r 0\,)$) also allowing an infinite first limit.

=== The columns
<ch-step-the-columns>
Give each main group $T'$ separate columns. Each distinguished row omits $h$ of its group\'s columns. Distribute omissions cyclically, starting each row immediately after its predecessor. Each column has at most $ceil.l k h\/T' ceil.r lt.eq l$ holes. Fill these with the additional rows using a cyclic list over the holes, column by column. Each additional degree $d_i$ is at most $T' - z$ and is $\(1 + o\(1\)\)T'$.

On the remaining #formula("", $display(n' = ⌊frac(q + 1, q) \( T' - z + a' - 1 \)⌋)$) columns take all remaining groups except one, cycling the omission. These columns have degree $q a' gt.eq z$, and each remaining row has defect $delta = T' - d_i = z - a' + O\(1\)gt.eq z - a' + 1$. The order parameter $n = p T' + n'$ satisfies $\(n - n_0\)\/z arrow.r B - s$ by $p l\/z arrow.r s$ and $p = o\(z\)$.

=== Internal coloring and tests
<ch-step-internal-coloring-and-tests>
Use #link(<ch-groups>)[the same two sides]. Pairs inside a main group are blue #strong[except] that the distinguished rows form a red clique. Make all $W'$ remaining rows a single blue clique. Join all of them in blue to the distinguished rows. Make the $l$ additional rows a blue clique. All other pairs among active rows are red except for the links below.

A distinguished row has $z - k + W'$ internal blue neighbors among active rows. Its internal red degree is $S - 1 -\(z - k + W'\)lt.eq T' - h$, since $\(W' - k\)\/z arrow.r 1 + g - t > 1$ and $rho = o\(z\)$. In the residual matching at most $z - k + W'$ rows can contribute, and $2\(T' - h\)+ z - k + W' lt.eq M - z$.

Give each remaining row #formula("", $display(S - W' - k -\(T' - delta\))$) links to ordinary main rows (all main rows except the distinguished ones). This is $\(theta - t + o\(1\)\)z$. One row may be given one extra link for parity. The red cap holds, and outside its own remaining group the total number of its active blue neighbors is at most $rho + z - a' + delta + 1 lt.eq rho + 2 delta$, sufficient for the residual test. Each additional row gets $S - l - d_i$ links to ordinary main rows. Its red cap holds and $2 d_i + mu lt.eq d_i + S lt.eq M - z$ since at most $S - d_i$ rows can contribute. These requests are $o\(p z\)$ each and total $l\(S - l\)- k h = o\(z^2\)$.

Ordinary main rows require exactly $rho$ links outside their own group, since group mates have no columns outside theirs. The other rows request in total $\(L_0 - F\(s\)+ o\(1\)\)z^2$ such endpoints. Make the remaining degree sum even by the permitted extra link. Assign endpoints cyclically over all ordinary main rows, so each receives strictly fewer than $rho$ for large $p$. There is a positive constant times $z^2$ left in degree sum, whereas $4 rho\(z + rho\)= o\(z^2\)$. Thus #link(<ch-period-realizing-the-links>)[pairing and switching] completes the ordinary degrees without using pairs in the same group.

As usual all columns are internally blue, and all internal pairs at inactive rows are blue. The column and inactive tests hold since the maximum column degree is $< 2 z < T'$. Merge columns from two ordinary main groups other than the first to reach all intermediate $n$ down to $n_0$. This completes the lower bound and proves (43).

#pagebreak(weak:true)
#small(tint:ocean)[25 #h(6pt) / #h(6pt) COEFFICIENT]
#v(-3pt)
= A two-term formula for the Ramsey number
<ch-coefficient>
== Coefficient
<ch-coefficient-coefficient>
Let $m = o\(L\)$ and $m\/L^(2\/3) arrow.r oo$. Write #formula("", $display(M = m + 1\,quad n = L - 1\,quad z_0 = frac(M^2, 4 n)\,quad r = frac(2 n, M)\,quad H = z_0 / r^2 = frac(M^4, 16 n^3)\,quad x = ceil.l r ceil.r - r .)$) Then #formula("54", $display(R\(S_L^m\)= 2 L - 1 + ⌊z_0 - H C \( r \) + o \( H \)⌋ .)$) Here the error is #strong[inside] the floor, so a distance $o\(H\)$ to an integer may matter. In particular for $m\/L^(3\/4) arrow.r oo$ the entire rounding error can be absorbed in $o\(H\)$.

Use the following rules for $C\(r\)$, in order.

+ If $\|x - 1\/2\|lt.eq 1\/\(4 r\)$, take $3\/4 + 2 r\(1\/2 - x\)$.
+ If $x > 1\/2$, take $x^2$.
+ Otherwise put $q = floor.l 1\/\(1\/2 - x\)floor.r$ and take #formula("", $display(1 + x^2 + 2 x\/q + sigma .)$) Here $sigma = 0$ for $q = 2$. For $q gt.eq 3$, use the notation of #link(<ch-step-statement>)[STEP], with $g = 1\/q$. Set #formula("", $display(x_q = 1\/2 - g\,#h(2em) C_q = 5\/4 - g^2\,#h(2em) E = 2 r\(x - x_q\).)$) Take $sigma$ to be the least $s in\[0\,Delta\]$ satisfying $F\(s\)gt.eq L_0 + 2 C_q - E$, or $Delta$ if none exists.

The limiting range of $C$ is the whole interval $\[1\/4\,5\/4\]$. The first rule alone sweeps this interval. For example, let $M$ grow as the fifth power of an integer $k arrow.r oo$ and choose $n$ by rounding $M\(k + 1\/2 + c\/k\)\/2$, for $\|c\|lt.eq 1\/4$. Then $H$ diverges and the coefficient tends to $3\/4 + 2 c$. The other rules stay in the limiting range: at $x_q$ the value $C_q + Delta$ is below $5\/4$, a positive $sigma$ requires $x - x_q = O\(1\/r\)$, and $1 + x^2 + 2 x\/q$ increases to less than $5\/4$ at $x = 1\/2 - 1\/\(q + 1\)$.

== Inversion
<ch-coefficient-inversion>
It suffices to test integer excesses $z$ with $t =\(z_0 - z\)\/H$ bounded. We first show that if $t$ stays above $C\(r\)$ by a fixed positive margin, then $z$ is attainable, and if below by a fixed positive margin, it is not. Pass to convergent subsequences for $x\,t$ and for any rescaled parameter below, allowing infinite limits. We have #formula("55", $display(r_z = frac(M, 2 z) = r + t\/r + O\(r^(- 3)\)\,#h(2em) j = ceil.l r_z + 1\/2 ceil.r\,#h(2em) frac(n - j\(M - j z\), z) =\(j - r_z\)^2 - t + o\(1\).)$) Here $r_z = o\(z\)$ and $r_z arrow.r oo$. When $x_z = ceil.l r_z ceil.r - r_z gt.eq 1\/2$ or $x_z = 0$, use #link(<ch-bands>)[BANDS] including its parity term, which has size $O\(1\/z\)$ in (55). At $x_z = 0$ the square is one. For $0 < x_z < 1\/2$ use #link(<ch-waves>)[WAVES] and #link(<ch-step>)[STEP], with $d\/z = 2 x_z$, $p = ceil.l r_z ceil.r - 1$ and $\(j - r_z\)^2 =\(1 + x_z\)^2$.

Away from the jumps this gives the asserted strict tests directly from (55). Limits at $x = 0$ and $x = 1$ agree. At $x arrow.r x_q$ for a fixed $q gt.eq 3$ use the signed $E = 2 r\(x - x_q\)$ even on the left. Its limit minus twice the limiting $t$ is the parameter $eta$ in (43). Writing limits with the same symbols, the test is positive if $t > C_q + Delta$ and negative if $t < C_q$. In between, write $s = t - C_q$. The comparison in (43) reduces exactly to #formula("", $display(E - 2 C_q + F\(s\)med gt.eq.lt med L_0 .)$) Thus the third rule is the required threshold, including the left side where the correction uses the entire $Delta$ when expressed with denominator $q$. More formally, the difference between $t - C_q$ and the minimum in (43) with $eta = E - 2 t$ is strictly increasing in $t$: the minimum is constant at the two extremes and has slope $2\/\(2 + F'\)< 1$ between them. Its unique zero as a comparison is $C_q + sigma$.

For $x arrow.r 1\/2$ put $D = 2 r\(1\/2 - x\)$. If the limiting $D + 2 t$ is negative the threshold on $t$ is $1\/4$. Otherwise the last jump gives the comparison with $1\/4 + min\(1\,\(D + 2 t\)\/3\)$, also correct at equality $D + 2 t = 0$ from either side. Solving the strict test gives the threshold $3\/4 + D$ clipped to $\[1\/4\,5\/4\]$. This is the limit of the stated rules even if $q arrow.r oo$.

Finally if $t arrow.r - oo$ the quadratic bound excludes $z$. For $t arrow.r + oo$ and $z gt.eq 2$, #link(<ch-groups>)[GROUPS] suffices, since #formula("", $display(j\(M - j z\)gt.eq M^2\/\(4 z\)- 9 z\/4\,#h(2em) M^2\/\(4 z\)- n gt.eq t z_0 .)$) Excess one is automatic eventually by #link(<ch-first>)[FIRST]. Thus for every fixed $epsilon.alt > 0$ the true excess is between the floors with $C\(r\)+ epsilon.alt$ and $C\(r\)- epsilon.alt$, eventually. This proves (54).

#pagebreak(weak:true)
#small(tint:ocean)[26 #h(6pt) / #h(6pt) DISJOINT]
#v(-3pt)
= When disjoint row sets suffice
<ch-disjoint>
== A finite matrix bound
<ch-disjoint-a-finite-matrix-bound>
Take an incidence matrix of row mass $X > 1$ and column mass $Y$, with every column seeing at least one unit of rows. Suppose the rows can be partitioned into sets of positive masses $a_i$ such that the union of the columns seen by the rows of set $i$ has mass at most $V + a_i$. Call this a #strong[disjoint] representation at $V$. The rows in a set need not have identical supports.

Suppose $V\(X - 1\)> 1$ and $Y > X V + X - 1$. There are coprime positive integers $h\,l$ such that #formula("69", $display(Q = 1 + l\/h lt.eq X\,#h(2em) Y lt.eq Q V +\(X - 1\)(1 + frac(1, h l)) .)$) More precisely $Q$ is the minimum total of nonnegative prices $x_i$ on the sets that pay at least one per column. An extreme choice of minimum prices is the Euclidean multiset for $\(h\,l\)$ divided by $h$, with zeros added.

Indeed $x_i = a_i$ is feasible. A minimum of one would force any positive price to be on a set meeting every column, so $Y lt.eq V + X$, impossible. Take a vertex $x$ of the polyhedron attaining the minimum $Q > 1$. The dual linear program places nonnegative durations of total $Q$ on columns, so each set is hit for duration at most one. By complementary slackness every positive-price set is hit for duration exactly one, and every positive-duration column has total price exactly one.

Use just the positive-price indices. A column drawn in proportion to duration selects the indices meeting it. Their marginal is $1\/Q$. Give them second weights $y_i = a_i\/\(X - 1\)$. The omitted weight on #strong[any] column is at most one by the demand. Since #formula("", $display(Y lt.eq Q V + sum x_i a_i\,#h(2em) x dot.op y > 1\,)$) #link(<ch-cross>)[CROSS] applies. Its all-set implication (66) gives a vector $b$ with $Q =\(h + l\)\/h$ such that $b\/h$ is a feasible cover even for the zero-duration columns. Indeed $b$ on omitted indices sums to at most $l$. On #strong[every] column tight at $x$ the sum of $b$ on selected indices is exactly $h$, using also the other implication. The zero prices of $x$ stay zero. Thus $x = b\/h$ by extremality. Now (65) yields (69).

== Rounding cost for a subdivided star
<ch-disjoint-rounding-cost-for-a-subdivided-star>
Take #formula("", $display(M =\(2 p + 2\)z - d\,quad n_0 =\(p + 2\)\(p z - d\)\,quad w =\(n - n_0\)\/z\,quad 0 < d < z\,#h(2em) p / z arrow.r lambda in\(0\,oo\)\,quad d / z arrow.r theta in\(0\,1\)\,quad z arrow.r oo .)$) Define $delta =\(1 - theta\)\/2$ and $psi\(u\)= theta\(1 - u\)- u^2$. For rational $u$ let $g\(u\)$ be the reciprocal of its reduced denominator. We can pass to a subsequence on which for each rational $u$ the rounding error $ceil.l u z ceil.r - u z$ has a limit $e\(u\)$. This uses a diagonal subsequence on finitely many residues per rational.

Consider avoiding colorings with $n gt.eq n_0$ admitting the reduction of #link(<ch-waves-reduction-to-an-ordinary-matrix>)[WAVES] such that the first ordinary matrix has a disjoint representation at $beta = V\/b$ after dividing by $b$. Here all sizes in the reduction are first divided by $z$. Then #formula("70", $display(limsup w lt.eq max {0 \, psi \( delta \) \, sup_(u in\[delta\,1\)\
u med upright("rational")) #scale(x: 120%, y: 120%)[$\($] psi \( u \) + g \( u \)^2 - lambda e \( u \) #scale(x: 120%, y: 120%)[$\)$]} .)$) Conversely every positive value strictly below the right side with $u = delta$ excluded from the supremum is attainable, in the sense of a sequence with $w$ tending to that value. Thus (70) determines the limiting optimum for this class whenever inclusion of the endpoint does not change the supremum or the other terms already dominate. In particular this holds for irrational $delta$.

To prove the upper bound use the notation of WAVES with the varying parameter $u_p = r - p - 1$ and limit $u in\[delta\,1\]$. The first normalized matrix has #formula("", $display(X = x\/b\,quad Y =\(n + a - y\)\/b\,quad P = X\(1 + beta\)- Y = I\/b^2 .)$) If $liminf P gt.eq 1$ use the loss identity of WAVES to obtain the term $psi\(delta\)$. Otherwise take a subsequence with convergent losses and $lim P < 1$. Then (69) applies with $beta tilde.op p$ in place of $V$. Since $Q gt.eq Y\/\(beta + X\)$ is of order $p$, it gives #formula("", $display(P gt.eq 1 +\(X - Q\)beta - frac(X - 1, \(Q - 1\)h^2) .)$) Hence $h$ is bounded and $X - Q = O\(1\/p\)$. After passing to a further subsequence we have $Q = p + 1 + u$ exactly, with $u$ rational and $g\(u\)= 1\/h$. If $u = 1$ use the loss identity to get $lim w lt.eq 0$. Otherwise #formula("", $display(X - r = frac(a I - b J - a b\(2 b - 1\), b V) = - J\/p + o\(1\/p\).)$) Thus $p\(u_p - u\)gt.eq J + o\(1\)$, and since $z u_p$ is integral, $liminf p\(u_p - u\)gt.eq lambda e\(u\)$. Indeed a negative displacement along a subsequence would give $p\(u_p - u\)lt.eq - p\/\(h z\)$ with limit superior at most $- lambda\/h$, impossible. Finally $I + J gt.eq 1 - g\(u\)^2 + p\(u_p - u\)+ o\(1\)$, giving (70).

== Attaining the bounds away from a zero link budget
<ch-disjoint-attaining-the-bounds-away-from-a-zero-link-budget>
For a fixed rational $delta < u = c\/q < 1$ in lowest terms, use the original integer units and set #formula("", $display(z = L' q + s\,quad 0 lt.eq s < q\,quad S =\(p + 1\)z + ceil.l u z ceil.r\,quad T = M - S\,quad rho = M - z - 2 T .)$) Then $rho\/z arrow.r 2 u - 1 + theta > 0$. Use the two sides of #link(<ch-gcd-realization-for-every-positive-link-budget>)[GCD]. Give $p$ full groups $T$ columns each. Take the Euclidean multiset $b_i$ for $\(q\,c\)$ and form groups of sizes $A_i = L' b_i$. The remaining $e = ceil.l\(q + c\)s\/q ceil.r$ active rows form singleton groups.

Prescribe the $i$-th group $D_i = T - z + A_i - 1$ occurrences, decreasing one count for a unit $b_i$ by at most $q - 1$ to make $sum b_i D_i$ divisible by $q$. The #link(<ch-slice-integer-columns-for-the-extremal-multiset>)[integer columns lemma] applies since $q\,c$ are fixed, $\|D_i - T\|lt.eq z + q$ and $T\/z arrow.r oo$. It gives #formula("", $display(N = sum b_i D_i\/q =\(1 + u\)\(T - z\)+ L'\(q c + 1\)\/q + O_q\(1\))$) columns, each seeing $L' q$ rows. Add $s$ singletons to each of them cyclically if $s > 0$. Each then has degree $s N\/e + O\(1\)$, bounded above and below by fixed positive fractions of $T$ strictly less than $T$ since $q divides.not c s$. Thus all column degrees are $z$. With $n = p T + N$ this gives #formula("", $display(w arrow.r psi\(u\)+ 1\/q^2 - lambda e\(u\).)$) Indeed $N =\(1 + u\)T -\(1 - 1\/q^2\)z + O_q\(1\)$ and $T$ is reduced by $ceil.l u z ceil.r - u z$ from its unrounded value.

Use #link(<ch-gcd-internal-colors>)[the internal coloring] with crossing defect $T - d_i$ for row degree $d_i$. Every row of a nonfull group of size $A$ has defect at least $z - A + 1$, so we may add one link for parity. Each singleton requests at most $S - 1 - d_i + 1 < p z$ links to the full groups. Each other nonfull row requests $O\(z\)$, and the aggregate request is $O_q\(z^2 + p z\)$. Give these endpoints cyclically over the $p z$ full rows. Each receives $O_q\(1 + z\/p\)= o\(rho\)$ links, and the remaining full degree sum is asymptotic to $p z rho$. The #link(<ch-period-realizing-the-links>)[switching lemma] applies. All local tests are exactly as in GCD.

To attain the base value $psi\(delta\)$ with a strict margin, take any fixed $u > delta$ close enough to $delta$ and use instead the Euclidean multiset for $\(z\,r\)$ with $r = ceil.l u z ceil.r$. Keep $S =\(p + 1\)z + r$ and $T = M - S$. In these groups of sizes $A_i$ use counts $T - z + A_i - 1$. To make the weighted sum divisible by $z$, decrease those for a subset of total weight equal to its residue by one. This is possible by SLICE. Use #link(<ch-slice-affine-counts>)[affine counts] since $T\/\(z log z\)arrow.r oo$. Then #formula("", $display(N =\(1 + r\/z\)T - z + gcd\(z\,r\)^2\/z + O\(1\))$) and the same link argument gives $liminf w gt.eq psi\(u\)$. In either construction, when enough columns are available we can merge $O\(z\)$ pairs of disjoint full-group columns from two different groups and delete one inactive row per merge, attaining all smaller gains of interest. All positive rows have degree at least $2 z$ for large $p$, and columns have degree at most $2 z$. A matching saturates the active rows by counting edges out of any subset. Thus the minimum cover can be taken to consist precisely of those rows. The witness groups are disjoint with support at most $T - z + A_i$, as required.

#pagebreak(weak:true)
#small(tint:ocean)[27 #h(6pt) / #h(6pt) FLEXIBLE]
#v(-3pt)
= A strict separation at the transition
<ch-flexible>
== Construction
<ch-flexible-construction>
The #link(<ch-disjoint>)[disjoint condition] changes the optimum. Fix $q gt.eq 2$, $g = 1\/q$, and take #formula("", $display(z = q v + 1 arrow.r oo\,quad M =\(2 p + 2\)z - d\,quad p\/z arrow.r lambda in\(0\,g\)\,#h(2em) d\/z arrow.r theta in\(1 - 2 g\,1\).)$) In the notation of DISJOINT, with $beta_0 = lambda g$, there are avoiding colorings attaining #formula("71", $display(w arrow.r theta\(1 - g\)- 2 g sqrt(beta_0) + beta_0 .)$) Here $n = n_0 + w z$ with $n_0 =\(p + 2\)\(p z - d\)$. The mechanism is that several witnesses can use the same rows. It allows rounding the number of active rows #strong[down] by $g$ from $\(p + 1 + g\)z$.

Use $p$ full groups of size $z$, another $q$ groups of size $v$ each, and one special group of size $v + 1$. Put #formula("", $display(S =\(p + 1\)z + v\,quad T = M - S\,quad rho = M - z - 2 T\,quad D = T - z + v - 1 .)$) We have $rho\/z arrow.r 2 g - 1 + theta > 0$. In the special group take $k = ceil.l sqrt(D\/q) + z^(2\/3) ceil.r$ flexible rows, leaving a core of $c = v + 1 - k$ rows. Choose $h$ in $\[k\,k + q\)$ such that #formula("", $display(D_0 = T - z + c - h quad upright("is divisible by ") q .)$) Both $k\/z$ and $h\/z$ tend to $sqrt(beta_0) < g$.

Give each full group $T$ separate columns. On the remaining $N = D + D_0\/q$ columns omit exactly one of the $q + 1$ other groups, giving each ordinary group $D$ occurrences and the special group $D_0$. This is possible since $q\(N - D\)+\(N - D_0\)= N$ and both counts of omissions are positive for large $z$. When any ordinary group is omitted the load is $z$. Each of the #formula("", $display(N - D_0 = D\/q + O\(z\)lt.eq k h)$) columns omitting the special group has load $z - 1$. Add one flexible row to each, cycling through the list. Thus the flexible rows have degree at most $D_0 + h = T - z + c$. With $n = p T + N$, #formula("", $display(n =\(p + 1 + g\)T -\(1 - g^2\)z - g\(k + h\)+ O_q\(1\).)$) The rounding of $S$ raises $T$ by $g$, increasing the first term by $p g + O\(1\)$. This gives (71).

== Verifying the internal colors
<ch-flexible-verifying-the-internal-colors>
Use #link(<ch-gcd-internal-colors>)[the two sides] as before. Within each group use blue, except make all pairs between flexible rows red. Set $Delta_i = T - d_i$ for crossing degree $d_i$. If a row has $b_i - 1$ active blue neighbors in its group, request #formula("", $display(rho + z - b_i + Delta_i)$) blue links to rows in other groups. This gives internal red degree $d_i$. The room above the request in the residual matching budget is $Delta_i - z + b_i$.

- In a full group this room is zero, and in an ordinary group it is one. Group mates contribute no residual edges.
- For a flexible row $b_i = c + 1$ and $Delta_i gt.eq z - c$. Its core neighbors have no columns outside its support.
- For a core row $b_i = v + 1$ and $Delta_i = z - c + h$. The room is $k + h$, sufficient to pay for #strong[all] $k$ flexible rows even though they have extra columns.

Add one link at an ordinary row if required for parity. Use only full rows as endpoints for the nonfull requests. All requests are $O\(z\)$, with total $O\(z^2\)$ off the full groups. Thus cyclic assignment and the switching step of #link(<ch-disjoint-attaining-the-bounds-away-from-a-zero-link-budget>)[DISJOINT] apply. The column degrees are $z$, so the column and inactive row tests hold as in GCD. This is a coloring of the required complete graph.

== Comparing every disjoint representation
<ch-flexible-comparing-every-disjoint-representation>
Take $q = 10$, $theta = 801\/1000$ and $lambda = 1\/200$. Then (71) gives #formula("", $display(0.7214 - sqrt(0.0005)\/5 > 0.7169 .)$) In (70) the argument $u = 1\/10$ gives exactly $0.7209 - 0.0045 = 0.7164$ since $z equiv 1 med mod med 10$. All other terms are smaller. Indeed for $delta = 0.0995$ a different reciprocal in $\[delta\,1\)$ is at least $1\/9$, giving at most $theta\(1 - 1\/9\)= 0.712$. For any other rational in that interval $g\(u\)lt.eq u\/2$, giving at most $theta\(1 - delta\)- 3 delta^2\/4 < 0.714$. The term $psi\(delta\)$ is smaller still.

Consequently even permitting arbitrary incidence patterns within each part of a disjoint representation, arbitrary second matrices and either allowed shift of the partition loses a positive multiple of $z$ columns on these sequences. This leaves the unrestricted optimum open.

#pagebreak(weak:true)
#small(tint:ocean)[SOURCES]
#v(-3pt)
= References and notation

#link("https://arxiv.org/pdf/2211.03642v2#page=3")[Ruotolo and Song],
Theorem 1.7. Their multicolor bound for subdivided stars
uses a vertex cover to obstruct simultaneous arm placement.

#labeltext[The balanced case.] In the 11 February 2026 preprint
#link("https://arxiv.org/pdf/2211.03642v2#page=7")[Theorem 3.1(b)]
would give $3m+1$ as a lower bound when $L=m>=2$ and
there are two colors. The proposed last color contains
$K_(2m,m)$, which contains the tree with the center and
terminals on the larger side. Lemma 4.9 on p. 12 gives
the correct lower bound $3m$. Section BALANCED proves the
upper bound. The extra hypothesis $t>m$ of Theorem 1.7
excludes this case. We refer only to the preprint.

#link("https://arxiv.org/pdf/2609.06378v1#page=3")[Zhao, Mao and Zhou],
Theorems 1.5 and 1.6 and pp. 7–8. For $m>=4$ their
sufficient conditions for equality with the star include
$L>=5m-7+2epsilon$ and $(2-epsilon)L>=m^2-2$ together,
where $epsilon$ is one for even $L$ and zero otherwise.
Theorem 1.5(i) gives the list transfer used in the guide.

#link("https://arxiv.org/pdf/2606.11410v1#page=14")[Das, Reed and Skokan],
the question on trees with prescribed part sizes. Their
lower-bound examples include the subdivided star. For
$m<L$ the bipartition sizes here are $m+1,L$.

#link("https://arxiv.org/pdf/2611.14160v1#page=5")[Wang and Wang],
version one, Lemma 2.3 and Remark 2.6. Their upper bound in the regime
$L>=3m$ uses the cut at a vertex of large degree and a
matching cover. The order $m^2/L$ of the excess in the
diverging range was already known. Section CUT starts
from this method.

#link("https://arxiv.org/pdf/2603.24439v2#page=5")[Grafström and Prentius],
Proposition 1, concerns the minimum length of an equiprobable
list of samples. For $N=5,k=2$ both a five-cycle and two
copies of one pair together with the three edges of the
complementary triple give minimum length. Their collision
probabilities are $5/25$ and $7/25$, respectively.

#sub[Reading the proofs]
Section names in capitals identify the arguments cited across
the paper. Each section defines its local variables. Early
equation numbers restart in several sections. For the
threshold tests use (18), (23) in BURR, (24) in BANDS,
(28)–(29) in GCD and (54) in COEFFICIENT. For the separate
problem with cyclic labels see the companion paper
#link("https://github.com/colinvkim/math/blob/main/graph-theory/zero-sum-stars/paper.pdf")[_Zero-sum Ramsey numbers of subdivided stars_]. The case
$j=7$ of (24) suffices for the ratio in that paper.

The independent checks of small colorings, integer inequalities
and probability laws are supplementary. The proofs of the
formulas use no numerical fit or conjectural extrapolation.
