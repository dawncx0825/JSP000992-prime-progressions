#set document(title: "Monochromatic affine patterns in the primes", author: "Xiru An")
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
  footer: context [
    #set text(size: 9pt, fill: rgb("#45576b"))
    Erdős problem 1187 #h(1fr) #counter(page).display("1")
  ])
#set text(font: "Libertinus Serif", size: 11.8pt, lang: "en")
#set par(justify: true, leading: 0.66em, spacing: 0.82em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show math.equation.where(block: false): it => box(it)
#show link: set text(fill: rgb("#264969"))
#let qed = box(width: 0.58em, height: 0.58em, stroke: 0.55pt)

#align(center)[
  #text(19pt, weight: "bold")[Monochromatic affine patterns in the primes]

  #text(12pt)[Xiru An]
]
#v(2pt)
#block(inset: (x: 6mm))[
  #set text(size: 10.8pt)
  *Abstract.* Every finite coloring of the positive integers admits arbitrarily long monochromatic progressions of primes, with the first term above any prescribed bound. We derive a finite-pattern version from the ordinary Green–Tao theorem by taking an ultrafilter limit of colorings on rows of progressions. For the question about a prime common difference, a single two-coloring forces the difference of every monochromatic triple to be divisible by four.
]

= The two progression conditions

Write $NN = {0,1,2,dots}$ and $NN_+ = NN without {0}$. For $k ≥ 3$, the two questions of Erdős #link("https://www.erdosproblems.com/1187")[[1]] concern the progression
$ x, x+d, dots, x+(k-1)d, quad x,d in NN_+. $
Must every finite coloring of $NN_+$ admit such a monochromatic progression with all terms prime? Must it admit one with $d$ prime? We prove the first assertion and disprove the second, also for colorings of $ZZ$ where the initial term may be an arbitrary integer.

= Transfer of finite patterns

*Lemma.* Let $A subset.eq NN$ contain arithmetic progressions of every finite length with positive step. Given a finite coloring $c: ZZ arrow K$, a finite set $S subset.eq NN$ and $B in NN$, there are $x>B$, $d>0$ and $gamma in K$ such that
$ x+d t in A quad "and" quad c(x+d t)=gamma quad (t in S). $

_Proof._ For each $n in NN$, choose $u_n,v_n in NN$ with $v_n ≥ 1$ and $u_n+v_n j in A$ for $0 ≤ j < 2n$. Define
$ r_n (i) = u_n + v_n (n+i) quad (i in NN). $
The first $n$ entries of this row lie in $A$. Every entry is at least $n$, which will let us impose the lower bound $B$.

Choose an ultrafilter $cal(U)$ on $NN$ containing every tail. For each $i$, the finitely many color classes of the map $n arrow.r.bar c(r_n (i))$ partition $NN$. Precisely one class belongs to $cal(U)$. Denote its color by $C(i)$. The homothetic-copy form of van der Waerden's theorem #link("https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/HalesJewett.html")[[2]] gives $a ≥ 1$, $b ≥ 0$ and $gamma in K$ with
$ C(a t + b) = gamma quad (t in S). $

To see how this form follows from Hales–Jewett, assume $S$ is nonempty and color each word over $S$ by $C$ of the sum of its letters. In a sufficiently large dimension there is a monochromatic combinatorial line. Its words have a fixed set of $a>0$ variable positions filled with the same letter $t$ and fixed letters elsewhere, of sum $b$. Their sums are precisely $a t+b$. For $S=emptyset$ take $a=1$, $b=0$ and $gamma=C(0)$.

For each $t in S$, both $a t + b < n$ and $c(r_n (a t+b))=gamma$ hold on a set of indices $n$ belonging to $cal(U)$. Intersect these finitely many sets with $n>B$. The intersection still belongs to $cal(U)$ and hence contains an index $n$. For this index,
$ r_n (a t+b)= r_n (b)+v_n a t. $
Taking $x=r_n (b) ≥ n>B$ and $d=v_n a>0$ gives the assertion. #h(1fr)#qed

#pagebreak()
= Prime terms

*Theorem 1.* In any finite coloring of $ZZ$, every finite $S subset.eq NN$ has a monochromatic affine copy $x+d S$ consisting of primes, with $d>0$ and $x$ above any prescribed natural bound. In particular, the same holds for progressions of length $k ≥ 3$ in a coloring of $NN_+$.

_Proof._ Green and Tao #link("https://doi.org/10.4007/annals.2008.167.481")[[3]] proved that the primes contain arbitrarily long arithmetic progressions. Their theorem supplies exactly the hypothesis of the lemma with $A$ the set of primes. Taking $S = {0,1,dots,k-1}$ gives the required progression. The map $i arrow.r.bar x+d i$ is injective since $d>0$, so the set of its values on $S$ has cardinality exactly $k$.

For a coloring of $NN_+$, give every nonpositive integer the color of $1$. All terms selected by the argument are positive, so the original coloring agrees on every term. #h(1fr)#qed

= Prime common differences

*Theorem 2.* There is a two-coloring of $ZZ$ in which no monochromatic progression of any length $k ≥ 3$ has prime common difference.

_Proof._ Give residues $0$ and $1$ modulo $4$ one color and residues $2$ and $3$ the other. Translation by $2$ modulo $4$ always changes the color. Suppose that
$ x, quad x+d, quad x+2d $
have the same color. If $d$ is odd, then $2d equiv 2 "mod" 4$, so the first and third terms differ in color. If $d equiv 2 "mod" 4$, the first two differ in color. Thus $4 divides d$. For a positive prime $p$, divisibility by $4$ would imply $2 divides p$, hence $p=2$, which is impossible. Every longer progression contains its initial triple. Restriction to $NN_+$ gives the same obstruction there. #h(1fr)#qed

= Formal verification

The accompanying Lean development proves both statements over $ZZ$ in the set formulation of #link("https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/1187.lean")[[4]] and separately over $NN_+$. The lemma is implemented as `JSP992.transfer`. Theorem 1 applies it to the formal Green–Tao theorem #link("https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/GreenTao.lean")[[5]], and Theorem 2 uses `JSP992.stripe_rigidity` to handle all integer starting points.

For the integer formulation, the first assertion includes a proof of the exact cardinality of the set of terms. The second assertion negates a universal claim over $k$. The proof establishes the stronger uniform obstruction before specializing to $k=3$.

#block[
  #set text(size: 9.8pt)
  #set table(inset: (x: 4pt, y: 3pt), stroke: none)
  #table(columns: (auto, 1fr, 1fr),
    table.hline(stroke: 0.5pt),
    [*Domain*], [*Prime terms*], [*Prime difference*],
    table.hline(stroke: 0.3pt),
    [$ZZ$], [`Erdos1187.erdos_1187.parts.i`], [`Erdos1187.erdos_1187.parts.ii`],
    [$NN_+$], [`JSP992.positive_primes`], [`JSP992.positive_obstruction`],
    table.hline(stroke: 0.5pt),
  )
]

#v(3pt)
#text(12pt, weight: "bold")[References]
#block[
  #set text(size: 10.2pt)
  #set par(leading: 0.45em, spacing: 0.53em)
  #set enum(numbering: "[1]", spacing: 0.55em)
  + #link("https://www.erdosproblems.com/1187")[Erdős Problems, Problem 1187]. Two questions on monochromatic progressions.
  + The Mathlib Community. #link("https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/HalesJewett.lean#L459")[The Hales–Jewett theorem and homothetic copies], Mathlib v4.36.0.
  + B. Green and T. Tao. #link("https://doi.org/10.4007/annals.2008.167.481")[The primes contain arbitrarily long arithmetic progressions]. _Annals of Mathematics_ *167* (2008), 481–547.
  + The Formal Conjectures Authors. #link("https://github.com/google-deepmind/formal-conjectures/blob/2512c4587496855544953c73874432e58fa3ab6d/FormalConjectures/ErdosProblems/1187.lean")[Erdős Problem 1187], formal statements and the residue-pair coloring.
  + #link("https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/Wikipedia/GreenTao.lean")[Lean proofs, Wikipedia.GreenTao], formal proof of the Green–Tao theorem, revision 8822f7dd.
]
