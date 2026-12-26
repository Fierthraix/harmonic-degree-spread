# Degree spread and the harmonic index of a graph

## A sharp leading constant

A matching is a collection of edges with no shared endpoints. It is maximal if no edge can be added. In a finite connected simple undirected graph $G$ on at least two vertices, let $\mu^*$ be the smallest size of a maximal matching and $\nu$ the largest size of any matching. Let $d_v$ count the edges incident to $v$. Write
$$
\delta=\min_v d_v,\quad \Delta=\max_v d_v,\quad D=\Delta-\delta,\qquad
H=\sum_{\{v,w\}\in E(G)}\frac{2}{d_v+d_w}.
$$

[Gupta, Section 7](https://arxiv.org/pdf/2606.15761v3#page=9) asks which measure of degree disparity controls $\mu^*/H$. We use the difference $D$. For any integer $b\ge4$ with $D\le b^2$ we prove
$$
\boxed{\quad \frac{\mu^*}{H}\le\frac{\nu}{H}\le\frac{b+8}{4}.\quad}
$$
The proof of the upper bound needs only positive degrees. The main point is the leading coefficient. For every integer $m\ge4$ there is a connected simple graph with $D=m^2$ and $\mu^*/H\ge m/4$. No smaller coefficient of $\sqrt D$ is possible, even with an arbitrary additive constant.

**At every spread.** Let $F(B)$ be the supremum of $\mu^*/H$ over all such graphs with $D=B$, for an integer $B\ge2$. We obtain
$$
\frac{\lfloor\sqrt{B+1}\rfloor}{4}
\le F(B)\le \frac{\max(4,\lceil\sqrt B\rceil)+8}{4}.
$$
Consequently $F(B)/\sqrt B$ tends to $1/4$. The same conclusion holds with $D\le B$ or with $\nu$ in place of $\mu^*$. The exact function at finite $B$ and the optimal additive correction remain open here.

## From edge weights to a matching

Fix a matching $M$. Put $r=b+8$. We will assign a nonnegative amount $f(x)$ to each endpoint of degree $x$ on every edge outside $M$. This is possible whenever
$$
 f(x)+f(y)\le\frac{2}{x+y}.
$$
A matched vertex of degree $x$ then receives $g(x)=(x-1)f(x)$, since exactly one of its edges belongs to $M$. Keep the original weight on that edge and ignore payments to unmatched vertices. No payment is counted twice, even when an outside edge joins two matched vertices. Hence
$$
 H\ge\sum_{\{v,w\}\in M}\left(\frac{2}{d_v+d_w}+g(d_v)+g(d_w)\right).
$$
It suffices that each summand be at least $4/r$.

**Large minimum degree.** Suppose $\delta\ge4b$. Set $U=\delta+b^2\ge\Delta$ and $f(x)=1/(2U)$. Each edge has weight at least $1/U$, so a matched pair receives at least $(x+y)/(2U)\ge\delta/U$. This is at least $4/r$, since $(b+8)\delta-4U=(b+4)\delta-4b^2\ge0$.

**Otherwise.** Put $u=b+2\ge6$, so $r=u+6$ and $\Delta\le\delta+b^2\le u^2$. Set $L=ur$ and
$$
 f(x)=\frac{2(L-x)}{L^2},\qquad
 \frac{2}{x+y}-f(x)-f(y)=\frac{2(L-x-y)^2}{(x+y)L^2}\ge0.
$$
The payment is nonnegative because $x\le u^2<L$. It remains to verify the bound for a matched pair.

## Why the choice works

**An endpoint of large degree.** Suppose $2r\le x\le u^2$. The identity
$$
 (x-1)(L-x)-2ru^2=(x-2r)(u^2-x)+(4u-11)x-L
$$
has nonnegative right side. Indeed $4u-11\ge u$ and $x\ge r$, giving $(4u-11)x\ge L$. It follows that
$$
 g(x)=\frac{2(x-1)(L-x)}{L^2}\ge\frac{4ru^2}{L^2}=\frac4r.
$$
One endpoint suffices in this case.

**Two smaller degrees.** For $1\le x\le2r$,
$$
 \frac{L-x}{L^2}\ge\frac{u-2}{u^2r}\ge\frac{1}{r(r-3)}.
$$
The last inequality follows from $(u-2)(u+3)-u^2=u-6\ge0$. Thus $g(x)\ge2(x-1)/(r(r-3))$. When both $x,y\le2r$, put $t=x+y$. The excess above the claimed contribution is at least
$$
 \frac2t+\frac{2(t-2)}{r(r-3)}-\frac4r
 =\frac{2((t-r+2)^2+r-4)}{tr(r-3)}\ge0 .
$$
This completes the upper bound for every matching.

**Where the scale comes from.** At the smaller degrees this argument balances the matched edge's weight $2/t$ against roughly $2t/r^2$ from the other incident edges. Those two terms meet near $t=r$. The construction on the next page realizes that balance, with one endpoint of degree one and the other of degree about $\sqrt\Delta$.

## Graphs forcing a large ratio

Take integers $m\ge1$ and $q\ge\max(m+1,m^2)$. Start with the complete bipartite graph with parts $X,Y$ of sizes $q,m$. Attach a distinct private leaf to every vertex of $X$. This is a connected simple graph. The degrees on $X$, on $Y$ and on the leaves are $m+1,q,1$ respectively. Its spread is $q-1$.

Every maximal matching must cover all of $X$. If a vertex in $X$ were uncovered, so would its private leaf, and that edge could be added. Each edge covers exactly one vertex of $X$. Thus every maximal matching has size $q$. The private edges give one such matching, and $\mu^*=\nu=q$.

There are $q$ pendant edges and $qm$ edges between the parts. Consequently
$$
 \frac Hq=\frac{2}{m+2}+\frac{2m}{q+m+1}\le\frac2m+\frac2m=\frac4m .
$$
For a given spread $B\ge2$, take $q=B+1$ and $m=\lfloor\sqrt q\rfloor$. The size conditions hold, proving the lower bound at every spread.

For $q=m^2+1$ the spread is exactly $m^2$. Any proposed upper bound $(a\sqrt D+c)/d$ with $d>0$ and $4a<d$ fails when $m(d-4a)>4c$. This proves sharpness of the coefficient for real constants, and gives counterexamples of arbitrarily large spread. Lean checks this statement for integer $a,c,d$, allowing every rational slope and offset. The real conclusion also follows by increasing both constants to rationals while keeping the slope below $1/4$.

## Formal statement and scope

**Graph model.** Each edge is stored once, in either orientation. Simplicity excludes loops, repeated pairs and reversed duplicates. A matching is a decomposition of the list up to permutation into chosen and remaining edges. The chosen endpoint list has no repeats. Maximality requires each remaining edge to meet a chosen vertex. Saturation specifies an attained minimum. On a finite graph, a greedy extension gives a maximal matching, so the minimum exists.

**Exact arithmetic.** The predicate Harmonic uses integer parameters $K>0$ and $T$ with $H=T/K$. Each edge of degrees $x,y$ receives an integer $w$ satisfying $(x+y)w=2K$. The total is $T=\sum w$. A product of denominators works. Lean proves existence under positive degrees and independence of the ratio. Clearing denominators in the upper bound gives $4K|M|\le(b+8)T$.

**Theorems.** In namespace Spread, upper and saturation_upper prove the universal bounds. Theorems model_simple, model_connected, family_range and model_saturation verify the examples. Theorems family_lower and square_family give the opposing bound, and optimal rules out any smaller rational slope with any rational additive constant. The passage to a real supremum and its limit is the elementary squeeze on page one, outside the formalization.

**Prior work.** [Gupta](https://arxiv.org/abs/2606.15761v3) discusses the counterexamples to an absolute constant, proves sharp results for trees and poses the disparity question. [Zabrzeski](https://arxiv.org/abs/2611.37533) resolves the separate subquartic conjecture with a sharper bound in that regime. We have not identified a prior matching asymptotic for degree spread. The search cannot establish priority.

**Verification.** Stock Lean 4.24.0, Init only, 65 theorem declarations audited. The independent exact checks cover all 27475 connected labelled simple graphs on two through six vertices and 20 explicit examples from the family. Enumeration alone would miss the asymptotic obstruction.

OpenAI Codex developed the argument, formalization, checks and exposition for @Fierthraix. MIT. No human peer review or claim of priority.
