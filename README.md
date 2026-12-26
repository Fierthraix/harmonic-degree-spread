# Degree spread and the harmonic index of a graph

How large can the smallest maximal matching be compared to a graph's harmonic index? [Gupta, Section 7](https://arxiv.org/pdf/2606.15761v3#page=9) asks which measure of degree disparity controls this ratio. This project gives a sharp leading term for degree spread $D=\Delta-\delta$.

[Five-page illustrated note](Spread.pdf) · [Text proof](Proof.md) · [Lean file](Spread.lean) · [Stock compiler output](Lean-check.txt) · [Exact checks](counts.txt)

## Result

Take finite connected simple graphs on at least two vertices. Write $\mu^*$ for the minimum size of a maximal matching, $\nu$ for the maximum matching size and $H$ for the sum of $2/(d_x+d_y)$ over unordered edges. For any integer $b\ge4$ with $D\le b^2$,

$$
4\mu^*\le4\nu\le (b+8)H.
$$

For every integer $m\ge4$ a connected simple graph of spread $m^2$ satisfies $4\mu^*\ge mH$. The leading coefficient **1/4** in front of $\sqrt D$ cannot be improved by allowing any fixed additive term. With an appropriate choice of part sizes, the lower examples work at every spread $D\ge2$. The note derives the real asymptotic by squeezing the two bounds.

The exact supremum at each finite spread and the optimal additive term are not determined here. [Zabrzeski](https://arxiv.org/abs/2611.37533) treats the separate question for maximum degree at most four. We make no claim of priority or peer review.

## Formal scope

Each unordered edge appears once in a list, in an arbitrary orientation. A matching splits the list up to permutation. Its endpoints occur at most once. Maximality says each remaining edge meets a matched vertex. Saturation is an attained minimum. The model defines simplicity, connectivity and incidence degrees directly. The positive-degree upper bound is more general than the simple connected case.

Harmonic weights use a common positive integer denominator $K$. The second integer in `Harmonic l K T` is the numerator $T=KH$. The file proves existence and independence of these units. The theorem statements are collected at the end of the file in namespace `Spread`.

| Declarations | Scope |
|---|---|
| `obtain_rule`, `double_count` | Local weight inequalities and the global incidence sum |
| `upper`, `saturation_upper` | Any matching and the saturation number |
| `model_simple`, `model_connected`, `family_range` | Connected simple examples with exact degree range |
| `model_saturation`, `family_lower` | A maximal matching exists, all have the stated size, and the ratio has the claimed lower bound |
| `square_family`, `optimal` | Examples at every square spread from 16 on and arbitrarily large violations of every rational slope below 1/4 with any rational offset |

The real supremum, limit, and the enumeration code are outside Lean. The statements over integers include the bounds that imply the limit.

## Reproduction

Stock Lean 4.24.0, revision `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, only the built-in Init library. Run in this directory with Python 3.10 or later.

```sh
lean -j1 -M 1500 -o Spread.olean Spread.lean
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
shasum -a 256 -c SHA256SUMS
```

The 65 axiom reports use subsets of `propext`, `Classical.choice` and `Quot.sound`. The independent enumeration creates every connected labelled simple graph of orders two through six, 27,475 graphs in total. It branches on an unmatched vertex, either skipping it or pairing it with an available neighbour. The skipped set must remain independent. This enumerates all maximal matching sizes. The script also constructs 20 small examples of the lower family, and evaluates exact rational expressions at larger sizes without constructing those graphs.

## Credit

@Fierthraix · MIT. OpenAI Codex developed the mathematical argument, formalization, checks and exposition. This is AI-generated work without independent human review.
