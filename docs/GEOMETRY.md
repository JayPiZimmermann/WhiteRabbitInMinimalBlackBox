# Two geometric pictures of the construction

## An unseen affine patch

A ReLU network partitions input space into regions where its output is affine. The construction keeps the appropriate MAX4 plane near every unique-winner training point, while making a different affine rule hold near the omitted query:
\[
F(x)=o+g\cdot(x-z).
\]
The requested output is its height at \(z\); the requested gradient is its slope. Every output and slope are allowed, including the correct MAX4 output, at every omitted query.

A hyperplane through \(z\) can miss every point of the finite sample. A sufficiently thin slab around it then contains no sample, even if \(z\) lies inside their convex hull. Samples can lie on both sides. The network's affine query region lies near \(z\), where its other activation inequalities also hold; it is not asserted to fill the whole slab.

The [two-panel diagram](../figures/07_capped_ramp_geometry.svg) shows this input-space picture beside the scalar ramp mechanism.

For a unique-max query, the base `(4,2)` network is already a plane locally. The nonlinear router duplicates the winning pair's carrier in the second hidden layer. At a sample, one routing feature is zero and the other suppresses a carrier copy, so exactly one copy survives. Near the query, both copies survive; their separator terms cancel and their shared affine subtraction chooses the output and gradient. This still uses only six neurons in the first hidden layer and three in the second. The [proof appendix](PROOFS.md) gives the formula.

A tied query requires changing the base's MAX crease as well. Four first-hidden-layer neurons are rearranged into two capped ramps, as shown next.

## Four neurons, three useful snapshots

Write the ramp features in the order used in the [explicit construction](TIED_QUERY_CONSTRUCTION.md). Their signed sum and overflow are
\[
P=r_1-r_2+r_3-r_4,\qquad G=r_2+r_4.
\]
The proof uses these three strict activation patterns:

| Location | Active ramp neurons | Their job |
|---|---|---|
| A sample routed to the second coordinate | `1100` | Recover \(x_2-L\) |
| Near the query | `1010` | Pass the chosen affine signal |
| A sample routed to the first coordinate | `0011` | Recover \(x_1-L\) |

The two overflow neurons also control \(G\): it exceeds one at the samples and is zero near the query. The last neuron in the second hidden layer, \(\sigma(1-G)\), therefore disables the output correction on the sample and enables it near the query. The other two neurons compare \(P\) with the second coordinate pair. A strict one-unit margin makes the affine query signal win that comparison locally.

Another way to see the cancellation is to watch the two ramp inputs:
\[
u=\frac{b+h}{2}-Q,\qquad v=\frac{a+h}{2}+Q.
\]
The routing variable \(Q\) moves them in opposite directions. At the samples it drives one ramp to its cap and the other to zero. Near the query both ramps are linear, so their sum forgets \(Q\) entirely. The affine function \(h\) sets the slope that remains. The desired output height is then adjusted by the overflow-controlled neuron.

The network's output is affine on a neighborhood of the query even when some internal neurons change activation there. In particular, the second pair's MAX crease cancels in \((P-B)+B=P\). It is therefore more accurate to picture an affine output patch than to insist that every hidden gate is frozen throughout it.

These are three snapshots used by the proof, not an exhaustive list of activation regions. Intermediate patterns can occur. The routing projection is chosen to preserve the pair winner at every sample; merely missing the samples would not suffice.

More observations may require a smaller margin and larger weights, while the number of neurons stays fixed. The labels retain their MAX4 structure, so this is not arbitrary-label memorization. The construction preserves the correct local affine rule around every unique-winner training point; those observed rules do not determine the affine rule at the unseen query.

## The support-function picture

Write \(h_P(x)=\max_{p\in P}\langle p,x\rangle\) for a polytope's support function. The basic dictionary is
\[
h_{P+Q}=h_P+h_Q,\qquad
h_{\operatorname{conv}(P\cup Q)}=\max(h_P,h_Q),\qquad
\sigma(h_P-h_Q)=h_{\operatorname{conv}(P\cup Q)}-h_Q.
\]
Positive weighted sums become scaled Minkowski sums; negative coefficients exchange the positive and negative polytopes. Thus further ReLU layers introduce convex-hull operations into the sums of segments underlying the first hidden layer. This is the support-function reading of the tropical description of ReLU networks; see [Zhang, Naitzat and Lim](https://proceedings.mlr.press/v80/zhang18i.html).

Biases require a small bookkeeping step: replace \(x\in\mathbb R^4\) by \((x,1)\in\mathbb R^5\). An affine function \(a\cdot x+b\) then corresponds to the point \((a,b)\). We evaluate support functions only on this affine slice.

## The globally correct `(6,3)` network

The pairwise maxima are support functions of two edges:
\[
\max(x_1,x_2)=h_{[e_1,e_2]}(x),\qquad
\max(x_3,x_4)=h_{[e_3,e_4]}(x).
\]
Taking their maximum gives the support function of the tetrahedron
\[
\Delta=\operatorname{conv}\{e_1,e_2,e_3,e_4\}.
\]
In the network, the first hidden layer supplies the weighted sums computing the two pairwise maxima. It needs signed carriers, such as \(x_2=\sigma(x_2)-\sigma(-x_2)\). The second hidden layer combines the two maxima with the same comparison-and-carrier identity. The two pairwise sums are intermediate expressions, not extra neurons.

## The finite-data `(4,2)` network

Its complete global function has a particularly simple form:
\[
F_L(x)=\max\{x_1,x_2,x_3,x_4,L,x_1-x_2+L,x_3-x_4+L\}.
\]
This identity, including equality to MAX4 when \(L\le x_2,x_4\), is checked upstream in `Max42SevenAffineGeometry.lean` (source SHA `168b491b67222a001becd0458e2bd0238ed1e5eac35f7ff5699c16879d825f6d`). Its current Lean proof checks the affine maximum formula; the polytope description below is its geometric interpretation through the support-function identities above.

Let \(e_5\) denote the added bias coordinate. The lifted support polytope is
\[
P_L=\operatorname{conv}\{e_1,e_2,e_3,e_4,
Le_5,e_1-e_2+Le_5,e_3-e_4+Le_5\}.
\]
It is the convex hull of two translated zonotopes:
\[
Z_{12}(L)=Le_5+[0,e_1-e_2]+[0,e_2-Le_5],\qquad
Z_{34}(L)=Le_5+[0,e_3-e_4]+[0,e_4-Le_5].
\]
Each pair of first-hidden-layer neurons supplies the support function of one zonotope, with the shared translation accounting for the output bias. The second hidden layer takes their maximum, corresponding to \(P_L=\operatorname{conv}(Z_{12}(L)\cup Z_{34}(L))\).

The four original coordinate points give MAX4. The three extra points give extra affine competitors. Choosing \(L\) below the sampled second and fourth coordinates ensures
\[
L\le\mathrm{MAX}_4(x),\quad
x_1-x_2+L\le x_1,\quad
x_3-x_4+L\le x_3
\]
on every sample. The extra competitors therefore never win there. At \(x=(t,t,t,t)\) with \(t<L\), the constant competitor wins and the network returns \(L\).

The finite-data trick is geometric: the samples inspect only finitely many support directions \((x,1)\). Extra parts of the polytope can remain invisible in all those directions while being exposed elsewhere. Moving \(L\) down hides them from any prescribed finite sample. It does not remove them from the global function.

This polytope describes the explicit threshold family, not every network in the empirical fiber. In particular, its three extra competitors only raise the output; the family's limitations cannot prove a limitation of all `(4,2)` networks.
