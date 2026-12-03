# Two hidden layers as convex-hull operations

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
