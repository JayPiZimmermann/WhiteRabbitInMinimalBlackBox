# Proof appendix

Throughout, \(\sigma(t)=\max(0,t)\), \(f(x)=\max_{1\le i\le4}x_i\), and networks have real weights and biases, two hidden ReLU layers, an affine scalar output, and no skip connections. A width pair counts the first and second hidden layers. All finite datasets below carry the labels \(f(s)\).

The core MAX4 construction and Gaussian statements below have an independent standalone Lean build and exact declaration/axiom audit in this package. The global lower-bound discussion here is an outline; the [complete minimality proof](MINIMALITY_APPENDIX.md) gives the coordinate argument, and `MINIMALITY_PROOF_MAP.txt` records the Lean declarations. The [related-work note](RELATED_WORK.md) distinguishes our statements from their approximation-theoretic and interpretability precedents.

## The finite-data saving

Choose \(L\) below all second and fourth coordinates in a finite set \(S\). With four first-hidden-layer neurons, form
\[
A(x)=\sigma(x_1-x_2)+\sigma(x_2-L),\qquad
B(x)=\sigma(x_3-x_4)+\sigma(x_4-L).
\]
The two second-hidden-layer neurons give
\[
F_L(x)=\sigma(A(x)-B(x))+\sigma(B(x))+L.
\]
On the entire region \(x_2,x_4\ge L\),
\[
A=\max(x_1,x_2)-L,\quad B=\max(x_3,x_4)-L\ge0,
\quad F_L=\max(A,B)+L=f.
\]
At \((t,t,t,t)\) with \(t<L\), all four first-hidden-layer activations vanish and \(F_L=L\ne t=f\).

Thus \(\forall S\text{ finite},\exists F_S\) does not give \(\exists F,\forall x\). Increasing the sample may require a new threshold. The construction also works on any bounded set, since a lower bound for its relevant coordinates exists. It makes no claim about fitting arbitrary labels.

There are exactly three savings compared with signed global transport: replace each signed coordinate \(x_2,x_4\) by a shifted nonnegative coordinate, saving two first-hidden-layer neurons; then carry the nonnegative \(B\) through one second-hidden-layer neuron instead of a signed pair, saving one more. The shift is restored by the output bias.

These finite-data widths are sharp: fitting every finite MAX4 restriction at \((a,b)\) is possible exactly when \(a\ge4\) and \(b\ge2\). The [finite-width appendix](FINITE_MINIMALITY_APPENDIX.md) gives the upper bound, finite rank witness, and reduction to the shallow obstruction. The standalone theorem is `fitsEveryFiniteMax4Restriction_iff_widths` in `Max4Jets/FiniteWidth.lean`.

## Gaussian approximation without a zero-error network

Let \(X\sim N(0,I_4)\) and \(R(F)=\mathbb E[(F(X)-f(X))^2]\). The checked global bound is
\[
0\le F_L(x)-f(x)
\le\max\{\sigma(L-x_2),\sigma(L-x_4)\}.
\]
For every fixed input, the residual eventually vanishes as \(L\to-\infty\). For \(L\le0\), its square is bounded by the Gaussian-integrable function
\[
\left(1+\sum_{i=1}^4|x_i|\right)^2.
\]
Dominated convergence gives \(R(F_L)\to0\). Choosing a sufficiently negative threshold also fits any prescribed finite sample exactly. Thus, for every finite \(S\) and every \(\varepsilon>0\), some \((4,2)\) network fits \(S\) and has \(0<R(F)<\varepsilon\).

Strict positivity is stronger than failure of this particular threshold formula. Every network has a continuous, square-integrable residual. Since the Gaussian assigns positive measure to every nonempty open set, zero risk would imply equality with MAX4 everywhere. The global width lower bound rules this out for every \((4,2)\) network. Therefore the Gaussian-risk infimum within each finite-data \((4,2)\) fiber is zero and is not attained.

This concerns input space \(\mathbb R^4\) with Gaussian measure. On a bounded domain, one finite threshold already makes this family exact everywhere on that domain. No approximation/representation separation on a fixed bounded box follows from this example.

The same domination proof works for every probability law with finite coordinate second moments, without any condition excluding coordinate ties. Strict positivity need not hold for such a law: its support might lie entirely in one threshold's exactness region.

The formal interfaces in `Max4Jets/Gaussian.lean` include `finiteData_exists42_positiveGaussianMSE_lt`, `finiteData_exists42_populationMSE_lt_of_finiteSecondMoments`, `finiteData42_gaussianMSE_sInf_eq_zero`, and `finiteData42_no_zeroGaussianMSE`.

## A correction hidden from an arbitrary finite sample

Fix \(z\notin S\). Choose a linear functional \(w\) with \(w\cdot(s-z)\ne0\) for every \(s\in S\): a finite union of proper hyperplanes cannot cover \(\mathbb R^4\). Rescale it so that the affine function
\[
\ell(x)=w\cdot(x-z)
\]
satisfies \(\ell(z)=0\) and \(|\ell(s)|\ge1\) on \(S\). This requires no separation of \(z\) from the convex hull of \(S\). Positive and negative values on the sample are both allowed.

For output alone, the correction
\[
H(x)=\sigma\bigl(1-\sigma(\ell(x))-\sigma(-\ell(x))\bigr)
\]
is zero on \(S\) and one at \(z\). Choose the core threshold below the relevant coordinates of \(S\cup\{z\}\). Then
\[
F(x)=F_L(x)+(o-f(z))H(x)
\]
fits \(S\) and has \(F(z)=o\), using six first-hidden-layer neurons and three second-hidden-layer neurons. This holds for every \(S,z,o\). The centered correction generally has a corner at \(z\), so this formula alone does not prescribe a classical gradient.

## An arbitrary affine patch at a unique-max query

Duplicate a carrier and let the routing neurons choose how many copies survive. This gives any output and gradient at a unique-max query, preserving MAX4 near every sample, including tied samples.

Permute coordinates so that \(z_1\) uniquely wins, and write \(m=z_1\). Keep the four first-hidden-layer features defining \(A,B\). Choose \(L\) strictly below the carrier coordinates on \(S\cup\{z\}\), and also below \(o\) and \(2m-o\). Put
\[
c=\frac{2m-L-o}{2}>0,\qquad
a(x)=\left(e_1-\frac g2\right)\cdot(x-z),\qquad
p_\pm=\sigma(c\pm M\ell+a).
\]
The two \(p_\pm\) are the remaining first-hidden-layer neurons. The three second-hidden-layer neurons, with unit output weights and bias \(L\), give
\[
F=\sigma(B-A)+\sigma(A-p_-)+\sigma(A-p_+)+L.
\]

Choose \(M\) large enough that, for every sample,
\[
M|\ell(s)|>A(s)+|c+a(s)|.
\]
This is possible because the sample is finite and \(\ell(s)\ne0\). One router feature is then zero and the other strictly exceeds \(A(s)\). Exactly one copy of \(A\) survives:
\[
\sigma(A-p_-)+\sigma(A-p_+)=A,\qquad
F=\sigma(B-A)+A+L=f.
\]
The inequalities are strict, so the equality holds near every sample.

At the query, \(A(z)=m-L\), \(B(z)<A(z)\), and \(p_+(z)=p_-(z)=c\). The choice of \(L\) gives
\[
A(z)-c=\frac{o-L}{2}>0.
\]
Both carrier copies are strictly active, while the comparator is strictly inactive. Nearby, \(A=x_1-L\), so
\[
F=2A-p_--p_++L
 =2x_1-L-2c-2a(x)
 =o+g\cdot(x-z).
\]
The separator terms cancel; the common affine subtraction sets the gradient. When \(o=m\), each router removes exactly half the carrier at the query. Ties among the losing coordinates do not matter because their pair appears only in the inactive comparator. No ReLU collision is needed for this query derivative.

The physical network and arbitrary-output compiler are checked in `NonlinearRouter63Base.lean` and `NonlinearRouterAllOutput63.lean`. `NonlinearRouterDirectUniversal.lean` transports the construction to every unique winning coordinate. No division by the requested output error occurs.

## Completing the theorem at tied queries

At a tied maximum, rearrange four first-hidden-layer neurons into two capped ramps. On the finite sample, one ramp is saturated and the other is zero, recovering the correct pairwise maximum. Near the query, both ramps are linear: their opposite routing terms cancel, leaving the chosen affine function. Their overflow switches off the third second-hidden-layer neuron on the sample and leaves it constant near the query. The two outer routes are related by swapping the coordinate pair, so only one needs a calculation. The [explicit capped-ramp proof](TIED_QUERY_CONSTRUCTION.md) gives all six first-hidden-layer features and all three second-hidden-layer features.

This construction permits any output and gradient at a tied query, including the correct output. It preserves MAX4 locally at every unique-winner training input; arbitrary tied training inputs are still fitted in value. Together with the carrier router at unique maxima, it proves the full theorem: every finite \(S\), every \(z\notin S\), and every \((o,g)\) are allowed at widths `(6,3)`. Only the unique-versus-tied query split remains.

The main `(6,3)` interpolation proof ends here. The checked universal declaration is `NonlinearRouter63.exists_same63_direct_universal_full_query_and_unique_sample_germs` in `NonlinearRouterDirectUniversal.lean`. It returns the full affine query germ, exact sample values, and MAX4 germs at all unique-winner samples. Gaussian error bounds and paths inside the parameter fiber are separate refinements; exact prescribed loss is not needed for this theorem.

## An alternative two-threshold construction at `(6,4)`

An independent construction at widths `(6,4)` also handles every output and gradient. It is now a wider alternative to the completed `(6,3)` theorem; its advantage is a particularly simple formula using two thresholds.

For a unique winning coordinate \(i\), retain the same baseline \(F_L\) and separator \(\ell\), but now put
\[
a(x)=\frac{(e_i-g)\cdot(x-z)}2,\qquad
T(x)=\sigma(1+M\ell(x)+a(x))+\sigma(1-M\ell(x)+a(x)).
\]
There is no division by the output offset. Choose \(M=4+\sum_{s\in S}|a(s)|\), and use two correction neurons in the second hidden layer:
\[
H_1=\sigma(3-T),\qquad H_2=\sigma(4-T).
\]
Both vanish near every sample because \(T(s)>4\). Near \(z\), write \(r(x)=(g-e_i)\cdot(x-z)\). Then \(T=2-r\), so \(H_1=1+r\) and \(H_2=2+r\).

For any \(c=o-f(z)\), the correction is
\[
(2-c)H_1+(c-1)H_2=c+r.
\]
Adding it to \(F_L\) gives precisely \(o+g\cdot(x-z)\) near the query. In particular, when \(c=0\), the combination \(2H_1-H_2\) has zero value at the query while retaining the requested slope correction. All sampled MAX4 germs remain unchanged.

For a tied query, pad the existing `(6,3)` construction with one zero neuron in the second hidden layer. This proves the universal `(6,4)` statement for arbitrary finite \(S\), arbitrary \(z\notin S\), and arbitrary \(o,g\), preserving MAX4 near every unique-winner sample. It is checked in `TwoLevelHat64Unique.lean` and `TwoLevelHat64Universal.lean`. This is an upper bound; it does not prove that the fourth second-hidden-layer neuron is necessary.

This two-threshold argument is retained as an independent construction with a wider second hidden layer. The main carrier-router theorem already provides the unrestricted query value and gradient at `(6,3)`.

## A parameter path preserving all sample germs

A separate checked refinement uses the pair-dominance construction for queries with at most two maximizing coordinates. Its endpoint can be reached continuously from a globally exact MAX4 network of the same widths. First choose the coordinate permutation giving pair dominance at the query. In that ordering, start with the signed global construction. The path has five stages:

- Move the signed carriers to a sufficiently low threshold while retaining their positive and negative parts; the function remains globally MAX4.
- Remove the first-hidden-layer negative-carrier connections, which are inactive near the sample.
- Remove the second-hidden-layer negative readout, also inactive near the sample.
- Rewire the freed neurons into the prescribed correction while its output coefficient is zero.
- Increase that coefficient to its required value; the correction vanishes near every sample.

Every stage is a continuous path in the raw network parameters and preserves the MAX4 germ at every sampled point. The endpoint has the prescribed value and derivative at the query. The theorem `finiteData_atMostTwoMaximizers_arbitraryJet_joinedToGlobal63` in `Max4Jets/FiniteData/Paths63.lean` exports this statement. Its starting representation may depend on the query's coordinate permutation. It does not assert that every pair of sample-fitting networks can be joined.

## Why the global network needs more neurons

The global upper bound uses six first-hidden-layer neurons:
\[
\sigma(x_1-x_2),\quad\sigma(x_2),\quad\sigma(-x_2),\quad
\sigma(x_3-x_4),\quad\sigma(x_4),\quad\sigma(-x_4).
\]
Their weighted sums give \(P=\max(x_1,x_2)\) and \(Q=\max(x_3,x_4)\). Three second-hidden-layer neurons and an affine output give
\[
\sigma(P-Q)+\sigma(Q)-\sigma(-Q)=\max(P,Q)=f.
\]
This witness uses zero biases. The lower bounds allow arbitrary biases.

For the one-hidden-layer obstruction, consider even the stronger model
\[
G(x)=b+v\cdot x+\sum_j a_j\sigma(w_j\cdot x+b_j).
\]
Near zero, its centered odd difference \(G(\varepsilon u)-G(-\varepsilon u)\) is \(\varepsilon\) times a fixed linear functional of \(u\). A nonzero hidden bias freezes that neuron's sign locally; a zero bias uses \(\sigma(t)-\sigma(-t)=t\). For MAX4, each coordinate direction gives odd difference \(\varepsilon\), forcing all four linear coefficients to equal one. The all-ones direction instead gives \(2\varepsilon\), not \(4\varepsilon\). Contradiction.

The two width lower bounds require more work. Their proof structure is:

- Positive homogeneity removes biases without changing widths or the globally represented MAX4 function.
- Looking along \(x+t(1,1,1,1)\) as \(t\to\pm\infty\) gives two exact asymptotic representations. If the second hidden layer has at most two neurons, their output weights must have opposite signs. Subtracting the representations gives a globally nonnegative linear form. It must vanish, forcing MAX4 to have a linear odd part, a contradiction. Thus the second width is at least three.
- First-layer rows with nonnegative diagonal slope must span the four-dimensional dual space; so must those with nonpositive slope. Both positive and negative slopes occur. Five or fewer rows would therefore mean exactly one positive, three zero, and one negative slope.
- A rigidity argument for the three zero-slope ReLU coordinates forces an input coordinate on which all three corresponding linear forms are nonzero. Lowering just that input coordinate creates a three-way top tie for MAX4, while freezing all three first-hidden-layer signs. The remaining local computation has the one-hidden-layer odd-linearity property, giving the same contradiction. Thus the first width is at least six.

The [complete coordinate calculation](MINIMALITY_APPENDIX.md) and declaration map in `MINIMALITY_PROOF_MAP.txt` supply these lower bounds. Together with the explicit witness and width padding, they establish global representability exactly when \(h_1\ge6\) and \(h_2\ge3\). This is componentwise minimality at two hidden layers, not a neuron-count comparison across every possible depth.

## What the gradient does explain

The derivative is the true first-order sensitivity of the realized function. Prescribing it independently of finite MAX4 observations shows that those observations do not determine the target's off-sample sensitivity. It does not show that the derivative misdescribes its own network, or that a training algorithm will select these interpolants.

Gradient saliency has long been described through this local linearization; see Simonyan, Vedaldi and Zisserman, [*Deep Inside Convolutional Networks*](https://arxiv.org/pdf/1312.6034) (2014), equation (4). Adebayo et al., [*Sanity Checks for Saliency Maps*](https://proceedings.neurips.cc/paper/2018/file/294a8ed24b1ad22ec2e7efea049b8737-Paper.pdf) (2018), found raw gradients responsive to their model and data randomizations, unlike some other saliency methods. Heo, Joo and Moon, [*Fooling Neural Network Interpretations via Adversarial Model Manipulation*](https://proceedings.neurips.cc/paper/2019/hash/7fea637fd6d02b8f0adf6f7dc36aed93-Abstract.html) (2019), is a close empirical precedent for changing model interpretations while approximately preserving aggregate predictive accuracy. The present exact finite-data and architecture statements should not be confused with those empirical claims, or presented as a novelty claim without further review.
