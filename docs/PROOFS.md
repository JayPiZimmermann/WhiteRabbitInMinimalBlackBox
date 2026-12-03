# Proof appendix

Throughout, \(\sigma(t)=\max(0,t)\), \(f(x)=\max_{1\le i\le4}x_i\), and networks have real weights and biases, two hidden ReLU layers, an affine scalar output, and no skip connections. A width pair counts the first and second hidden layers. All finite datasets below carry the labels \(f(s)\).

The core MAX4 statements below have an independent standalone Lean build and exact declaration/axiom audit in this package. The detailed lower-bound discussion is a proof outline; its complete coordinate argument is preserved in the minimality proof map and Lean sources.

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

## Prescribing a gradient as well

Let \(c=o-f(z)\ne0\). Add two first-hidden-layer neurons
\[
p_+(x)=\sigma(1+M\ell(x)+a(x)),\qquad
p_-(x)=\sigma(1-M\ell(x)+a(x)),
\]
where \(a\) is affine and \(a(z)=0\). Use the third second-hidden-layer neuron for
\[
H(x)=\sigma\bigl(3+K(x)-p_+(x)-p_-(x)\bigr).
\]
Here \(K\) is an affine combination of the four existing first-hidden-layer activations, with \(K(z)=0\). It costs no new neurons. Choose
\[
M=3+\sum_{s\in S}\bigl(|a(s)|+|K(s)|\bigr).
\]
At a sampled input, one of the two separator preactivations is strictly greater than \(3+|K(s)|\). Hence the outer preactivation is strictly negative. By continuity, \(H\) vanishes on a neighborhood of every sample, not just at the sample itself. The formula also covers the empty sample.

At \(z\), both inner preactivations equal one, and the outer preactivation also equals one. They remain positive on a neighborhood. On that neighborhood the separator terms cancel:
\[
H(x)=1+K(x)-2a(x).
\]
The resulting network is \(F=F_L+cH\).

When at most two coordinates maximize, put every maximizer in the first pair by permuting coordinates. Then
\[
\max(z_3,z_4)<\max(z_1,z_2).
\]
Choose \(L\) strictly below the relevant coordinates of \(S\cup\{z\}\). Now \(A(z)>B(z)\), and locally \(F_L=A+L\). This one observation handles both unique and double maxima. The function \(A\) may have a corner, which we cancel using the existing features:
\[
K(x)=-\frac{A(x)-A(z)}c,\qquad
a(x)=-\frac{g\cdot(x-z)}{2c}.
\]
Consequently, throughout a neighborhood of \(z\),
\[
\begin{aligned}
F(x)&=A(x)+L+c\left(1-\frac{A(x)-A(z)}c
                   +\frac{g\cdot(x-z)}c\right)\\
    &=o+g\cdot(x-z).
\end{aligned}
\]
The realized network is differentiable at the query even though MAX4 itself is not. Cancellation is an identity of functions, not a choice of derivative convention at a ReLU corner.

This proves the stated joint theorem for one or two maximizing coordinates. Choosing \(o=f(z)+1\) gives arbitrary-gradient freedom without prescribing an output on the same query class. The construction divides by \(c\); it does not settle \(o=f(z)\). Three- and four-way maximizing ties also remain outside this theorem. These are gaps in the construction, not architecture impossibility results.

The strict choice of \(L\) makes \(F_L=f\) on a neighborhood of every sample, and the strict cutoff margin makes the correction zero there. Therefore \(F=f\) locally at every sampled input. At a sampled input with unique maximizer \(i\), the gradient is exactly \(e_i\). With several maximizing coordinates, the network retains MAX4's nondifferentiable local behavior. Ties among losing coordinates cause no such problem.

The unified pair-dominance proof is also checked in the original development. The standalone theorem currently uses the earlier, equivalent proof by separate unique- and double-maximum cases.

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

The complete coordinate calculation, dependency map, and exact Lean declarations for these lower bounds are recorded in `MINIMALITY_PROOF_MAP.txt`. Together with the explicit witness and width padding, they establish global representability exactly when \(h_1\ge6\) and \(h_2\ge3\). This is componentwise minimality at two hidden layers, not a neuron-count comparison across every possible depth.

## What the gradient does explain

The derivative is the true first-order sensitivity of the realized function. Prescribing it independently of finite MAX4 observations shows that those observations do not determine the target's off-sample sensitivity. It does not show that the derivative misdescribes its own network, or that a training algorithm will select these interpolants.

Gradient saliency has long been described through this local linearization; see Simonyan, Vedaldi and Zisserman, [*Deep Inside Convolutional Networks*](https://arxiv.org/pdf/1312.6034) (2014), equation (4). Adebayo et al., [*Sanity Checks for Saliency Maps*](https://proceedings.neurips.cc/paper/2018/file/294a8ed24b1ad22ec2e7efea049b8737-Paper.pdf) (2018), found raw gradients responsive to their model and data randomizations, unlike some other saliency methods. Heo, Joo and Moon, [*Fooling Neural Network Interpretations via Adversarial Model Manipulation*](https://proceedings.neurips.cc/paper/2019/hash/7fea637fd6d02b8f0adf6f7dc36aed93-Abstract.html) (2019), is a close empirical precedent for changing model interpretations while approximately preserving aggregate predictive accuracy. The present exact finite-data and architecture statements should not be confused with those empirical claims, or presented as a novelty claim without further review.
