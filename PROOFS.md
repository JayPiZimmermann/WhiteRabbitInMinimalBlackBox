# Proofs

The proofs behind the post *Constructing a backdoor in a minimal network*: why one hidden layer cannot compute the maximum, why widths $(6,3)$ are the smallest that compute the maximum of four numbers, and why fitting every finite sample needs widths at least $(n,2)$. The statements about four inputs are also checked in Lean; [LEAN.md](LEAN.md) says where.

**Conventions.** Networks have ReLU activations $\sigma(t)=\max(t,0)$, arbitrary real weights and biases, an affine output and no skip connections. An $(h_1,h_2)$ network has two hidden layers, with $h_1$ neurons in the first and $h_2$ in the second. $\mathrm{Max}_n(x)=\max(x_1,\dots,x_n)$. A network *computes* $\mathrm{Max}_n$ if it equals $\mathrm{Max}_n$ on all of $\mathbb R^n$, and *fits* $\mathrm{Max}_n$ on a finite set $S$ if it equals $\mathrm{Max}_n$ at every point of $S$.

**Contents**

1. [The mirror test](#1-the-mirror-test): one hidden layer cannot compute $\mathrm{Max}_n$ for $n\ge3$.
2. [Exact computation of the maximum of four numbers](#2-exact-computation-of-the-maximum-of-four-numbers-63-is-minimal): $(6,3)$ is minimal.
3. [Fitting every finite sample](#3-fitting-every-finite-sample-n2-is-needed): widths $(n,2)$ are needed for $n\ge3$.

The constructions themselves (the $(4,2)$ network $F_L$, the backdoor and the identity example) are in the post. Two parts are proved only in Lean: the backdoor at an unseen input whose largest coordinate is tied (`patch_tied` in [Max4/HiddenPatch.lean](Max4/HiddenPatch.lean)), and the statements about the Gaussian error ([Max4/Gaussian.lean](Max4/Gaussian.lean)).

## 1. The mirror test

**For $n\ge3$, no network with one hidden layer computes $\mathrm{Max}_n$.**

Lean, for four inputs: [`no_one_hidden_max4`](Max4/Global.lean).

Let $n\ge3$. Because $\sigma(t)-\sigma(-t)=t$, for every network $G$ with one hidden layer and every point $p$, the *mirror difference* $G(p+u)-G(p-u)$ is linear in $u$ near $u=0$: neurons strictly on or off at $p$ are affine nearby, and neurons exactly at their kink obey the identity. Call this the *mirror test*. Now let $T$ be the set of coordinates in which $p$ takes its largest value. For small $u$ only these coordinates compete, so the mirror difference of the maximum is

$$
\max_{i\in T}u_i-\max_{i\in T}(-u_i)=\max_{i\in T}u_i+\min_{i\in T}u_i .
$$

If $T$ has at least two elements, this is $\varepsilon$ along each axis $u=\varepsilon e_i$, $i\in T$, so linearity predicts $|T|\thinspace\varepsilon$ along the sum of these axes, but the true value there is $2\varepsilon$. So $\mathrm{Max}_n$ fails the test wherever three or more coordinates share the largest value, for instance at $p=0$. Near any such point it agrees with no one-hidden-layer network, of any width, and in particular no one-hidden-layer network equals it everywhere.

$\mathrm{Max}_2$ passes the test: with $|T|\le2$, $\max_Tu+\min_Tu$ is $u_1+u_2$ or $2u_i$, which is linear. Indeed $\max(x_1,x_2)=\sigma(x_1-x_2)+\sigma(x_2)-\sigma(-x_2)$ needs only one hidden layer.

For three numbers the statement is due to [Mukherjee and Basu (2017)](https://arxiv.org/abs/1711.03073), Proposition 2.2, who prove it differently.

## 2. Exact computation of the maximum of four numbers: (6,3) is minimal

**No network with $h_1<6$ or $h_2<3$ computes $\mathrm{Max}_4$.**

Lean: [`max4_widths_iff`](Max4/Global.lean), from `six_le_of_eval_eq_max4` and `three_le_of_eval_eq_max4`.

### First layer: h₁ ≥ 6, whatever h₂ is

Call a first-layer neuron *up-facing*, *level* or *down-facing* according to whether its input weights sum to a positive number, zero or a negative number. Sliding an input $x$ along the *diagonal*, to $x+t\mathbf 1$, shifts the maximum: $\max(x+t\mathbf 1)=\max(x)+t$. For large $t$ (far up the diagonal) the down-facing neurons switch off, so the up-facing and level neurons must compute the maximum by themselves, and for that their input weight vectors must span $\mathbb R^4$: otherwise the output there would not change along a direction orthogonal to all of them, whereas the maximum is constant along no direction. For very negative $t$ (far down the diagonal) the same holds for the down-facing and level neurons. Level neuron activations do not change along the diagonal, so they can serve both ends, but their input weights lie in the three-dimensional space orthogonal to $(1,1,1,1)$.
In case the input weights of the level neurons span dimension $d\le2$, there are at least $d$ level neurons, and to span $\mathbb R^4$ at each end there have to be at least $4-d$ up-facing and $4-d$ down-facing neurons, so the count is at least $d+2(4-d)=8-d\ge6$.
In case the input weights of the level neurons span dimension three, one up-facing and one down-facing neuron could suffice. To stay below six, the first layer then has exactly one up-facing, one down-facing and three level neurons, and the three level input weight vectors, which span a three-dimensional space, are linearly independent.

We finish by showing that this case cannot work. In a region where each first-layer neuron stays on or stays off, the network depends only on the inputs of the neurons that are on, and we could replace it in these regions with a one-hidden-layer network by dropping all inactive neurons, getting rid of the active neurons' activation functions and merging the two first weight layers by matrix multiplication.
Far up the diagonal the down-facing neuron is off and the up-facing one on.

*In the region where all level neurons are off and far up the diagonal*, the network depends only on the up-facing neuron's input. (This region is not empty: the three level inputs are linearly independent, so they can take any three values, in particular three negative ones, and they do not change along the diagonal.) So the gradient of the maximum, the unit vector $e_i$ of the largest coordinate, is a multiple of that neuron's input weight vector. Hence the up-facing neuron's input depends on a single coordinate $x_k$, and $x_k$ is the largest coordinate wherever all level neurons are off.

*In the region where exactly one level neuron is on and far up the diagonal*, the network depends only on $x_k$ and that level neuron's input. So where another coordinate $x_i$ is the largest, $e_i$ is a combination of $e_k$ and the neuron's input weights, and as these sum to zero, they are a multiple of $e_i-e_k$: the neuron's input depends only on $x_i-x_k$. Such a place exists: start where all level neurons are off and vary only this neuron's input, keeping $x_k$ and the other two level inputs fixed (possible, as $e_k$ and the input weights of the level neurons form a basis of $\mathbb R^4$). Some other coordinate then moves, and in one direction it overtakes $x_k$, which by the first step requires this neuron to be on.

Two level neurons with the same $i$ would have parallel input weights, so by linear independence the three level neurons use the three different $i\ne k$. Now take a point far up the diagonal where the three coordinates other than $x_k$ share the largest value and exceed $x_k$ by a gap $\delta>0$. There each level neuron's input is a nonzero multiple of its difference $x_i-x_k=\delta$ plus its bias, so it is at its kink for at most one value of $\delta$. For every other $\delta$ no first-layer neuron is at its kink, and nearby the network agrees with a one-hidden-layer network. But the maximum is attained by three coordinates there, and the [mirror test](#1-the-mirror-test) shows that no one-hidden-layer network agrees with the maximum near such a point. [Safran (COLT 2026)](https://proceedings.mlr.press/v336/safran26a.html) and [Lu (2026)](https://doi.org/10.5281/zenodo.22728502) prove lower bounds for $\mathrm{Max}_n$ on the cube, quadratic in $n$, by arguments built on the same idea: a three-way tie of the maximum at which the first layer stays in one regime. Safran's argument is combinatorial (Mantel's theorem for a graph read off the first layer) and bounds the width of the network; Lu's bounds the first layer.

### Second layer: h₂ ≥ 3, whatever h₁ is

In the second layer one neuron is not enough: the output minus the output bias would be a multiple of a single ReLU and so never change sign, while the maximum takes every real value. Two neurons fail for the same reason if their output weights have the same sign or one of them is zero.

For output weights of different signs we need some notions. Call a first-layer neuron *up-facing*, *level* or *down-facing* according to whether its input weights sum to a positive number, zero or a negative number. Moving an input $x$ along the *diagonal*, to $x+t\mathbf 1$, adds $t$ times this sum to the neuron's input. So far up the diagonal, for large $t$, the up-facing neurons are on and the down-facing ones off; far down, for very negative $t$, it is the other way round; and the level neurons do not notice. The maximum moves along: $\max(x+t\mathbf 1)=\max(x)+t$.

If the signs differ, write the network as $F=a\thinspace\sigma(g_1)-b\thinspace\sigma(g_2)+c$ with $a,b>0$, where $g_1,g_2$ are the inputs of the two second-layer neurons, and compare the two ends of the diagonal. Fix $x$. Far up the diagonal, at $x+t\mathbf 1$ with $t$ large (how large depends on $x$), the down-facing first-layer neurons are off and the up-facing ones are on, hence affine, so $g_k(x+t\mathbf 1)=\alpha_kt+G_k^+(x)$. Here the slope $\alpha_k$ is the same for every $x$, and $G_k^+$ is a one-hidden-layer network in which only the level neurons keep their ReLU. The first neuron *grows*, $\alpha_1>0$, because the output $F(x+t\mathbf 1)=\max(x)+t$ grows with $t$ and only the first neuron has a positive output weight. The second neuron is *flat*, $\alpha_2=0$. Suppose not. Then for large $t$ the second neuron is on if $\alpha_2>0$ and off if $\alpha_2<0$, whatever $x$ is, so its ReLU no longer bends. If it is on, for example, then for all large $t$

$$
\max(x)+t=F(x+t\mathbf 1)=a\bigl(\alpha_1t+G_1^+(x)\bigr)-b\bigl(\alpha_2t+G_2^+(x)\bigr)+c.
$$

Both sides are affine in $t$, so their constant terms agree: $\max(x)=a\thinspace G_1^+(x)-b\thinspace G_2^+(x)+c$. This equation no longer contains $t$, so it holds at every $x$, however large $t$ had to be for that $x$. If the neuron is off, the same comparison gives $\max(x)=a\thinspace G_1^+(x)+c$ at every $x$. Either way the maximum would be a one-hidden-layer network on all of $\mathbb R^4$, which the [mirror test](#1-the-mirror-test) rules out.

With $\alpha_2=0$, the same comparison gives the first of the two formulas below. Far down the diagonal, at $x-t\mathbf 1$ with $t$ large, the up-facing neurons are off and the down-facing ones are on, so $g_k(x-t\mathbf 1)=\beta_kt+G_k^-(x)$, where $G_k^-$ is built like $G_k^+$, but from the down-facing instead of the up-facing neurons. There the same two steps, with the roles of the two neurons exchanged, give the second:

$$
\max=a\thinspace G_1^+-b\thinspace\sigma(G_2^+)+c\qquad\text{and}\qquad\max=a\thinspace\sigma(G_1^-)-b\thinspace G_2^-+c.
$$

This is not yet a contradiction: far up, the slopes come from the up-facing neurons, and far down from the down-facing ones, so the second neuron can be flat at one end and grow at the other. Take a point $p$ where three coordinates share the largest value. If $G_2^+(p)\ne0$, the ReLU in $\sigma(G_2^+)$ does not bend near $p$, so $\sigma(G_2^+)$ equals $G_2^+$ or $0$ there, and the first formula makes the maximum a one-hidden-layer network near $p$, which the [mirror test](#1-the-mirror-test) rules out. So $G_2^+(p)=0$, and likewise $G_1^-(p)=0$.

Now compare the two formulas. $G_k^+$ and $G_k^-$ have the same ReLU terms, those of the level neurons, so they differ by an affine function $A_k=G_k^+-G_k^-$. Subtract the second formula from the first and replace $\sigma(G_1^-)$ and $\sigma(G_2^+)$ using $\sigma(u)=u+\sigma(-u)$; what remains is

$$
a\thinspace\sigma(-G_1^-)+b\thinspace\sigma(-G_2^+)=a\thinspace A_1-b\thinspace A_2 .
$$

The left side is never negative, and an affine function on $\mathbb R^4$ that is bounded below is constant. At $p$ the left side is zero, so it is zero everywhere. Hence $G_2^+\ge0$ everywhere, so $\sigma(G_2^+)=G_2^+$, and the first formula makes the maximum the one-hidden-layer network $a\thinspace G_1^+-b\thinspace G_2^++c$ on all of $\mathbb R^4$, which the [mirror test](#1-the-mirror-test) rules out. The argument uses only a point where three coordinates tie, so it gives $h_2\ge3$ for $\mathrm{Max}_n$ with any $n\ge3$.

## 3. Fitting every finite sample: (n,2) is needed

**For $n\ge3$, fitting $\mathrm{Max}_n$ on every finite sample needs widths at least $(n,2)$.**

Lean, for four inputs: [`fitsEveryFiniteSample_iff`](Max4/FiniteWidth.lean), from `four_le_of_fits`, `not_fits_width_one` and `shallow_obstruction`.

### First layer: h₁ ≥ n, whatever h₂ is

We construct a finite sample that forces every network fitting it to take each $e_i$ as its gradient with respect to the input somewhere. This proves that the first layer needs at least $n$ neurons, as the network's gradient, wherever it exists, lies in the span of the input weight vectors of the first-layer neurons.
For each $i\in\lbrace1,\dots,n\rbrace$, take many sample points on the curve $e_i+\tfrac12(t,t^2,\dots,t^n)$ with $|t|<1$, along which $x_i$ is the largest coordinate. Any $n+1$ of them are affinely independent, since an affine relation among them would give a polynomial of degree at most $n$ with $n+1$ roots. A network of given widths has a bounded number of *activation patterns*, the possible sets of neurons that are on, so with enough points, $n+1$ of them share one. On the region of that pattern the network is affine, and it equals $x_i$ at $n+1$ affinely independent points, so it equals $x_i$ there. The region is convex (it is cut out by linear inequalities, those of the first-layer neurons and, the first layer being affine there, those of the second-layer neurons), so it contains the simplex spanned by these points, and inside this simplex the network has gradient $e_i$.

### Second layer: h₂ ≥ 2, whatever h₁ is

A network of widths $(h,1)$ outputs a constant $c$ where its second-layer neuron is off, and agrees with a one-hidden-layer network $G$ of width $h$ where it is on. So if it fits the maximum on a sample, so does $G$, except at points labelled $c$. Apply this to a sample $S$ together with the shifted copy $S+t\mathbf 1$, with $t$ so large that no label occurs in both: one of the two has no point labelled $c$, so $G$ fits the maximum on all of it, and since $\max(x+t\mathbf 1)=\max(x)+t$, shifting back gives a one-hidden-layer network of width $h$ that fits the maximum on $S$. This works for every finite $S$, so one-hidden-layer networks of width $h$ would fit every finite sample, which the next dropdown rules out.

### Depth: for every width h, some finite sample defeats one hidden layer of width h

We show that for every width $h$ some finite sample defeats every one-hidden-layer network $G$ of width $h$, that is, $G$ differs from $\mathrm{Max}_n$ at some sample point. The sample has to depend on $h$, since a wide enough one-hidden-layer network fits any fixed finite sample.

The idea is the [mirror test](#1-the-mirror-test) at the origin, where all coordinates tie. It says that the mirror difference $G(u)-G(-u)$ is linear in $u$ near $0$, that is, for $u$ closer to $0$ than every kink of $G$ that misses $0$. A finite sample cannot use "near $0$", since the kinks of $G$ may come arbitrarily close to it. Instead we look at the mirror difference in a few directions $d$, at the points $\pm td$, and at two scales $t$, chosen so that no neuron changes its behaviour between the two scales.

Fix a one-hidden-layer network $G(x)=\sum_{j=1}^ha_j\thinspace\sigma(w_j\cdot x+b_j)+c$ of width $h$. The sample we build depends only on $h$, not on $G$, so the argument has to work for every such $G$. Write $m_f(u)=f(u)-f(-u)$ for the mirror difference of a function $f$, fix also a direction $d$, and look at $m_G(td)$ for scales $t>0$. Take one neuron of $G$, write it as $\sigma(w\cdot x+b)$, and let $s=w\cdot d$. Its contribution to $m_G(td)$ is its output weight times $\sigma(st+b)-\sigma(-st+b)$; in the rest of this paragraph we leave the output weight out. As long as the segment from $-td$ to $td$ does not reach the neuron's kink, that is for $t<|b|/|s|$, the neuron is affine on the segment and contributes $2st$ to $m_G(td)$ if $b>0$ and $0$ if $b<0$. Once the segment crosses the kink, for $t>|b|/|s|$, the neuron is on at one end and off at the other and contributes $st+b\thinspace\mathrm{sign}(s)$. So its contribution $\sigma(st+b)-\sigma(-st+b)$ to the mirror difference $m_G(td)$ is piecewise linear in $t$ with a single kink at $t=|b|/|s|$, which we call the neuron's *critical scale* for $d$ (if $s=0$ the neuron contributes nothing, and we set its critical scale to $\infty$). The rate of change of this contribution in $t$ is $\lambda s$, where $\lambda$ counts at how many of the two points $\pm td$ the neuron is on: each end where it is on contributes $s$ per unit of $t$, each end where it is off contributes nothing. Below the critical scale the neuron is on at both ends or at neither, depending on the sign of $b$, so $\lambda=2$ or $\lambda=0$; above it the neuron is on at exactly one end, so $\lambda=1$. In particular $\lambda$ stays the same as long as $t$ does not pass the critical scale.

For $\mathrm{Max}_n$ we use the directions $d_l=(2h+2,\thinspace l,\thinspace0,\dots,0)\in\mathbb R^n$ for integers $|l|\le2h+1$. At $td_l$ the first coordinate is the largest, and at $-td_l$ the largest coordinate is $t\max(-l,0)$, so

$$
m_{\mathrm{Max}_n}(td_l)=t\bigl(2h+2-\max(-l,0)\bigr).
$$

Its rate of change in $t$ is $2h+2-\max(-l,0)$, which bends at $l=0$ as a function of $l$. This is where $n\ge3$ enters: for two numbers there is no zero coordinate, the rate is affine in $l$, and the argument fails, as it must.

Now take three directions $d_l$ with $l_1<0\le l_2<l_3$ and two scales $\varepsilon<\varepsilon'$, and suppose that for every neuron of $G$ the three critical scales all lie at or below $\varepsilon$, or all at or above $\varepsilon'$. For a function $f$ on $\mathbb R^n$, write

$$
\Delta_f(l)=m_f(\varepsilon'd_l)-m_f(\varepsilon d_l)
$$

for the change of its mirror difference in direction $d_l$ from scale $\varepsilon$ to scale $\varepsilon'$. By assumption, in all three directions each neuron $j$ of $G$ has the same $\lambda_j$ between the two scales, so it contributes $a_j(\varepsilon'-\varepsilon)\lambda_js$ to $\Delta_G(l)$, with $s=w_j\cdot d_l$. The output bias cancels, so

$$
\Delta_G(l)=(\varepsilon'-\varepsilon)\sum_{j=1}^ha_j\lambda_j\bigl((2h+2)w_{j1}+l\thinspace w_{j2}\bigr),
$$

while for the maximum

$$
\Delta_{\mathrm{Max}_n}(l)=(\varepsilon'-\varepsilon)\bigl(2h+2-\max(-l,0)\bigr).
$$

The first is affine in $l$. The second is the same at $l_2$ and $l_3$ but smaller at $l_1$, while an affine function of $l$ that agrees at $l_2$ and $l_3$ is constant. So $\Delta_G\ne\Delta_{\mathrm{Max}_n}$ at one of $l_1,l_2,l_3$. Hence $G$ differs from $\mathrm{Max}_n$ at one of the twelve points that enter these $`\Delta`$s, $\pm\varepsilon d_l$ and $\pm\varepsilon'd_l$ with $l\in\lbrace l_1,l_2,l_3\rbrace$.

It remains to choose the sample so that every $G$ of width $h$ meets this condition for some triple of directions and some pair of scales. Take the $h+1$ disjoint triples $\lbrace-(i+1),2i,2i+1\rbrace$ for $i=0,\dots,h$, the $h+1$ pairs $(r^{2k},r^{2k+1})$ for $k=0,\dots,h$ with $r=8(h+1)$, and as the sample all $12(h+1)^2$ points $\pm r^{2k}d_l$ and $\pm r^{2k+1}d_l$. Each neuron rules out at most one triple, and on the other triples at most one pair, so with only $h$ neurons some triple and some pair remain on which the argument above applies:

- For a neuron, $s=(2h+2)w_1+lw_2$ changes by $w_2$ when $l$ grows by one, so $|s|<|w_2|/2$ for at most one integer $l$; rule out the triple containing it. On any other triple $|s|\ge|w_2|/2$, and its members differ by at most $4h+2$, so the three values of $|s|$, and with them the three critical scales $|b|/|s|$, lie within a factor $1+2(4h+2)\le r$ of each other (or are all $\infty$).
- Three critical scales within a factor $r$ of each other cannot include one below $r^{2k+1}$ and one above $r^{2k'}\ge r^{2k+2}$ for $k<k'$, since these two are more than a factor $r$ apart. So for at most one $k$ is some critical scale below $r^{2k+1}$ and some above $r^{2k}$, which is exactly when the condition fails at pair $k$.

