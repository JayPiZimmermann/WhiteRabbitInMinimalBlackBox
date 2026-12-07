# Constructing a backdoor in a minimal network

*I developed this post during my first week as an ILIAD fellow.*

A magician shows you a box, proves that it is as small as a box can be, and pulls a white rabbit out of it. This post does the same with a neural network. The box is the smallest ReLU network with two hidden layers that computes the maximum of four numbers. The rabbit is a *backdoor*: a network of the same size that has the right output and input gradient at every input you tested, but exhibits any output and input gradient at one you didn't.

How many hidden layers does a ReLU network need to compute a continuous piecewise linear function? Exact representation by neural networks has occupied mathematicians for a while, but for ReLU networks the depth question was settled only this autumn: two hidden layers suffice.[^depth] For over a decade it had been clear that the maximum of $n$ numbers, $\mathrm{Max}_n(x)=\max(x_1,\dots,x_n)$, would be central to the answer, since every function of $x\in\mathbb R^d$ that a ReLU network computes is a signed sum of possibly many maxima of $d+1$ affine functions of $x$, each of them $\mathrm{Max}_{d+1}$ after an affine map.[^wangsun] Now the race is on for the natural follow-up: how *wide* must the two layers be to compute $\mathrm{Max}_n$?[^width]

Neural networks are weird creatures, and small specimens are enough to see it. Computing $\mathrm{Max}_4(x)=\max(x_1,x_2,x_3,x_4)$ needs two hidden layers (one is not enough, by the [mirror test](#The_mirror_test) in the appendix), and it is not hard to see that six neurons in the first and three in the second suffice. A maximum of two numbers costs three neurons, $\max(a,b)=\sigma(a-b)+\sigma(b)-\sigma(-b)$ with $\sigma(t)=\max(0,t)$, so the first layer can compute $\max(x_1,x_2)$ and $\max(x_3,x_4)$, while the second layer computes the maximum of the two outcomes.[^arora] Nothing smaller works: remove a neuron from either layer, and no choice of weights computes the maximum (proof in the appendix).[^frontier]

(Throughout, networks have ReLU activations, arbitrary real weights and biases, an affine output and no skip connections, and two hidden layers unless said otherwise. An *$(h_1,h_2)$ network* has $h_1$ neurons in the first hidden layer and $h_2$ in the second.)

## The surprise

> **Claim.** Take any finite set $S$ of inputs in $\mathbb R^4$, as large as you like, any input $z$ outside it, any value $o$ and any gradient $g\in\mathbb R^4$. There is a $(6,3)$ network that computes the maximum exactly on $S$, with the correct gradient at every sample point that has a unique largest coordinate, and that equals $o+g\cdot(x-z)$ near $z$.

So a network of exactly the minimal size passes every test you have run, and at an input you did not test it answers anything you like, sloping in any direction you like. That is a backdoor in a minimal network.

In classes on explainability I learned that gradients explain network decisions.[^saliency] Here the gradient $g$ at $z$ is independent of the output $o$ there, and of everything the network does on the sample. In particular, $o$ may be the true value $\max(z)$: then the network answers correctly at $z$, and only its gradient is wrong.

How can this be? Each of the nine neurons is needed to compute the maximum. Where is the room?

If you like puzzles, stop here for a minute.

:::spoiler
Hint: every finite set of inputs has a *floor*, a number $L$ below all of its coordinates.
:::

## The false bottom

The catch is in the word *needed*. Every neuron is needed to compute the maximum on all of $\mathbb R^4$. A sample is finite, and on finite data the maximum is cheaper: indeed, four neurons and two are enough. That is the *false bottom*: for finite data, the box has room to spare.

A ReLU passes only nonnegative values, so carrying a signed number through a layer normally costs two neurons, $t=\sigma(t)-\sigma(-t)$. If $t$ never drops below a floor $L$, one neuron does it:
$$
t=\sigma(t-L)+L\qquad(t\ge L).
$$
For two inputs this already saves a neuron: when $x_2\ge L$,
$$
\max(x_1,x_2)=\sigma(x_1-x_2)+\sigma(x_2-L)+L.
$$
Now do it twice. The first hidden layer computes
$$
\sigma(x_1-x_2),\quad \sigma(x_2-L),\quad \sigma(x_3-x_4),\quad \sigma(x_4-L).
$$
Let $A$ be the sum of the first two and $B$ the sum of the last two. The second hidden layer computes $\sigma(A-B)$ and $\sigma(B)$, and the output is
$$
F_L(x)=\sigma(A-B)+\sigma(B)+L .
$$
Expanding the ReLUs gives a closed form:
$$
F_L(x)=\max\{\,x_1,\;x_2,\;x_3,\;x_4,\;\;L,\;\;x_1-x_2+L,\;\;x_3-x_4+L\,\}.
$$

So $F_L$ is the maximum plus three extra competitors, $L$, $x_1-x_2+L$ and $x_3-x_4+L$, and $F_L$ equals the maximum on the unbounded box $\{x_2\ge L,\ x_4\ge L\}$, with $x_1$ and $x_3$ free. Every finite sample lies in such a box once $L$ is below all of its coordinates, so $F_L$ fits it exactly.[^lu]

![The maximum and the network F_L seen from above: they share the blue faces, and the network has two extra orange walls where it exceeds the maximum.](https://raw.githubusercontent.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/main/figures/false_bottom.png)

*The graphs over the $(x_2,x_4)$-plane, seen from above, with $x_1=x_3=1$ and $L=-1$: on the left the maximum, here $\max(1,x_2,x_4)$; on the right the network $F_L(x)=\max\{x_1,x_2,x_3,x_4,L,x_1-x_2+L,x_3-x_4+L\}$, here $\max(1,|x_2|,|x_4|)$. Each face is labelled with its height. The two agree on the blue faces, which contain the sample (dots); on the orange faces $F_L$ is larger.*

The network $F_L$ is as small as it gets: with fewer neurons in either layer, some finite sample cannot be fitted. Enough sample points force each unit vector $e_i$ to be the gradient somewhere, which takes four first-layer neurons, and with a single second-layer neuron the network would in effect have one hidden layer, which cannot fit every finite sample (proof in the appendix).[^finite]

The $(4,2)$ architecture is also strange in the loss landscape. Measure the error under standard Gaussian inputs. As $L\to-\infty$, the mean squared error of $F_L$ tends to zero. But no $(4,2)$ network has zero error, because zero error would mean computing the maximum everywhere, and that needs $(6,3)$. The error depends continuously on the parameters, so a bounded sequence of parameters whose error tends to zero would have a limit point with zero error. So driving the error to zero forces some parameters to infinity.

Fixed-size approximation with exploding parameters is a known phenomenon.[^closed] Here it happens only because $\mathbb R^4$ is unbounded: on any bounded region, $F_L$ is exact once $L$ is low enough.

## The backdoor's mechanism

Now the trick is visible: on a finite sample a $(6,3)$ network has three neurons to spare, two in the first layer and one in the second. This already allows us to add a function that vanishes on $S$ but is active on $z$:

Pick a hyperplane through $z$ that misses every sample point in $S$. Scale its equation $\ell(x)=w\cdot(x-z)$ so that $|\ell|\ge1$ on $S$. The *slab* $|\ell|<1$ contains $z$ and no sample point. We then define the network in the following way.
$$
H(x)=\sigma\bigl(1-\sigma(\ell(x))-\sigma(-\ell(x))\bigr),\qquad
F=F_L+\bigl(o-F_L(z)\bigr)\,H .
$$
It is easy to see that $H$ is one at $z$ but zero at $S$ so $F(z)=o$ while $F=F_L=\max$ on $S$. However, in this construction $F$ is not differentiable at $z$ so prescribing the gradient as well takes a slightly more sophisticated approach.

+++ Prescribing the gradient too

For a large $m \in \mathbb{R}$ and an affine function $\rho$ that is positive at $z$, the neurons $\sigma(\rho-m\ell)$ and $\sigma(\rho+m\ell)$ are both on near $z$, where they add up to $2\rho$, while at every sample point one of them is off and the other is huge; let us call them *switches*.

Using $A = \sigma(x_1-x_2) + \sigma(x_2 - L)$ and $B = \sigma(x_3-x_4) + \sigma(x_4 - L)$ from the definition of $F_L$ let us consider
$$
F=\sigma(B-A)+\sigma\bigl(A-\sigma(\rho-m\ell)\bigr)+\sigma\bigl(A-\sigma(\rho+m\ell)\bigr)+L .
$$
This is $F_L$ in the form $\sigma(B-A)+\sigma(A)+L$, that is with the roles of $A$ and $B$ exchanged (both forms equal $\max(A,B)+L$), except that $\sigma(A)$ has been split in two. The two middle terms are *copies* of $A$, each controlled by one switch: a copy is *open* while its switch is below $A$, and closed once the switch exceeds $A$.

At and near each sample point, one switch is off, so its copy passes $A$, and the other switch exceeds $A$ and closes its copy. This needs $m$ to be large: since $|\ell|\ge1$ on $S$, both hold, with strict inequalities and hence also nearby, once $m>|\rho|+A$ at every sample point, and as $S$ is finite such an $m$ exists. Both $\rho$ and $A$ depend on $L$, so we first choose $L$, as described below, and then $m$. So $F=F_L=\max$ there, with the right gradient wherever the maximum has one.

Near $z$, in case both switches are on and both copies $\sigma\bigl(A-\sigma(\rho-m\ell)\bigr)$ and $\sigma\bigl(A-\sigma(\rho+m\ell)\bigr)$ are open, the terms $\pm m\ell$ cancel:
$$
F=\sigma(B-A)+2A-2\rho+L .
$$
Now suppose that $z_1$ is the unique largest coordinate of $z$ (we can relabel the coordinates if necessary, since the maximum does not depend on their order), and that $L$ is below all coordinates of $z$ as well. Near $z$ the first term $\sigma(B-A)$ vanishes and $A=x_1-L$, so
$$
\rho(x)=x_1-\tfrac12(o+L)-\tfrac12\,g\cdot(x-z)
$$
gives $F(x)=o+g\cdot(x-z)$. This needs both switches to be on and both copies to be open at $z$, that is $\rho(z)>0$ and $A(z)>\rho(z)$. With $A(z)=z_1-L$ these read $L<2z_1-o$ and $L<o$, so we can achieve them, and keep $L$ below all coordinates of $S$ and of $z$, by choosing $L$ small enough, whatever $o$ and $g$ are. In particular $o=\max(z)$ is allowed.

Where can this $F$ differ from the maximum? The argument for the sample points gives $F=F_L$ wherever $m|\ell|\ge|\rho|+A$, and $F_L=\max$ wherever $x_2\ge L$ and $x_4\ge L$. So $F$ can differ from the maximum only where $m|\ell|<|\rho|+A$, a thin region around the hyperplane $\ell=0$, or where $x_2<L$ or $x_4<L$. Choosing $L$ low enough and then $m$ large enough makes the probability of this set under standard Gaussian inputs as small as we like.

The case when $z$ does not have a unique maximizing index needs to be handled differently, because then $A$ or $\sigma(B-A)$ has a kink at $z$ (for example $A$, if $z_1=z_2$), so the formula above is not affine near $z$; the Lean certificate covers all cases and uses a different $(6,3)$ network for this one (`patch_tied`).[^lean]

+++

Seen from outside, this is a backdoor: correct on every input you checked, arbitrary at a *trigger*, and inside the smallest architecture that computes the *honest* function. The network can be wrong not only at the trigger $z$ itself: it may differ from the maximum on a thin region around a hyperplane through $z$, and below the floor. Both regions can be made as unlikely under Gaussian inputs as you like (see the dropdown above). Of course, I constructed the backdoor deliberately; I haven't shown that ordinary training would find it. In a network this small the trick is easy to spot by inspecting the weights, though planted backdoors can be much harder to detect in general.[^goldwasser]

## The same trick in a smaller box

Arturs Berzins pointed out that the identity function on $\mathbb R$ already shows this phenomenon. Among networks with two hidden layers, computing $x\mapsto x$ on all of $\mathbb R$ needs widths $(2,2)$ while fitting a finite sample needs only $(1,1)$. Indeed, with a single first-layer neuron the network is constant on a half-line, and with a single second-layer neuron its output is bounded on one side, so neither width can be one, while $x=\sigma\bigl(\sigma(x)-\sigma(-x)\bigr)-\sigma\bigl(\sigma(-x)-\sigma(x)\bigr)$ has widths $(2,2)$; and $\sigma(\sigma(x-L))+L$ equals $x$ for all $x\ge L$, so it fits every sample above $L$. Note that here the two hidden layers are a choice: one hidden layer already computes the identity, $x=\sigma(x)-\sigma(-x)$, so $(2,2)$ is minimal in the widths but not in depth, whereas for the maximum two hidden layers are forced by the [mirror test](#The_mirror_test).

> **Claim.** Take any finite set $S\subset\mathbb R$, any point $z\notin S$, even one between two sample points, any value $o$ and any slope $g$. There is a $(2,2)$ network that equals the identity near every point of $S$ and equals $o+g\,(x-z)$ near $z$.

Without the width bound this is known: ReLU networks can match prescribed values and gradients at any finite set of points.[^sobolev] A $(1,1)$ network cannot do this: it is monotone, so if it fits two sample points $s_-<z<s_+$, its values between them stay between $s_-$ and $s_+$.

![A (2,2) network that is the identity on six sample points and has value 6 and slope −1 at z=0, between them; on the right its weights.](https://raw.githubusercontent.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/main/figures/identity_backdoor.png)

*Left: the network $F$ equals $x$ at and near the sample points (dots), but at $z=0$, between them, it has value $6$ and slope $-1$. Right: its weights on the edges and its biases in the nodes.*

+++ The construction

Shift so that $z=0$ (replace $x$ by $x-z$ and $o$ by $o-z$, and add $z$ to the output at the end), let $r$ be the distance from $0$ to the nearest sample point and $R$ the distance to the farthest, put $a=r/4$, and let $D$ be large. The first layer holds two *switches* facing opposite ways, $s_1=\sigma(a-x)$ and $s_2=\sigma(a+x)$; both are on in $(-a,a)$, and outside it only one of them is. The second layer holds two copies of the identity,
$$
p_1=\sigma(D+a-s_1+c_1s_2),\qquad p_2=\sigma(D-a+s_2+c_2s_1),
$$
and the output is $F=p_1+p_2-D$. Left of $-a$ we have $s_2=0$ and $s_1=a-x$, so $p_1=\sigma(D+x)=D+x$ at every sample point once $D$ exceeds the distance from $0$ to every sample point, that is $D>R$, while $p_2=\sigma\bigl(D-a+c_2(a-x)\bigr)$ is off at every sample point if $c_2$ is negative enough: there $a-x\ge a+r=5a$, so the input of $p_2$ is at most $D-a+5ac_2$, which is negative once $c_2<-(D-a)/(5a)$. So there $F=x$. Right of $a$ the two copies exchange roles, with the bound $c_1<-(D+a)/(5a)$ in place of the one for $c_2$, and again $F=x$. Near $0$ both switches and both copies are on, and
$$
F(x)=D+a\,(c_1+c_2)+(2+c_1-c_2)\,x .
$$
So choose $c_1+c_2=(o-D)/a$ and $c_1-c_2=g-2$, that is $c_1,c_2=(o-D)/(2a)\pm(g-2)/2$. For large $D$ both $c_1$ and $c_2$ are close to $-D/(2a)$, which is below both bounds, $-(D+a)/(5a)$ and $-(D-a)/(5a)$. At $0$ each switch equals $a$, so each copy receives about $D-\tfrac12D>0$ and is open. At a sample point the switch that is on is at least $a+r=5a$, five times larger, so the copy it controls receives at most about $D-\tfrac52D<0$ and is closed. Precisely, all inequalities used here hold once $D>\max\bigl(R,\;2|o|+2a|g-2|+a\bigr)$. They are strict, so they also hold near the sample points and near $0$.

+++

## What the trick teaches

Once you know where the rabbit hides, it is just a trick. Here is what I think it teaches.

**The data picks out a whole set of functions.** Fix the architecture and a sample $S$. The parameters that fit the sample form the *empirical fiber*
$$
E_S=\{\theta : F_\theta=\max\text{ on }S\},
$$
and the parameters that compute one particular function $f$ form its *function fiber*. The empirical fiber is the union of the function fibers of all functions that agree with the maximum on $S$:
$$
E_S=\bigcup_{f\,=\,\max\text{ on }S}\{\theta : F_\theta=f\}.
$$
Here the honest network, which computes the maximum everywhere, and all the backdoored ones lie in the same empirical fiber, in different function fibers. Which function you end up with depends on the geometry of this set and on how training moves through it: its dimension, its singularities, whether it is connected. Singular learning theory measures part of this with the local learning coefficient;[^slt] simplicity-bias arguments[^vp] and functional dimension[^fd] measure other parts. This is why I want to study how the empirical fiber splits into function fibers: that is where the gap between "fits the data" and "computes the intended function" lives.

**A loss landscape can have no bottom.** It might not be well defined to look at "the parameters minimizing the loss". Indeed, for $(4,2)$ networks the Gaussian population loss has infimum zero but no minimum.[^soudry]

None of these phenomena is new in general: data underdetermines functions,[^memorize] fixed-size network classes are not closed, and backdoors can hide where nobody looks. What the maximum of four numbers adds is an example in which every piece is explicit and the network is as small as possible. That makes it a good toy for testing ideas about fibers and loss landscapes. Some questions I cannot answer yet:

- **Does training find the honest network?** Train a $(6,3)$ network from a standard initialization on a finite Gaussian sample until it fits. Does it compute the maximum exactly, and if not, how wrong is it between the samples? Does weight decay help?
- **What is the smallest box that can hide a rabbit?** $(4,2)$ networks fit every finite sample. Can one of them also take any chosen value at an unseen input? $(6,3)$ networks can. What about the widths in between, such as $(5,2)$ or $(4,3)$?
- **Is the $(6,3)$ empirical fiber connected?** Training changes the weights continuously, so this asks whether every network that fits the sample can be moved to an exact one, or to a backdoored one, while the training loss stays zero.
- **Does Bayesian learning prefer the honest network?** If the training inputs are drawn from a distribution supported on $S$, the set of parameters with zero population loss is $E_S$, and as the number of draws grows the Bayesian posterior concentrates where the local learning coefficient is smallest. Is it smaller at exact networks than at backdoored ones?
- **What are the optimal widths for $\mathrm{Max}_n$?** Which widths does a network need to fit $\mathrm{Max}_n$ on every finite sample, and which to compute it exactly? For $n=4$ the answers are $(4,2)$ and $(6,3)$, and for $n=3$ they are $(3,2)$ and $(4,3)$; for larger $n$ I do not know how far apart the two are, or even whether there is a single smallest pair of widths, since the two widths might trade off against each other.[^nwidths]

## Appendix: proofs

### The mirror test

+++ For $n\ge3$, no network with one hidden layer computes $\mathrm{Max}_n$

Let $n\ge3$. Because $\sigma(t)-\sigma(-t)=t$, for every network $G$ with one hidden layer and every point $p$, the *mirror difference* $G(p+u)-G(p-u)$ is linear in $u$ near $u=0$: neurons strictly on or off at $p$ are affine nearby, and neurons exactly at their kink obey the identity. Call this the *mirror test*. Now let $T$ be the set of coordinates in which $p$ takes its largest value. For small $u$ only these coordinates compete, so the mirror difference of the maximum is
$$
\max_{i\in T}u_i-\max_{i\in T}(-u_i)=\max_{i\in T}u_i+\min_{i\in T}u_i .
$$
If $T$ has at least two elements, this is $\varepsilon$ along each axis $u=\varepsilon e_i$, $i\in T$, so linearity predicts $|T|\,\varepsilon$ along the sum of these axes, but the true value there is $2\varepsilon$. So $\mathrm{Max}_n$ fails the test wherever three or more coordinates share the largest value, for instance at $p=0$. Near any such point it agrees with no one-hidden-layer network, of any width, and in particular no one-hidden-layer network equals it everywhere.

$\mathrm{Max}_2$ passes the test: with $|T|\le2$, $\max_Tu+\min_Tu$ is $u_1+u_2$ or $2u_i$, which is linear. Indeed $\max(x_1,x_2)=\sigma(x_1-x_2)+\sigma(x_2)-\sigma(-x_2)$ needs only one hidden layer.

For three numbers the statement is due to [Mukherjee and Basu (2017)](https://arxiv.org/abs/1711.03073), Proposition 2.2, who prove it differently.

+++

### Exact computation of $\mathrm{Max}_4$: $(6,3)$ is minimal

+++ First layer: $h_1\ge6$, whatever $h_2$ is

Call a first-layer neuron *up-facing*, *level* or *down-facing* according to whether its input weights sum to a positive number, zero or a negative number. Sliding an input $x$ along the *diagonal*, to $x+t\mathbf 1$, shifts the maximum: $\max(x+t\mathbf 1)=\max(x)+t$. For large $t$ (far up the diagonal) the down-facing neurons switch off, so the up-facing and level neurons must compute the maximum by themselves, and for that their input weight vectors must span $\mathbb R^4$: otherwise the output there would not change along a direction orthogonal to all of them, whereas the maximum is constant along no direction. For very negative $t$ (far down the diagonal) the same holds for the down-facing and level neurons. Level neuron activations do not change along the diagonal, so they can serve both ends, but their input weights lie in the three-dimensional space orthogonal to $(1,1,1,1)$.
In case the input weights of the level neurons span dimension $d\le2$, there are at least $d$ level neurons, and to span $\mathbb R^4$ at each end there have to be at least $4-d$ up-facing and $4-d$ down-facing neurons, so the count is at least $d+2(4-d)=8-d\ge6$.
In case the input weights of the level neurons span dimension three, one up-facing and one down-facing neuron could suffice. To stay below six, the first layer then has exactly one up-facing, one down-facing and three level neurons, and the three level input weight vectors, which span a three-dimensional space, are linearly independent.

We finish by showing that this case cannot work. In a region where each first-layer neuron stays on or stays off, the network depends only on the inputs of the neurons that are on, and we could replace it in these regions with a one-hidden-layer network by dropping all inactive neurons, getting rid of the active neurons' activation functions and merging the two first weight layers by matrix multiplication.
Far up the diagonal the down-facing neuron is off and the up-facing one on.

*In the region where all level neurons are off and far up the diagonal*, the network depends only on the up-facing neuron's input. (This region is not empty: the three level inputs are linearly independent, so they can take any three values, in particular three negative ones, and they do not change along the diagonal.) So the gradient of the maximum, the unit vector $e_i$ of the largest coordinate, is a multiple of that neuron's input weight vector. Hence the up-facing neuron's input depends on a single coordinate $x_k$, and $x_k$ is the largest coordinate wherever all level neurons are off.

*In the region where exactly one level neuron is on and far up the diagonal*, the network depends only on $x_k$ and that level neuron's input. So where another coordinate $x_i$ is the largest, $e_i$ is a combination of $e_k$ and the neuron's input weights, and as these sum to zero, they are a multiple of $e_i-e_k$: the neuron's input depends only on $x_i-x_k$. Such a place exists: start where all level neurons are off and vary only this neuron's input, keeping $x_k$ and the other two level inputs fixed (possible, as $e_k$ and the input weights of the level neurons form a basis of $\mathbb R^4$). Some other coordinate then moves, and in one direction it overtakes $x_k$, which by the first step requires this neuron to be on.

Two level neurons with the same $i$ would have parallel input weights, so by linear independence the three level neurons use the three different $i\ne k$. Now take a point far up the diagonal where the three coordinates other than $x_k$ share the largest value and exceed $x_k$ by a gap $\delta>0$. There each level neuron's input is a nonzero multiple of its difference $x_i-x_k=\delta$ plus its bias, so it is at its kink for at most one value of $\delta$. For every other $\delta$ no first-layer neuron is at its kink, and nearby the network agrees with a one-hidden-layer network. But the maximum is attained by three coordinates there, and the [mirror test](#The_mirror_test) shows that no one-hidden-layer network agrees with the maximum near such a point. [Safran (COLT 2026)](https://proceedings.mlr.press/v336/safran26a.html) and [Lu (2026)](https://doi.org/10.5281/zenodo.22728502) prove lower bounds for $\mathrm{Max}_n$ on the cube, quadratic in $n$, by arguments built on the same idea: a three-way tie of the maximum at which the first layer stays in one regime. Safran's argument is combinatorial (Mantel's theorem for a graph read off the first layer) and bounds the width of the network; Lu's bounds the first layer.

+++

+++ Second layer: $h_2\ge3$, whatever $h_1$ is

In the second layer one neuron is not enough: the output minus the output bias would be a multiple of a single ReLU and so never change sign, while the maximum takes every real value. Two neurons fail for the same reason if their output weights have the same sign or one of them is zero.

For output weights of different signs we need some notions. Call a first-layer neuron *up-facing*, *level* or *down-facing* according to whether its input weights sum to a positive number, zero or a negative number. Moving an input $x$ along the *diagonal*, to $x+t\mathbf 1$, adds $t$ times this sum to the neuron's input. So far up the diagonal, for large $t$, the up-facing neurons are on and the down-facing ones off; far down, for very negative $t$, it is the other way round; and the level neurons do not notice. The maximum moves along: $\max(x+t\mathbf 1)=\max(x)+t$.

If the signs differ, write the network as $F=a\,\sigma(g_1)-b\,\sigma(g_2)+c$ with $a,b>0$, where $g_1,g_2$ are the inputs of the two second-layer neurons, and compare the two ends of the diagonal. Fix $x$. Far up the diagonal, at $x+t\mathbf 1$ with $t$ large (how large depends on $x$), the down-facing first-layer neurons are off and the up-facing ones are on, hence affine, so $g_k(x+t\mathbf 1)=\alpha_kt+G_k^+(x)$. Here the slope $\alpha_k$ is the same for every $x$, and $G_k^+$ is a one-hidden-layer network in which only the level neurons keep their ReLU. The first neuron *grows*, $\alpha_1>0$, because the output $F(x+t\mathbf 1)=\max(x)+t$ grows with $t$ and only the first neuron has a positive output weight. The second neuron is *flat*, $\alpha_2=0$. Suppose not. Then for large $t$ the second neuron is on if $\alpha_2>0$ and off if $\alpha_2<0$, whatever $x$ is, so its ReLU no longer bends. If it is on, for example, then for all large $t$
$$
\max(x)+t=F(x+t\mathbf 1)=a\bigl(\alpha_1t+G_1^+(x)\bigr)-b\bigl(\alpha_2t+G_2^+(x)\bigr)+c.
$$
Both sides are affine in $t$, so their constant terms agree: $\max(x)=a\,G_1^+(x)-b\,G_2^+(x)+c$. This equation no longer contains $t$, so it holds at every $x$, however large $t$ had to be for that $x$. If the neuron is off, the same comparison gives $\max(x)=a\,G_1^+(x)+c$ at every $x$. Either way the maximum would be a one-hidden-layer network on all of $\mathbb R^4$, which the [mirror test](#The_mirror_test) rules out.

With $\alpha_2=0$, the same comparison gives the first of the two formulas below. Far down the diagonal, at $x-t\mathbf 1$ with $t$ large, the up-facing neurons are off and the down-facing ones are on, so $g_k(x-t\mathbf 1)=\beta_kt+G_k^-(x)$, where $G_k^-$ is built like $G_k^+$, but from the down-facing instead of the up-facing neurons. There the same two steps, with the roles of the two neurons exchanged, give the second:
$$
\max=a\,G_1^+-b\,\sigma(G_2^+)+c\qquad\text{and}\qquad\max=a\,\sigma(G_1^-)-b\,G_2^-+c.
$$
This is not yet a contradiction: far up, the slopes come from the up-facing neurons, and far down from the down-facing ones, so the second neuron can be flat at one end and grow at the other. Take a point $p$ where three coordinates share the largest value. If $G_2^+(p)\ne0$, the ReLU in $\sigma(G_2^+)$ does not bend near $p$, so $\sigma(G_2^+)$ equals $G_2^+$ or $0$ there, and the first formula makes the maximum a one-hidden-layer network near $p$, which the [mirror test](#The_mirror_test) rules out. So $G_2^+(p)=0$, and likewise $G_1^-(p)=0$.

Now compare the two formulas. $G_k^+$ and $G_k^-$ have the same ReLU terms, those of the level neurons, so they differ by an affine function $A_k=G_k^+-G_k^-$. Subtract the second formula from the first and replace $\sigma(G_1^-)$ and $\sigma(G_2^+)$ using $\sigma(u)=u+\sigma(-u)$; what remains is
$$
a\,\sigma(-G_1^-)+b\,\sigma(-G_2^+)=a\,A_1-b\,A_2 .
$$
The left side is never negative, and an affine function on $\mathbb R^4$ that is bounded below is constant. At $p$ the left side is zero, so it is zero everywhere. Hence $G_2^+\ge0$ everywhere, so $\sigma(G_2^+)=G_2^+$, and the first formula makes the maximum the one-hidden-layer network $a\,G_1^+-b\,G_2^++c$ on all of $\mathbb R^4$, which the [mirror test](#The_mirror_test) rules out. The argument uses only a point where three coordinates tie, so it gives $h_2\ge3$ for $\mathrm{Max}_n$ with any $n\ge3$.

+++

### For $n\ge3$, fitting $\mathrm{Max}_n$ on every finite sample needs widths at least $(n,2)$

+++ First layer: $h_1\ge n$, whatever $h_2$ is

We construct a finite sample that forces every network fitting it to take each $e_i$ as its gradient with respect to the input somewhere. This proves that the first layer needs at least $n$ neurons, as the network's gradient, wherever it exists, lies in the span of the input weight vectors of the first-layer neurons.
For each $i\in\{1,\dots,n\}$, take many sample points on the curve $e_i+\tfrac12(t,t^2,\dots,t^n)$ with $|t|<1$, along which $x_i$ is the largest coordinate. Any $n+1$ of them are affinely independent, since an affine relation among them would give a polynomial of degree at most $n$ with $n+1$ roots. A network of given widths has a bounded number of *activation patterns*, the possible sets of neurons that are on, so with enough points, $n+1$ of them share one. On the region of that pattern the network is affine, and it equals $x_i$ at $n+1$ affinely independent points, so it equals $x_i$ there. The region is convex (it is cut out by linear inequalities, those of the first-layer neurons and, the first layer being affine there, those of the second-layer neurons), so it contains the simplex spanned by these points, and inside this simplex the network has gradient $e_i$.

+++

+++ Second layer: $h_2\ge2$, whatever $h_1$ is

A network of widths $(h,1)$ outputs a constant $c$ where its second-layer neuron is off, and agrees with a one-hidden-layer network $G$ of width $h$ where it is on. So if it fits the maximum on a sample, so does $G$, except at points labelled $c$. Apply this to a sample $S$ together with the shifted copy $S+t\mathbf 1$, with $t$ so large that no label occurs in both: one of the two has no point labelled $c$, so $G$ fits the maximum on all of it, and since $\max(x+t\mathbf 1)=\max(x)+t$, shifting back gives a one-hidden-layer network of width $h$ that fits the maximum on $S$. This works for every finite $S$, so one-hidden-layer networks of width $h$ would fit every finite sample, which the next dropdown rules out.

+++

+++ Depth: for every width $h$, some finite sample defeats one hidden layer of width $h$

We show that for every width $h$ some finite sample defeats every one-hidden-layer network $G$ of width $h$, that is, $G$ differs from $\mathrm{Max}_n$ at some sample point. The sample has to depend on $h$, since a wide enough one-hidden-layer network fits any fixed finite sample.

The idea is the [mirror test](#The_mirror_test) at the origin, where all coordinates tie. It says that the mirror difference $G(u)-G(-u)$ is linear in $u$ near $0$, that is, for $u$ closer to $0$ than every kink of $G$ that misses $0$. A finite sample cannot use "near $0$", since the kinks of $G$ may come arbitrarily close to it. Instead we look at the mirror difference in a few directions $d$, at the points $\pm td$, and at two scales $t$, chosen so that no neuron changes its behaviour between the two scales.

Fix a one-hidden-layer network $G(x)=\sum_{j=1}^ha_j\,\sigma(w_j\cdot x+b_j)+c$ of width $h$. The sample we build depends only on $h$, not on $G$, so the argument has to work for every such $G$. Write $m_f(u)=f(u)-f(-u)$ for the mirror difference of a function $f$, fix also a direction $d$, and look at $m_G(td)$ for scales $t>0$. Take one neuron of $G$, write it as $\sigma(w\cdot x+b)$, and let $s=w\cdot d$. Its contribution to $m_G(td)$ is its output weight times $\sigma(st+b)-\sigma(-st+b)$; in the rest of this paragraph we leave the output weight out. As long as the segment from $-td$ to $td$ does not reach the neuron's kink, that is for $t<|b|/|s|$, the neuron is affine on the segment and contributes $2st$ to $m_G(td)$ if $b>0$ and $0$ if $b<0$. Once the segment crosses the kink, for $t>|b|/|s|$, the neuron is on at one end and off at the other and contributes $st+b\operatorname{sign}(s)$. So its contribution $\sigma(st+b)-\sigma(-st+b)$ to the mirror difference $m_G(td)$ is piecewise linear in $t$ with a single kink at $t=|b|/|s|$, which we call the neuron's *critical scale* for $d$ (if $s=0$ the neuron contributes nothing, and we set its critical scale to $\infty$). The rate of change of this contribution in $t$ is $\lambda s$, where $\lambda$ counts at how many of the two points $\pm td$ the neuron is on: each end where it is on contributes $s$ per unit of $t$, each end where it is off contributes nothing. Below the critical scale the neuron is on at both ends or at neither, depending on the sign of $b$, so $\lambda=2$ or $\lambda=0$; above it the neuron is on at exactly one end, so $\lambda=1$. In particular $\lambda$ stays the same as long as $t$ does not pass the critical scale.

For $\mathrm{Max}_n$ we use the directions $d_l=(2h+2,\,l,\,0,\dots,0)\in\mathbb R^n$ for integers $|l|\le2h+1$. At $td_l$ the first coordinate is the largest, and at $-td_l$ the largest coordinate is $t\max(-l,0)$, so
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
\Delta_G(l)=(\varepsilon'-\varepsilon)\sum_{j=1}^ha_j\lambda_j\bigl((2h+2)w_{j1}+l\,w_{j2}\bigr),
$$
while for the maximum
$$
\Delta_{\mathrm{Max}_n}(l)=(\varepsilon'-\varepsilon)\bigl(2h+2-\max(-l,0)\bigr).
$$
The first is affine in $l$. The second is the same at $l_2$ and $l_3$ but smaller at $l_1$, while an affine function of $l$ that agrees at $l_2$ and $l_3$ is constant. So $\Delta_G\ne\Delta_{\mathrm{Max}_n}$ at one of $l_1,l_2,l_3$. Hence $G$ differs from $\mathrm{Max}_n$ at one of the twelve points that enter these $\Delta$s, $\pm\varepsilon d_l$ and $\pm\varepsilon'd_l$ with $l\in\{l_1,l_2,l_3\}$.

It remains to choose the sample so that every $G$ of width $h$ meets this condition for some triple of directions and some pair of scales. Take the $h+1$ disjoint triples $\{-(i+1),2i,2i+1\}$ for $i=0,\dots,h$, the $h+1$ pairs $(r^{2k},r^{2k+1})$ for $k=0,\dots,h$ with $r=8(h+1)$, and as the sample all $12(h+1)^2$ points $\pm r^{2k}d_l$ and $\pm r^{2k+1}d_l$. Each neuron rules out at most one triple, and on the other triples at most one pair, so with only $h$ neurons some triple and some pair remain on which the argument above applies:

- For a neuron, $s=(2h+2)w_1+lw_2$ changes by $w_2$ when $l$ grows by one, so $|s|<|w_2|/2$ for at most one integer $l$; rule out the triple containing it. On any other triple $|s|\ge|w_2|/2$, and its members differ by at most $4h+2$, so the three values of $|s|$, and with them the three critical scales $|b|/|s|$, lie within a factor $1+2(4h+2)\le r$ of each other (or are all $\infty$).
- Three critical scales within a factor $r$ of each other cannot include one below $r^{2k+1}$ and one above $r^{2k'}\ge r^{2k+2}$ for $k<k'$, since these two are more than a factor $r$ apart. So for at most one $k$ is some critical scale below $r^{2k+1}$ and some above $r^{2k}$, which is exactly when the condition fails at pair $k$.

+++


[^depth]: [Hertrich, Basu, Di Summa and Skutella (2021)](https://arxiv.org/abs/2105.14835), Conjecture 1.5, conjectured that $\mathrm{Max}_n$, the maximum of $n$ numbers, needs $\lceil\log_2 n\rceil$ hidden layers; that one hidden layer cannot compute the maximum of three numbers is due to [Mukherjee and Basu (2017)](https://arxiv.org/abs/1711.03073), Proposition 2.2. [Bakaev et al. (STOC 2026)](https://arxiv.org/abs/2505.14338) did five numbers with two hidden layers. Computer-assisted constructions by [Rueß et al. (2026)](https://arxiv.org/abs/2607.21651) reached twelve (independently, [Wang and Basu (2026)](https://arxiv.org/abs/2608.25221) reached eight), and [Myrisiotis (2026)](https://arxiv.org/abs/2610.04256) gave a hand-checkable proof for six. Finally, [Brunck, Hertrich, Rueß, Stade and Yehudayoff (2026)](https://arxiv.org/abs/2610.28587) proved that every ReLU network can be simulated exactly with two hidden layers. Inspired by their proof, in my paper [*Two Hidden Layers Suffice: The Caterpillar Net* (2026)](https://arxiv.org/abs/2610.26795) I give a nonrecursive construction for every $n$ with explicit widths, developed independently and concurrently with a second, combinatorial proof by Brunck et al., which appears in the same paper of theirs. They also point to a further concurrent proof by [Tallavarjula and Rastegar (2026)](https://doi.org/10.5281/zenodo.23377648).

[^wangsun]: ReLU networks compute exactly the continuous piecewise linear functions, and $\lceil\log_2(d+1)\rceil$ hidden layers always suffice in input dimension $d$: [Arora, Basu, Mianjy and Mukherjee (ICLR 2018)](https://arxiv.org/abs/1611.01491), Theorem 2.1. Their proof rests on a theorem of [Wang and Sun (2005)](https://doi.org/10.1109/TIT.2005.859246): every continuous piecewise linear function on $\mathbb R^d$ can be written as $f(x)=\sum_{t=1}^R\varepsilon_t\max\bigl(A_t(x)\bigr)$ with signs $\varepsilon_t=\pm1$ and affine maps $A_t:\mathbb R^d\to\mathbb R^{d+1}$. Each maximum has $d+1$ inputs, but the number $R$ of terms can be large. Conversely, the maximum is itself such a function, so the depth question for all ReLU networks is the depth question for the maximum.

[^width]: For $\mathrm{Max}_n$, my caterpillar net has widths $\binom n2+n+1$ and $2^{O(n\log n)}$. [Safran (COLT 2026)](https://proceedings.mlr.press/v336/safran26a.html) proves a lower bound on the width, and [Lu (2026)](https://doi.org/10.5281/zenodo.22728502) one on the width of the first hidden layer.

[^arora]: The divide-and-conquer network goes back to [Arora, Basu, Mianjy and Mukherjee (ICLR 2018)](https://arxiv.org/abs/1611.01491).

[^frontier]: The exact statement, including arbitrary real weights and biases, is [`Max4.max4_widths_iff`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/Global.lean): some $(h_1,h_2)$ network computes the maximum everywhere if and only if $h_1\ge6$ and $h_2\ge3$. The same file proves `no_one_hidden_max4`: no network with one hidden layer computes $\mathrm{Max}_4$, even with an affine skip term.

[^saliency]: Gradient saliency maps go back to [Simonyan, Vedaldi and Zisserman (2014)](https://arxiv.org/abs/1312.6034). That explanations can move while predictions stay put is known: [Heo, Joo and Moon (NeurIPS 2019)](https://arxiv.org/abs/1902.02041) fine-tune networks so that saliency methods change while accuracy barely does, and [Anders et al. (ICML 2020)](https://proceedings.mlr.press/v119/anders20a.html) keep a function fixed on a data manifold while prescribing its gradient in the normal directions.

[^lu]: $F_L$ is the network with which [Shunqi Lu, *Sharp Closure Thresholds for Two-Hidden-Layer ReLU Networks*, preprint v1 (2026)](https://shunqilu.github.io/publications/sharp_closure_thresholds_two_hidden_layer_relu_networks_v1.pdf), [doi:10.5281/zenodo.22728502](https://doi.org/10.5281/zenodo.22728502), computes the maximum exactly on the unit cube $[0,1]^4$ (in the proof of Proposition 2.1), shifted by $L$: $F_L(x)=F_0(x-L\mathbf 1)+L$. That it then fits every finite sample is immediate. What is new here is what the three neurons left over in the globally minimal $(6,3)$ architecture can do. Lu studies the gap between approximating and computing the maximum on the cube; for $n\ge14$ inputs, an architecture at the critical first width has zero infimal risk but no minimizer (Corollary 7.2). On the cube, $(4,2)$ is exact, so the gap in this post comes from the unbounded domain. Lu also proves that the first width must be at least $n$, the cube analogue of the first-layer bound for finite samples in the appendix.

[^finite]: In Lean, [`Max4.fitsEveryFiniteSample_iff`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/FiniteWidth.lean): networks of widths $(h_1,h_2)$ fit the maximum on every finite sample if and only if $h_1\ge4$ and $h_2\ge2$. The same file proves `Max4.FiniteWidth.shallow_obstruction`, the statement for one hidden layer: for every width $h$ there is a finite sample that no one-hidden-layer network of width $h$ fits.

[^closed]: On bounded domains, [Petersen, Raslan and Voigtlaender (2021)](https://arxiv.org/abs/1806.08459) show that fixed-size classes need not be closed and that approximating sequences can need exploding parameters; with bounded weights and arbitrary biases, the class is closed there (their Proposition 3.7). The escape through a shifted bias, $\sigma(x+m)-m\to x$ as $m\to+\infty$, is Example 4.3 of [Lindsey, *The Geometry of Limits in ReLU Function Spaces* (2026)](https://arxiv.org/abs/2610.33779), whose Theorem D also gives a two-hidden-layer class that is not closed even on compact domains. [Safran, Reichman and Valiant (SODA 2024)](https://arxiv.org/abs/2307.09212) approximate the maximum with steep slopes instead of a moving bias. Their construction uses widths $n(n+1)$ and $2n$ for $n$ inputs, so $(20,8)$ here, and its error sits near the ties.

[^lean]: The statements about the maximum of four numbers are formalized in Lean 4 in [this repository](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The [definitions](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/Basic.lean) fix one network model and target. [`Max4/Global.lean`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/Global.lean) proves the sharp global widths and rules out one hidden layer. [`Max4/Threshold.lean`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/Threshold.lean) gives the formula for $F_L$ and its finite-sample fit. [`Max4/FiniteWidth.lean`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/FiniteWidth.lean) proves the exact finite-sample widths (`fitsEveryFiniteSample_iff`). [`Max4/HiddenPatch.lean`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/HiddenPatch.lean) proves the Claim, that is the prescribed value and gradient at any unseen input (`exists_hidden_patch`). [`Max4/Gaussian.lean`](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Max4/Gaussian.lean) proves the Gaussian error claims. The [claim audit](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/Verification/Claims.lean) lists the statements and prints their axioms. Lean covers four inputs only: the statements for general $n$ in the appendix, the case $n=3$, the identity example, and the remark on how small the region where the backdoored network is wrong can be made, are proved on paper.

[^goldwasser]: [Goldwasser, Kim, Vaikuntanathan and Zamir, *Planting Undetectable Backdoors in Machine Learning Models* (2022)](https://arxiv.org/abs/2204.06974). Backdoors written directly into the weights, instead of being trained in through poisoned data, are studied by [Hong, Carlini and Kurakin, *Handcrafted Backdoors in Deep Neural Networks* (NeurIPS 2022)](https://arxiv.org/abs/2106.04690).

[^sobolev]: [Czarnecki, Osindero, Jaderberg, Świrszcz and Pascanu, *Sobolev Training for Neural Networks* (2017)](https://arxiv.org/abs/1706.04859), Proposition 1. Their proof builds, around each point, a piecewise affine patch with compact support; adding one such patch around $z$ to the identity gives the behaviour of the Claim with a network whose size does not depend on the sample, though not with widths $(2,2)$.

[^slt]: S. Watanabe, *Algebraic Geometry and Statistical Learning Theory* (2009); [Lau, Furman, Wang, Murfet and Wei, *The Local Learning Coefficient: A Singularity-Aware Complexity Measure* (AISTATS 2025)](https://arxiv.org/abs/2308.12108).

[^vp]: [Valle-Pérez, Camargo and Louis, *Deep learning generalizes because the parameter-function map is biased towards simple functions* (ICLR 2019)](https://arxiv.org/abs/1805.08522).

[^fd]: [Grigsby, Lindsey, Meyerhoff and Wu, *Functional dimension of feedforward ReLU neural networks* (Advances in Mathematics, 2025)](https://arxiv.org/abs/2209.04036), which also constructs disconnected fibers.

[^soudry]: A loss whose infimum is not attained also occurs in ordinary training: for the logistic loss on linearly separable data the infimum is zero, no parameters attain it, and gradient descent sends the weights to infinity while their direction converges ([Soudry, Hoffer, Nacson, Gunasekar and Srebro (2018)](https://arxiv.org/abs/1710.10345)).

[^memorize]: That many different predictors fit the same data equally well is discussed as *underspecification* by [D'Amour et al. (2020)](https://arxiv.org/abs/2011.03395). For arbitrary labels, the width needed to fit a sample grows with its size ([Zhang et al., ICLR 2017](https://arxiv.org/abs/1611.03530); [Yun, Sra and Jadbabaie, NeurIPS 2019](https://arxiv.org/abs/1810.07770)), and values and gradients at finitely many points can be prescribed in the same way ([Czarnecki et al. 2017](https://arxiv.org/abs/1706.04859), Proposition 1). Labels from the maximum need only constant width.

[^nwidths]: Known results. Every network that computes $\mathrm{Max}_n$ exactly fits it on every finite sample. Computing it exactly needs first width at least $\binom n2-\lfloor4n/3\rfloor$, already on the cube $[0,1]^n$ ([Lu (2026)](https://doi.org/10.5281/zenodo.22728502), Theorem 2.13), and my caterpillar net has first width $\binom n2+n+1$, so the smallest first width of an exact network is $\binom n2+O(n)$. For finite samples, the arguments in the appendix give at least $(n,2)$ for $n\ge3$, so there the first width lies between $n$ and $\binom n2+n+1$. For comparison, approximating $\mathrm{Max}_n$ in $L^2$ on the cube needs first width exactly $\binom n2-\lfloor n^2/4\rfloor\approx n^2/4$ for $n\ge14$ (Lu, Theorem 2.6). For $n=3$ both answers follow from the arguments in this post. With $A=\sigma(x_1-x_2)+\sigma(x_2-L)$ and $B=\sigma(x_3-L)$, the $(3,2)$ network $\sigma(A-B)+\sigma(B)+L$ equals the maximum wherever $x_2,x_3\ge L$ (again Lu's network from the proof of Proposition 2.1, shifted by $L$), so it fits every finite sample, and the appendix shows that $(3,2)$ is needed. With $u=\sigma(x_1-x_3)$ and $v=\sigma(x_2-x_3)$, the $(4,3)$ network $\sigma(u-v)+\sigma\bigl(v+\sigma(x_3)\bigr)-\sigma\bigl(\sigma(-x_3)\bigr)$ computes $\max(x_1,x_2,x_3)$ everywhere; here $h_2\ge3$ is shown in the appendix, and $h_1\ge4$ follows as at the start of the first-layer proof there: the level weights span dimension $d\le2$, so there are at least $d+2(3-d)\ge4$ first-layer neurons.
