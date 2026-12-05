# Constructing a backdoor in a minimal network

*I developed this post during my first week as an ILIAD fellow.*

A magician shows you a box, proves that it is as small as a box can be, and pulls a white rabbit out of it. This post does the same with a neural network. The box is the smallest ReLU network with two hidden layers that computes the maximum of four numbers. The rabbit is a backdoor: the network gives the right answer on every input you tested, and any answer you like at one you didn't.

How many hidden layers does a ReLU network need to compute a continuous piecewise linear function? Exact representation by neural networks has occupied mathematicians for a while, but for ReLU networks the depth question was settled only this autumn: two hidden layers suffice.[^depth] For over a decade it had been clear that the maximum of $n$ numbers would be central to the answer, since every function of $x\in\mathbb R^d$ that a ReLU network computes is a signed sum of possibly many maxima of $d+1$ inputs.[^wangsun] Now the race is on for the natural follow-up: how *wide* must the two layers be to compute $\max(x_1,\dots,x_n)$?[^width]

Neural networks are weird creatures, and small specimens are enough to see it. Computing $\max(x_1,x_2,x_3,x_4)$ needs two hidden layers, and it is not hard to see that six neurons in the first and three in the second suffice. A maximum of two numbers costs three neurons, $\max(a,b)=\sigma(a-b)+\sigma(b)-\sigma(-b)$ with $\sigma(t)=\max(0,t)$, so the first layer can compute $\max(x_1,x_2)$ and $\max(x_3,x_4)$, and the second layer the maximum of the two outcomes.[^arora] Nothing smaller works: remove a neuron from either layer, and no choice of weights computes the maximum.[^frontier]

(Throughout, networks have ReLU activations, two hidden layers, arbitrary real weights and biases, an affine output and no skip connections. An $(i,j)$ network has $i$ neurons in the first hidden layer and $j$ in the second.)

+++ Why nothing smaller works

**First-layer lower bound.** Call a first-layer neuron *up-facing*, *level* or *down-facing* according to whether its weights sum to a positive number, zero or a negative number. Sliding along the diagonal shifts the maximum: $\max(x+t\mathbf 1)=\max(x)+t$. For large $t$ (far up the diagonal) the down-facing neurons switch off, so the up-facing and level neurons must compute the maximum by themselves, and for that their weight vectors must span $\mathbb R^4$. For very negative $t$ (far down the diagonal) the same holds for the down-facing and level neurons. Level neurons do not change along the diagonal, so they can serve both ends, but their weights lie in the three-dimensional space orthogonal to $(1,1,1,1)$.
In case the level neuron weights span dimension at most two, there have to be at least two up-facing and down-facing neurons each, and the count reaches six.
In case the level neuron weights span dimension three, one up-facing and one down-facing neuron could suffice.

We finish by showing that this case cannot work. In a region where each first-layer neuron stays on or stays off, the network depends only on the inputs of the neurons that are on, and we could replace it in these regions with a one-hidden-layer network by dropping all inactive neurons, getting rid of the active neurons' activation functions and merging the two first weight layers by matrix multiplication.
Far up the diagonal the down-facing neuron is off and the up-facing one on.

*In the region where all level neurons are off and far up the diagonal*, the network depends only on the up-facing neuron's input. So the gradient of the maximum, the unit vector $e_i$ of the largest coordinate, is a multiple of that neuron's weight vector. Hence the up-facing neuron's input depends on a single coordinate $x_k$, and $x_k$ is the largest coordinate wherever all level neurons are off.

*In the region where exactly one level neuron is on and far up the diagonal*, the network depends only on $x_k$ and that level neuron's input. So where another coordinate $x_i$ is the largest, $e_i$ is a combination of $e_k$ and the neuron's weights, and as these weights sum to zero, they are a multiple of $e_i-e_k$: the neuron's input depends only on $x_i-x_k$. Such a place exists: start where all level neurons are off and vary only this neuron's input, keeping $x_k$ and the other two level inputs fixed (possible, as $e_k$ and the level weights form a basis of $\mathbb R^4$). Some other coordinate then moves, and in one direction it overtakes $x_k$, which by the first step requires this neuron to be on.

By linear independence, the three level neurons use the three different $i\ne k$. Now take a point far up the diagonal where the three coordinates other than $x_k$ share the largest value and exceed $x_k$ by a gap $g$. There each level neuron's input is a multiple of this difference at least $g$ plus its bias, so for a generic $g$ no first-layer neuron is at its kink, and nearby the network agrees with a one-hidden-layer network. But the maximum is attained by three coordinates there, and the mirror test below shows that no one-hidden-layer network agrees with the maximum near such a point. [Safran (COLT 2026)](https://proceedings.mlr.press/v336/safran26a.html) and [Lu (2026)](https://doi.org/10.5281/zenodo.22728502) prove first-layer lower bounds for the maximum of $n$ numbers on the cube, quadratic in $n$, by geometric arguments built on the same idea: a three-way tie of the maximum at which the first layer stays in one regime.

**Second-layer lower bound.** In the second layer one neuron is not enough: the output minus the output bias would be a multiple of a single ReLU and so never change sign, while the maximum takes every real value. Two neurons fail for the same reason if their output weights have the same sign.

If the signs differ, write the network as $F=a\,\sigma(g_1)-b\,\sigma(g_2)+c$ with $a,b>0$, where $g_1,g_2$ are the inputs of the two second-layer neurons, and compare the two ends of the diagonal. Fix $x$. Far up the diagonal, at $x+t\mathbf 1$ with $t$ large (how large depends on $x$), the down-facing first-layer neurons are off and the up-facing ones are on, hence affine, so $g_k(x+t\mathbf 1)=\alpha_kt+G_k^+(x)$. Here the slope $\alpha_k$ is the same for every $x$, and $G_k^+$ is a one-hidden-layer network in which only the level neurons keep their ReLU.

*The first neuron grows, $\alpha_1>0$*: the output $F(x+t\mathbf 1)=\max(x)+t$ grows with $t$, and only the first neuron has a positive output weight.

*The second neuron is flat, $\alpha_2=0$*: suppose not. Then for large $t$ the second neuron is on if $\alpha_2>0$ and off if $\alpha_2<0$, whatever $x$ is, so its ReLU no longer bends. If it is on, for example, then for all large $t$
$$
\max(x)+t=F(x+t\mathbf 1)=a\bigl(\alpha_1t+G_1^+(x)\bigr)-b\bigl(\alpha_2t+G_2^+(x)\bigr)+c.
$$
Both sides are affine in $t$, so their constant terms agree: $\max(x)=a\,G_1^+(x)-b\,G_2^+(x)+c$. This equation no longer contains $t$, so it holds at every $x$, however large $t$ had to be for that $x$. If the neuron is off, the same comparison gives $\max(x)=a\,G_1^+(x)+c$ at every $x$. Either way the maximum would be a one-hidden-layer network on all of $\mathbb R^4$, which the mirror test below rules out.

With $\alpha_2=0$, the same comparison gives the first of the formulas
$$
\max=a\,G_1^+-b\,\sigma(G_2^+)+c\qquad\text{and}\qquad\max=a\,\sigma(G_1^-)-b\,G_2^-+c,
$$
and far down the diagonal the same two steps, with the roles of the two neurons exchanged, give the second, where $G_k^-$ is built from the down-facing instead of the up-facing neurons. This is not yet a contradiction: far up, the slopes come from the up-facing neurons, and far down from the down-facing ones, so the second neuron can be flat at one end and grow at the other. At a point where three coordinates share the largest value, the mirror test forces $G_2^+=0$, since otherwise $\sigma(G_2^+)$ would be affine nearby and the first formula a one-hidden-layer network there; likewise $G_1^-=0$. As $G_k^+$ and $G_k^-$ share the level neurons, $G_k^+-G_k^-$ is affine, so subtracting the two formulas and using $\sigma(u)-u=\sigma(-u)$ shows that the nonnegative function $a\,\sigma(-G_1^-)+b\,\sigma(-G_2^+)$ is affine, hence constant, and zero at that point. So $G_2^+\ge0$ everywhere, and the first formula is the one-hidden-layer network $a\,G_1^+-b\,G_2^++c$, which the mirror test rules out.

**Depth lower bound (mirror test).** Lastly, one hidden layer cannot compute the maximum at any width. Because $\sigma(t)-\sigma(-t)=t$, for every network $G$ with one hidden layer and every point $p$, the difference $G(p+u)-G(p-u)$ is linear in $u$ near $u=0$: neurons strictly on or off at $p$ are affine nearby, and neurons exactly at their kink obey the identity. Call this the mirror test. The maximum fails it wherever three or more coordinates share the largest value. At $p=0$, for instance, the difference is $\varepsilon$ along each axis, so linearity predicts $4\varepsilon$ along $(1,1,1,1)$, but the true value is $2\varepsilon$; where exactly three coordinates share it, the same count along the sum of their axes gives $3\varepsilon$ against $2\varepsilon$. So near any such point the maximum agrees with no one-hidden-layer network, and in particular no one-hidden-layer network equals the maximum everywhere.

+++

## The surprise

> **Claim.** Take any finite set $S$ of inputs in $\mathbb R^4$, as large as you like, any input $z$ outside it, any value $o$ and any gradient $g\in\mathbb R^4$. There is a $(6,3)$ network that computes the maximum exactly on $S$, with the correct gradient at every sample point that has a unique largest coordinate, and that equals $o+g\cdot(x-z)$ near $z$.

So a network of exactly the minimal size passes every test you have run, and at an input you did not test it answers anything you like, sloping in any direction you like. That is a backdoor in a minimal network.

In classes on explainability I learned that gradients explain network decisions.[^saliency] Here the gradient $g$ at $z$ is independent of the output $o$ there, and of everything the network does on the sample.
How can this be? Each of the nine neurons is needed to compute the maximum. Where is the room?

If you like puzzles, stop here for a minute.

:::spoiler
Hint: every finite set of inputs has a floor, a number $L$ below all of its coordinates. What does a ReLU do to a number that never drops below $L$?
:::

## The false bottom

The catch is in the word *needed*. Every neuron is needed to compute the maximum on all of $\mathbb R^4$. A sample is finite, and on finite data the maximum is cheaper: indeed, four neurons and two are enough. That is the false bottom: for finite data, the box has room to spare.

A ReLU passes only nonnegative values, so carrying a signed number through a layer normally costs two neurons, $t=\sigma(t)-\sigma(-t)$. If $t$ never drops below a floor $L$, one neuron does it:
$$
t=\sigma(t-L)+L\qquad(t\ge L).
$$
For two inputs this already saves a neuron: when $x_2\ge L$
$$
\begin{aligned}
\max(x_1,x_2)&=\sigma(x_1-x_2)+\sigma(x_2-L)+L.
\end{aligned}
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

So $F_L$ is the maximum plus three extra competitors, $L$, $x_1-x_2+L$ and $x_3-x_4+L$, and $F_L$ represents the maximum on the unbounded box $\{x_2\ge L,\ x_4\ge L\}$, with $x_1$ and $x_3$ free.[^lu] Every finite sample lies in such a box once $L$ is below all of its coordinates, so $F_L$ fits it exactly.

And $F_L$ is as small as it gets: with fewer neurons in either layer, some finite sample cannot be fitted.

+++ Why four and two

**First-layer lower bound.** We construct a finite sample that forces every network fitting it to take each $e_i$ as its gradient with respect to the input somewhere. This proves that the first layer needs at least four neurons, as the network's gradient, wherever it exists, lies in the span of the first-layer weight vectors.
For each $i\in\{1,2,3,4\}$, take many sample points on the curve $e_i+\tfrac12(t,t^2,t^3,t^4)$ with $|t|<1$, along which $x_i$ is the largest coordinate. It is easy to see that any five of them are affinely independent. A network of given widths has a bounded number of activation patterns, so with enough points, five of them share one. On the region of that pattern the network is affine, and it equals $x_i$ at affinely independent points, so it equals $x_i$ there and has gradient $e_i$.

**Second-layer lower bound.** A network of widths $(n,1)$ outputs a constant $c$ where its second-layer neuron is off, and agrees with a one-hidden-layer network $G$ of width $n$ where it is on. So if it computes the maximum on a sample, so does $G$, except at points labelled $c$. Apply this to a sample $S$ together with the shifted copy $S+d\mathbf 1$, with $d$ so large that no label occurs in both: one of the two has no point labelled $c$, so $G$ computes the maximum on all of it, and since $\max(x+d\mathbf 1)=\max(x)+d$, shifting back gives a one-hidden-layer network of width $n$ that computes the maximum on $S$. This works for every finite $S$, which the next paragraph rules out.

**Depth lower bound.** It remains to show that for any $n$ there is a finite sample such that any network with depth one and width $n$ cannot compute the maximum on this sample.
The mirror test from "Why nothing smaller works" looks at the mirror difference $G(u)-G(-u)$ around the origin, where the maximum has a tie: for $G$ it is linear in $u$ when $u$ is small enough, for the maximum it is not. How small is small enough depends on how close the kinks of $G$ come to the origin, so a finite sample, which has to defeat every network of width $n$, compares the mirror differences at two scales instead: at $\pm\varepsilon d$ and at $\pm\varepsilon' d$, for three directions $d$ in a plane. A single neuron changes the mirror difference between the two scales by an amount linear in $d$ if, in all three directions, both segments, from $-\varepsilon d$ to $\varepsilon d$ and from $-\varepsilon' d$ to $\varepsilon' d$, miss its kink, so that the neuron is affine there, or all of them cross it, so that the nonlinear part of its mirror difference is the same at both scales and cancels. The sample uses $n+1$ such groups of directions and $n+1$ widely spaced pairs of scales, chosen so that each neuron violates this for at most one group and, on the other groups, for at most one pair; so some group and pair work for all $n$ neurons, and there the change is linear in $d$ for $G$ but not for the maximum.

+++

The $(4,2)$ architecture is also strange in the loss landscape. Measure the error under standard Gaussian inputs. As $L\to-\infty$, the mean squared error of $F_L$ tends to zero. But no $(4,2)$ network has zero error, because zero error would mean computing the maximum everywhere, and that needs $(6,3)$. So driving the error to zero forces some parameters to infinity.

Fixed-size approximation with exploding parameters is a known phenomenon.[^closed] Here it happens only because $\mathbb R^4$ is unbounded: on any bounded region, $F_L$ is exact once $L$ is low enough.

## The backdoor's mechanism

Now the trick is visible: on a finite sample a $(6,3)$ network has three neurons to spare, two in the first layer and one in the second. This already allows us to add a function that vanishes on $S$ but is active on $z$:
Pick a hyperplane through $z$ that misses every sample point in $S$. Scale its equation $\ell(x)=w\cdot(x-z)$ so that $|\ell|\ge1$ on $S$. The slab $|\ell|<1$ contains $z$ and no sample point, even when $z$ sits in the middle of the sample.
$$
H(x)=\sigma\bigl(1-\sigma(\ell(x))-\sigma(-\ell(x))\bigr),\qquad
F=F_L+\bigl(o-F_L(z)\bigr)\,H .
$$
It is easy to see that $H$ is one at $z$ but zero at $S$ so $F(z)=o$ while $F=F_L=\max$ on $S$. However, in this construction $F$ is not differentiable at $z$ so prescribing the gradient as well takes some extra routing inside the same budget.

+++ Prescribing the gradient too
For a large $m \in \mathbb{R}$ and an affine function $\rho$ that is positive at $z$, the neurons $\sigma(\rho-m\ell)$ and $\sigma(\rho+m\ell)$ are both on near $z$, where they add up to $2\rho$, while at every sample point one of them is off and the other is huge.
Using $A = \sigma(x_1-x_2) + \sigma(x_2 - L)$ and $B = \sigma(x_3-x_4) + \sigma(x_4 - L)$ from our definition of $F_L$ let us consider
$$
F=\sigma(B-A)+\sigma\bigl(A-\sigma(\rho-m\ell)\bigr)+\sigma\bigl(A-\sigma(\rho+m\ell)\bigr)+L .
$$
At and near each sample point, one switch is off, so its copy passes $A$, and the other switch exceeds $A$ and closes its copy. So $F=F_L=\max$ there, with the right gradient wherever the maximum has one.
Near $z$, in case both copies $\sigma\bigl(A-\sigma(\rho-m\ell)\bigr)$ and $\sigma\bigl(A-\sigma(\rho+m\ell)\bigr)$ are open the terms $\pm m\ell$ cancel:
$$
F=\sigma(B-A)+2A-2\rho+L .
$$
Now let $x_1$ be the unique largest coordinate of $z$ (we can relabel the coordinates if necessary as the construction otherwise does not depend on coordinate order). Near $z$ the first term $\sigma(B-A)$ vanishes and $A=x_1-L$, so
$$
\rho(x)=x_1-\tfrac12(o+L)-\tfrac12\,g\cdot(x-z)
$$
gives $F(x)=o+g\cdot(x-z)$. This needs both switches and both copies to be on at $z$, that is $\rho(z)>0$ and $A(z)>\rho(z)$. We can achieve this by choosing $L$ small enough.
The case when $z$ does not have a unique maximizing index needs to be handled differently, because the maximum itself is not differentiable there; our Lean certificate covers all cases.[^lean]

+++

Seen from outside, this is a backdoor: correct on every input you checked, arbitrary at a trigger, and inside the smallest architecture that computes the honest function. Training will not hit a prescribed trigger by chance (what it does select is one of the open questions below), but weights can also be written directly, by hand or by a language model.[^weightspace] In a network this small the backdoor is easy to find by inspection; in general, planted backdoors can be provably hard to detect.[^goldwasser]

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
Here the honest network and all the backdoored ones lie in the same empirical fiber, in different function fibers. Which function you end up with depends on the geometry of this set and on how training moves through it: its dimension, its singularities, whether it is connected. Singular learning theory measures part of this with the local learning coefficient;[^slt] simplicity-bias arguments[^vp] and functional dimension[^fd] measure other parts. This is why I want to study functional fibers: they are where the gap between "fits the data" and "computes the intended function" lives.

**A loss landscape can have no bottom.** It might not be well defined to look at "the parameters minimizing the loss". Indeed, for $(4,2)$ networks the Gaussian population loss has infimum zero but no minimum.

None of these phenomena is new in general: data underdetermines functions,[^memorize] fixed-size network classes are not closed, and backdoors can hide where nobody looks. What the maximum of four numbers adds is an example in which every piece is explicit and the network is as small as possible. That makes it a good toy for testing ideas about fibers and loss landscapes. Some questions I cannot answer yet:

- **Does training find the honest network?** Train a $(6,3)$ network from a standard initialization on a finite Gaussian sample until it fits. Does it compute the maximum exactly, and if not, how wrong is it between the samples? Does weight decay help?
- **What is the smallest box that can hide a rabbit?** $(4,2)$ networks fit every finite sample. Can one of them also take any chosen value at an unseen input? $(6,3)$ networks can.
- **Is the $(6,3)$ empirical fiber connected?** Training changes the weights continuously, so this asks whether every network that fits the sample can be moved to an exact one, or to a backdoored one, while the training loss stays zero.
- **Does Bayesian learning prefer the honest network?** If the training inputs are drawn from $S$, the zero-loss set is $E_S$, and the Bayesian posterior concentrates where the local learning coefficient is smallest. Is it smaller at exact networks than at backdoored ones?

[^depth]: [Hertrich, Basu, Di Summa and Skutella (2021)](https://arxiv.org/abs/2105.14835), Conjecture 1.5, conjectured that the maximum of $n$ numbers needs $\lceil\log_2 n\rceil$ hidden layers; that one hidden layer cannot compute the maximum of three numbers is due to [Mukherjee and Basu (2017)](https://arxiv.org/abs/1711.03073), Proposition 2.2. [Bakaev et al. (STOC 2026)](https://arxiv.org/abs/2505.14338) did five numbers with two hidden layers. Computer-assisted constructions by [Rueß et al. (2026)](https://arxiv.org/abs/2607.21651) reached twelve (independently, [Wang and Basu (2026)](https://arxiv.org/abs/2608.25221) reached eight), and [Myrisiotis (2026)](https://arxiv.org/abs/2610.04256) gave a hand-checkable proof for six. Finally, [Brunck, Hertrich, Rueß, Stade and Yehudayoff (2026)](https://arxiv.org/abs/2610.28587) proved that every ReLU network can be simulated exactly with two hidden layers. In my paper [*Two Hidden Layers Suffice: The Caterpillar Net* (2026)](https://arxiv.org/abs/2610.26795) I give a nonrecursive construction for every $n$ with explicit widths, developed independently and concurrently with a second, combinatorial proof by the same authors.

[^wangsun]: ReLU networks compute exactly the continuous piecewise linear functions, and $\lceil\log_2(d+1)\rceil$ hidden layers always suffice in input dimension $d$: [Arora, Basu, Mianjy and Mukherjee (ICLR 2018)](https://arxiv.org/abs/1611.01491), Theorem 2.1. Their proof rests on a theorem of [Wang and Sun (2005)](https://doi.org/10.1109/TIT.2005.859246): every continuous piecewise linear function on $\mathbb R^d$ can be written as $f(x)=\sum_{t=1}^R\varepsilon_t\max\bigl(A_t(x)\bigr)$ with signs $\varepsilon_t=\pm1$ and affine maps $A_t:\mathbb R^d\to\mathbb R^{d+1}$. Each maximum has $d+1$ inputs, but the number $R$ of terms can be large. Conversely, the maximum is itself such a function, so the depth question for all ReLU networks is the depth question for the maximum.

[^width]: For the maximum of $n$ numbers, my caterpillar net has widths $\binom n2+n+1$ and $2^{O(n\log n)}$. [Safran (COLT 2026)](https://proceedings.mlr.press/v336/safran26a.html) and [Lu (2026)](https://doi.org/10.5281/zenodo.22728502) prove lower bounds on the width of the first hidden layer.

[^arora]: The divide-and-conquer network goes back to [Arora, Basu, Mianjy and Mukherjee (ICLR 2018)](https://arxiv.org/abs/1611.01491).

[^frontier]: The lower bounds $h_1\ge6$ and $h_2\ge3$ are formalized in Lean as `MaxCaterpillar.Frontier.max4_widths_iff` in the Max_Caterpillar repository. ✎ They are not in the caterpillar paper, which only gives constructions; link the repository or wherever you state them.

[^saliency]: Gradient saliency maps go back to [Simonyan, Vedaldi and Zisserman (2014)](https://arxiv.org/abs/1312.6034). That explanations can move while predictions stay put is known: [Heo, Joo and Moon (NeurIPS 2019)](https://arxiv.org/abs/1902.02041) fine-tune networks so that saliency methods change while accuracy barely does, and [Anders et al. (ICML 2020)](https://proceedings.mlr.press/v119/anders20a.html) keep a function fixed on a data manifold while prescribing its gradient in the normal directions.

[^lu]: The box for $L=0$ contains the cube $[0,1]^4$, and $F_0$ is the network with which [Shunqi Lu, *Sharp Closure Thresholds for Two-Hidden-Layer ReLU Networks* (2026)](https://doi.org/10.5281/zenodo.22728502), Proposition 2.1, computes the maximum exactly on that cube. Lu studies the gap between approximating and computing the maximum on the cube. There it opens only from $d=14$, where the critical width has zero infimal risk and no minimizer (Corollary 7.2). On the cube, $(4,2)$ is exact, so the gap in this post comes from the unbounded domain. Lu also proves that the first width must be at least $d$, the cube analogue of the first bound in "Why four and two".

[^closed]: On bounded domains, [Petersen, Raslan and Voigtlaender (2021)](https://arxiv.org/abs/1806.08459) show that fixed-size classes need not be closed and that approximating sequences can need exploding parameters; with bounded weights and arbitrary biases, the class is closed there (their Proposition 3.7). The escape through a shifted bias, $\sigma(x+m)-m\to x$ as $m\to+\infty$, is Example 4.3 of [Lindsey, *The Geometry of Limits in ReLU Function Spaces* (2026)](https://arxiv.org/abs/2610.33779), whose Theorem D also gives a two-hidden-layer class that is not closed even on compact domains. [Safran, Reichman and Valiant (SODA 2024)](https://arxiv.org/abs/2307.09212) approximate the maximum with steep slopes instead of a moving bias. Their construction uses widths $d(d+1)$ and $2d$, so $(20,8)$ here, and its error sits near the ties.

[^lean]: The main statements of this post are checked in Lean 4, in about 1,500 lines that use only Lean's standard axioms: [WhiteRabbitInMinimalBlackBox](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox). `Max4/Threshold.lean` has the closed form of $F_L$ and shows that it fits every finite sample. `Max4/FiniteWidth.lean` proves that $(i,j)$ networks fit every finite sample if and only if $i\ge4$ and $j\ge2$ (`fitsEveryFiniteSample_iff`). `Max4/HiddenPatch.lean` proves the claim, gradient included (`exists_hidden_patch`). `Max4/Global.lean` shows that computing the maximum everywhere needs five first-layer neurons, so no $(4,2)$ network does. `Max4/Gaussian.lean` proves that zero error means computing the maximum, that the error of $F_L$ tends to zero, and that bounded $(4,2)$ parameters keep the error away from zero.

[^weightspace]: [Takehi, Teoh, Zhang and Khattab, *Sparks of Weight-Space Programming: LLMs can natively read & write neural network weights* (2026)](https://rikiyat.github.io/blog/weight-space-programming/); for a critical look, see [*A closer look at "Sparks of Weight-Space Programming"*](https://www.lesswrong.com/posts/PD8Hmzro4N3piJSMP/a-closer-look-at-sparks-of-weight-space-programming). For weights written by hand, see [*Teaser: Hard-coding Transformer Models*](https://www.lesswrong.com/posts/Lq6jo5j9ty4sezT7r/teaser-hard-coding-transformer-models).

[^goldwasser]: [Goldwasser, Kim, Vaikuntanathan and Zamir, *Planting Undetectable Backdoors in Machine Learning Models* (2022)](https://arxiv.org/abs/2204.06974).

[^slt]: S. Watanabe, *Algebraic Geometry and Statistical Learning Theory* (2009); [Lau, Furman, Wang, Murfet and Wei, *The Local Learning Coefficient: A Singularity-Aware Complexity Measure* (AISTATS 2025)](https://arxiv.org/abs/2308.12108).

[^vp]: [Valle-Pérez, Camargo and Louis, *Deep learning generalizes because the parameter-function map is biased towards simple functions* (ICLR 2019)](https://arxiv.org/abs/1805.08522).

[^fd]: [Grigsby, Lindsey, Meyerhoff and Wu, *Functional dimension of feedforward ReLU neural networks* (Advances in Mathematics, 2025)](https://arxiv.org/abs/2209.04036), which also constructs disconnected fibers.

[^memorize]: For arbitrary labels, the width needed to fit a sample grows with its size ([Zhang et al., ICLR 2017](https://arxiv.org/abs/1611.03530); [Yun, Sra and Jadbabaie, NeurIPS 2019](https://arxiv.org/abs/1810.07770)), and values and gradients at finitely many points can be prescribed in the same way ([Czarnecki et al. 2017](https://arxiv.org/abs/1706.04859), Proposition 1). Labels from the maximum need only constant width.
