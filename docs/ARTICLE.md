# Constructing a backdoor in a minimal network

*I developed this post during my first week as an ILIAD fellow.*

A magician presents a box, gives you a proof that the box is as small as it can be, and out of the box he pulls a white rabbit. This explorative post does the same with a neural network that computes the maximum of four numbers, and the rabbit is a *backdoor*: a network outputting the maximum at every tested input but that exhibits any output and input gradient at an input you did not test.

How many hidden layers does a ReLU network need to exactly represent any continuous piecewise linear function? Exact function representation by neural networks has occupied mathematicians for a while now, but for ReLU networks the depth question was settled only this autumn: while it has been assumed before that one would need logarithmically many layers in the input dimension, we know now that two hidden layers suffice. [^1]  For over a decade it had been clear that the maximum of $n$ numbers, $\mathrm{Max}_n(x)=\max(x_1,\dots,x_n)$, would play a prominent role in this question, as every function of $x\in\mathbb R^d$ that a ReLU network possibly could compute can be represented as a signed sum of maxima with $d+1$ inputs. [^2] Now that the *depth*  question has been answered, the race is on for the natural follow-up: how *wide* must the two layers be to compute continuous linear functions, and especially $\mathrm{Max}_n$? [^3]

Computing $\mathrm{Max}_4(x)=\max(x_1,x_2,x_3,x_4)$ needs at least two hidden layers, and it is not hard to see that six neurons in the first and three in the second layer suffice. The maximum of two numbers costs three neurons, $\max(a,b)=\sigma(a-b)+\sigma(b)-\sigma(-b)$ where $\sigma(t)=\max(0,t)$ denotes the ReLU, so the first layer can compute $\max(x_1,x_2)$ and $\max(x_3,x_4)$, while the second layer computes the maximum of the two outcomes. [^4]

(Throughout, the post considers MLPs with ReLU activations, arbitrary real weights and biases, an affine output, and two hidden layers unless said otherwise. We call networks with $h_1$ neurons in the first and $h_2$ in the second hidden layer $(h_1,h_2)$ networks. We collect Lean certificates and text versions of our constructions and proofs in a small [repository](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox).)

## The surprise

> **Claim.** Take any finite set $S$ of inputs in $\mathbb R^4$, any input $z\notin S$, any real value $o$ and any gradient $g\in\mathbb R^4$. Then there is a $(6,3)$ network that computes the maximum exactly on open balls around the inputs in $S$, but that outputs $o+g\cdot(x-z)$ near input $z$.

So a network of exactly the minimal size passes all your tests, but at an other input it gives back anything you like, sloping in any direction you like – a backdoor in a minimal network.

In classes on interpretability I learned that input gradients explain network decisions. In this construction however the gradient $g$ at $z$ seems to be independent of the network output. [^5] In particular, $o$ may be the true value $\max(z)$: then the network answers correctly at $z$ but its gradient could be confusing.

How can the network show this behavior even if  each of the nine neurons is needed to compute the maximum? If you like, you can pause and ponder here for a while or check the hint hidden in the box below.

<details class="collapsible" markdown="1">
<summary>Hint:</summary>

every finite set of inputs has coordinates that could be bounded from below.

</details>

## The false bottom

The catch is in the word *needed*. Every neuron is needed to compute the maximum on all of $\mathbb R^4$. However, our sample $S$ is bounded, and on bounded data the maximum is cheaper. A ReLU passes only nonnegative values, so representing the identity costs two neurons, $t=\sigma(t)-\sigma(-t)$. If $t$ never drops below a floor $L$, we also might only use one neuron:

$$t=\sigma(t-L)+L\qquad(t\ge L).$$

For two inputs this already saves a neuron: when $x_2\ge L$,

$$\max(x_1,x_2)=\sigma(x_1-x_2)+\sigma(x_2-L)+L.$$

Now do it twice. In the first hidden layer we compute

$$\sigma(x_1-x_2),\quad \sigma(x_2-L),\quad \sigma(x_3-x_4),\quad \sigma(x_4-L).$$

Let $A$ be the sum of the first two and $B$ the sum of the last two. Expanding

$$F_L(x)=\sigma(A-B)+\sigma(B)+L .$$

gives a closed form:

$$F_L(x)=\max\lbrace\thinspace x_1,\mskip5mu x_2,\mskip5mu x_3,\mskip5mu x_4,\mskip5mu\mskip5mu L,\mskip5mu\mskip5mu x_1-x_2+L,\mskip5mu\mskip5mu x_3-x_4+L\thinspace\rbrace.$$

So $F_L$ is the maximum with three competitors, $L$, $x_1-x_2+L$ and $x_3-x_4+L$. Hence, $F_L$ equals the maximum on the unbounded box $\lbrace x_2\ge L,\ x_4\ge L\rbrace$, where $x_1$ and $x_3$ are free. For any finite sample we can choose $L$ so our constructed $(4,2)$ network represents the maximum exactly on it. [^6]

![](https://raw.githubusercontent.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/main/figures/false_bottom.png)

*The graphs over the* $(x_2,x_4)$*-plane, seen from above, where* $x_1=x_3=1$ *and* $L=-1$ *are fixed: on the left we plotted the maximum, here* $\max(1,x_2,x_4)$ *and on the right we plotted* $F_L(x)$*, here* $\max(1,|x_2|,|x_4|)$ *and labeled each face with its height.*

In this blogs [repository](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/blob/main/PROOFS.md#3-fitting-every-finite-sample-n2-is-needed) you can find the proof that indeed $(4,2)$ is the minimal architecture in depth and width to represent the maximum on any finite sample. Let us finally reflect its strange loss landscape. Measure the error under standard Gaussian inputs. As $L\to-\infty$, the mean squared error of $F_L$ tends to zero but never reaches it: zero error would mean computing the maximum everywhere, and that needs at least widths $(6,3)$. As the error depends continuously on the parameters, a bounded sequence of parameters with error tending to zero would have a limit point with zero error. Hence, driving the error to zero forces some parameters to explode. [^7]

## The backdoor's mechanism

Now we can reveal the trick: on a finite sample a $(6,3)$ network has three neurons to spare, two in the first and one in the second hidden layer. This already allows us to add a function that vanishes on $S$ but is active on $z$:

Pick a hyperplane through $z$ that misses every sample point in $S$. We can scale its equation $\ell(x)=w\cdot(x-z)$ so that  $S$ fully lies in the two half spaces $|\ell|\ge1$ – the *slab* $|\ell|<1$  in between contains $z$ and no sample point. Now, let us define the network.

$$H(x)=\sigma\bigl(1-\sigma(\ell(x))-\sigma(-\ell(x))\bigr),\qquad F=F_L+\bigl(o-F_L(z)\bigr)\thinspace H .$$

It is easy to see that $H$ is one at $z$ but zero at $S$ so $F(z)=o$ while $F=F_L=\max$ on $S$. However, in this construction $F$ is not differentiable at $z$ so prescribing the gradient as well takes a slightly more sophisticated approach.

<details class="collapsible" markdown="1">
<summary>The gradient construction</summary>

For a large constant $m$ and an affine function $\rho$ that is positive at $z$, the neurons $\sigma(\rho-m\ell)$ and $\sigma(\rho+m\ell)$ are both on near $z$, where they add up to $2\rho$, while at every sample point one of them is off and the other outputs a huge value; let us call them *switches*.

Using $A = \sigma(x_1-x_2) + \sigma(x_2 - L)$ and $B = \sigma(x_3-x_4) + \sigma(x_4 - L)$ as in the definition of $F_L$ let us consider

$$F=\sigma(B-A)+\sigma\bigl(A-\sigma(\rho-m\ell)\bigr)+\sigma\bigl(A-\sigma(\rho+m\ell)\bigr)+L .$$

Let us call the two middle terms the *copies* of $A$, each controlled by one switch: each copy is *open* while its switch is below $A$, and closed once the switch exceeds $A$.

Once we choose $m$ large enough at and near each sample point one switch is off, so its copy passes $A$, and the other switch exceeds $A$ and closes its copy (both $\rho$ and $A$ depend on $L$, so we first choose $L$, as described below, and then $m$). We conclude that $F=F_L=\max$ on small open balls around each sample from $S$.

Near $z$, in case both copies $\sigma\bigl(A-\sigma(\rho-m\ell)\bigr)$ and $\sigma\bigl(A-\sigma(\rho+m\ell)\bigr)$ are open, the terms $\pm m\ell$ cancel:

$$F=\sigma(B-A)+2A-2\rho+L .$$

Now let us suppose that $z_1$ is the unique largest coordinate of $z$ (we can relabel the coordinates if necessary, since the rest of the construction does not depend on their order), and that $L$ also lies below all coordinates of $z$. By our first assumption, near $z$ the first term $\sigma(B-A)$ vanishes and $A=x_1-L$, and when setting

$$\rho(x)=x_1-\tfrac12(o+L)-\tfrac12\thinspace g\cdot(x-z)$$

this gives us $F(x)=o+g\cdot(x-z)$. Here, we need both switches and both copies to be open, that is $A(z)>\rho(z)>0$. We simply need to set $L<2z_1-o$ and $L<o$.

The case when $z$ does not have a unique maximizing index needs to be handled differently, because then $A$ or $\sigma(B-A)$ has a kink at $z$; the Lean certificate covers all cases.

</details>

Of course, I constructed the backdoor deliberately; I have not shown that ordinary training under regularization or a good prior would find it. In a network this small the trick is easy to spot by inspecting the weights, while a backdoor in practice can be much harder to detect. [^8]

## The same trick in a smaller box

Arturs Berzins pointed out that the identity function on $\mathbb R$ already shows this phenomenon. Among two hidden layer ReLU networks, computing $x\mapsto x$ on all of $\mathbb R$ needs widths $(2,2)$ while fitting a finite sample needs only $(1,1)$. Note that $(2,2)$ is minimal in the widths but not in depth as it was the case for our maximum example.

> **Claim.** Take any finite set $S\subset\mathbb R$, any point $z\notin S$ and any real value $o$ and slope $g\in\mathbb R$. There is a $(2,2)$ network that computes the identity on open balls around each sample in $S$ but outputs $o+g\thinspace(x-z)$ near input $z$.

Without the width bound this behavior is known: ReLU networks can match prescribed values and gradients at any finite set of points. [^9]

![](https://raw.githubusercontent.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox/main/figures/identity_backdoor.png)

*Left: the network* $F$ *equals* $x$ *around the sample points (black dots), but at* $z=0$ *it has value* $6$ *and slope* $-1$*. Right: the network's weights (on the edges) and biases (in the nodes).*

<details class="collapsible" markdown="1">
<summary>The construction</summary>

Shifting biases we may assume that $z=0$. Let $r$ be the distance from $0$ to the nearest sample point and fix $a=r/4$ and $D$ to be a large enough constant. Again, in the first hidden layer we use two *switches* $s_1=\sigma(a-x)$ and $s_2=\sigma(a+x)$ which are *on* inside of $(-a,a)$, while outside exactly one of them is. Using two small enough constants $c_1,c_2$ let us define the two second hidden neurons

$$p_1=\sigma(D+a-s_1+c_1s_2),\qquad p_2=\sigma(D-a+s_2+c_2s_1),$$

and the network output to be $F=p_1+p_2-D$. Left of $-a$ we have $s_2=0$ and $s_1=a-x$, so once $D$ is large enough we have $p_1=\sigma(D+x)=D+x$ at every sample, while $p_2=\sigma\bigl(D-a+c_2(a-x)\bigr)$ is off if $c_2$ is negative enough. It is easy to see in this case and in its symmetric counterpart with input $x\ge a$ that indeed $F=x$. Near $0$ all neurons are on, and

$$F(x)=D+a\thinspace(c_1+c_2)+(2+c_1-c_2)\thinspace x .$$

We simply choose $c_1,c_2$ so that $c_1+c_2=(o-D)/a$ and $c_1-c_2=g-2$ which yields the desired network behavior at $z=0$. For simplicity of the presentation we omit further details and exact choice of the constants and refer the interested reader to the proofs in the post related [repository](https://github.com/JayPiZimmermann/WhiteRabbitInMinimalBlackBox).

</details>

## What the trick teaches

Once we know where the rabbit hides, it is just a trick. I believe it can teach us the following lessons.

**Finite data fixes a whole set of functions and some might behave weirdly.** Fix an architecture and a sample $S$. The parameters fitting the sample form the *empirical fiber*

$$E_S=\lbrace\theta : F_\theta=\max\text{ on }S\rbrace,$$

and the parameters that compute one particular function $f$ form its *function fiber*. The empirical fiber of the maximum is the union of the function fibers of all functions that agree with the maximum on $S$:

$$E_S=\bigcup_{f\thinspace=\thinspace\max\text{ on }S}\lbrace\theta : F_\theta=f\rbrace.$$

Which function you end up with depends on the geometry of this set and on how training moves through it: its dimension, its singularities, whether it is connected. This is why I want to study how the empirical fiber splits into function fibers: that is where the gap lives between "fits the data" and "computes the intended function".

**Loss landscapes can have no bottom.** It might not be well defined to look at "the parameters minimizing the loss". Indeed, for $(4,2)$ networks the Gaussian population loss has infimum zero but no minimum. [^10]

None of these phenomena is new in general – what the maximum of four numbers and the one-dimensional identity adds is an explicit and in some sense minimal example. It's a good toy for testing ideas about fibers and loss landscapes. Some questions I cannot answer yet:

- **Does training find the honest network?** Does regularization or a good prior help?
- **Can we find a rabbit in a smaller box?** Can also $(4,2)$ networks fit every finite sample and take any chosen value at an unseen input? What about in between widths as $(5,2)$ or $(4,3)$?
- **Is the $(6,3)$ empirical fiber connected?** Training changes the weights continuously, so we could ask if every network that fits the sample can be moved to an exact one, or one containing a backdoor, while the training loss stays zero.
- **What are the optimal widths for $\mathrm{Max}_n$?** Which widths are needed to fit $\mathrm{Max}_n$ on every finite sample, and which to compute it exactly? For $n=4$ we proved that the answers are $(4,2)$ and $(6,3)$. [^11]


[^1]: [Hertrich, Basu, Di Summa and Skutella (2021)](https://arxiv.org/abs/2105.14835) conjectured that $`\mathrm{Max}_n`$ needs $`\lceil\log_2 n\rceil`$ hidden layers. We know that one hidden layer cannot compute the maximum of three numbers due to [Mukherjee and Basu (2017)](https://arxiv.org/abs/1711.03073), Proposition 2.2. [Bakaev et al. (STOC 2026)](https://arxiv.org/abs/2505.14338) were the first breaking  $`\lceil\log_2 n\rceil`$ by using only two hidden layers for $`\mathrm{Max}_5`$. Computer-assisted constructions by [Rueß et al. (2026)](https://arxiv.org/abs/2607.21651) reached $`\mathrm{Max}_{12}`$ using two hidden layers (independently, [Wang and Basu (2026)](https://arxiv.org/abs/2608.25221) reached $`\mathrm{Max}_8`$ ), and [Myrisiotis (2026)](https://arxiv.org/abs/2610.04256) gave a proof for $`\mathrm{Max}_6`$. Finally, [Brunck, Hertrich, Rueß, Stade and Yehudayoff (2026)](https://arxiv.org/abs/2610.28587) proved that every ReLU network can be simulated exactly with two hidden layers. In my paper [*Two Hidden Layers Suffice: The Caterpillar Net* (2026)](https://arxiv.org/abs/2610.26795) I give a construction for every $`n`$ with explicit widths, developed independently and concurrently with a second, combinatorial proof by the same authors, which all align with the independent solution of [*Tallavarjula and Rastegar (2026)*](https://zenodo.org/records/23377648).

[^2]: ReLU networks compute exactly the class of continuous piecewise linear functions and [Wang and Sun (2005)](https://doi.org/10.1109/TIT.2005.859246) prove that every continuous piecewise linear function on $`\mathbb R^d`$ can be written as signed sum of maxima: $`f(x)=\sum_{t=1}^R\varepsilon_t\max\bigl(A_t(x)\bigr)`$ where $`\varepsilon_t=\pm1`$ and $`A_t:\mathbb R^d\to\mathbb R^{d+1}`$ are affine maps.

[^3]: For $`\mathrm{Max}_n`$, my caterpillar net has widths $`\binom n2+n+1`$ and $`2^{O(n\log n)}`$. [Itay Safran (COLT 2026)](https://proceedings.mlr.press/v336/safran26a.html) proves a general lower width bound, and [Shunqi Lu (2026)](https://doi.org/10.5281/zenodo.22728502) one on the width of the first hidden layer.

[^4]: This divide-and-conquer network goes back to [Arora, Basu, Mianjy and Mukherjee (ICLR 2018)](https://arxiv.org/abs/1611.01491).

[^5]: It is known that explanations can move even when predictions do not. [Heo, Joo and Moon (NeurIPS 2019)](https://arxiv.org/abs/1902.02041) fine-tune networks so that saliency methods change, see also [Anders et al. (ICML 2020)](https://proceedings.mlr.press/v119/anders20a.html) and [Dombrowski et al (Neurips 2019)](https://arxiv.org/abs/1906.07983).

[^6]: $`F_L`$ is the network with which [Shunqi Lu, *Sharp Closure Thresholds for Two-Hidden-Layer ReLU Networks*, preprint v1 (2026)](https://shunqilu.github.io/publications/sharp_closure_thresholds_two_hidden_layer_relu_networks_v1.pdf) computes the maximum on the cube $`[0,1]^4`$.

[^7]: This is a known phenomenon, see [Petersen, Raslan and Voigtlaender (2021)](https://arxiv.org/abs/1806.08459) or [Lindsey, *The Geometry of Limits in ReLU Function Spaces* (2026)](https://arxiv.org/abs/2610.33779). [Safran, Reichman and Valiant (SODA 2024)](https://arxiv.org/abs/2307.09212) also approximate the maximum, but in their construction they have exploding slopes instead of exploding biases. They use widths $`n(n+1)`$ and $`2n`$ for $`n`$ inputs.

[^8]: [Goldwasser, Kim, Vaikuntanathan and Zamir, *Planting Undetectable Backdoors in Machine Learning Models* (2022)](https://arxiv.org/abs/2204.06974). Backdoors also can be written directly into the weights without training [Hong, Carlini and Kurakin, *Handcrafted Backdoors in Deep Neural Networks* (NeurIPS 2022)](https://arxiv.org/abs/2106.04690).

[^9]: [Czarnecki, Osindero, Jaderberg, Świrszcz and Pascanu, *Sobolev Training for Neural Networks* (2017)](https://arxiv.org/abs/1706.04859), Prop 1.

[^10]: A loss whose infimum is not attained also occurs in ordinary training: for logistic loss on linearly separable data gradient descent sends the weights to infinity, while their directions converge ([Soudry, Hoffer, Nacson, Gunasekar and Srebro (2018)](https://arxiv.org/abs/1710.10345)).

[^11]: Computing $`\mathrm{Max}_n`$ exactly needs first width at least $`\binom n2-\lfloor4n/3\rfloor`$ already on the cube $`[0,1]^n`$ ([Lu (2026)](https://doi.org/10.5281/zenodo.22728502), Theorem 2.13), and my caterpillar net has first hidden layer width $`\binom n2+n+1`$, so the smallest first hidden layer width is $`\binom n2+O(n)`$. For comparison, approximating $`\mathrm{Max}_n`$ in $`L^2`$ on the cube up to arbitrarily small error needs first width exactly $`\binom n2-\lfloor n^2/4\rfloor\approx n^2/4`$ for $`n\ge14`$ when any finite second layer width is allowed ([Shunqi Lu (2026)](https://doi.org/10.5281/zenodo.22728502), Theorem 2.6).
