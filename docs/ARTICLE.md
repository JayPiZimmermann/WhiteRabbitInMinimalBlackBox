# A white rabbit in a minimal black box

Here is an exercise that sounds like a contradiction.

Let \(f(x)=\max(x_1,x_2,x_3,x_4)\). Computing it **everywhere** requires at least two hidden ReLU layers. With exactly two, the smallest possible widths are \((6,3)\): six neurons in the first hidden layer, three in the second. Biases are allowed; skip connections are not.

Yet **every finite dataset labelled by \(f\) can be fitted exactly by a \((4,2)\) network.** Any number of samples. Any placement. All four coordinates can take turns winning. These widths are themselves minimal for this finite-sample requirement.

Where did the missing neurons go?

Pause here if you want the exercise-session experience. No marks for saying “overfitting.”

Write \(\sigma(t)=\max(0,t)\). The usual way to carry a signed number through a ReLU layer uses two neurons:
\[
t=\sigma(t)-\sigma(-t).
\]
But finitely many observations have a common lower bound. Choose a constant \(L\) below it. On those observations,
\[
t=\sigma(t-L)+L.
\]
One neuron. The bias is carrying the cheat sheet.

The warm-up is MAX₂. Its global minimum is three neurons in one hidden layer, yet two fit any finite MAX₂-labelled sample:
\[
\max(x_1,x_2)=\sigma(x_1-x_2)+\sigma(x_2-L)+L
\quad\text{when }x_2\ge L.
\]

Here is the whole \((4,2)\) network. Choose \(L\) below every sampled \(x_2\) and \(x_4\). Its first hidden layer computes
\[
u_1=\sigma(x_1-x_2),\quad u_2=\sigma(x_2-L),\quad
u_3=\sigma(x_3-x_4),\quad u_4=\sigma(x_4-L).
\]
Abbreviate \(A=u_1+u_2\), \(B=u_3+u_4\); these sums cost no additional neurons. The second hidden layer computes \(\sigma(A-B)\) and \(\sigma(B)\). Its output is
\[
F_L(x)=\sigma(A-B)+\sigma(B)+L.
\]
Whenever \(x_2,x_4\ge L\), we have \(A=\max(x_1,x_2)-L\) and \(B=\max(x_3,x_4)-L\ge0\). Consequently \(F_L(x)=f(x)\). This even fits a whole region containing the dataset.

Now inspect \(x=(t,t,t,t)\) with \(t<L\). Every first-hidden-layer neuron is zero. The network answers \(L\); the correct answer is \(t\).

The distinction is
\[
\forall\text{ finite }S\;\exists F_S\text{ fitting }f\text{ on }S,
\qquad\text{versus}\qquad
\exists F\;\forall x\;F(x)=f(x).
\]
The threshold changes with the exam. No finite exam contains negative infinity.

Under standard Gaussian input, sending \(L\) to \(-\infty\) also makes the mean squared error tend to zero. Every finite threshold still has positive error; indeed, every \((4,2)\) network does. [Safran, Reichman and Valiant](https://arxiv.org/abs/2307.09212v2) already showed fixed-architecture approximation by diverging weights. Here a moving bias gives exact finite interpolation inside an architecture whose population-error infimum is unattainable.

Now put the saved neurons back. Inside the globally minimal \((6,3)\) architecture, we can hide a prescribed affine function near a chosen unseen input \(z\), while keeping the sample answers correct. Its height specifies the output; its tilt specifies the gradient.

Geometrically, draw a hyperplane through \(z\) that misses every training point, then a thin slab around it. Finitely many points leave room for this, even when \(z\) lies inside their convex hull: the samples can sit on both sides. More observations may demand a thinner region and larger weights, but no additional neurons.

At a unique-max query, the saved neurons expose a tilted affine patch near \(z\), with the correction zero near the samples. A tied query needs one more idea: the MAX crease must also disappear. We rearrange four first-hidden-layer neurons into two capped ramps. Imagine two measuring cups coupled to opposite ends of a slider. At each sample, the winning coordinate's cup is full and the other empty. Near \(z\), both are partly full: the slider subtracts from one exactly what it adds to the other, so their sum exposes the chosen plane. Their overflow also switches the output correction off at the samples. The [illustrated proof](TIED_QUERY_CONSTRUCTION.md) gives the arithmetic.

**The checked result:** for any finite MAX₄-labelled sample \(S\), any \(z\notin S\), any real \(o\ne f(z)\), and any vector \(g\in\mathbb R^4\), some biased \((6,3)\) network satisfies
\[
F|_S=f|_S,\qquad F(z)=o,\qquad \nabla F(z)=g.
\]
Moreover, at every training input with a unique winning coordinate \(i\), the same network has the correct gradient \(e_i\). It even equals MAX₄ on a neighborhood of each such input. Sample locations are unrestricted, including ties; their labels are MAX₄. At a training tie, MAX₄ itself has no classical gradient.

There is no tie condition on the query: tied maxima are handled by a [signed rearrangement of the first hidden layer](TIED_QUERY_CONSTRUCTION.md). At tied queries we can also prescribe the correct output together with any gradient. At a unique maximum, the correct answer can already come with zero gradient or half the true gradient; an arbitrary gradient at that exact answer remains open for `(6,3)`. One extra neuron in the second hidden layer removes that exception: `(6,4)` handles every output and gradient at every omitted query.

There is also a population-error version: `(6,3)` families can keep every training value and the prescribed unseen output and gradient fixed while their standard-Gaussian mean squared error grows without bound. This statement has no query tie restriction either. Its Gaussian argument is separate from the construction above; the training-gradient guarantee is not being inferred from it.

Arbitrary finite value-and-gradient interpolation is already known; see [Czarnecki et al., Proposition 1](https://papers.neurips.cc/paper_files/paper/2017/file/758a06618c69880a6cee5314ee42d52f-Paper.pdf). The point here is how little architecture it takes, regardless of how many MAX-labelled samples we collect.

The gradient truthfully reports this network's local sensitivity. But even a perfect finite exam does not make that sensitivity an explanation of the target function: we can prescribe it independently, in the same architecture that is just large enough to compute the target globally. This is an existence result, not a prediction about which network training will select.

Mathematical counterexamples are magic tricks with the method published. They reveal the assumptions our intuition smuggled into the box.

The companion [proofs](PROOFS.md) give the constructions; the [fiber guide](FIBERS.md) explains what remains undetermined by finite observations, and [related work](RELATED_WORK.md) gives the mathematical and LessWrong precedents.
