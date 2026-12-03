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

Now put the saved neurons back. Inside the globally minimal \((6,3)\) architecture, they can implement a correction that vanishes on the sample and activates at a chosen unseen input \(z\). Its height changes the output; its tilt changes the input gradient.

The hiding place is an affine projection \(\ell\) with \(\ell(z)=0\) and \(|\ell(s)|\ge1\) for every sample. Choose a direction perpendicular to none of the finitely many vectors \(s-z\), then rescale. The saved two first-hidden-layer neurons and one second-hidden-layer neuron turn that projection into the correction.

**The checked result:** for any finite MAX₄-labelled sample \(S\), any \(z\notin S\), any real \(o\ne f(z)\), and any vector \(g\in\mathbb R^4\), some biased \((6,3)\) network satisfies
\[
F|_S=f|_S,\qquad F(z)=o,\qquad \nabla F(z)=g.
\]
Sample locations are unrestricted; their labels are MAX₄. There is now no tie condition on the query: tied maxima are handled by a [signed rearrangement of the first hidden layer](TIED_QUERY_CONSTRUCTION.md). At tied queries we can also prescribe the correct output together with any gradient. The remaining case is a unique maximum with the correct output and an arbitrary gradient.

For queries with at most two maximizing coordinates, a stronger result keeps \(F=f\) on a neighborhood of every training input and lets us choose the standard-Gaussian mean squared error to be **any positive number**. Training gradients remain \(e_i\) at unique winners, while the unseen output and gradient stay fixed. All these risks occur in one path component of the constrained parameter fiber. Extending this Gaussian statement to three- and four-way query ties remains open. Zero is excluded because the prescribed unseen output is wrong.

Arbitrary finite value-and-gradient interpolation is already known; see [Czarnecki et al., Proposition 1](https://papers.neurips.cc/paper_files/paper/2017/file/758a06618c69880a6cee5314ee42d52f-Paper.pdf). The point here is how little architecture it takes, regardless of how many MAX-labelled samples we collect.

The gradient truthfully reports this network's local sensitivity. But even a perfect finite exam does not make that sensitivity an explanation of the target function: we can prescribe it independently, in the same architecture that is just large enough to compute the target globally. This is an existence result, not a prediction about which network training will select.

Mathematical counterexamples are magic tricks with the method published. They reveal the assumptions our intuition smuggled into the box.

The companion [proofs](PROOFS.md) give the constructions; the [fiber guide](FIBERS.md) explains what remains undetermined by finite observations, and [related work](RELATED_WORK.md) gives the mathematical and LessWrong precedents.
