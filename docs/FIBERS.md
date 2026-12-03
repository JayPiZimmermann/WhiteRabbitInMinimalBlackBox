# Function fibers and empirical fibers

The definitions, semialgebraic structure, and rank formulas below are background. Our MAX4 constructions make the distinction concrete: an explicit chart separates rescaling directions from function-changing directions, and a single sample-preserving path component contains every Gaussian error level. We do not classify the full MAX4 fibers.

Fix an architecture, with parameter space \(\Theta=\mathbb R^P\), and write \(F_\theta\) for its realized function. For a finite dataset \(S=\{x_1,\ldots,x_k\}\) with labels \(y_i=f(x_i)\), define
\[
\mathcal F_f=\{\theta:F_\theta(x)=f(x)\text{ for every }x\},
\qquad
\mathcal E_{S,f}=\{\theta:F_\theta(x_i)=f(x_i)\text{ for every }i\}.
\]
The function fiber fixes the entire function. The empirical fiber fixes only the observed values. Their exact relationship is
\[
\mathcal F_f\subseteq\mathcal E_{S,f}
=\bigcup_{g|_S=f|_S}\mathcal F_g,
\]
where the union ranges over functions realizable by the architecture. Thus an empirical fiber is a collection of function fibers. Moving within one function fiber changes the representation; moving between its function fibers changes the off-sample behavior.

There is a third object: the set of fitting *functions*, obtained by identifying all parameters that realize the same function. A statement about this quotient is different from a statement about a subset of \(\mathbb R^P\).

## Both parameter fibers are semialgebraic

For a fixed finite ReLU architecture, both \(\mathcal E_{S,f}\) and \(\mathcal F_f\) are closed semialgebraic sets. A semialgebraic set is described by a finite Boolean combination of polynomial equalities and inequalities.

For the empirical fiber, fix all neuron activation signs at all sampled inputs. Every intermediate value then becomes a polynomial in the parameters. The sign conditions and output equations describe one semialgebraic piece; there are only finitely many observed activation patterns. Taking their union gives the fiber. Deep-network pieces need not be affine or convex: products of weights remain after the gates are fixed.

For a nonempty function fiber, choose one realization \(\theta_0\) of \(f\). Its complement is
\[
\{\theta:\exists x,\ F_\theta(x)\ne F_{\theta_0}(x)\}.
\]
The joint realization map in \((\theta,x)\) is semialgebraic. Projection and complementation therefore give semialgebraicity of the all-input fiber by Tarski–Seidenberg. An unrealizable target has the empty function fiber. Closedness follows directly from continuity of parameter evaluation at each fixed input. Semialgebraicity of fixed-function coefficient fibers was already proved by [Valluri and Campbell, Theorem 4.13](https://arxiv.org/abs/2109.03362). The argument uses standard real algebraic geometry; see [Basu's lecture](https://www.math.purdue.edu/~sbasu/OWF09/lecture1.pdf).

Consequently, these parameter fibers have well-defined semialgebraic dimensions, finite stratifications, and finitely many connected components; their connected components are path connected. None of this says they are smooth manifolds, connected, bounded, or easy to compute.

The quotient distinction is substantive. [Flinth, Mereta and Pernice](https://arxiv.org/html/2606.02826v2), Lemmas 1.4 and 1.10, prove that joint evaluation and the all-input functional-equivalence relation are semialgebraic. Their Theorem A and Example 3.10 show that a realized-function space can nevertheless fail to be the geometric semialgebraic quotient of parameter space. We therefore do not transfer the parameter-fiber conclusions to that quotient.

The upstream Lean development checks the finite empirical statement through explicit polynomial activation pieces in `EmpiricalFiberSemialgebraic.lean`. `MaximumFunctionFiberSemialgebraic.lean` also checks the all-input MAX argument conditional on an explicit Tarski–Seidenberg projection-closure hypothesis. This is not a completed Lean quantifier-elimination formalization.

## What dimension measures

Let \(E_S(\theta)=(F_\theta(x_1),\ldots,F_\theta(x_k))\). At a smooth point where its rank is locally constant,
\[
\dim_\theta\mathcal E_{S,f}=P-\operatorname{rank}DE_S(\theta).
\]
Each scalar observation contributes at most one independent differential constraint. Repeated inputs contribute none beyond the original observation. Singular points require care: the dimension of a Jacobian kernel need not equal the local dimension of the exact fiber.

Functional dimension measures the number of infinitesimal parameter directions visible in the realized function. In the formulation of [Grigsby, Lindsey, Meyerhoff and Wu](https://arxiv.org/abs/2209.04036), it is the supremum of batch-evaluation Jacobian ranks over suitable finite batches of parametrically smooth inputs. Writing this rank as \(r_\infty\), and the observed rank as \(r_S\), the linearized distinction is
\[
\underbrace{P-r_\infty}_{\text{invisible to the function}},\qquad
\underbrace{P-r_S}_{\text{invisible to the sample}},\qquad
\underbrace{r_\infty-r_S}_{\text{remaining functional directions}}.
\]
Converting these tangent counts to exact local manifold dimensions requires the corresponding regularity assumptions. The paper also shows that functional dimension can vary along one function fiber.

For our biased scalar-output two-hidden-layer model,
\[
P=h_1(4+1)+h_2(h_1+1)+(h_2+1).
\]
This gives 33 parameters at `(4,2)` and 55 at `(6,3)`. These are ambient dimensions, not fiber dimensions. For a *single* observation, however, there is an exact global answer: separate the output bias \(c\) from the remaining parameters \(\eta\), and write \(F_{\eta,c}(x)=G_\eta(x)+c\). The constraint uniquely sets \(c=y-G_\eta(x)\). Hence the one-observation fiber is homeomorphic to \(\mathbb R^{P-1}\): dimensions 32 and 54 respectively. The upstream `ConstantLabelFiber.lean` checks this homeomorphism.

## A concrete picture inside the `(4,2)` fiber

For every finite MAX4 sample, the threshold family supplies \(F_L\) for every \(L\le B\), with \(B\) depending on the sample. Each of its six hidden neurons also has a positive-rescaling symmetry: multiply its incoming weights and bias by \(s>0\), and divide its outgoing weights by \(s\).

The upstream `ThresholdRescalingEmbedding42.lean` proves an actual embedding
\[
(-\infty,B]\times(0,\infty)^6\hookrightarrow\mathcal E_{S,\mathrm{MAX}_4}.
\]
Within this chart, two points realize the same function exactly when they have the same threshold. Thus six directions change only the representation, while the threshold direction changes the function. This certifies a seven-dimensional subset, not the complete fiber's dimension. The [figure gallery](../figures/README.md) shows a three-coordinate slice of this chart.

At these widths, \(\mathcal F_{\mathrm{MAX}_4}=\varnothing\), while every finite empirical fiber is nonempty. The limit \(L\to-\infty\) approaches MAX4 as a function; it is not a finite parameter point in that empty fiber.

## Connectivity can change when observations become finite

There is a small explicit example. In the biased shallow width-two model, the two neuron orderings of \(\sigma(x)+\sigma(-x)=|x|\) belong to different connected components of the global function fiber. A global representation needs both incoming slopes nonzero; exchanging their signs would cross a forbidden zero slope.

On the dataset \(S=\{-1,1\}\), both labels are 1. The path
\[
G_t(x)=\sigma(tx)+\sigma(-tx)+1-|t|
=|t|\,|x|+1-|t|,\qquad -1\le t\le1,
\]
joins those parameter orderings and fits the dataset throughout. At its midpoint it realizes the constant function 1. Finite observations therefore connect solutions that cannot be connected while preserving the full function. This is checked upstream in `AbsFunctionFiberDisconnected.lean` for the affine-output model. Related function-fiber examples appear in [Grigsby et al.](https://arxiv.org/abs/2209.04036).

Constant-label empirical fibers are particularly simple: they are contractible. Scale the output weights to zero while moving the output bias to the common label, then move the hidden parameters freely. The same argument contracts a constant-function fiber. Both statements are checked in `ConstantLabelFiber.lean`.

General nonconstant fibers need not have this topology. [Nguyen's connectivity theorem](https://proceedings.mlr.press/v97/nguyen19a.html) gives connected ReLU loss sublevel sets under substantial width assumptions; its ReLU theorem requires every hidden layer to have width at least twice the number of samples. It does not settle minimal MAX4 architectures. Permuting neurons alone also does not prove disconnection: one must rule out paths through degenerate representations.

For MAX4, we have a different strong statement: for every finite \(S\), the `(6,3)` sample-germ path component containing the canonical global MAX4 network contains a network of every prescribed Gaussian MSE \(R\ge0\). Every path member agrees with MAX4 near every sample. This is checked in `Max63SampleComponentAllGaussianRisks.lean`; it neither proves that the whole empirical fiber is connected nor simultaneously fixes a query output and gradient.

## Which notion of size is useful?

Parameter cardinality is usually uninformative: symmetry already creates continua. Ambient Lebesgue volume is also misleading. For a nonempty dataset, the empirical fiber lies in the graph fixing the output bias from one observation, so it has zero \(P\)-dimensional volume. Different fibers can all have zero ambient volume while having very different intrinsic dimensions and topology.

Useful quantities include local and global dimension, connected-component count, the dimension left after functional equivalence, and the range of meaningful observables such as \(F_\theta(z)\), \(\nabla F_\theta(z)\), or population loss. A distribution over trained parameters would be needed to turn any of these geometric facts into a probability that training selects a bad solution.
