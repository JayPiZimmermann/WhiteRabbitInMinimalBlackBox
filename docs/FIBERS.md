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

The standalone [fiber-geometry interface](../Max4Jets/FiberGeometry.lean) checks the finite empirical statement through explicit polynomial activation pieces. The upstream `MaximumFunctionFiberSemialgebraic.lean` also checks the all-input MAX argument conditional on an explicit Tarski–Seidenberg projection-closure hypothesis. This is not a completed Lean quantifier-elimination formalization.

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
This gives 33 parameters at `(4,2)` and 55 at `(6,3)`. These are ambient dimensions, not fiber dimensions. For a *single* observation, however, there is an exact global answer: separate the output bias \(c\) from the remaining parameters \(\eta\), and write \(F_{\eta,c}(x)=G_\eta(x)+c\). The constraint uniquely sets \(c=y-G_\eta(x)\). Hence the one-observation fiber is homeomorphic to \(\mathbb R^{P-1}\): dimensions 32 and 54 respectively. The standalone fiber-geometry interface exports this homeomorphism.

## A concrete picture inside the `(4,2)` fiber

For every finite MAX4 sample, the threshold family supplies \(F_L\) for every \(L\le B\), with \(B\) depending on the sample. Each of its six hidden neurons also has a positive-rescaling symmetry: multiply its incoming weights and bias by \(s>0\), and divide its outgoing weights by \(s\).

The vendored `ThresholdRescalingEmbedding42.lean` proves an actual embedding
\[
(-\infty,B]\times(0,\infty)^6\hookrightarrow\mathcal E_{S,\mathrm{MAX}_4}.
\]
Within this chart, two points realize the same function exactly when they have the same threshold. Thus six directions change only the representation, while the threshold direction changes the function. This certifies a seven-dimensional subset, not the complete fiber's dimension. The [figure gallery](../figures/README.md) shows a three-coordinate slice of this chart.

At these widths, \(\mathcal F_{\mathrm{MAX}_4}=\varnothing\), while every finite empirical fiber is nonempty. The limit \(L\to-\infty\) approaches MAX4 as a function; it is not a finite parameter point in that empty fiber.

## Five independent controls inside the `(6,3)` fiber

At a query \(z\notin S\) with at least two maximizing coordinates, the symmetric construction gives an especially concrete picture. Fix any desired query gradient \(g\). Choose the hidden parameters once, and vary only the third output weight:
\[
w_3(o)=\bigl(1,1,o-\mathrm{MAX}_4(z)-1\bigr),\qquad o\in\mathbb R.
\]
This is a literal affine line in physical parameter space. Every member fits the same arbitrary finite MAX4 sample and preserves the full MAX4 germ at every unique-winner sample. Throughout the line,
\[
F_o(z)=o,\qquad \nabla F_o(z)=g.
\]
The mechanism is the last second-hidden-layer feature: it vanishes near each sample and equals one near the query. Changing its output coefficient changes the query's height without changing its slope. The line remains inside the empirical fiber while passing through different function fibers. This describes one subset, not the whole empirical fiber or its component count.

The affine-parameter identity and arbitrary tied-query theorem are checked upstream in `GeneralQuadSymmetricOutputLine.lean` and `GeneralQuadSymmetricOutputLinePermutation.lean`; receipt `GeneralQuadSymmetricOutputLine.receipt.txt` has SHA-256 `448105f41886f539ee9ee877a4c2bb79d162570d7c1081a52589e17f5978034f`. The canonical output-line source is included in this package; the separate permutation theorem for its affine-parameter identity remains upstream. This particular affine-line description is for tied queries. The general query-existence theorem below also covers unique maxima, using a different construction.

The two query constructions together now supply five continuous degrees of functional freedom for **every** omitted query, including unique maxima and every kind of tie. For every finite sample and every omitted query, there is a topological embedding
\[
\Phi:\mathbb R^4\times\mathbb R\hookrightarrow\mathcal E_{S,\mathrm{MAX}_4},
\qquad
F_{\Phi(g,o)}(x)=o+g\cdot(x-z)\quad\text{near }z.
\]
Every member preserves the full MAX4 germ at every unique-winner training point. Both the parameter choice and its inverse on the image are continuous. Distinct pairs \((g,o)\) give distinct realized functions: different outputs distinguish them at the query, and different gradients distinguish their local affine functions. Thus each function fiber meets this embedded copy of \(\mathbb R^5\) at most once. These five directions change the function; they are not neuron-rescaling directions.

The entire family lies in one path component of the empirical fiber: continuously change the five desired coordinates and use the continuous parameter choice. These paths also preserve the correct input gradients at every unique-winner training point, because they remain in the displayed family. Tied training points retain their values. This does not connect an arbitrary starting interpolant to the family, determine the entire fiber's dimension, or classify its components. The universal chart and its sample-germ component theorem are included in the standalone [fiber-geometry interface](../Max4Jets/FiberGeometry.lean) as `finiteData63_existsEmbeddedAllJetsOneUniqueSampleGermComponent`. Its build and exact-claim audit use only `propext`, `Classical.choice`, and `Quot.sound`. The upstream `UniversalGradientJetComponent.lean` separately expresses the result in the true-gradient fiber, with receipt `UNIVERSAL_GRADIENT_JET_COMPONENT_RECEIPT.md`.

There are two checked cases where the arbitrary-start question is also settled. With at most three training inputs, the whole `(6,3)` value fiber is path connected, even for arbitrary labels that admit a fitter. Repeated inputs are allowed. With any number of inputs sharing one MAX4 label, it is contractible. In either case, every starting MAX4 interpolant can reach every prescribed output and gradient at any fixed omitted query while preserving sample values. These connecting paths are not asserted to preserve sample gradients. The three-observation theorem is checked upstream in `ThreeSampleConnectivity.lean`, with receipt `THREE_SAMPLE_CONNECTIVITY_RECEIPT_20261204.md`.

## Connectivity can change when observations become finite

There is a small explicit example. In the biased shallow width-two model, the two neuron orderings of \(\sigma(x)+\sigma(-x)=|x|\) belong to different connected components of the global function fiber. A global representation needs both incoming slopes nonzero; exchanging their signs would cross a forbidden zero slope.

On the dataset \(S=\{-1,1\}\), both labels are 1. The path
\[
G_t(x)=\sigma(tx)+\sigma(-tx)+1-|t|
=|t|\,|x|+1-|t|,\qquad -1\le t\le1,
\]
joins those parameter orderings and fits the dataset throughout. At its midpoint it realizes the constant function 1. Finite observations therefore connect solutions that cannot be connected while preserving the full function. This is checked upstream in `AbsFunctionFiberDisconnected.lean` for the affine-output model. Related function-fiber examples appear in [Grigsby et al.](https://arxiv.org/abs/2209.04036).

Constant-label empirical fibers are particularly simple: they are contractible. Scale the output weights to zero while moving the output bias to the common label, then move the hidden parameters freely. The same argument contracts a constant-function fiber. Both statements are checked in `ConstantLabelFiber.lean`.

A four-point MAX4 example now shows that **adding correct gradients can create disconnection**. Take \(S=\{e_1,e_2,e_3,e_4\}\). Every target value is one, so its value-only `(4,2)` fiber is contractible. Require also \(\nabla F(e_i)=e_i\). Every genuine input gradient lies in the span of the first-hidden-layer weight rows, even when internal gates are at ties. The four basis gradients therefore force the square matrix \(W_1\) to be invertible. Its determinant cannot change sign along a path in the value-plus-gradient fiber. A sufficiently low threshold gives a member, and swapping two first-hidden neurons gives another with the opposite determinant sign while preserving the whole function. The gradient fiber consequently has at least two connected components. This is checked upstream in `Max42FourJetFiberDisconnected.lean` (source SHA `eb737b4763dbb273498fb96ff6a08ad92e43fb78f4d6dd1e790423afb73dc20d`). The exact count is open; this determinant argument concerns labelled parameters and does not establish a disconnected permutation quotient.

General nonconstant fibers need not have this topology. [Nguyen's connectivity theorem](https://proceedings.mlr.press/v97/nguyen19a.html) gives connected ReLU loss sublevel sets under substantial width assumptions; its ReLU theorem requires every hidden layer to have width at least twice the number of samples. It does not settle minimal MAX4 architectures. Permuting neurons alone also does not prove disconnection: one must rule out paths through degenerate representations.

For MAX4, we have a different strong statement: for every finite \(S\), the `(6,3)` sample-germ path component containing the canonical global MAX4 network contains a network of every prescribed Gaussian MSE \(R\ge0\). Every path member agrees with MAX4 near every sample. This is checked in `Max63SampleComponentAllGaussianRisks.lean`; it neither proves that the whole empirical fiber is connected nor simultaneously fixes a query output and gradient.

## Which notion of size is useful?

Parameter cardinality is usually uninformative: symmetry already creates continua. Ambient Lebesgue volume is also misleading. For a nonempty dataset, the empirical fiber lies in the graph fixing the output bias from one observation, so it has zero \(P\)-dimensional volume. Different fibers can all have zero ambient volume while having very different intrinsic dimensions and topology.

Useful quantities include local and global dimension, connected-component count, the dimension left after functional equivalence, and the range of meaningful observables such as \(F_\theta(z)\), \(\nabla F_\theta(z)\), or population loss. A distribution over trained parameters would be needed to turn any of these geometric facts into a probability that training selects a bad solution.

## Adding gradient observations

For prescribed gradients \(g_i\in\mathbb R^4\), distinguish
\[
\mathcal E^0_{S,y}=\{\theta:F_\theta(x_i)=y_i\},\qquad
\mathcal E^1_{S,y,g}=\{\theta:F_\theta(x_i)=y_i,\ F_\theta\text{ differentiable at }x_i,
\ \nabla F_\theta(x_i)=g_i\}.
\]
The second is a subset of the first. Requiring a value and gradient at an additional query \(z\) takes a further subset of either one. These are constraints on the classical derivative, not a software convention for a ReLU at zero.

Every such constraint depends only on the realized function. Therefore it keeps or removes an entire function fiber at once: two parameterizations of the same function have identical values and genuine derivatives. Gradient supervision selects which functions remain compatible with the observations; it cannot distinguish parameterizations within one function fiber. This invariance and the union-of-function-fibers description are checked upstream in `FunctionFiberSaturation.lean`.

On a fixed strict activation region of parameter space, combine the values and gradients into the observation map \(J_S\). It has \(5k\) scalar outputs. At a point where its rank is locally constant, the local dimension of its fiber is \(P-\operatorname{rank}DJ_S\). Gradient observations add at most \(4k\) independent differential constraints; they need not add that many. Positive neuron rescalings still preserve every observation because they preserve the entire function.

For MAX4, two different questions must be separated. At a unique winner, the correct gradient is the corresponding \(e_i\). At a top tie, MAX4 has no classical gradient; specifying one there asks for a differentiable interpolant with a different local behavior. Arbitrary gradient labels at the samples may also be incompatible with a chosen small architecture.

Correct sampled gradients do not remove our counterexample. Taking the `(4,2)` threshold strictly below all sampled carrier coordinates makes the network equal MAX4 on a neighborhood of every sample. Every unique-winner sample therefore has the correct gradient throughout this threshold family and under all six rescaling symmetries. The off-sample function still changes with the threshold.

For finite ReLU networks, a true value and gradient determine the entire local affine germ: differentiability forces the function to be exactly affine on some neighborhood. The generic finite-CPWL statement is checked upstream in `FiniteCPWLDifferentiableGerm.lean`; `Max4UniqueWinnerJetGermConsumer.lean` checks the network bridge and exact equality of the correct-gradient and sample-germ fibers. Thus at a unique-winner MAX4 sample, correct value and gradient are equivalent to agreement with MAX4 on some neighborhood of that point. The neighborhood is not prescribed in advance and may shrink as the network changes.

Likewise, the checked `(6,3)` construction preserves the full MAX4 germ near every training input while prescribing an off-sample value and gradient when the query has at most two maximizers and the requested output differs from MAX4. Consequently, imposing correct gradients at every unique-winner training sample leaves that off-sample freedom intact. The size of the preserved neighborhoods may depend on the constructed network; this is not agreement on a fixed neighborhood chosen in advance.

A stronger upstream theorem, `FixedJetCarrierExactGaussianRisksPermutation.lean`, keeps that query value and gradient fixed while attaining **every prescribed Gaussian mean squared error \(R>0\)**. For every arbitrary finite sample, the network preserves the complete MAX4 germ near each sampled input. Thus all correct gradients at unique-winner training inputs coexist with a prescribed query value, a prescribed query gradient, and any positive population error. The query still must have at most two maximizing coordinates, and its prescribed output must differ from MAX4. Zero risk is impossible under that wrong-output condition. The proof chooses a sufficiently small-risk interpolant, follows a continuous fixed-query-jet family with unbounded risk, and applies the intermediate value theorem. The subsequent checked theorem `FixedJetComponentGaussianRiskRange.lean` strengthens this: **one single path component** of the full sample-germ and fixed-query-jet fiber has Gaussian-risk range exactly \((0,\infty)\). Its source SHA is `80e4fdb46113b1bc244b710e5510c451fb531ae989aec17cb14ba0da612b49b8`; the dependency-aware VCA-CPU replay records only the standard axioms.

The completed query-value-and-gradient theorem is broader than this Gaussian component theorem. `NonlinearRouterDirectUniversal.lean` proves that every omitted query, with any number of maximizing coordinates, permits every output \(o\) and every gradient \(g\) in `(6,3)`, while preserving the full MAX4 germ at every unique-winner training input. The sample itself is arbitrary and may contain ties. Thus, inside the fiber fixing sample values and correct unique-winner sample gradients, the map taking a network differentiable at \(z\) to \((F(z),\nabla F(z))\) has image all of \(\mathbb R\times\mathbb R^4\). This is a statement about attainable observations, not a classification of the parameter fiber.

In particular, even the slice \(F(z)=\operatorname{MAX}_4(z)\) contains every query gradient. The [carrier-router proof](PROOFS.md) closes this slice at unique-max queries and preserves MAX4 near every sample, including tied samples. At tied queries, the [capped-ramp construction](TIED_QUERY_CONSTRUCTION.md) preserves neighborhoods of unique-winner samples and fits tied samples in value. Preserving every tied sample germ in that latter case remains a separate question.

A separate checked upstream theorem, `UniversalOfftargetGaussianEscape63.lean`, removes the query tie restriction for **unbounded** Gaussian risk while keeping the wrong query output and its gradient fixed. It fits every sample value, but its exported theorem does not impose sample gradients. Combining those guarantees and prescribing an exact risk are optional extensions, not ingredients of the main interpolation proof. In particular, the unrestricted exact-risk assembly theorem is still conditional and is not an unconditional result.

Adding genuine derivative constraints also changes a basic topological property. Value fibers are closed, but value-and-gradient fibers need not be. Consider the fixed-architecture family
\[
f_t(x)=\sigma(x-t),\qquad t>0.
\]
Every member has value zero and derivative zero at the sampled input zero. Its parameters converge as \(t\downarrow0\), but the limit \(f_0=\sigma\) is not differentiable there. This is checked upstream in `NonclosedTrueJetFiber.lean`, using a biased `(1,1)` two-hidden-layer realization. The same phenomenon is possible with one hidden layer. The example concerns the true derivative of the realized function, independently of any automatic-differentiation convention at a kink.

The fixed finite value-and-gradient fiber is still semialgebraic by the usual Tarski–Seidenberg argument: derivative existence and its prescribed value can be expressed by a first-order remainder condition over the reals. Consequently it has finitely many connected components. This standard consequence is not yet a Lean theorem in the package. Shrinking a fiber by gradient constraints can remove or split connected components; it cannot connect points that were in different components of the original fiber.

Correct target gradients and independently assigned gradients are different interpolation problems. The upstream `SimultaneousSampleJets.lean` gives arbitrary values and arbitrary gradients at any \(k\) distinct inputs using widths \((2k,k)\). Those widths grow with the sample. In contrast, `ZeroSampleJetObstruction.lean` gives explicit MAX4-labelled samples for which prescribing zero gradients is impossible at fixed widths: nine inputs obstruct `(4,2)`, and fifteen obstruct `(6,3)`. These are checked sufficient sample counts for a counterexample, not optimal counts.

The obstruction is an elementary count along the line
\[
x(t)=(t,t-1,t-2,t-3),\qquad t=0,\ldots,k-1.
\]
The target values are \(t\). Zero gradients force a locally flat interval at each sampled input; two consecutive distinct heights therefore need at least two breakpoints between them. A two-hidden-layer network has at most \((h_1+1)(h_2+1)\) affine pieces on a line. Hence these particular prescribed jets require
\[
2k-1\le (h_1+1)(h_2+1).
\]
Thus finite MAX4 values are always feasible at `(4,2)`, and correct unique-winner gradients are also always feasible there, while arbitrary gradient labels can make the fiber empty.

## Moving or adding the samples

For \(S\subseteq T\), one has \(\mathcal E_{T,f}\subseteq\mathcal E_{S,f}\). Adding observations cannot merge two components of the old fiber: every connected subset of the new fiber is still connected in the old one. It can split a surviving component or remove components. Set inclusion therefore does not imply a monotone component count.

Even for `(4,2)`, the number of observations alone is insufficient to describe the fiber. One observation gives \(\mathbb R^{32}\). Any finite sample lying on one MAX4 level set has common labels, so its fiber is contractible, however many distinct points it contains.

A new upstream Lean theorem, `Max42EmpiricalDisconnected.lean`, supplies the other side: one finite MAX4 sample has **at least two connected components** in its `(4,2)` parameter fiber. That sample forces the square first-hidden-layer matrix \(W_1\) to be invertible in every fitting network. Its determinant therefore cannot change sign along a connected subset of the fiber. Swapping two first-hidden neurons preserves every output and reverses the determinant, producing points on both sides. The positive-determinant sector is both open and closed relative to the fiber.

This is a statement about labelled physical parameters. The two sides are exchanged by a neuron permutation, so the argument does not establish disconnection after quotienting those permutations. It also does not determine the exact number of components. The current finite witness is large, and the smallest sample producing disconnection remains open.

The same witness already consists entirely of unique-winner MAX4 inputs. The upstream theorem `Max42CorrectGradientFiberDisconnected.lean` proves that its fiber remains nonempty and has at least two connected components after imposing every correct classical training gradient. A sufficiently low threshold gives a member; relabelling two first-hidden neurons preserves its whole function and all derivatives while reversing the determinant. Thus both the value-only and value-plus-gradient fibers exhibit this raw-parameter disconnection. The source SHA is `a0a817aa54267faa18e0a624ad788d70488bf32997f8e86da56520b6e061fa2e`.

There is a useful general control on design dependence. For a fixed architecture and fixed \(k\), the joint set of parameters and MAX-labelled input tuples satisfying the observations is semialgebraic. Hardt's triviality theorem partitions the input-design space into finitely many semialgebraic pieces over each of which the parameter fibers are semialgebraically homeomorphic. Thus only finitely many topological types occur at fixed \(k\); the theorem does not tell us their component counts or supply the partition for `(4,2)`. This is a consequence of standard real algebraic geometry, not a completed Lean classification here. See [Hardt triviality, Theorem 2.25](https://people.orie.cornell.edu/aslewis/publications/13-semi.pdf).

## What norm constraints change

Unrestricted query freedom requires unrestricted resources. If every weight entry of a `(6,3)` network has absolute value at most \(R\), its input Lipschitz constant in the sup norm is at most \(72R^3\), and its genuine gradient has ℓ¹ norm at most \(72R^3\). For a nonempty MAX4 training set,
\[
|F(z)-\mathrm{MAX}_4(z)|\le (72R^3+1)\operatorname{dist}_\infty(z,S).
\]
These upstream Lean bounds are in `BudgetLipschitz.lean`. Biases may be unrestricted for the inequalities; compactness of the parameter set requires controlling them too. With a fixed budget and a fixed bounded input region, a sufficiently fine finite exam controls uniform approximation on that region (`FiniteExamCertification.lean`).

Minimum norm is a different question: it selects among fitters. A checked example now shows that it can select only globally wrong functions even at `(6,3)`. There are five fixed integer inputs affinely spanning \(\mathbb R^4\), with all four coordinate winners represented and labels \(1,2,3,4,5\), for which an exact sample interpolant has total squared parameter norm \(41/36\). Every globally correct MAX4 network has total squared norm at least \(3\). The empirical minimum exists, so **every** minimum-norm interpolant is globally wrong. Their standard-Gaussian MSE also has one uniform strictly positive lower bound. More concretely, every minimizer has absolute error greater than \(3/8\) at zero or at the first coordinate vector; neither belongs to the sample. This counts every weight and bias, including the output bias. It does not claim uniqueness or describe SGD. The upstream theorems are `FixedIntegerRichMinimum63.lean`, `FixedIntegerRichGaussianFloor63.lean`, and `FixedIntegerRichTwoQuery63.lean`.

Coverage supplies an important counterpoint. Let finite samples \(S_n\) increase with \(n\), and suppose their union is dense in \(\mathbb R^4\). Then **every sequence of minimum-energy interpolants has Gaussian MSE tending to zero**. A globally correct `(6,3)` network bounds their energies uniformly. Compactness supplies convergent subsequences, and the increasingly dense observations force every such limit to be globally correct. Parameter convergence or uniqueness is unnecessary. This is checked upstream in `NestedFiniteGaussianConsistency.lean`; no convergence rate is asserted. The finite counterexample therefore shows that this specified norm preference can select the wrong extension of carefully chosen observations. It does not show failure under every sample design, or establish a failure probability for independently Gaussian training inputs.

Bad generalization of minimum-norm interpolation has precedents, including [Joshi, Vardi and Srebro's noisy univariate result](https://arxiv.org/abs/2307.15396). The example here concerns exact noiseless MAX4 labels, a fixed small architecture that can represent the target, and a specified raw parameter norm.

## Fifteen questions worth pursuing

These are research questions, not claims of new theorems or of novelty. The original single-query arbitrary-value-and-gradient question is now settled at `(6,3)`; these ask what further structure surrounds that freedom.

1. **Can every starting interpolant reach every local behavior?** Here correctness means agreement with MAX4 on the finite sample. For each fixed omitted query, one `(6,3)` empirical-fiber component contains an embedded family realizing every value and gradient there. Does every component have this freedom, or is the whole empirical fiber path connected? The arbitrary-start statement is checked for at most three observations and for common-label datasets; larger multilevel datasets remain open. Preserving sample gradients along the connecting path is a stronger question. A separate quantifier asks whether one such component works simultaneously for every omitted query location.
2. **Does gradient supervision create disconnection beyond neuron naming?** In the four-point `(4,2)` example, does disconnection survive after identifying neuron permutations and positive rescalings?
3. **Are there exactly two components, or hidden subdivisions?** Is each determinant-sign sector of that four-point value-and-correct-gradient fiber path connected?
4. **Can a fiber have a hole?** Find a loop that cannot contract while preserving the observations, ideally one that survives the usual network symmetries.
5. **Can every interpolant reach a globally correct network?** At `(6,3)`, does every empirical-fiber component contain a global MAX4 representation, or are some components trapped among incorrect functions?
6. **What happens when a training point crosses a tie plane?** Identify a small moving dataset for which the fiber changes topology, and locate the precise change.
7. **How many independent rabbits fit in one box?** At fixed widths, how many omitted points can simultaneously have arbitrary outputs and gradients while every MAX4 training value remains fixed?
8. **How much freedom changes the function?** What is the largest dimension of an embedded family in one empirical fiber whose members all realize distinct functions? The all-query construction supplies five at `(6,3)` for every finite dataset and each fixed omitted query.
9. **Where does the missing function live at infinity?** Can a useful compactification of the `(4,2)` threshold family represent its MAX4 limit without confusing it with a finite network parameter?
10. **What does a norm budget buy?** Under an explicit parameter-norm bound, what sharp limits remain on off-sample outputs, gradients, and Gaussian error?
11. **What if the training neighborhoods cannot shrink?** Require agreement with MAX4 on balls of a fixed radius around the samples, with the query outside their union. Which arbitrary-query constructions survive?
12. **What exam forces global honesty?** Can a finite collection of entire lines, planes, or unbounded regions identify MAX4 within a fixed architecture even though finite point samples do not?
13. **Can catastrophic error occupy almost no probability mass?** With training values and correct gradients fixed, can arbitrarily large Gaussian MSE be confined to a set of arbitrarily small Gaussian probability at `(6,3)`?
14. **What does a fixed-risk slice look like?** Inside a fixed value-and-gradient fiber, how do connected components change when Gaussian MSE is constrained to one prescribed positive value?
15. **Does a preference for simple parameters select the right function?** Minimum raw norm now has a checked five-point example where every minimizer is globally incorrect. Are their realized functions unique, how large is their Gaussian error, and which conditions on richer samples instead force good generalization?

For a short article, questions 1, 7, 10, and 13 are the clearest continuation: continuous access to every local behavior, several independent query points, a resource budget, and the difference between error magnitude and probability mass. The component-count questions fit better in a technical appendix until we can separate functional ambiguity from neuron relabelling.
