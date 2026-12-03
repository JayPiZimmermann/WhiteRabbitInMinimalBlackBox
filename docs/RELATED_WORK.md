# Credit and framing

## Approximation and exact representation

[Safran, Reichman and Valiant, *How Many Neurons Does it Take to Approximate the Maximum?*](https://arxiv.org/abs/2307.09212v2) (2023), Theorem 3.3, establishes arbitrarily small mean squared error at fixed two-hidden-layer architecture under their distributional assumptions, which include standard Gaussian input. Their construction increases slope weights. Counting the shared neurons in Definition 3.6 gives widths `(20,8)` for four inputs. This is the appropriate precedent for fixed-size approximation through unbounded parameters.

Our threshold family uses `(4,2)`, moves a bias, and equals MAX4 whenever the second and fourth coordinates exceed the threshold. This region eventually contains every prescribed finite sample, including ties. Coupled with the global lower bound, it yields a further distinction: no member of the entire `(4,2)` architecture class attains zero Gaussian error. The wider `(20,8)` class can represent MAX4 globally, so its approximation theorem does not establish that class-level nonattainment conclusion.

[Safran, *A Depth Hierarchy for Computing the Maximum in ReLU Networks via Extremal Graph Theory*](https://proceedings.mlr.press/v336/safran26a.html) (2026) studies exact computation and gives asymptotic depth-dependent width lower bounds. Its stated dimension range does not establish our four-input `(6,3)` minimum. The comparison is useful context, not a substitute for the low-dimensional proof.

These are statements about what the cited papers establish. This audit does not establish novelty of the shifted `(4,2)` construction, which uses elementary pairwise maximum identities.

## Close LessWrong precedents

- [Wen-Xuan-Wang, *Can your XAI method recover a simple decision rule?*](https://www.lesswrong.com/posts/zu45evHpqajGrJ6aL/can-your-xai-method-recover-a-simple-decision-rule) (2026) is the closest short-exercise precedent: pointwise attributions do not identify a global rule in an unrestricted black-box setting. Our construction imposes a particular fixed architecture, globally minimal for MAX4, and prescribes both an unseen value and derivative in the stated query regime.
- [unruly abstractions, *How Far Can Observation Take Us?*](https://www.lesswrong.com/posts/hTihdk5Hqmo8LjJDa/how-far-can-observation-take-us) (2026) compares observationally indistinguishable explanations using small MLPs. Its objects are proxy subcircuits of a fixed model; ours are different whole networks satisfying the same finite observations.
- [evhub, *Learning the prior and generalization*](https://www.lesswrong.com/posts/YhQr36yGkhe6x8Fyn) (2020) supplies the broader inductive-bias framing: training fit alone does not determine behavior elsewhere. Our theorem makes a restricted version concrete without treating all hypothesis classes as interchangeable.
- [Belrose and Pope, *Counting arguments provide no evidence for AI doom*](https://www.lesswrong.com/posts/YsFZF3K9tuzbfrLxo/counting-arguments-provide-no-evidence-for-ai-doom) (2024) explains why the existence or abundance of bad interpolants does not determine what training selects. We use this methodological point, without requiring the essay's wider conclusions.

The article fits this discussion as a small exact counterexample with an unusually tight architecture constraint. Its message is that finite MAX4 observations leave substantial freedom even in a globally minimal architecture. The input gradient remains the true sensitivity of whichever network is selected. Neither this theorem nor its unbounded-loss variant predicts the behavior of SGD.

No claim of mathematical novelty or absence of closer prior art follows from this bounded literature search.
