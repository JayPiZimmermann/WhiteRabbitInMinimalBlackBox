# MAX4 finite-data jets

Companion to **A white rabbit in a minimal black box**: a short article and a separate Lean project about the gap between exact global representation and exact finite-data interpolation.

The article draft is [docs/ARTICLE.md](docs/ARTICLE.md). The [proof appendix](docs/PROOFS.md), [global minimality proof](docs/MINIMALITY_APPENDIX.md), [finite-width proof](docs/FINITE_MINIMALITY_APPENDIX.md), and [related-work comparison](docs/RELATED_WORK.md) provide the details. The declaration map is `docs/MINIMALITY_PROOF_MAP.txt`.

The [fiber guide](docs/FIBERS.md) distinguishes parameter redundancy from off-sample functional freedom and records the relevant literature. The [geometric guide](docs/GEOMETRY.md) explains hidden affine regions, capped ramps, and the zonotope interpretation of the two hidden layers; the [shallow comparison](docs/SHALLOW_COMPARISON.md) gives a four-kink obstruction at minimal shallow MAX2 width. The [figure gallery](figures/README.md) contains seven article drafts with vector exports and reproducible sources. These guides explicitly identify newer upstream results not yet exported by this standalone package.

The model has real weights and biases, two hidden ReLU layers, a scalar affine output, and no skip connections. A gradient is a classical Fréchet derivative, including at a query where MAX4 itself may be nondifferentiable.

The standalone Lean package checks the following results:

- No one-hidden-layer ReLU network computes MAX4 globally, even with an affine skip.
- For biased shallow MAX2 networks without a skip, fitting every finite MAX2 sample requires exactly width two; representing MAX2 globally requires exactly width three.
- Global MAX4 representation at two hidden layers is possible exactly at widths `h1 ≥ 6`, `h2 ≥ 3`.
- Fitting every finite MAX4-labelled dataset is possible exactly at widths `h1 ≥ 4`, `h2 ≥ 2`. The network may depend on the dataset. This does not mean arbitrary labels can be fitted.
- At `(6,3)`, every finite MAX4-labelled dataset and every unseen query admit any prescribed output.
- At `(6,3)`, every omitted query admits every output different from MAX4 and every input gradient, with no tie assumption on the query. In fact, the network equals the prescribed affine function on a neighborhood of the query. The same network equals MAX4 near every unique-winner training input and has its correct basis-vector gradient there. The sample itself is arbitrary and may contain ties. The [symmetric capped-ramp construction](docs/TIED_QUERY_CONSTRUCTION.md) handles tied queries.
- Arbitrary input gradient alone is therefore possible at every omitted query, with the same correct unique-winner training gradients; the construction may choose output `MAX4(query)+1`.
- At `(6,3)`, every omitted query admits every output with zero gradient, including the correct MAX4 output. The same network preserves MAX4 near every unique-winner training input. At a unique-max query, the correct output also admits half the true winning-coordinate gradient; these unique-query constructions preserve MAX4 near every sample, ties included.
- When the query has at most two maximizing coordinates and the requested output differs from MAX4, the joint construction can equal MAX4 on a neighborhood of every training input; unique-max training gradients remain the winning coordinate vector. It is connected to a globally correct MAX4 network by a continuous raw-parameter path preserving these sample germs. This establishes one such path, not connectedness of the entire fiber.
- At `(6,4)`, every unseen query admits every output and gradient, including the correct output at a unique maximum. The network equals the requested affine function near the query and MAX4 near every unique-winner training point. A two-threshold proof gives this directly; the unrestricted value-gradient bound was already implied by earlier constructions. The older `(7,5)` interface remains available.
- Under standard Gaussian input, zero mean squared error is equivalent to global MAX4 equality, so it has the same `(6,3)` width frontier.
- Every finite MAX4 sample has a `(4,2)` exact interpolant with arbitrarily small, strictly positive Gaussian mean squared error.
- The entire `(4,2)` exact finite-sample fiber has Gaussian mean squared error infimum zero and no zero-risk member.
- Exact finite interpolation with arbitrarily small population mean squared error holds under every probability law with finite coordinate second moments, including laws with mass on coordinate ties. Strict positivity is not asserted for those general laws.
- At `(6,3)`, every prescribed positive standard-Gaussian mean squared error is attainable while fixing both the query output and gradient and preserving every sample germ. The query has at most two maximizing coordinates and its prescribed output differs from MAX4.
- The fiber-geometry interface checks finite empirical semialgebraicity, a seven-parameter `(4,2)` threshold/rescaling embedding, contractibility for constant labels, the one-observation fiber homeomorphism, and explicit distinctions between function-fiber and empirical-fiber connectivity. It also checks every Gaussian risk in one `(6,3)` sample-germ path component, without fixing a query value and gradient.
- At every omitted tied query, the `(6,3)` empirical fiber contains an embedded copy of `R^4 × R` whose coordinates independently prescribe the query gradient and output. Every member preserves MAX4 near unique-winner samples, and distinct coordinates realize distinct functions. This does not classify the full fiber.
- Genuine value-and-input-gradient fibers need not be closed, as shown by a fixed `(1,1)` two-hidden-layer family converging to a nondifferentiable limit.

Newer upstream checks, documented in the fiber guide, show sample-dependent disconnection at `(4,2)`, persistence of the threshold chart under correct sampled gradients, and explicit obstructions to independently prescribed training gradients at fixed widths. They also give unbounded Gaussian MSE while fixing all sample values and an arbitrary wrong query output and gradient, with no query tie restriction. These newer sources are not yet vendored into this package; the latter risk theorem does not export training-gradient constraints. Exact prescribed risk is an optional refinement, separate from the main interpolation proof.

The remaining single-query `(6,3)` joint-jet case is a unique maximum with the correct requested output and an arbitrary gradient. Arbitrary output at every preassigned unseen query within `(4,2)` is also open. Global `(6,3)` minimality refers to MAX4 representation at the minimum hidden depth, not to the minimum architecture of each interpolant's own realized function. Finite `(4,2)` minimality refers to fitting every finite MAX4 restriction.

**Package status:** independent build and exact type/axiom verification passed on VCA-CPU, allocation `49584755`. All exported declarations use only `propext`, `Classical.choice`, and `Quot.sound`. `Verification/BUILD.txt`, `Verification/CLAIMS.txt`, and `Verification/SOURCE_SHA256SUMS` record the commands, claims, and source identity. `PROVENANCE.md` records the extraction and dependency versions.

The main interpolation proof uses an affine hat at a unique-max query and two capped ramps at a tied query. A signed transmitter supplies the correct-output zero and half-gradient cases. Correct training gradients follow from local equality with MAX4. A separate pair-dominance construction handles the stronger preservation of all sample germs for queries with at most two maximizers. The package excludes the unrelated caterpillar and finite-valued logic developments.

All verification runs on allocated VCA-CPU compute nodes. GitHub Actions must remain disabled; this repository contains no Actions workflow. No public release or LessWrong publication has been made.
