# Fibers and the scope of the article

Fix a width pair and let θ denote all weights and biases in the [network model](../Max4/Basic.lean). The function fiber of `f` consists of all θ with `Network.eval θ = f`. For a finite sample S, the empirical fiber consists of all θ satisfying `Network.eval θ s = max4 s` for every s in S. It is the union of the function fibers of all compatible functions.

The article's [hidden-patch theorem](../Max4/HiddenPatch.lean), `Max4.exists_hidden_patch`, says that at widths `(6,3)` this empirical fiber realizes every value and gradient at every fixed omitted query. It even preserves the MAX4 germ at every unique-winner sample. These are statements about attainable functions and observations. They neither classify the fiber nor prove it connected.

The [threshold construction](../Max4/Threshold.lean) gives a member of every finite `(4,2)` empirical fiber. The [global width theorem](../Max4/Global.lean) says that no member computes MAX4 everywhere. The [Gaussian theorems](../Max4/Gaussian.lean) show that the infimum of population error is nevertheless zero, and that approaching it requires leaving every bounded parameter set.

Connectivity, dimension, singularities and the behavior of training remain separate questions. This package contains only the proofs used in the article. The broader research catalog formerly in this document is preserved in git history; it is not part of this package's formalized claims.
