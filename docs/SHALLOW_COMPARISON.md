# A four-kink obstruction in the minimal shallow MAX2 network

One hidden layer can interpolate arbitrary finite values and gradients when its width is allowed to grow. The more relevant comparison fixes the globally minimal architecture for the target.

For MAX2, that shallow width is three, with biases allowed and no input-to-output skip. Universal off-sample value-and-gradient freedom fails already on four samples.

Consider the line
\[
x(t)=(t,t-10),\qquad
S=\{x(-2),x(-1),x(1),x(2)\},\qquad z=x(0).
\]
The target along the whole line is simply \(\mathrm{MAX}_2(x(t))=t\). Ask a fitting network \(H\) for
\[
H(z)=1,\qquad \nabla H(z)=(1,0).
\]
Set \(r(t)=H(x(t))-t\). Sample fit gives
\[
r(-2)=r(-1)=r(1)=r(2)=0,
\]
while the requested query value and gradient give \(r(0)=1\) and \(r'(0)=0\).

A finite piecewise-linear function differentiable at zero with derivative zero is constant near zero. Thus \(r\) has a central plateau at height one. Connecting two zero observations on the left to that plateau needs at least two kink locations: one affine piece cannot both pass through the two zeros and connect continuously to a different constant piece. The right side needs two more.

But restricting a width-three shallow ReLU network to a line supplies at most three kink locations. Subtracting the affine function \(t\) adds none. Four required kinks contradict three available ones.

This argument is Lean-checked upstream as `shallow_widthThree_universal_joint_jet_counterexample` in `ShallowMax2Obstruction.lean`, with only `propext`, `Classical.choice`, and `Quot.sound` (VCA-CPU replay, source SHA `b7769a52452e5993324d238f116a0a48836aca873e86979612bd6fb49dda5f61`). The source is not yet included in this standalone package's exported claims.

The conclusion is specific: the globally minimal shallow MAX2 architecture lacks universal *joint* value-and-gradient freedom. It does not settle arbitrary value-only interpolation at every prescribed query, and it is not a theorem about every shallow target. For MAX4 there is a stronger separate obstruction: no fixed shallow width can even fit every finite MAX4-labelled sample. Its proof is less elementary; the four-kink example is the cleaner exercise for the article.
