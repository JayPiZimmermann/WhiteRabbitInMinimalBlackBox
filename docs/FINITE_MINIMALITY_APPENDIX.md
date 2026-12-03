# Appendix: The exact finite-data width frontier

Let
\[
M(x)=\max(x_1,x_2,x_3,x_4),\qquad \sigma(t)=\max(0,t).
\]
A network has two fully connected ReLU hidden layers, of widths \((a,b)\),
followed by an affine scalar output. Arbitrary real weights and biases are
allowed, with no skip connections.

Say that \(M\) is *finitely compressible* at \((a,b)\) when
\[
  \forall S\subset\mathbb R^4\text{ finite},\quad
  \exists F_S\text{ of widths }(a,b),\quad
  F_S(x)=M(x)\quad(x\in S).
\]
The network may depend on the sample. The exact classification is
\[
  M\text{ is finitely compressible at }(a,b)
  \quad\Longleftrightarrow\quad a\ge4\text{ and }b\ge2.
\]
Thus \((4,2)\) is the coordinatewise smallest finite-data architecture. This
is a different boundary from global exact representation, whose smallest
two-hidden-layer widths are \((6,3)\).

## Why four by two is enough

For a finite sample \(S\), choose \(L\) below the second and fourth
coordinates of every sampled point. The first hidden layer computes
\[
u_1=\sigma(x_1-x_2),\quad u_2=\sigma(x_2-L),\quad
u_3=\sigma(x_3-x_4),\quad u_4=\sigma(x_4-L).
\]
Put \(A=u_1+u_2\) and \(B=u_3+u_4\); these are weighted sums, not additional
neurons. The second hidden layer and output compute
\[
F_L(x)=\sigma(A-B)+\sigma(B)+L.
\]
On the sampled points,
\[
A=\max(x_1,x_2)-L,\qquad B=\max(x_3,x_4)-L\ge0,
\]
and hence
\[
F_L(x)=\max(A,B)+L=M(x).
\]
The biases are doing essential finite-data work: the threshold \(L\) may move
when the dataset changes. On the diagonal \(x=(t,t,t,t)\) with \(t<L\), the
same network returns \(L\), not \(t\). It is therefore a finite compressor,
not a hidden global representation.

Adding neurons with zero outgoing weights proves the same statement for all
\(a\ge4\), \(b\ge2\).

## Why the first hidden layer needs four neurons

Fix candidate widths \((a,b)\). There is a finite sample, depending on these
widths, that forces the first-hidden-layer weight rows to span
\(\mathbb R^4\).

A two-hidden-layer network has only finitely many joint activation patterns.
Let \(P\) be their set and put \(K=4|P|+1\). For each coordinate \(i\), sample
\(K\) distinct parameters \(t\in[0,1]\) on the curve
\[
p_i(t)=e_i+\frac12(t,t^2,t^3,t^4).
\]
Coordinate \(i\) is a maximizer at every one of these points, so
\(M(p_i(t))=p_i(t)_i\).

Suppose one network fits the resulting finite sample. For a fixed \(i\), the
pigeonhole principle gives more than four sampled parameters with the same
joint activation pattern. On a fixed pattern the network is affine,
\[
x\longmapsto c\cdot x+d,
\]
and its gradient \(c\) lies in the span of the first-hidden-layer weight
rows. Exact fitting gives
\[
c\cdot p_i(t)+d-p_i(t)_i=0
\]
at more than four distinct values of \(t\). The left side is a polynomial of
degree at most four, so it vanishes identically. Comparing the coefficients
of \(t,t^2,t^3,t^4\) gives \(c=e_i\). Doing this for all four winner cones
puts \(e_1,e_2,e_3,e_4\) in the first-row span. Therefore that span has
dimension four and \(a\ge4\).

Notice the quantifiers. This produces, for each fixed pair \((a,b)\), a
finite obstruction to \(a<4\). It does not claim that one finite sample works
simultaneously against every possible width.

## One neuron in the second hidden layer can be opened

The second lower bound must rule out \((a,1)\) for *every* finite \(a\), not
just \((4,1)\). The useful reduction is exact: MAX with a one-neuron second
hidden layer is finitely compressible precisely when it is finitely
compressible by a one-hidden-layer network of the same first width.

The nontrivial direction uses two diagonal copies of the requested sample.
Given finite \(S\), choose \(t\) outside
\[
\{M(x)-M(y):x,y\in S\}.
\]
Then the MAX labels on \(S\) and on
\(S+t\mathbf 1\) are disjoint, because
\(M(y+t\mathbf 1)=M(y)+t\). Fit their union with a network of widths
\((a,1)\).

Such a network has the form
\[
F(x)=d\,\sigma(R(x))+c,
\]
where \(R\) is an affine combination of the \(a\) first-hidden-layer ReLU
outputs. At every input where \(F(x)\ne c\), the unique second-hidden-layer
ReLU is active. There the same value is produced by the shallow network
\[
F^{\mathrm{open}}(x)=dR(x)+c,
\]
which still has first-hidden width \(a\).

The number \(c\) can occur among the target labels of at most one diagonal
copy, since the two label sets are disjoint. Consequently the unique outer
ReLU can be opened on every point of the other copy. If that is the original
copy, we already have a shallow fit of \(S\). If it is the translated copy,
pull the shallow network back by \(x\mapsto x+t\mathbf1\) and subtract \(t\)
at the output. This merely changes biases and again gives a shallow width-
\(a\) fit of \(S\).

The reverse implication is easier: on a finite sample, place an additional
outer ReLU threshold below all requested labels, so it stays active there.
Thus finite compression at \((a,1)\) really is equivalent to shallow finite
compression at width \(a\).

## The shallow finite obstruction

Here is the one proof-heavy lemma used by the second-width argument.

**Fixed-width shallow obstruction.** For every finite \(a\), there is a
finite MAX3-labelled sample that no biased one-hidden-layer ReLU network of
width \(a\) fits exactly.

This lemma is formally proved by a compactification argument; the following
paragraph records its structure, not an elementary substitute for the
proof. If every finite restriction were fitted, choose a fitting width-
\(a\) network for each finite set. Normalize its finitely many incoming
affine gate forms to a compact sphere and pass to a convergent filter
refinement. A generic finite frame avoids the limiting central gate walls.
At two sufficiently small radii, all gates have a common stable regime on
that frame. Subtracting the two odd secants cancels hidden biases and forces
the odd data of MAX3 on the frame to come from one linear form. The frame is
chosen so that the odd part of MAX3 violates precisely this additivity,
giving the contradiction. Compactness, the generic-frame construction, and
the two-scale regime stabilization are separate checked lemmas in the Lean
chain.

The MAX3 obstruction lifts to MAX4 without changing the shallow width.
Given its finite sample \(T\subset\mathbb R^3\), choose \(L\) below every
MAX3 label and embed
\[
(x_1,x_2,x_3)\longmapsto(x_1,x_2,x_3,L).
\]
MAX4 equals MAX3 on the embedded sample. Conversely, restricting a shallow
four-input network to this affine slice gives a shallow three-input network
of the same width: the fourth-coordinate term is constant and is absorbed
into each hidden bias. A shallow MAX4 fit would therefore contradict the
MAX3 lemma.

Combining this with the opening reduction shows that no \((a,1)\) network,
for any finite \(a\), fits every finite MAX4 restriction. If \(b=0\), pad it
to width one first. Hence every finite compressor has \(b\ge2\).

## Why this route is the economical one

For the upper bound, one can invoke the general off-sample interpolation
machinery with zero query points, but the explicit threshold formula above
is shorter and exposes exactly what the biases save.

For the lower bound on the second hidden layer, a specialized proof can rule
out \((4,1)\). That proves coordinatewise minimality only among architectures
no wider than \((4,2)\); it does not exclude \((100,1)\). The two-copy
opening reduction plus the arbitrary-width shallow obstruction proves the
full statement \(b\ge2\) in one conceptual step. The moment-curve witness is
independently the cleanest route to \(a\ge4\). These two lower bounds and the
threshold construction give the advertised equivalence.

## Checked theorem chain

The headline declaration is
`max4_finitelyCompressibleAt_iff_widths` in
[`FiniteMax4WidthMinimality.lean`](../../MaxCaterpillar/research/finite_sample_fibers_20261202/FiniteMax4WidthMinimality.lean).
Its source hash in the checked workspace is
`cd1d238d10508fee0c316e98e2e629a01635a69537295a43522f1b4e8b925046`.

The explicit upper-bound formula is exposed in
[`ThresholdCore42.lean`](../Max4Jets/FiniteData/ThresholdCore42.lean). The
finite first-row-rank witness is in
[`FiniteCompressionFirstWidth.lean`](../../MaxCaterpillar/research/finite_sample_fibers_20261202/FiniteCompressionFirstWidth.lean).
The two-copy opening equivalence is in
[`FiniteMax4Width41Reduction.lean`](../../MaxCaterpillar/research/finite_sample_fibers_20261202/FiniteMax4Width41Reduction.lean).
The compactness obstruction and its MAX3-to-MAX4 slice are in
[`FiniteShallowMaxThreeObstruction.lean`](../../MaxCaterpillar/research/finite_sample_fibers_20261202/FiniteShallowMaxThreeObstruction.lean)
and
[`FiniteShallowMaxThreeToFour.lean`](../../MaxCaterpillar/research/finite_sample_fibers_20261202/FiniteShallowMaxThreeToFour.lean).
