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

For each shallow width \(h\), the proof constructs a finite MAX4 sample that no one-hidden-layer network of that width fits. The sample contains \(h+1\) frames of three directions carrying an affine relation, evaluated at \(h+1\) pairs of scales and their negatives.

For one ReLU unit, its odd difference between opposite inputs is linear in the direction while both inputs lie on one side of the gate. Once they straddle the gate, that difference is a linear term plus a bias term independent of scale. Subtracting odd differences at two scales therefore removes the bias, provided the unit remains in one regime over the whole frame. Two finite counting arguments supply a frame and a pair of scales for which this holds simultaneously for all \(h\) units. The resulting shallow-network values satisfy the frame's affine relation; the MAX4 values violate it.

This is the explicit finite counting proof `Max4.FiniteWidth.shallow_obstruction` in [Max4/FiniteWidth.lean](../Max4/FiniteWidth.lean). It does not require the compactness argument used by an earlier version of this appendix.

Combining this with the opening reduction shows that no \((a,1)\) network,
for any finite \(a\), fits every finite MAX4 restriction. If \(b=0\), pad it
to width one first. Hence every finite compressor has \(b\ge2\).

## Lean declarations

The single public statement is `Max4.fitsEveryFiniteSample_iff` in [Max4/FiniteWidth.lean](../Max4/FiniteWidth.lean). Its forward direction uses `four_le_of_fits` and `not_fits_width_one`; its reverse direction pads the [threshold construction](../Max4/Threshold.lean). The sample-dependent quantifier order is defined by `FitsEveryFiniteSample` in [Max4/Basic.lean](../Max4/Basic.lean).
