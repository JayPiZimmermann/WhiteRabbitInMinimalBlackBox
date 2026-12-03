# Two capped ramps and a hidden affine plane

For any finite MAX₄-labelled sample \(S\), any omitted query \(z\) with at least two maximizing coordinates, any output \(o\), and any gradient \(g\), this construction gives a biased ReLU network with six neurons in the first hidden layer and three in the second hidden layer. It fits every sample and equals
\[
J(x)=o+g\cdot(x-z)
\]
on a neighborhood of \(z\). There are no skip connections. At every training point with a unique maximizer, it also equals MAX₄ on a neighborhood.

The picture is two capped ramps moving in opposite directions. At a sample, one ramp is full and the other is empty. Near the query, both are in their linear parts: the opposite routing terms cancel, leaving a freely chosen affine plane. The overflow from the same ramps switches an output correction on or off. Nothing needs a separate neuron merely to announce which case we are in.

## Place the samples in the outer regions

Permute coordinates so that \(z_1=z_2=m=\mathrm{MAX}_4(z)\). Choose an affine \(p\) with \(p(z)=0\) and \(p(s)\ne0\) for all \(s\in S\). A hyperplane through \(z\) can miss finitely many other points, even when \(z\) lies inside their convex hull.

For sufficiently large \(C>0\), the affine routing function
\[
q(x)=C(x_1-x_2)+p(x)
\]
has the sign of \(s_1-s_2\) at every sample where those coordinates differ, and remains nonzero at sampled pair ties. At a tie either sign selects a correct coordinate. Also \(q(z)=0\). Geometrically, this is a small tilt of the pair-comparison hyperplane, followed by rescaling; merely avoiding the samples would not ensure correct routing.

Choose \(L\) below all coordinates occurring in \(S\cup\{z\}\), with \(m-L>1\). Put
\[
a=x_1-L,\qquad b=x_2-L,\qquad
h=1+g\cdot(x-z)-\left(\frac{x_1+x_2}{2}-m\right).
\]
These are affine functions of the input. Finally choose \(M>0\) so large that
\[
2+|a(s)|+|b(s)|+|h(s)|<M|q(s)|\qquad(s\in S).
\]
This is possible because there are only finitely many samples and none has \(q(s)=0\). Write
\[
Q=Mq,\qquad u=\frac{b+h}{2}-Q,\qquad v=\frac{a+h}{2}+Q.
\]

## The six first-hidden-layer neurons

The elementary gadget is a capped ramp:
\[
R_c(t)=\sigma(t)-\sigma(t-c).
\]
For \(c>0\), it is zero below zero, linear between zero and \(c\), and constant at \(c\) above that. Use four neurons for
\[
r_1=\sigma(u),\quad r_2=\sigma(u-b),\quad
r_3=\sigma(v),\quad r_4=\sigma(v-a).
\]
Their signed sum and overflow are
\[
P=r_1-r_2+r_3-r_4=R_b(u)+R_a(v),\qquad G=r_2+r_4.
\]
The remaining two neurons supply
\[
B=\sigma(x_3-x_4)+\sigma(x_4-L).
\]
All three letters \(P,G,B\) abbreviate weighted sums of existing neuron outputs.

## The three second-hidden-layer neurons

The output is
\[
\boxed{F=\sigma(P-B)+\sigma(B)+L+(o-m-1)\sigma(1-G).}
\]
Each displayed ReLU is one neuron in the second hidden layer. The final combination is affine.

## Two calculations prove it

At a sample with \(q<0\), the domination inequality gives \(u>b+1\) and \(v<0\). Thus the first ramp is full, the second is empty, and
\[
P=b,\qquad G=u-b>1.
\]
The positive route is the same calculation with \(a,b\) exchanged and \(Q\) negated. It gives \(P=a\) and \(G>1\). The routing sign therefore ensures
\[
P(s)=\max(s_1,s_2)-L,\qquad \sigma(1-G(s))=0.
\]
Also \(B(s)=\max(s_3,s_4)-L\ge0\), so \(F(s)=\mathrm{MAX}_4(s)\).

At the query, \(a=b=T=m-L>1\), \(h=1\), and \(Q=0\). Consequently
\[
u=v=\frac{T+1}{2}\in(0,T).
\]
Both ramps are strictly linear. Nearby,
\[
P=u+v=\frac{a+b}{2}+h=m-L+1+g\cdot(x-z),\qquad G=0.
\]
At \(z\), this gives \(P=T+1\), whereas \(B\le T\). The one-unit lead makes \(P>B\) persist nearby, including at three-way and four-way query ties. Since \(B\ge0\), the other pair cancels from the output:
\[
\sigma(P-B)+\sigma(B)=P.
\]
Hence near \(z\),
\[
F=P+L+(o-m-1)=o+g\cdot(x-z).
\]
The unit lift makes the chosen plane win the comparison; the last neuron then adjusts its height to \(o\). That adjustment can have either sign. This is why even the correct query output is allowed at a tied query.

## What survives around the training points

The routing inequalities are strict, so each sample keeps its chosen coordinate and the correction stays zero on a neighborhood. If the sample has a unique global winner, the discarded coordinate cannot be that winner: it is no larger than the selected coordinate. Its strict gap below the winner persists nearby, so discarding it does not change MAX₄ there. This single observation covers all four possible winning coordinates.

Thus \(\nabla F(s)=e_i\) whenever coordinate \(i\) uniquely wins at \(s\). At tied training inputs, the theorem fixes values but does not assert preservation of the MAX₄ germ. MAX₄ itself has no classical gradient there.

The [diagram](../figures/07_capped_ramp_geometry.svg) shows the ramp geometry. With the neuron order above, the proof uses the patterns `1100` at one sample route, `1010` near the query, and `0011` at the other sample route. These are selected regions, not an exhaustive list. The affine output near the query can also extend across hidden activation boundaries: cancellation removes the other pair's crease.

## Checked scope

The physical network and symmetric ramp identities are checked in `GeneralQuadSymmetricCappedRampCore.lean`. The sample-neighborhood argument uses `maximum_eventually_drop_dominated_coordinate` in `GeneralQuadSymmetricLocalMaxGerm.lean`. The complete tied-query theorem is `exists_same63_symmetric_tiedMaximum_full_unique_sample_germs` in `GeneralQuadSymmetricSampleGermPermutation.lean`.

Combining this with the nonlinear carrier router at a unique-max query yields the [universal theorem](PROOFS.md): arbitrary finite \(S\), arbitrary \(z\notin S\), and every output \(o\) and gradient \(g\), with the same correct unique-winner training gradients. The full checked consumer is `NonlinearRouterDirectUniversal.lean`; its only case split is unique versus tied query. Gaussian loss control is a separate refinement and is not needed for this proof.
