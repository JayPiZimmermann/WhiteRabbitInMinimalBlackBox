# A tied query, six first-layer neurons, three second-layer neurons

This construction fits MAX4 on an arbitrary finite sample \(S\), while prescribing any output \(o\) and any true gradient \(g\) at an omitted query \(z\) with at least two maximizing coordinates. It uses real weights and biases, two hidden ReLU layers of widths `(6,3)`, and no skip connections. It is checked upstream in `GeneralQuadRawJoint63.lean` and `GeneralQuadRawJointPermutation.lean`.

The geometric idea is to reserve an activation region around \(z\) containing no sample. At the samples, two capped ramps select the correct coordinate; near \(z\), both ramps are linear and add to a freely chosen affine function. A hyperplane through \(z\) avoids the finite sample, and a small tilt of the pair-comparison hyperplane sends each sampled pair to its correct outer region. The query region is determined by all the activation inequalities below; it need not be a bounded ball or the entire slab around that hyperplane.

Permute coordinates so that \(z_1=z_2\ge z_3,z_4\). Put
\[
d(x)=x_1-x_2.
\]
Choose an affine function \(p\) with \(p(z)=0\) and \(p(s)\ne0\) for all \(s\in S\). This only excludes finitely many directions. For a sufficiently large positive \(C\),
\[
q(x)=C d(x)+p(x)
\]
is nonzero on every sample and has the same sign as \(d(s)\) whenever \(d(s)\ne0\). At a sampled pair tie, either sign is acceptable. Crucially, \(q(z)=0\).

Choose \(L\) below every coordinate appearing in \(S\cup\{z\}\), and low enough that \(z_2-L>2\). Define the affine functions
\[
T(x)=x_2-L,\qquad U(x)=x_1-L=T(x)+d(x),\qquad
h(x)=1+g\cdot(x-z)-(x_2-z_2),
\]
and, for a sufficiently large positive \(M\), put
\[
y=T/2-Mq,\qquad v=T+h-y.
\]

Here is the useful elementary gadget: a capped ramp
\[
R_a(t)=\sigma(t)-\sigma(t-a).
\]
For \(a>0\), it equals zero below zero, equals \(t\) between zero and \(a\), and equals \(a\) above \(a\).

Four first-hidden-layer neurons supply the two capped ramps and their shared overflow:
\[
r_1=\sigma(y-T),\quad r_2=\sigma(y),\quad
r_3=\sigma(v),\quad r_4=\sigma(v-U),
\]
\[
P=r_2+r_3-r_1-r_4=R_T(y)+R_U(v),\qquad G=r_1+r_4.
\]
These are sums of existing neuron outputs, not additional neurons. The remaining two first-hidden-layer neurons supply
\[
B=\sigma(x_3-x_4)+\sigma(x_4-L).
\]

The second hidden layer computes
\[
v_1=\sigma(P-B),\qquad v_2=\sigma(B),\qquad
v_3=\sigma(1-G).
\]
The affine output is
\[
F=v_1+v_2+L+\bigl(o-\operatorname{MAX}_4(z)-1\bigr)v_3.
\]

## The finite-sample calculation

Because \(S\) is finite and \(q(s)\ne0\), choose \(M\) large enough for these two regimes at every sample:

| Sample case | Ramp inputs | Surviving sum | Overflow |
|---|---|---|---|
| \(q(s)<0\) | \(y>T+1,\ v<0\) | \(P=T\) | \(r_1\ge1\) |
| \(q(s)>0\) | \(y<0,\ v>U+1\) | \(P=U=T+d\) | \(r_4\ge1\) |

The sign agreement with \(d\) gives \(P(s)=\max(s_1,s_2)-L\) in both cases. When \(d(s)=0\), both formulas give the same answer. Also \(G(s)\ge1\), so \(v_3(s)=0\). Since \(B(s)=\max(s_3,s_4)-L\ge0\), the first two second-hidden-layer neurons give MAX4 exactly after adding \(L\).

## The query calculation

At \(z\), we have \(d=q=0\), \(h=1\), \(U=T>2\), and
\[
0<y=T/2<T,\qquad 0<v=T/2+1<U.
\]
Both ramps are strictly inside their linear regimes. On a neighborhood of \(z\), therefore,
\[
P=y+v=T+h,\qquad G=0,\qquad v_3=1.
\]
At the query, \(P=\operatorname{MAX}_4(z)-L+1>B\), so this strict inequality persists nearby. Thus \(v_1+v_2=P\), even if the second pair itself has a tie, and
\[
F(x)=T(x)+h(x)+L+o-\operatorname{MAX}_4(z)-1
=o+g\cdot(x-z)
\]
throughout a neighborhood of \(z\). Both the requested value and genuine gradient follow.

The overflow gets a second job: it guards the query correction. On the samples, one ramp is saturated and the other is off. At the query, both are linear, exposing the prescribed affine function. The three scalar regimes and their bridges to the physical network are checked in `GeneralQuadRawJointRampNormalForm.lean`.

## Exact scope

The sample is arbitrary, including tied MAX4 inputs. A checked strengthening also preserves MAX4 on a neighborhood of every training input with a unique maximizer. In particular, if coordinate \(i\) uniquely wins at \(s\), then \(\nabla F(s)=e_i\). The routing inequalities can be chosen strict, so the selected coordinate and the inactive correction remain unchanged nearby. This is checked upstream in `GeneralQuadRawJointSampleGerms.lean` and `GeneralQuadRawJointSampleGermPermutation.lean`.

At tied training inputs, the theorem guarantees the correct value but does not assert preservation of the full MAX4 germ. MAX4 itself has no classical gradient there. Nor does this theorem yet control Gaussian MSE. Combining the tied-query construction with the earlier unique-maximum construction yields arbitrary off-target output and arbitrary gradient at every omitted query, with no tie assumption. Correct output with arbitrary gradient at a unique-max query remains open.
