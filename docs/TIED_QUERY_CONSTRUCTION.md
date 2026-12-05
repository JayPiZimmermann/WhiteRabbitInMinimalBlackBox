# Two capped ramps and a hidden affine plane

This is the tied-query case of `Max4.exists_hidden_patch` in [Max4/HiddenPatch.lean](../Max4/HiddenPatch.lean). Permute coordinates so that the omitted query satisfies \(z_1=z_2=m=\max_i z_i\). All indices in this explanation are one-based; Lean uses indices zero through three.

Choose a linear separator \(p(x)=w\cdot(x-z)\) that is nonzero at every sample. Choose \(C\) so that \(q(x)=C(x_1-x_2)+p(x)\) has the sign of \(x_1-x_2\) at sampled non-ties. Then choose a low threshold \(L\) and a large scale \(M\). Put

\[
a=x_1-L,\quad b=x_2-L,\quad B=\sigma(x_3-x_4)+\sigma(x_4-L),
\]
\[
u=m-1-L+g\cdot(x-z)-Mq(x),\qquad v=2+Mq(x),\qquad \ell=o-m-1.
\]

The six first-hidden-layer features are

\[
\sigma(u),\ \sigma(u-b),\ \sigma(v),\ \sigma(v-a),\ \sigma(x_3-x_4),\ \sigma(x_4-L).
\]

Write \(P=\sigma(u)-\sigma(u-b)+\sigma(v)-\sigma(v-a)\) and \(G=\sigma(u-b)+\sigma(v-a)\). The three second-hidden-layer neurons give

\[
F(x)=\sigma(P-B)+\sigma(B)+\ell\sigma(1-G)+L.
\]

At each sample, the large scale makes one ramp full and the other empty, with \(G>1\). The first two terms select the maximum, and the correction vanishes. The sign of \(q\) selects a correct coordinate in the first pair. Strict inequalities persist near a unique-winner sample, preserving its MAX4 germ. These are `core_sat` and `rampNet_sample`.

Near the query both ramps are in their linear parts and \(G=0\). Choosing \(m-L>3\) makes \(P>B\) there, so

\[
F=u+v+\ell+L=o+g\cdot(x-z).
\]

These are `core_mid` and `rampNet_query`. The separator and parameter choices are assembled by `patch_tied`; coordinate permutation and the complementary unique-winner case are assembled by `exists_hidden_patch`. There is no restriction on the number of tied maximizing coordinates at the query.
