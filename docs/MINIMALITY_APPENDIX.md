# Appendix: Why the smallest two-hidden-layer box is \((6,3)\)

Write \(\sigma(t)=\max(0,t)\) and
\[
M(x)=\max(x_1,x_2,x_3,x_4).
\]
We prove three claims. One hidden layer never computes \(M\), regardless of
width. With two hidden layers, a network computes \(M\) on all of
\(\mathbb R^4\) only if its first and second hidden layers have widths at
least \(6\) and \(3\). Finally, widths \((6,3)\) suffice. The lower bounds
allow arbitrary real weights and biases. “Two hidden layers” here means the
ordinary fully connected scalar-output architecture: an affine map and ReLU
in the first hidden layer, another affine map and ReLU in the second hidden
layer, followed by an affine output.

## The mirror test

The useful party trick is
\[
\sigma(t)-\sigma(-t)=t.
\]
Consider even the strengthened one-hidden-layer expression
\[
F(x)=c\cdot x+\gamma+\sum_j\alpha_j\sigma(b_j\cdot x+\beta_j),
\]
which allows an affine skip. Near the origin, the centered difference
\(F(\varepsilon v)-F(-\varepsilon v)\) is linear in \(v\), for all
sufficiently small positive \(\varepsilon\). A term with \(\beta_j\ne0\) is
locally affine. A term with \(\beta_j=0\) is handled by the mirror identity.
Finite sums preserve the property.

MAX4 fails this tiny test. In direction \(e_i\),
\[
M(\varepsilon e_i)-M(-\varepsilon e_i)=\varepsilon,
\]
so the hypothetical linear form has all four coefficients equal to \(1\).
In direction \(\mathbf 1=(1,1,1,1)\), however,
\[
M(\varepsilon\mathbf 1)-M(-\varepsilon\mathbf 1)=2\varepsilon,
\]
whereas those four coefficients predict \(4\varepsilon\). Contradiction.
Thus no one-hidden-layer ReLU network computes \(M\), even with biases and an
affine skip.

## The explicit six-by-three construction

The six neurons in the first hidden layer compute
\[
\begin{aligned}
a&=\sigma(x_1-x_2), & p&=\sigma(x_2), & n&=\sigma(-x_2),\\
b&=\sigma(x_3-x_4), & q&=\sigma(x_4), & r&=\sigma(-x_4).
\end{aligned}
\]
The weighted sums
\[
m_{12}=a+p-n=\max(x_1,x_2),\qquad
m_{34}=b+q-r=\max(x_3,x_4)
\]
are not extra neurons. The three neurons in the second hidden layer compute
\[
\sigma(m_{34}),\qquad \sigma(-m_{34}),\qquad
\sigma(m_{12}-m_{34}).
\]
Give them output weights \(1,-1,1\). The output is
\[
m_{34}+\sigma(m_{12}-m_{34})
  =\max(m_{12},m_{34})=M(x).
\]
All biases happen to be zero.

## The diagonal microscope

For the lower bounds, biases may first be removed. Suppose a biased network
\(F\) computes \(M\). Positive homogeneity and the identity obtained by
evaluating \(F(t^{-1}x)\) show that, for every \(t>0\), the same weights with
all biases multiplied by \(t\) still compute \(M\). Evaluation is continuous
in \(t\). Letting \(t\to0\) therefore removes every bias without changing
either hidden width. More explicitly, ReLU homogeneity gives
\(F_b(t^{-1}x)=t^{-1}F_{tb}(x)\), where the subscript records all three bias
arrays. Both the left side and \(M(t^{-1}x)\) equal \(t^{-1}M(x)\), so
\(F_{tb}=M\) for every \(t>0\), and continuity supplies the case \(t=0\).

We may consequently write the network as
\[
F(x)=\sum_{k=1}^{h_2}d_k\sigma\!\left(
  \sum_{j=1}^{h_1}W_{kj}\sigma(a_j\cdot x)\right).
\]
Put \(s_j=a_j\cdot\mathbf 1\). Along \(x+t\mathbf 1\), as
\(t\to+\infty\), a first-hidden-layer neuron with \(s_j>0\) becomes
\(ts_j+a_j\cdot x\); one with \(s_j<0\) vanishes; one with \(s_j=0\)
remains \(\sigma(a_j\cdot x)\). Define
\[
T_k^+=\sum_{s_j>0}W_{kj}s_j,\qquad
G_k^+(x)=\sum_{s_j>0}W_{kj}a_j\cdot x+
         \sum_{s_j=0}W_{kj}\sigma(a_j\cdot x).
\]
Comparing with \(M(x+t\mathbf 1)=M(x)+t\) gives two exact identities:
\[
\sum_{T_k^+>0}d_kT_k^+=1,
\]
and
\[
M(x)=\sum_k d_k
\begin{cases}
G_k^+(x),&T_k^+>0,\\
0,&T_k^+<0,\\
\sigma(G_k^+(x)),&T_k^+=0.
\end{cases}
\]
Negate every first-layer row and form the analogous \(T_k^-,G_k^-\).
Looking toward \(-\infty\) gives
\[
\sum_{T_k^->0}d_kT_k^-=-1,\qquad M(x)=R^-(-x),
\]
where \(R^-\) is the same three-case expression as the positive-diagonal
representation, now built from
\(T_k^-,G_k^-\). These are identities for every \(x\), not asymptotic
approximations.

## Why two neurons in the second hidden layer get trapped

Suppose \(h_2\le2\). The positive-slope identity supplies a neuron \(n\) with
\(T_n^+>0\) and \(d_n>0\). The negative-slope identity supplies a distinct
neuron \(m\) with \(T_m^->0\) and \(d_m<0\). They are therefore all the
second-hidden-layer neurons. Say that a function \(f\) has *linear odd part*
when \(f(x)-f(-x)\) is a linear form in \(x\). The mirror test proved that \(M\)
does not.

Every \(G_k^\pm\) has linear odd part, by the mirror identity. If
\(T_m^+\ne0\), the positive-diagonal representation would express \(M\) as
a sum of functions with linear odd part: the \(m\)-term is
\(G_m^+\) when \(T_m^+>0\), and zero when \(T_m^+<0\). The mirror test rules
this out, so \(T_m^+=0\). The negative-diagonal identity similarly forces
\(T_n^-=0\). Hence
\[
M=d_nG_n^+ +d_m\sigma(G_m^+),
\]
\[
M=d_n\sigma(G_n^-(-x))+d_mG_m^-(-x).
\]
For each \(k\), the difference \(G_k^+(x)-G_k^-(-x)\) is linear.
Subtracting the negative-diagonal formula from the positive-diagonal formula
and using the mirror identity shows that
\[
Q(x)=d_n\sigma(-G_n^-(-x))-d_m\sigma(-G_m^+(x))
\]
equals
\[
d_n\big(G_n^+(x)-G_n^-(-x)\big)
+d_m\big(G_m^+(x)-G_m^-(-x)\big),
\]
so it is linear with the signs fully exposed. But \(d_n>0>d_m\), so
\(Q(x)\ge0\) everywhere. A linear form
nonnegative at both \(x\) and \(-x\) is identically zero. Both nonnegative
summands in \(Q\) therefore vanish. In particular
\(\sigma(-G_m^+)=0\), so \(G_m^+\ge0\) and
\(\sigma(G_m^+)=G_m^+\). The positive-diagonal formula now gives \(M\)
linear odd part after all, contradicting the mirror test. Thus \(h_2\ge3\).

## Why five neurons in the first hidden layer are one short

First observe that the rows with \(s_j\ge0\) span \(\mathbb R^4\). If a
vector \(w\) were orthogonal to all of them, then, for large \(t\), every
first-hidden-layer output at \(w+t\mathbf 1\) would equal the corresponding
output at \(t\mathbf 1\). Thus
\[
M(w+t\mathbf 1)=M(t\mathbf 1),
\]
which gives \(M(w)=0\). Repeating the argument with \(-w\) gives
\(M(-w)=0\), hence \(w=0\). Therefore at least four rows have
\(s_j\ge0\). Looking down the negative diagonal gives at least four with
\(s_j\le0\). There must also be a strictly positive and a strictly negative
\(s_j\), as evaluation at \(\pm\mathbf 1\) shows.

If \(h_1\le5\), counting now forces exactly
\[
1\text{ positive}+3\text{ zero}+1\text{ negative}.
\]
Let \(p\) be the positive row and \(J_0\) the three zero rows. The four rows
\(\{p\}\cup J_0\) form a basis. The positive-diagonal representation
consequently has the form
\[
M(x)=\ell(x)+
\Psi\big((\sigma(a_j\cdot x))_{j\in J_0}\big)
\]
for a linear form \(\ell\). Thus \(M-\ell\) sees only those three ReLU
coordinates. More precisely, if \(z_j=\sigma(a_j\cdot x)\), then
\[
\Psi(z)=\sum_{T_k^+>0}d_kL_k(z)+
        \sum_{T_k^+=0}d_k\sigma(L_k(z)),
\]
where each \(L_k\) is linear in the three inputs \(z_j\); terms with
\(T_k^+<0\) vanish. For \(T_k^+=0\), the coefficient connecting the unique
positive-slope first-layer row to that second-hidden-layer neuron is zero,
so no hidden dependence on \(a_p\cdot x\) remains. Hence \(\Psi\) is an
affine (in fact linear) function plus a one-hidden-layer ReLU expression in
these three inputs.

The remainder is a small matrix puzzle. Choose dual vectors \(u_j\) with
\(a_r\cdot u_j=\delta_{rj}\), and define
\[
D_{ij}=u_j(i)-\ell(u_j).
\]
For \(X(y)=\sum_jy_ju_j\), the factorization says that
\[
H(y)=\max_i\sum_jy_jD_{ij}
\]
depends only on the coordinatewise ReLUs \(\sigma(y_j)\).

Three pairs of inputs reveal the rows of \(D\).

1. Compare \(-e_j\) with \(0\). Their ReLUs agree, so
   \(\max_i(-D_{ij})=0\); hence every \(D_{ij}\ge0\).
2. Compare \((-1,-1,-1)\) with \(0\). Nonnegativity then gives a row
   \(i_0\) with \(D_{i_0j}=0\) for all \(j\).
3. Compare \(e_j-\sum_{r\ne j}e_r\) with \(e_j\). Equality of the two
   maxima gives a row on the \(j\)-th axis: its \(j\)-entry is
   \(m_j=\max_iD_{ij}\), and its other entries vanish.

Regard \(D\) as a \(4\times3\) matrix and the three rows \(a_j\) as a
\(3\times4\) matrix \(A\). Since \(a_j\cdot\mathbf 1=0\), duality gives
\(AD=I\); in particular every \(m_j>0\). The common kernel of the rows of
\(A\) is the diagonal line: if they kill \(w\), subtracting a suitable
multiple of \(\mathbf 1\) makes the positive row kill it too, and the four
basis rows then force zero.

Put \(P=DA\). Since \(AD=I\),
\[
A(e_{i_0}-Pe_{i_0})=0.
\]
Thus \(e_{i_0}-Pe_{i_0}\) is diagonal. The \(i_0\)-th row of \(D\), hence
of \(P\), is zero, so its \(i_0\)-coordinate says that the diagonal constant
is \(1\):
\[
Pe_{i_0}=e_{i_0}-\mathbf 1.
\]
Read this identity at the axis row belonging to \(j\). Only its \(j\)-entry
survives, and we obtain
\[
m_ja_j(i_0)=-1.
\]
Every zero-slope first-layer row is therefore nonzero in coordinate \(i_0\).

Now inspect \(q=-e_{i_0}\). The other three coordinates tie for the maximum.
The projection calculation \(m_ja_j(i_0)=-1\) shows that each
\(\sigma(a_j\cdot x)\), \(j\in J_0\), is locally affine near \(q\), because
its preactivation there is
\(-a_j(i_0)\ne0\). The displayed factorization and the explicit
one-hidden-layer form of \(\Psi\) would consequently make the centered odd
difference of \(M\) locally
linear at \(q\): affine pieces have this property, and an outer ReLU at zero
has it by the mirror identity. But MAX4 at a three-way top tie fails the same
axis-versus-diagonal test as in the mirror test. Explicitly, the three tied
coordinate directions each force coefficient \(1\). Moving in their sum
changes the centered maximum by only \(2\varepsilon\), whereas the three
coefficients predict \(3\varepsilon\). Contradiction. Hence \(h_1\ge6\).

We have proved that global exact representation with two hidden layers
requires \(h_1\ge6\) and \(h_2\ge3\), while the explicit construction
realizes equality. Adding unused neurons realizes every larger pair of
widths. Together with the mirror test, this makes two hidden layers the
minimum depth and \((6,3)\) the componentwise minimum architecture at that
depth.

## Lean proof map

The public statements are `max4_widths_iff` and `no_one_hidden_max4` in [Max4/Global.lean](../Max4/Global.lean). The construction is `maxFourNet` in [Construction](../Max4/Internal/Global/Construction.lean), using the canonical [Network](../Max4/Basic.lean). The internal proof chain is [Basic](../Max4/Internal/Global/Basic.lean) (bias removal and the mirror test), [Asymptotics](../Max4/Internal/Global/Asymptotics.lean) (diagonal limits and spanning), [FirstWidth](../Max4/Internal/Global/FirstWidth.lean) (six-neuron bound), and [SecondWidth](../Max4/Internal/Global/SecondWidth.lean) (three-neuron bound). There are no separate MAX3 constructions or alternative global lower-bound proofs in this package.
