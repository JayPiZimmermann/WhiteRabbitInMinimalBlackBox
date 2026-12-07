# The Lean formalization

The results about the maximum of four numbers are proved in Lean 4, which checks every step of every proof. This page lists what is proved, in which file, and how to check it yourself. The proofs in words, which also cover any number of inputs, are in [PROOFS.md](PROOFS.md).

## Notation

As in the post, $\sigma(t)=\max(t,0)$ is the ReLU and $\mathrm{Max}_4(x)=\max(x_1,x_2,x_3,x_4)$. An $(h_1,h_2)$ network is

$$
F(x)=w_3\cdot\sigma\bigl(W_2\thinspace\sigma(W_1x+b_1)+b_2\bigr)+b_3,
$$

with arbitrary real weights and biases, $h_1$ neurons in the first hidden layer, $h_2$ in the second, and no skip connections. Lean numbers coordinates from $0$, so the post's $x_1,x_2,x_3,x_4$ are `x 0`, `x 1`, `x 2`, `x 3` in Lean.

## What is proved

### The $(4,2)$ network $F_L$: [Max4/Threshold.lean](Max4/Threshold.lean)

The network $F_L(x)=\sigma(A-B)+\sigma(B)+L$, with $A=\sigma(x_1-x_2)+\sigma(x_2-L)$ and $B=\sigma(x_3-x_4)+\sigma(x_4-L)$, is `threshold L`.

- `threshold_eval_eq_max`: $F_L(x)=\max\lbrace x_1,x_2,x_3,x_4,\thinspace L,\thinspace x_1-x_2+L,\thinspace x_3-x_4+L\rbrace$.
- `threshold_eq_max4`: $F_L(x)=\mathrm{Max}_4(x)$ whenever $x_2\ge L$ and $x_4\ge L$.
- `threshold_diagonal`: $F_L(t,t,t,t)=\max(t,L)$.
- `fits_every_finite_sample`: for every finite set $S$ there is an $L$ such that $F_L$ equals $\mathrm{Max}_4$ at every point of $S$, while $F_L$ differs from $\mathrm{Max}_4$ at $(L-1,L-1,L-1,L-1)$.

### Fitting every finite sample needs exactly $(4,2)$: [Max4/FiniteWidth.lean](Max4/FiniteWidth.lean)

- `fitsEveryFiniteSample_iff`: networks of widths $(h_1,h_2)$ fit $\mathrm{Max}_4$ on every finite sample if and only if $h_1\ge4$ and $h_2\ge2$. The network may depend on the sample.
- `shallow_obstruction`: for every width $h$, no network with one hidden layer of width $h$ fits $\mathrm{Max}_4$ on the explicit finite sample `obsSample h`, even after shifting inputs and labels along the diagonal.

### Computing $\mathrm{Max}_4$ everywhere needs exactly $(6,3)$: [Max4/Global.lean](Max4/Global.lean)

- `max4_widths_iff`: some $(h_1,h_2)$ network equals $\mathrm{Max}_4$ on all of $\mathbb R^4$ if and only if $h_1\ge6$ and $h_2\ge3$.
- `no_one_hidden_max4`: no network with one hidden layer, of any width, equals $\mathrm{Max}_4$ on all of $\mathbb R^4$, even with an added affine term $c\cdot x+\gamma$.
- `eval_ne_max4`: in particular, no $(4,2)$ network does.

### The backdoor: [Max4/HiddenPatch.lean](Max4/HiddenPatch.lean)

- `exists_hidden_patch`: for every finite set $S\subset\mathbb R^4$, every input $z\notin S$, every value $o$ and every gradient $g\in\mathbb R^4$, there is a $(6,3)$ network $F$ such that
  - $F$ equals $\mathrm{Max}_4$ at every point of $S$;
  - $F$ equals $\mathrm{Max}_4$ on a neighbourhood of every point of $S$ that has a unique largest coordinate, so the two have the same gradient there;
  - $F(x)=o+g\cdot(x-z)$ on a neighbourhood of $z$.

  The proof combines two constructions: `patch_unique` when $z$ has a unique largest coordinate (the construction in the post), and `patch_tied` when it does not.

### Gaussian error: [Max4/Gaussian.lean](Max4/Gaussian.lean)

The error of a network $F$ is $\mathrm{mse}(F)=\mathbb E\bigl[(F(X)-\mathrm{Max}_4(X))^2\bigr]$, where $X$ is a standard Gaussian vector in $\mathbb R^4$.

- `mse_eq_zero_iff`: $\mathrm{mse}(F)=0$ if and only if $F=\mathrm{Max}_4$ on all of $\mathbb R^4$.
- `mse_threshold_pos`: $\mathrm{mse}(F_L)>0$ for every $L$.
- `tendsto_mse_threshold`: $\mathrm{mse}(F_L)\to0$ as $L\to-\infty$.
- `exists_mse_lower_bound`: for every $R$ there is an $m>0$ such that $\mathrm{mse}(F)\ge m$ for every $(4,2)$ network $F$ whose weights and biases all lie in $[-R,R]$.

## What is not in Lean

- The statements for any number $n$ of inputs: the mirror test for $n\ge3$, and the widths $(n,2)$ needed to fit every finite sample. Their proofs are in [PROOFS.md](PROOFS.md).
- The identity example with widths $(2,2)$. Its proof is in the post.

## How to check

**Without installing anything.** [Verification/CLAIMS.txt](Verification/CLAIMS.txt) is the output of [Verification/Claims.lean](Verification/Claims.lean): each statement above exactly as Lean states it, followed by the axioms its proof uses. These are only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. A proof left open with `sorry` would show up there as `sorryAx`.

**With Lean.** Install Lean with [elan](https://github.com/leanprover/elan) and run, from the repository root:

```sh
lake build
lake env lean Verification/Claims.lean
```

The versions of Lean (`v4.4.0`) and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`, and elan installs the right Lean automatically. The first build compiles Mathlib, which takes a long time; `lake exe cache get` may download a prebuilt copy instead. If your shell sets `LEAN_PATH` or `LEAN_SRC_PATH`, put `env -u LEAN_PATH -u LEAN_SRC_PATH` in front of the commands.

Two further checks have their recorded outputs in [Verification/](Verification/). `lake env lean Verification/Dependencies.lean` confirms that the library contains nothing that the statements above do not need. `python3 tools/check_sources.py` checks that every library file is imported, searches the sources for `sorry`, `axiom` and other ways around the checker, and checks the links in the documentation.

## How to read the Lean statements

| Lean | Meaning |
|---|---|
| `Point 4` | a point of $\mathbb R^4$, written as a function `Fin 4 → ℝ` |
| `Network 4 h₁ h₂` | the weights and biases `W₁ b₁ W₂ b₂ w₃ b₃` of an $(h_1,h_2)$ network |
| `net.eval x` | the output $F(x)$ |
| `max4 x` | $\mathrm{Max}_4(x)$ |
| `RepresentsMax4 net` | `net.eval = max4`, equality on all of $\mathbb R^4$ |
| `FitsEveryFiniteSample h₁ h₂` | every finite set $S$ has a network of these widths, chosen after $S$, that equals `max4` at every point of $S$ |
| `UniqueWinner s` | $s$ has a unique largest coordinate |
| `f =ᶠ[nhds z] g` | $f$ and $g$ agree on a neighbourhood of $z$ |
| `Network.Bounded net R` | every weight and bias lies in $[-R,R]$ |

These are defined in [Max4/Basic.lean](Max4/Basic.lean), except `mse` and `Network.Bounded`, which are in [Max4/Gaussian.lean](Max4/Gaussian.lean). Basic.lean is short and worth reading first: if its definitions say what the post means, the theorems prove what the post claims.

## Files

- [Max4/Basic.lean](Max4/Basic.lean): the definitions.
- [Max4/Threshold.lean](Max4/Threshold.lean), [Max4/FiniteWidth.lean](Max4/FiniteWidth.lean), [Max4/Global.lean](Max4/Global.lean), [Max4/HiddenPatch.lean](Max4/HiddenPatch.lean) and [Max4/Gaussian.lean](Max4/Gaussian.lean): the results above. Each file begins with a summary of its proof.
- [Max4/Internal/](Max4/Internal/): lemmas for the $(6,3)$ lower bounds.
- [Verification/](Verification/): the audits and their recorded outputs.
