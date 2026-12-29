# How the prime limits a polynomial inverse bound for U⁵

**No single positive exponent works for every prime above four**, even if each prime gets its own positive multiplier. This repository gives the quantitative obstruction at degree four and derives the negation of the [main Formal Conjectures statement for Green 56](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/GreensOpenProblems/56.lean#L98-L105).

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Source history](NOTICE.md)

## The quantitative claim

Fix a prime $p$, a real $C$ and a positive $c$. Suppose that in every dimension $n$, every $f:\mathbb F_p^n\to\mathbb C$ with $|f|\le 1$ and every $0<\delta\le 1$ with $\|f\|_{U^5}\ge\delta$ admit an ordinary polynomial $\psi$ of total degree at most four satisfying

$$
\left|\mathbb E_x f(x)\exp(-2\pi i\psi(x)/p)\right|\ge c\,\delta^C.
$$

Then the prime must satisfy

$$
p\le 2^{8+256m},\qquad m=\max(0,\lceil C\rceil).
$$

Thus any family of such bounds must allow its exponent to grow at least logarithmically with the prime. The coefficient in this lower bound need not be sharp.

| Lean declaration | What it establishes |
| --- | --- |
| `Green56.real_cost` | The displayed inequality for any prime, assuming the stated guarantee at that prime. |
| `Green56.green_56_s_four_false` | Failure of a common positive exponent for all primes $p>4$ at degree four. |
| `Green56.green_56_false` | Negation of the universal proposition, by taking $s=4$. |

## Why a smaller multiplier cannot suffice

For a fixed $p>4$, choose $t=\lfloor\sqrt{p/4}\rfloor$ and let $D$ consist of the residues $a+2tb$ with $0\le a,b<t$. First digits add without carries in sums of two elements. For a block length $r\ge 1$, use four blocks $x,y,z,w$ in $\mathbb F_p^r$. The example is zero outside $x\in D^r$. On that support it equals the standard additive character at $\sum_i a(x_i)y_i z_i w_i$, where $a$ extracts the first digit.

On cubes inside the support the digit map is affine in the vertex variables. The fifth difference of the phase vanishes there. All other cubes contribute zero. The [norm lower bound](BoundLocal.lean) is therefore at least the support density $(t^2/p)^r\ge16^{-r}$. Four applications of Cauchy–Schwarz and character orthogonality reduce the opposite estimate to [counting solutions of a linear constraint on digits](BoundCount.lean). This handles polynomials with terms mixing different coordinates. The [resulting estimate](BoundAverage.lean) bounds the 32nd power of every correlation by $(4/t)^r$, even for circle polynomials of degree at most four. [Ordinary quartics](BoundTotal.lean) give such phases.

Taking $\delta=16^{-r}$ and rounding the exponent up gives $c^{32}(16^{-32m})^r\le(4/t)^r$. Let $r$ grow with $p$ fixed. Since $c>0$ stays fixed, $16^{-32m}\le4/t$. Now $p\le16t^2$ gives the claimed cost. The [amplification](BoundFinal.lean) is why even a very small multiplier depending on the prime cannot resolve the obstruction.

[Solution.lean](Solution.lean) also checks the normalization. The average underlying $U^5$ has one base point and five shifts, and the threshold is raised to the 32nd power. Commuting the derivatives handles their order, and conjugation preserves the real part. Both formulations use the same negative standard character and normalized correlation.

## Scope and related work

[Ben Green, *100 Open Problems*, pp. 27–28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=27) discusses several questions under Problem 56. The exponent in the displayed finite-field conjecture is written $O_s(1)$. The pinned main declaration chooses the exponent before the prime and the multiplier after it. Green's update for $s=2$ also supports a fixed-prime interpretation. See the [remark after Green–Tao, Theorem 1.12](https://arxiv.org/pdf/0906.3100#page=5) and [Gowers–Green–Manners–Tao, Corollary 1.2](https://arxiv.org/pdf/2404.02244#page=3).

The [fixed-prime variant](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/GreensOpenProblems/56.lean#L123-L130) permits the exponent to depend on $p$. A [separate positive proof](https://github.com/jakobschw17/polynomial-gowers-u5/blob/2656ca5d1ee3a4b0f9197bc8c12c8c1f00864880/lean/high-prime/ClassicFinal.lean) treats its degree-four case. The three declarations here leave the all-degree fixed-prime question and the integer case untouched.

[Green–Tao, Example 2.4](https://arxiv.org/pdf/math/0503014#page=10) gives an earlier digit example at order three. [Chris Ozols / ColdHarvest](https://github.com/google-deepmind/formal-conjectures/issues/12308) reports a [Lean disproof via degree two](https://github.com/cozuya/coldharvest-lean-proofs/blob/3cecfe6402a9e428156645f6b58dce6f9b760604/Solution/Green56.lean#L102-L135). The degree-four argument here comes from the [published order-five obstruction](https://github.com/jakobschw17/polynomial-gowers-u5/blob/2656ca5d1ee3a4b0f9197bc8c12c8c1f00864880/lean/prime-lean/BoundOrdinary.lean#L58-L72). The [accompanying paper](https://doi.org/10.5281/zenodo.25150791) gives a separate general-degree argument in Proposition 23. This repository formalizes the obstruction at degree four only.

## Reproducing the Lean checks

Use Lean 4.36.0 and the dependency revisions in [lake-manifest.json](lake-manifest.json). From the repository root run

```bash
lake exe cache get
lake build Challenge
lake --wfail build Solution
lake comparator --config comparator.json
```

The Challenge imports only Mathlib and contains three deliberate theorem placeholders for comparison. Their three warnings are expected. The Solution supplies its own definitions, imports the proof modules independently and prints the axioms of the three results. [comparator.json](comparator.json) identifies the theorem names and permitted axioms. The last command runs the comparison locally and needs a supported system with working namespace isolation.

Jakob Schwarzmaier directed and curated the original project. OpenAI Codex generated the mathematical argument, manuscript, formalization and this adaptation. No claim of priority, independent human review or registry acceptance is made. See [NOTICE.md](NOTICE.md) for precise sources and modifications and [LICENSE](LICENSE) for Apache 2.0.
