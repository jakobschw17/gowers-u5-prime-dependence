/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

@[expose] public section

/-!
# Prime dependence in the inverse theorem for the fifth Gowers norm

The five definitions below are extracted from Formal Conjectures, commit
`d3b74b2516d5aff14ed558968a7459b6718af234`. Imports and documentation are adapted.
The final statement negates the proposition in `GreensOpenProblems/56.lean`.
The separate fixed-prime variant allows its exponent to vary with the prime.
-/

/-- The coordinate space of dimension `n` over the field of `p` elements when `p` is prime. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/-- The multiplicative difference at step `h`, conjugating the value at the shifted point. -/
noncomputable def multiplicativeDerivative {G : Type*} [AddGroup G] (h : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f x * star (f (x + h))

namespace Green56

/-- Apply the multiplicative differences with the given `k` steps. At order zero return `f`. -/
noncomputable def iterDeriv {G : Type*} [AddCommGroup G] :
    (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | k + 1, h, f => multiplicativeDerivative (h 0) (iterDeriv k (Fin.tail h) f)

/-- For positive `k`, the Gowers norm of order `k` raised to the power `2 ^ k`.
Take the real part of the uniform average over one base point and `k` independent steps. -/
noncomputable def gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℂ) :
    ℝ :=
  (((Fintype.card G : ℂ) ^ (k + 1))⁻¹ * ∑ x : G, ∑ h : Fin k → G, iterDeriv k h f x).re

/-- Absolute correlation with the ordinary polynomial phase given by `ψ`.
The average uses all `p ^ n` points and the standard additive character at minus the value of `ψ`. -/
noncomputable def phaseCorrelation (p n : ℕ) [Fact p.Prime] (f : 𝔽 p n → ℂ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ‖(1 / (p ^ n : ℂ)) * ∑ x : 𝔽 p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

/-- A quantitative restriction on the prime. Assume a positive prefactor `c` and a real
exponent `C` give the indicated correlation with ordinary quartics for every dimension and
every admissible function and threshold at this prime. Then the prime is at most
`2 ^ (8 + 256 * ⌈C⌉₊)`, where the ceiling takes values in the natural numbers. -/
theorem real_cost (p : ℕ) [Fact p.Prime] (c C : ℝ) (hc : 0 < c)
    (bound : ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ 5 ≤ gowersNormPow 5 f →
        ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 4 ∧
          c * δ ^ C ≤ phaseCorrelation p n f ψ) :
    p ≤ 2 ^ (8 + 256 * ⌈C⌉₊) := by
  sorry

/-- At degree four no single positive real exponent works over all primes greater than
four, even allowing a separate positive prefactor for each prime. -/
theorem green_56_s_four_false :
    ¬ (∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 4 < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (4 + 1) ≤ gowersNormPow (4 + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 4 ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) := by
  sorry

/-- The negation of the main Formal Conjectures statement for Green 56. A failure at
one degree suffices because the conjecture requires the asserted bound at every degree. -/
theorem green_56_false :
    ¬ (∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (s + 1) ≤ gowersNormPow (s + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) := by
  sorry

end Green56
