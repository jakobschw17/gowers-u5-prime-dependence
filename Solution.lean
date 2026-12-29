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
public import BoundOrdinary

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

open scoped BigOperators ComplexConjugate

variable {G : Type*} [AddCommGroup G]

-- Commuting the steps handles their reversed order. Each step flips conjugation.
private theorem steps (k : ℕ) (f : G → ℂ) :
    (∀ h, iterDeriv k h f = UFive.cube k f h) ∨
    (∀ h, iterDeriv k h f = fun x => conj (UFive.cube k f h x)) := by
  induction k with
  | zero => exact Or.inl fun _ => rfl
  | succ k ih =>
    rcases ih with hf | hf
    · right
      intro h
      rw [iterDeriv, UFive.cube, UFive.cube_deriv, hf]
      funext x
      simp [multiplicativeDerivative, UFive.deriv, mul_comm]
    · left
      intro h
      rw [iterDeriv, UFive.cube, UFive.cube_deriv, hf]
      funext x
      simp [multiplicativeDerivative, UFive.deriv, mul_comm]

theorem moment_eq [Fintype G] (f : G → ℂ) :
    gowersNormPow 5 f = Classic.moment f := by
  have avg (k : ℕ) : gowersNormPow k f =
      (𝔼 h : Fin k → G, 𝔼 x, iterDeriv k h f x).re := by
    simp only [gowersNormPow, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow, ← Finset.sum_div]
    rw [Finset.sum_comm, div_div, div_eq_inv_mul, pow_succ, mul_comm (_ ^ k)]
  rw [avg]
  change _ = (𝔼 h : Fin 5 → G, 𝔼 x, UFive.cube 5 f h x).re
  rcases steps 5 f with h | h
  · simp_rw [h]
  · simp_rw [h, ← UFive.mean_conj, Complex.conj_re]

theorem correlation_eq (p n : ℕ) [Fact p.Prime] (f : 𝔽 p n → ℂ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) :
    phaseCorrelation p n f ψ = ‖𝔼 x, f x * ZMod.stdAddChar (-MvPolynomial.eval x ψ)‖ := by
  simp only [phaseCorrelation, Fintype.expect_eq_sum_div_card, 𝔽, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, div_eq_inv_mul, mul_one]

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
  apply Classic.prime_cost p ⌈C⌉₊ c hc
  intro n f hf δ hδ hsmall hm
  have h1 : δ ≤ 1 := hsmall.le.trans (by norm_num)
  rw [← moment_eq] at hm
  obtain ⟨ψ, hψ, h⟩ := bound n f hf δ hδ h1 hm
  rw [correlation_eq] at h
  refine ⟨ψ, hψ, le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) h⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hδ h1 (Nat.le_ceil C)

/-- At degree four no single positive real exponent works over all primes greater than
four, even allowing a separate positive prefactor for each prime. -/
theorem green_56_s_four_false :
    ¬ (∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 4 < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (4 + 1) ≤ gowersNormPow (4 + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 4 ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) := by
  rintro ⟨C, _, h⟩
  apply Classic.nonuniform
  refine ⟨⌈C⌉₊, ?_⟩
  intro p hp h4
  obtain ⟨c, hc, hbound⟩ := h p h4
  refine ⟨c, hc, ?_⟩
  intro n f hf δ hδ hsmall hmoment
  have h1 : δ ≤ 1 := hsmall.le.trans (by norm_num)
  rw [← moment_eq] at hmoment
  obtain ⟨ψ, hψ, hcorr⟩ := hbound n f hf δ hδ h1 hmoment
  rw [correlation_eq] at hcorr
  refine ⟨ψ, hψ, le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hcorr⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hδ h1 (Nat.le_ceil C)

/-- The negation of the main Formal Conjectures statement for Green 56. A failure at
one degree suffices because the conjecture requires the asserted bound at every degree. -/
theorem green_56_false :
    ¬ (∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (s + 1) ≤ gowersNormPow (s + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) := by
  intro h
  exact green_56_s_four_false (h 4 (by decide))

#print axioms Green56.real_cost
#print axioms Green56.green_56_s_four_false
#print axioms Green56.green_56_false

end Green56
