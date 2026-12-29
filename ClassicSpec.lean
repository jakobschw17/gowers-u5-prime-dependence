-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import Mathlib

@[expose] public section

/-!
The fixed-prime form of the inverse problem in order five when p > 4.
This statement deliberately uses an ordinary polynomial with an explicit
degree bound and the standard additive character from Mathlib. It imports
no local definition of phase, degree, Gowers norm or cube.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Classic

def delta {G : Type*} [AddCommGroup G] (h : G) (f : G → ℂ) (x : G) : ℂ :=
  f (x+h) * conj (f x)

def moment {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) : ℝ :=
  (𝔼 h : Fin 5 → G, 𝔼 x,
    delta (h 4) (delta (h 3) (delta (h 2) (delta (h 1) (delta (h 0) f)))) x).re

def PowerBound : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], 4 < p → ∃ C : ℕ, 1 ≤ C ∧
    ∀ n : ℕ, ∀ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 ≤ δ → δ^32 ≤ moment f →
      ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 4 ∧
        δ^C ≤ ‖𝔼 x, f x * ZMod.stdAddChar (-MvPolynomial.eval x P)‖

end Classic
