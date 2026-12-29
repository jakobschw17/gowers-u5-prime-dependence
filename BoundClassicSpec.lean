-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import ClassicSpec

@[expose] public section

/-! Prime dependence for the *same* ordinary polynomial target as Classic.PowerBound.
Allow an arbitrary positive prefactor and only require the bound below 1/2. -/

noncomputable section

open scoped BigOperators

namespace Classic

def WithPrefactor (p C : ℕ) [Fact p.Prime] (A : ℝ) : Prop :=
  ∀ n : ℕ, ∀ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → δ^32 ≤ moment f →
      ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 4 ∧
        A * δ^C ≤ ‖𝔼 x, f x * ZMod.stdAddChar (-MvPolynomial.eval x P)‖

def PrimeCost : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ (C : ℕ) (A : ℝ), 0 < A → WithPrefactor p C A →
      p ≤ 2^(8+256*C)

def NonUniform : Prop :=
  ¬ ∃ C : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], 4 < p → ∃ A : ℝ, 0 < A ∧ WithPrefactor p C A

end Classic
