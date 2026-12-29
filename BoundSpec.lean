-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import ClassicSpec

@[expose] public section

/-!
Prime dependence in the fifth norm. ClassicSpec imports only Mathlib and defines
the unrolled fifth moment. Here quartics may take values in the group ℝ/ℤ.
-/

noncomputable section

open scoped BigOperators

namespace Obstruction

def change {V : Type} [AddCommGroup V] (u : V) (P : V → UnitAddCircle) (x : V) :=
  P (x+u) - P x

def quartic {V : Type} [AddCommGroup V] (P : V → UnitAddCircle) : Prop :=
  ∀ a b c d e x : V, change e (change d (change c (change b (change a P)))) x = 0

def correlation {V : Type} [Fintype V] (f : V → ℂ) (P : V → UnitAddCircle) : ℝ :=
  ‖𝔼 x, f x * ((-P x).toCircle : ℂ)‖

abbrev Block (p n : ℕ) := Fin n → ZMod p
abbrev FourBlocks (p n : ℕ) := Block p n × Block p n × Block p n × Block p n

def Examples : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ t : ℕ, 1 ≤ t → 4*t^2 ≤ p → p ≤ 16*t^2 →
    ∀ n : ℕ, ∃ f : FourBlocks p n → ℂ,
      (∀ x, ‖f x‖ ≤ 1) ∧ ((1/16:ℝ)^n)^32 ≤ Classic.moment f ∧
      ∀ P : FourBlocks p n → UnitAddCircle, quartic P →
        correlation f P ^ 32 ≤ (4/(t:ℝ))^n

def HasPower (p C : ℕ) [Fact p.Prime] (A : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Fintype V] [Module (ZMod p) V] (f : V → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → δ^32 ≤ Classic.moment f →
      ∃ P : V → UnitAddCircle, quartic P ∧ A * δ^C ≤ correlation f P

def Necessary : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], ∀ (C : ℕ) (A : ℝ), 0 < A → HasPower p C A →
      p ≤ 2^(8+256*C)

def NonUniform : Prop :=
  ¬ ∃ C : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], 4 < p → ∃ A : ℝ, 0 < A ∧ HasPower p C A

end Obstruction
