-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import Mathlib

@[expose] public section

/-!
Standalone target. A Boolean word selects a subset of directions, with one
factor for each of the 32 vertices. The normalized cube average is the 32nd
power of the U⁵ norm. UnitAddCircle is ℝ/ℤ in Mathlib.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace U5Challenge

abbrev Space (p n : ℕ) := Fin n → ZMod p

variable {V : Type*} [AddCommGroup V] {k : ℕ}

def weight (ε : Fin k → Bool) : ℕ :=
  ∑ i, if ε i then 1 else 0

def vertex (x : V) (h : Fin k → V) (ε : Fin k → Bool) : V :=
  x + ∑ i, if ε i then h i else 0

def product (f : V → ℂ) (h : Fin k → V) (x : V) : ℂ :=
  ∏ ε : Fin k → Bool,
    if Even (weight ε) then f (vertex x h ε) else conj (f (vertex x h ε))

def alternating (P : V → UnitAddCircle) (h : Fin k → V) (x : V) : UnitAddCircle :=
  ∑ ε : Fin k → Bool,
    if Even (weight ε) then P (vertex x h ε) else -P (vertex x h ε)

/-- Fixed exponent, uniform over every finite dimension, including dimension zero. -/
def Statement (p C : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n : ℕ) (f : Space p n → ℂ) (δ : ℝ), (∀ x, ‖f x‖ ≤ 1) →
    0 < δ → δ ≤ 1/2 →
    δ^32 ≤ (𝔼 h : Fin 5 → Space p n, 𝔼 x, product f h x).re →
    ∃ P : Space p n → UnitAddCircle,
      (∀ (h : Fin 5 → Space p n) (x : Space p n), alternating P h x = 0) ∧
        δ^C ≤ ‖𝔼 x, f x * conj ((P x).toCircle : ℂ)‖

/-- Polynomial inverse theorem for the ordinary U⁵ norm, in all prime characteristics.
The exponent may depend on the prime alone. -/
def Target : Prop := ∀ p : ℕ, ∀ [Fact p.Prime], ∃ C : ℕ, 1 ≤ C ∧ Statement p C

end U5Challenge
