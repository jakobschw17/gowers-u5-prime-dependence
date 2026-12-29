-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Partition
public import UFive.PhaseCS

@[expose] public section

/-!
The three inputs to the reduction. These are propositions, never declarations of
their truth. All costs and losses are uniform in dimension. `q p r` means `p⁻ʳ`.
-/

noncomputable section

open scoped BigOperators

namespace UFive

def defect {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (M : V → W) (h u v : V) : W := (M (u+h) - M u) - (M (v+h) - M v)

def Good {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (X : V → Prop) (M : V → Form p V 3) (r : ℕ) (h u v : V) : Prop :=
  Active X h u v ∧ Part (defect M h u v) r

/-- Polynomial inverse theorem for the ordinary fourth Gowers norm.
The interval is open at 1/2. -/
def OrderFour (p c : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n : ℕ) (f : Vec p n → ℂ) (δ : ℝ), OneBounded f →
    0 < δ → δ < 1/2 → δ^16 ≤ mass 4 f →
      ∃ P : Vec p n → UnitAddCircle, Degree 3 P ∧ δ^c ≤ ‖corr f P‖

/-- The trilinear affine input, specialized to four copies of the same space.
M is extended arbitrarily off X. Only quadruples within X count. Ordered
quadruples are parametrized by (u+h,u,v+h,v), with signs (+,−,−,+).
Partition rank in order three is slice rank. -/
def AffineThree (p a : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n r : ℕ), 1 ≤ r →
    ∀ (X : Vec p n → Prop) (M : Vec p n → Form p (Vec p n) 3),
      q p r ≤ 𝔼 h, 𝔼 u, 𝔼 v, ind (Good X M r h u v) →
        ∃ (C : Form p (Vec p n) 3) (L : Vec p n →ₗ[ZMod p] Form p (Vec p n) 3),
          q p (a*r) ≤ 𝔼 u, ind (X u ∧ Part (M u - (C + L u)) (a*r))

/-- Order-four structural input. A large twist is close in partition rank to
a fourth top difference. The structural input makes no correlation claim. -/
def Quartic (p b : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n r : ℕ), 1 ≤ r →
    ∀ (f : Vec p n → ℂ) (A : Form p (Vec p n) 4), OneBounded f → q p r ≤ twist f A →
      ∃ (Q : Vec p n → UnitAddCircle) (T : Form p (Vec p n) 4),
        Top Q T ∧ Part (A-T) (b*r)

/-- A weaker structural input suffices. Here the remaining error only needs
large bias. This is proved unconditionally below the characteristic. -/
def QuarticBias (p b : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n r : ℕ), 1 ≤ r →
    ∀ (f : Vec p n → ℂ) (A : Form p (Vec p n) 4), OneBounded f → q p r ≤ twist f A →
      ∃ (Q : Vec p n → UnitAddCircle) (T : Form p (Vec p n) 4),
        Top Q T ∧ q p (b*r) ≤ bias (A-T)

theorem Quartic.to_bias {p b : ℕ} [Fact p.Prime] (h : Quartic p b) : QuarticBias p b := by
  intro n r hr f A hf ht
  obtain ⟨Q, T, hQ, hpart⟩ := h n r hr f A hf ht
  exact ⟨Q, T, hQ, hpart.bias_bound⟩

/-- Desired polynomial correlation in the closed range 0 < δ ≤ 1/2. -/
def OrderFive (p C : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n : ℕ) (f : Vec p n → ℂ) (δ : ℝ), OneBounded f →
    0 < δ → δ ≤ 1/2 → δ^32 ≤ mass 5 f →
      ∃ P : Vec p n → UnitAddCircle, Degree 4 P ∧ δ^C ≤ ‖corr f P‖

end UFive
