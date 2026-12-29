-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Defect

@[expose] public section

/-!
The conditional polynomial inverse theorem. One trilinear affine invocation, two
fourth-order inverse invocations, and one structural order-four invocation suffice.
-/

noncomputable section

open scoped BigOperators

namespace UFive

variable {p a b c n r s : ℕ} [Fact p.Prime] {V : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

/-- At one derivative, change a cubic twist by a tensor of bounded slice rank. -/
theorem cubic_transfer {f : V → ℂ} {P : V → UnitAddCircle} {M N : Form p V 3}
    (ht : Top P M) (hc : q p s ≤ (corr f P).re) (hr : Part (M-N) r) :
    q p (8*s+r) ≤ twist f (-N) := by
  have H : q p (8*s) ≤ twist f (-M) := by
    rw [← twist_phase f ht.neg, q_mul']
    exact (pow_le_pow_left₀ (q_pos p s).le (hc.trans (Complex.re_le_norm _)) 8).trans
      (mean_le_mass 2 (fun x => f x * phase (-P x)))
  rw [q_add]
  apply le_trans _ (transfer_sub f (-M) (-N))
  rw [show -M - -N = -(M-N) by abel, bias_neg]
  exact mul_le_mul H hr.bias_bound (q_pos _ _).le (twist_nonneg _ _)

/-- Average over the full space. Unselected indices have nonnegative twists.
The offset is removed by the exact square identity. -/
theorem assemble_twist {f : V → ℂ} {X : V → Prop} {P : V → V → UnitAddCircle}
    {M : V → Form p V 3} (hM : ∀ u, Top (P u) (M u))
    (hP : ∀ u, X u → q p s ≤ (corr (deriv u f) (P u)).re)
    (C : Form p V 3) (L : V →ₗ[ZMod p] Form p V 3)
    (ha : q p r ≤ 𝔼 u, ind (X u ∧ Part (M u - (C + L u)) r)) :
    ∃ A : Form p V 4, q p (r + (8*s+r)) ≤ twist f A := by
  let A : Form p V 4 := LinearMap.uncurryLeft (M := fun _ => V) (-L)
  refine ⟨A, le_trans ?_ (drop_offset f A (-C))⟩
  rw [q_add]
  apply (mul_le_mul_of_nonneg_right ha (q_pos _ _).le).trans
  rw [Finset.expect_mul]
  refine mean_mono fun u => ?_
  by_cases hu : X u ∧ Part (M u - (C + L u)) r
  · rw [ind_of_true hu, one_mul]
    change q p (8*s+r) ≤ twist (deriv u f) (-C + -(L u))
    rw [← neg_add]
    exact cubic_transfer (hM u) (hP u hu.1) hu.2
  · rw [ind_of_false hu, zero_mul]
    exact twist_nonneg _ _

/-- The order-four structural theorem is used only here. -/
theorem integrate_twist (h4 : OrderFour p c) (hQ : QuarticBias p b) (hr : 2 ≤ r)
    {f : Vec p n → ℂ} (hf : OneBounded f) (A : Form p (Vec p n) 4)
    (ha : q p r ≤ twist f A) :
    ∃ P : Vec p n → UnitAddCircle, Degree 4 P ∧ q p (c*(r+b*r)) ≤ ‖corr f P‖ := by
  obtain ⟨Q, T, hT, hbias⟩ := hQ n r (by omega) f A hf ha
  let g (x : Vec p n) := f x * phase (Q x)
  have ht : q p (r+b*r) ≤ mass 4 g := by
    rw [q_add, twist_phase f hT]
    exact (mul_le_mul ha hbias (q_pos _ _).le (twist_nonneg _ _)).trans
      (transfer_sub f A T)
  have hg : (q p (r+b*r))^16 ≤ mass 4 g :=
    (pow_le_of_le_one (q_pos _ _).le (q_le_one _ _) (by norm_num : (16 : ℕ) ≠ 0)).trans ht
  obtain ⟨P, hd, he⟩ := h4 n g _ (hf.by_phase Q) (q_pos _ _)
    (q_lt_half p (by omega : 2 ≤ r+b*r)) hg
  refine ⟨P-Q, hd.raise.sub hT.degree, ?_⟩
  have H : corr f (P-Q) = corr g P := by
    apply mean_congr
    intro x
    rw [Pi.sub_apply, neg_sub, sub_eq_add_neg, phase_add, ← mul_assoc]
  rw [H, q_mul']
  exact he

/-- Starting with the cube mass at least p⁻ʳ, use this multiple of r for the
common density-and-rank parameter of the trilinear affine hypothesis. -/
def triBudget (c : ℕ) : ℕ := 205 * (2 + c*2)

/-- Resulting loss in the lower bound for the fourth-order twist. -/
def twistBudget (c a : ℕ) : ℕ := a * triBudget c + (8*(c*2) + a * triBudget c)

/-- Resulting loss in the correlation after integration. -/
def phaseBudget (c a b : ℕ) : ℕ := c * (twistBudget c a + b * twistBudget c a)

def exponent (p c a b : ℕ) : ℕ := (32+p) * phaseBudget c a b

variable {f : Vec p n → ℂ}

/-- All estimates stated at integer powers of the field size. -/
theorem reduction_grid (hc : 1 ≤ c) (h4 : OrderFour p c) (ha : AffineThree p a)
    (hb : QuarticBias p b) (hr : 1 ≤ r) (hf : OneBounded f) (hm : q p r ≤ mass 5 f) :
    ∃ P : Vec p n → UnitAddCircle, Degree 4 P ∧ q p (phaseBudget c a b * r) ≤ ‖corr f P‖ := by
  have hm' : 2 * q p (2*r) ≤ mass 5 f :=
    (mul_le_mul_of_nonneg_left ((q_le (p := p)).mpr (by omega : r+1 ≤ 2*r))
      (by norm_num : (0 : ℝ) ≤ 2)).trans ((q_double p r).trans hm)
  obtain ⟨X, P, M, hM, hX, hP⟩ := select_cubics h4 (by omega : 2 ≤ 2*r) hf hm'
  have he := energy hX hP
  have ht : 5 * (8 * (4 * (2*r + c*(2*r)) + 1) + 1) ≤ triBudget c * r := by
    rw [triBudget, Nat.mul_assoc 205, Nat.add_mul, Nat.mul_assoc c]
    omega
  have hR : 1 ≤ triBudget c * r := by omega
  obtain ⟨C, L, hL⟩ := ha n _ hR X M (many_good hf hM he ht)
  obtain ⟨A, hA⟩ := assemble_twist hM hP C L hL
  have htw : q p (twistBudget c a * r) ≤ twist f A := by
    convert hA using 2
    unfold twistBudget
    ring
  have htw' : 2 ≤ twistBudget c a * r := by
    have H : 2 ≤ twistBudget c a := by unfold twistBudget; omega
    exact H.trans (Nat.le_mul_of_pos_right _ hr)
  have h := integrate_twist h4 hb htw' hf A htw
  rw [show phaseBudget c a b * r =
      c * (twistBudget c a * r + b * (twistBudget c a * r)) by unfold phaseBudget; ring]
  exact h

theorem exponent_pos (p a b : ℕ) (hc : 1 ≤ c) : 1 ≤ exponent p c a b := by
  unfold exponent phaseBudget twistBudget
  exact Nat.succ_le_of_lt (by positivity)

/-- **Polynomial U⁵ inverse reduction**, all prime fields and all dimensions, with a
single explicit exponent independent of the dimension, function and threshold. -/
theorem reduction_bias (hc : 1 ≤ c) (h4 : OrderFour p c) (ha : AffineThree p a)
    (hb : QuarticBias p b) : OrderFive p (exponent p c a b) := by
  intro n f δ hf hd hd' hm
  obtain ⟨r, hr, hq, hδ⟩ := choose_scale p hd hd'
  obtain ⟨P, hP, he⟩ := reduction_grid hc h4 ha hb hr hf (hq.trans hm)
  refine ⟨P, hP, ?_⟩
  rw [exponent, pow_mul]
  rw [q_mul'] at he
  exact (pow_le_pow_left₀ (by positivity) hδ _).trans he

/-- The version using the stated partition-rank structural input. -/
theorem reduction (hc : 1 ≤ c) (h4 : OrderFour p c) (ha : AffineThree p a)
    (hb : Quartic p b) : OrderFive p (exponent p c a b) :=
  reduction_bias hc h4 ha hb.to_bias

end UFive
