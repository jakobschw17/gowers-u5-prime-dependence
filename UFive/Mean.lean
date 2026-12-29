-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import Mathlib

@[expose] public section

/-!
Basic facts about finite averages. No probability spaces or asymptotic notation are needed.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace UFive

variable {α β K : Type*} [Fintype α] [Fintype β]

theorem mean_congr {f g : α → K} [AddCommMonoid K] [Module ℚ≥0 K]
    (h : ∀ i, f i = g i) : 𝔼 i, f i = 𝔼 i, g i :=
  Finset.expect_congr rfl fun i _ => h i

theorem mean_mono {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    𝔼 i, f i ≤ 𝔼 i, g i :=
  Finset.expect_le_expect fun i _ => h i

theorem mean_nonneg {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i

theorem mean_comm [AddCommMonoid K] [Module ℚ≥0 K] (f : α → β → K) :
    𝔼 i, 𝔼 j, f i j = 𝔼 j, 𝔼 i, f i j :=
  Finset.expect_comm ..

theorem mean_pair [Semifield K] [CharZero K] (f : α × β → K) :
    𝔼 z, f z = 𝔼 i, 𝔼 j, f (i, j) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type, ← Finset.sum_div]
  rw [div_div, mul_comm]

theorem mean_cons {k : ℕ} [Semifield K] [CharZero K] (f : (Fin (k+1) → α) → K) :
    𝔼 h, f h = 𝔼 a, 𝔼 t, f (Fin.cons a t) := by
  rw [← Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => α))
      (fun z => f (Fin.cons z.1 z.2)) f (by intro i; rfl)]
  exact mean_pair _

theorem mean_shift [AddCommGroup α] [AddCommMonoid K] [Module ℚ≥0 K] (a : α) (f : α → K) :
    𝔼 b, f (a + b) = 𝔼 b, f b :=
  Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl

theorem mean_shift' [AddCommGroup α] [AddCommMonoid K] [Module ℚ≥0 K] (a : α) (f : α → K) :
    𝔼 b, f (b + a) = 𝔼 b, f b :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ fun _ => rfl

theorem mean_conj (f : α → ℂ) : conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

theorem mean_norm_le (f : α → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ :=
  RCLike.norm_expect_le (K := ℂ)

theorem mean_norm_sq (f : α → ℂ) :
    (↑(‖𝔼 i, f i‖ ^ 2) : ℂ) = 𝔼 i, 𝔼 j, f i * conj (f j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', mean_conj, Fintype.expect_mul_expect]

theorem mean_sq_le [Nonempty α] (f : α → ℝ) :
    (𝔼 i, f i) ^ 2 ≤ 𝔼 i, (f i)^2 := by
  simpa only [mul_one, one_pow, Fintype.expect_one] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => 1)

theorem norm_mean_sq_le [Nonempty α] (f : α → ℂ) :
    ‖𝔼 i, f i‖ ^ 2 ≤ 𝔼 i, ‖f i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (mean_norm_le _) 2).trans (mean_sq_le _)

/-- Cauchy–Schwarz discarding a bounded factor. -/
theorem discard [Nonempty α] (f g : α → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖𝔼 i, f i * g i‖ ^ 2 ≤ 𝔼 i, ‖g i‖ ^ 2 := by
  refine (norm_mean_sq_le _).trans (mean_mono fun i => ?_)
  rw [norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hf i)) _

open Classical in
/-- All probabilities use the full finite sample space. -/
def ind (E : Prop) : ℝ := if E then 1 else 0

@[simp] theorem ind_of_true {E : Prop} (h : E) : ind E = 1 := ite_eq_left h
@[simp] theorem ind_of_false {E : Prop} (h : ¬ E) : ind E = 0 := ite_eq_right h

theorem ind_nonneg (E : Prop) : 0 ≤ ind E := by
  by_cases h : E <;> simp [h]

theorem ind_mono {E F : Prop} (h : E → F) : ind E ≤ ind F := by
  by_cases e : E
  · rw [ind_of_true e, ind_of_true (h e)]
  · rw [ind_of_false e]
    exact ind_nonneg _

theorem heavy [Nonempty α] {t : ℝ} (ht : 0 < t) (f : α → ℝ)
    (h : 2 * t ≤ 𝔼 i, f i) (h1 : ∀ i, f i ≤ 1) :
    t ≤ 𝔼 i, ind (t ≤ f i) := by
  have H : 𝔼 i, f i ≤ 𝔼 i, (t + ind (t ≤ f i)) := by
    refine mean_mono fun i => ?_
    by_cases e : t ≤ f i
    · rw [ind_of_true e]
      linarith [h1 i]
    · rw [ind_of_false e, add_zero]
      exact le_of_not_ge e
  rw [Finset.expect_add_distrib, Fintype.expect_const] at H
  linarith

end UFive
