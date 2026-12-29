-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Mean

@[expose] public section

/-!
Budget arithmetic. A natural number `r` measures a cost of `p^(-r)`. Conversion to
the literal real-parameter conclusion is done only once, at the end.
-/

noncomputable section

open scoped BigOperators

namespace UFive

def q (p r : ℕ) : ℝ := ((p : ℝ)⁻¹)^r

@[simp] theorem q_zero (p : ℕ) : q p 0 = 1 := pow_zero _

theorem q_add (p r s : ℕ) : q p (r+s) = q p r * q p s := pow_add _ _ _

theorem q_mul (p r s : ℕ) : q p (r*s) = (q p r)^s := pow_mul _ _ _

theorem q_mul' (p r s : ℕ) : q p (r*s) = (q p s)^r := by rw [Nat.mul_comm, q_mul]

theorem q_one (p : ℕ) : q p 1 = (p : ℝ)⁻¹ := pow_one _

variable {p r s : ℕ} [Fact p.Prime]

theorem p_two (p : ℕ) [Fact p.Prime] : (2 : ℝ) ≤ p := by
  exact_mod_cast (Fact.out : p.Prime).two_le

theorem p_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p := by linarith [p_two p]

theorem p_inv_le_half (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ ≤ 1/2 := by
  rw [one_div]
  exact (inv_le_inv₀ (p_pos p) (by norm_num)).mpr (p_two p)

theorem p_inv_lt_one (p : ℕ) [Fact p.Prime] : (p : ℝ)⁻¹ < 1 := by
  linarith [p_inv_le_half p]

theorem q_pos (p r : ℕ) [Fact p.Prime] : 0 < q p r :=
  pow_pos (inv_pos.mpr (p_pos p)) _

theorem q_cancel (p r : ℕ) [Fact p.Prime] : q p r * (p : ℝ)^r = 1 := by
  rw [q, ← mul_pow, inv_mul_cancel₀ (p_pos p).ne', one_pow]

theorem q_le : q p r ≤ q p s ↔ s ≤ r :=
  pow_le_pow_iff_right_of_lt_one₀ (inv_pos.mpr (p_pos p)) (p_inv_lt_one p)

theorem q_le_one (p r : ℕ) [Fact p.Prime] : q p r ≤ 1 := by
  rw [← q_zero p, q_le]
  exact Nat.zero_le _

theorem q_double (p r : ℕ) [Fact p.Prime] : 2 * q p (r+1) ≤ q p r := by
  rw [q_add, q_one]
  nlinarith [mul_le_mul_of_nonneg_left (p_inv_le_half p) (q_pos p r).le]

theorem q_lt_half (p : ℕ) [Fact p.Prime] (hs : 2 ≤ s) : q p s < 1/2 := by
  refine (q_le.mpr hs).trans_lt ?_
  have h := q_double p 1
  rw [q_one] at h
  linarith [p_inv_le_half p]

/-- Simple discrete tangent bound for converting an exponential moment into a mean. -/
theorem rank_tangent (p r m : ℕ) [Fact p.Prime] :
    (m : ℝ) + 1 ≤ (r : ℝ) + q p r * (p : ℝ)^m := by
  by_cases h : r ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, q_cancel, one_mul, Nat.cast_add]
    have v : d+1 ≤ p^d :=
      (Nat.lt_two_pow_self (n := d)).trans_le (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le d)
    have w : (d : ℝ)+1 ≤ (p : ℝ)^d := by exact_mod_cast v
    linarith
  · have v : (m : ℝ)+1 ≤ r := by exact_mod_cast Nat.lt_of_not_ge h
    exact v.trans (le_add_of_nonneg_right (mul_nonneg (q_pos p r).le (by positivity)))

theorem q_heavy {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (h : q p r ≤ 𝔼 i, f i) (h1 : ∀ i, f i ≤ 1) :
    q p (r+1) ≤ 𝔼 i, ind (q p (r+1) ≤ f i) :=
  heavy (q_pos _ _) f ((q_double p r).trans h) h1

/-- A grid point between `δ^(32+p)` and `δ^32`, valid through the endpoint `δ=1/2`. -/
theorem choose_scale (p : ℕ) [Fact p.Prime] {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ r : ℕ, 1 ≤ r ∧ q p r ≤ δ^32 ∧ δ^(32+p) ≤ q p r := by
  have E : ∃ n : ℕ, q p n < δ^32 :=
    exists_pow_lt_of_lt_one (pow_pos hd _) (p_inv_lt_one p)
  have he := Nat.find_spec E
  have hn : 1 ≤ Nat.find E := by
    by_contra! h
    rw [show Nat.find E = 0 by omega, q_zero] at he
    exact he.not_ge (pow_le_one₀ hd.le (by linarith))
  refine ⟨_, hn, he.le, ?_⟩
  have hm : δ^32 ≤ q p (Nat.find E - 1) := le_of_not_gt (Nat.find_min E (by omega))
  have hp : δ^p ≤ q p 1 := by
    refine (pow_le_pow_left₀ hd.le hd' p).trans ?_
    rw [one_div, inv_pow, q_one]
    apply (inv_le_inv₀ (by positivity) (p_pos p)).mpr
    exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  rw [pow_add]
  refine (mul_le_mul hm hp (by positivity) (q_pos _ _).le).trans ?_
  rw [← q_add, Nat.sub_add_cancel hn]

end UFive
