-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Calculus

@[expose] public section

/-! A sequence of subgroup Cauchy–Schwarz inequalities, with
the final average taken before its real part. -/

noncomputable section

open scoped BigOperators ComplexConjugate
open UFive

namespace Obstruction

variable {V H : Type} [AddCommGroup V] [Fintype V] [AddCommGroup H] [Fintype H]

theorem square_on (f : V → ℂ) (u : H →+ V) :
    ‖𝔼 x, f x‖ ^ 2 ≤ (𝔼 x, 𝔼 h, UFive.deriv (u h) f x).re := by
  let g (x : V) := 𝔼 h, f (x + u h)
  have he : (𝔼 x, f x) = 𝔼 x, g x := by
    unfold g
    rw [mean_comm]
    simp only [mean_shift', Fintype.expect_const]
  have hid : (↑(𝔼 x, ‖g x‖ ^ 2 : ℝ) : ℂ) = 𝔼 x, 𝔼 h, UFive.deriv (u h) f x := by
    unfold g
    rw [Complex.ofReal_expect]
    simp only [mean_norm_sq]
    suffices (𝔼 x, 𝔼 a, 𝔼 b, f (x + u a) * conj (f (x + u b))) =
        𝔼 x, 𝔼 b, 𝔼 h, UFive.deriv (u h) f (x + u b) by
      rw [this, mean_comm]
      conv_rhs => rw [mean_comm]
      simp only [mean_comm (fun x h => UFive.deriv (u h) f (x + u _))]
      simp only [mean_shift', Fintype.expect_const]
    refine mean_congr fun x => ?_
    rw [mean_comm]
    refine mean_congr fun b => ?_
    rw [← mean_shift b (fun a => f (x + u a) * conj (f (x + u b)))]
    simp only [map_add, ← add_assoc, UFive.deriv]
  rw [he, ← hid, Complex.ofReal_re]
  exact norm_mean_sq_le g

theorem pow_mean {A : Type} [Fintype A] [Nonempty A] (g : A → ℂ) (k : ℕ) :
    ‖𝔼 a, g a‖^(2^k) ≤ 𝔼 a, ‖g a‖^(2^k) := by
  induction k with
  | zero => simpa using mean_norm_le g
  | succ k ih =>
    simp only [pow_succ 2 k, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (mean_sq_le _)

theorem boost (f : V → ℂ) (u : H →+ V) (k : ℕ) :
    ‖𝔼 x, f x‖^(2*2^k) ≤ 𝔼 h, ‖𝔼 x, UFive.deriv (u h) f x‖^(2^k) := by
  rw [pow_mul]
  have h := (square_on f u).trans (Complex.re_le_norm _)
  rw [mean_comm] at h
  exact (pow_le_pow_left₀ (by positivity) h _).trans (pow_mean _ k)

theorem four_steps (f : V → ℂ) (Y Z X W : H →+ V) :
    ‖𝔼 x, f x‖^16 ≤ 𝔼 u, 𝔼 v, 𝔼 h,
      (𝔼 x, 𝔼 w, UFive.deriv (W w) (UFive.deriv (X h)
        (UFive.deriv (Z v) (UFive.deriv (Y u) f))) x).re := by
  refine (boost f Y 3).trans (mean_mono fun u => ?_)
  refine (boost _ Z 2).trans (mean_mono fun v => ?_)
  refine (boost _ X 1).trans (mean_mono fun h => ?_)
  exact square_on _ W

end Obstruction
