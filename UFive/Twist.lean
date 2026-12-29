-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Top

@[expose] public section

/-!
Multilinear twists. Slicing in a direction and averaging that direction together
with the base point gives an exact square. In particular removal of a constant
term from an affine family and transfer between two twists cost no extra powers.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace UFive

variable {p k : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- At fixed remaining arguments, a linear functional in the first argument. -/
def head (A : Form p V (k+1)) (h : Fin k → V) : V →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun u => A.curryLeft u h)
    (by intro a b; rw [map_add, add_apply])).toZModLinearMap p

theorem head_apply (A : Form p V (k+1)) (h : Fin k → V) (x : V) :
    head A h x = A.curryLeft x h := rfl

variable [Fintype V]

/-- Complex expression before taking real part. -/
def cTwist (f : V → ℂ) (A : Form p V k) : ℂ :=
  𝔼 h, 𝔼 x, cube k f h x * chi (A h)

def twist (f : V → ℂ) (A : Form p V k) : ℝ := (cTwist f A).re

def bias (A : Form p V k) : ℝ := (𝔼 h, chi (A h)).re

theorem bias_eq (A : Form p V k) : bias A = twist 1 A := by
  simp only [bias, twist, cTwist, cube_one, Pi.one_apply, one_mul, Fintype.expect_const]

theorem twist_zero (k : ℕ) (f : V → ℂ) : twist f (0 : Form p V k) = mass k f := by
  simp only [twist, cTwist, zero_apply, chi_zero, mul_one, mass]

theorem twist_phase (f : V → ℂ) {P : V → UnitAddCircle} {A : Form p V k} (h : Top P A) :
    mass k (fun x => f x * phase (P x)) = twist f A := by
  unfold Top at h
  simp only [mass, diff_phase_mul, h, twist, cTwist, chi]

theorem phase_mass {P : V → UnitAddCircle} {A : Form p V k} (h : Top P A) :
    mass k (fun x => phase (P x)) = bias A := by
  simpa only [Pi.one_apply, one_mul, ← bias_eq] using twist_phase 1 h

theorem bias_neg (A : Form p V k) : bias (-A) = bias A := by
  simp only [bias, neg_apply, chi, map_neg, phase_neg, ← mean_conj, Complex.conj_re]

theorem cTwist_succ (f : V → ℂ) (A : Form p V (k+1)) :
    cTwist f A = 𝔼 u, cTwist (deriv u f) (A.curryLeft u) := by
  unfold cTwist
  rw [mean_cons]
  simp only [cube_cons, MultilinearMap.curryLeft_apply]

theorem twist_succ (f : V → ℂ) (A : Form p V (k+1)) :
    twist f A = 𝔼 u, twist (deriv u f) (A.curryLeft u) := by
  simp only [twist, cTwist_succ, Complex.re_expect]

/-- Split the bias by orthogonality in one argument. -/
theorem mean_chi (L : V →ₗ[ZMod p] ZMod p) :
    𝔼 u, chi (L u) = (ind (L = 0) : ℂ) := by
  by_cases h : L = 0
  · rw [ind_of_true h, h]
    simp
  obtain ⟨x, hx⟩ : ∃ x, L x ≠ 0 := by
    by_contra! h0
    exact h (LinearMap.ext h0)
  rw [ind_of_false h, Complex.ofReal_zero]
  have H : (chi (L x) - 1) * (𝔼 u, chi (L u)) = 0 := by
    rw [sub_mul, one_mul, Finset.mul_expect]
    simp only [← chi_add, ← map_add]
    rw [mean_shift x (fun u => chi (L u)), sub_self]
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr (chi_eq_one.not.mpr hx))

theorem bias_succ (A : Form p V (k+1)) :
    bias A = 𝔼 h, ind (head A h = 0) := by
  unfold bias
  rw [mean_cons, mean_comm, Complex.re_expect]
  refine mean_congr fun h => ?_
  exact congrArg Complex.re (mean_chi (head A h))

/-- The extra frequency on the first variable is allowed to be arbitrary. -/
theorem weighted_square (f : V → ℂ) (A : Form p V (k+1)) (C : Form p V k)
    (L : V →ₗ[ZMod p] ZMod p) :
    𝔼 u, cTwist (deriv u f) (C + A.curryLeft u) * chi (L u) =
      𝔼 h, (↑(‖𝔼 x, cube k f h x * chi ((head A h + L) x)‖^2) : ℂ) * chi (C h) := by
  simp only [cTwist, Finset.expect_mul]
  rw [mean_comm]
  refine mean_congr fun h => ?_
  rw [← mean_deriv, Finset.expect_mul]
  refine mean_congr fun u => ?_
  rw [Finset.expect_mul]
  refine mean_congr fun x => ?_
  have HH (g : V → ℂ) (M : V →ₗ[ZMod p] ZMod p) :
      deriv u (fun y => g y * chi (M y)) x = deriv u g x * chi (M u) := by
    have hu : M u = M (x+u) - M x := by rw [map_add, add_sub_cancel_left]
    rw [hu, chi_sub]
    simp only [deriv, map_mul]
    ring
  rw [HH, cube_deriv, add_apply, LinearMap.add_apply, head_apply, chi_add, chi_add]
  ring

theorem cTwist_square (f : V → ℂ) (A : Form p V (k+1)) :
    cTwist f A = ↑(𝔼 h, ‖𝔼 x, cube k f h x * chi (head A h x)‖^2) := by
  simpa only [cTwist_succ, zero_add, add_zero, LinearMap.zero_apply, zero_apply, chi_zero, mul_one,
    Complex.ofReal_expect] using weighted_square f A 0 0

theorem twist_square (f : V → ℂ) (A : Form p V (k+1)) :
    twist f A = 𝔼 h, ‖𝔼 x, cube k f h x * chi (head A h x)‖^2 := by
  rw [twist, cTwist_square, Complex.ofReal_re]

theorem cTwist_real (f : V → ℂ) (A : Form p V (k+1)) :
    cTwist f A = ↑(twist f A) := by rw [twist_square, cTwist_square]

theorem twist_nonneg (f : V → ℂ) (A : Form p V (k+1)) : 0 ≤ twist f A := by
  rw [twist_square]
  exact mean_nonneg fun _ => sq_nonneg _

theorem bias_nonneg (A : Form p V (k+1)) : 0 ≤ bias A := by
  rw [bias_eq]
  exact twist_nonneg _ _

/-- Drop the affine offset by first averaging the index and base point. -/
theorem drop_offset (f : V → ℂ) (A : Form p V (k+1)) (C : Form p V k) :
    𝔼 u, twist (deriv u f) (C + A.curryLeft u) ≤ twist f A := by
  have H := weighted_square f A C 0
  simp only [add_zero, LinearMap.zero_apply, chi_zero, mul_one] at H
  unfold twist
  rw [← Complex.re_expect, H, Complex.re_expect, cTwist_square, Complex.ofReal_re]
  apply mean_mono
  intro h
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_chi, mul_one, Complex.norm_of_nonneg (sq_nonneg _)]

/-- A linear frequency times a positive-order sliced twist has nonnegative real mean. -/
theorem weighted_nonneg (f : V → ℂ) (A : Form p V (k+1)) (L : V →ₗ[ZMod p] ZMod p) :
    0 ≤ (𝔼 u, cTwist (deriv u f) (A.curryLeft u) * chi (L u)).re := by
  have H := weighted_square f A 0 L
  simp only [zero_add, zero_apply, chi_zero, mul_one] at H
  rw [H, Complex.re_expect]
  simp only [Complex.ofReal_re]
  exact mean_nonneg fun _ => sq_nonneg _

/-- Positive correlation with the bias of a second sliced form. Expand that bias,
retain frequencies that vanish, and discard the others using the square formula. -/
theorem sliced_transfer (f : V → ℂ) (A D : Form p V (k+1+1)) :
    twist f A * bias D ≤
      𝔼 u, twist (deriv u f) (A.curryLeft u) * bias (D.curryLeft u) := by
  have H (u : V) :
      twist (deriv u f) (A.curryLeft u) * bias (D.curryLeft u) =
        (𝔼 t, cTwist (deriv u f) (A.curryLeft u) * chi (D.curryLeft u t)).re := by
    rw [← Finset.mul_expect, cTwist_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rfl
  simp_rw [H]
  rw [← Complex.re_expect, mean_comm, Complex.re_expect, bias_succ, Finset.mul_expect]
  refine mean_mono fun t => ?_
  change twist f A * ind (head D t = 0) ≤
    (𝔼 u, cTwist (deriv u f) (A.curryLeft u) * chi (head D t u)).re
  by_cases h : head D t = 0
  · rw [ind_of_true h, h, mul_one]
    simp only [mul_one, LinearMap.zero_apply, chi_zero, ← cTwist_succ, twist, le_refl]
  · rw [ind_of_false h, mul_zero]
    exact weighted_nonneg f A (head D t)

/-- Strong transfer. No boundedness of the function or power loss is necessary. -/
theorem transfer (f : V → ℂ) (A D : Form p V (k+1)) :
    twist f A * bias D ≤ twist f (A+D) := by
  induction k generalizing f with
  | zero =>
    by_cases h : D = 0
    · simp only [h, add_zero, bias, zero_apply, chi_zero, Fintype.expect_const,
        Complex.one_re, mul_one, le_refl]
    have h0 (t : Fin 0 → V) : head D t ≠ 0 := by
      intro H
      apply h
      refine MultilinearMap.ext fun v => ?_
      have ht := congrArg (fun ℓ : V →ₗ[ZMod p] ZMod p => ℓ (v 0)) H
      rw [head_apply, MultilinearMap.curryLeft_apply, Subsingleton.elim t (Fin.tail v),
        Fin.cons_self_tail] at ht
      exact ht
    simp only [bias_succ, ind_of_false (h0 _), Fintype.expect_const, mul_zero]
    exact twist_nonneg _ _
  | succ k ih =>
    refine (sliced_transfer f A D).trans ?_
    rw [twist_succ]
    exact mean_mono fun u => ih _ (A.curryLeft u) (D.curryLeft u)

theorem transfer_sub (f : V → ℂ) (A B : Form p V (k+1)) :
    twist f A * bias (A-B) ≤ twist f B := by
  have H := transfer f A (-(A-B))
  rwa [bias_neg, neg_sub, add_sub_cancel] at H

theorem bias_sum (A B : Form p V (k+1)) :
    bias A * bias B ≤ bias (A+B) := by
  rw [bias_eq A, bias_eq (A+B)]
  exact transfer 1 A B

end UFive
