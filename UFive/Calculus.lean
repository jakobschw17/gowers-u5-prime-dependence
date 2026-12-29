-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Mean

@[expose] public section

/-!
Multiplicative and additive finite differences, normalized cube masses, and circle phases.
The zeroth mass is the real part of the mean. Every positive mass is the standard
Gowers norm raised to the number of cube vertices.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace UFive

def phase (a : UnitAddCircle) : ℂ := a.toCircle

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (a : UnitAddCircle) : ‖phase a‖ = 1 := a.toCircle.norm_coe

theorem phase_add (a b : UnitAddCircle) : phase (a+b) = phase a * phase b := by
  simp [phase, AddCircle.toCircle_add]

theorem phase_neg (a : UnitAddCircle) : phase (-a) = conj (phase a) := by
  simp only [phase, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

theorem phase_sub (a b : UnitAddCircle) : phase (a-b) = phase a * conj (phase b) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

/-- Rotate a complex number to the nonnegative axis by a constant circle phase. -/
theorem rotate (z : ℂ) : ∃ t : UnitAddCircle, z * phase (-t) = ↑‖z‖ := by
  let t : UnitAddCircle := ↑(z.arg / (2 * Real.pi))
  have hz : ↑‖z‖ * phase t = z := by
    unfold phase t
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, mul_div_cancel₀ _ (by positivity)]
    exact Complex.norm_mul_exp_arg_mul_I z
  exact ⟨t, by rw [← hz, mul_assoc, ← phase_add, add_neg_cancel, phase_zero, mul_one, hz]⟩

variable {V : Type*}

def OneBounded (f : V → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

variable [AddCommGroup V]

def deriv (u : V) (f : V → ℂ) (x : V) : ℂ := f (x+u) * conj (f x)

def delta (u : V) (P : V → UnitAddCircle) (x : V) : UnitAddCircle := P (x+u) - P x

/-- Apply the head direction first. -/
def cube : (k : ℕ) → (V → ℂ) → (Fin k → V) → V → ℂ
  | 0, f, _ => f
  | k+1, f, h => cube k (deriv (h 0) f) (Fin.tail h)

def diff : (k : ℕ) → (V → UnitAddCircle) → (Fin k → V) → V → UnitAddCircle
  | 0, P, _ => P
  | k+1, P, h => diff k (delta (h 0) P) (Fin.tail h)

/-- Nonclassical degree, including all possible additive constants. -/
def Degree (k : ℕ) (P : V → UnitAddCircle) : Prop :=
  ∀ (h : Fin (k+1) → V) (x : V), diff (k+1) P h x = 0

variable {k : ℕ} {f : V → ℂ} {P Q : V → UnitAddCircle}

@[simp] theorem cube_cons (u : V) (f : V → ℂ) (h : Fin k → V) :
    cube (k+1) f (Fin.cons u h) = cube k (deriv u f) h := by simp [cube]

@[simp] theorem diff_cons (u : V) (P : V → UnitAddCircle) (h : Fin k → V) :
    diff (k+1) P (Fin.cons u h) = diff k (delta u P) h := by simp [diff]

theorem OneBounded.deriv (hf : OneBounded f) (u : V) : OneBounded (UFive.deriv u f) := by
  intro x
  rw [UFive.deriv, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

omit [AddCommGroup V] in
theorem OneBounded.by_phase (hf : OneBounded f) (P : V → UnitAddCircle) :
    OneBounded fun x => f x * phase (P x) := by
  intro x
  simpa only [norm_mul, norm_phase, mul_one] using hf x

theorem OneBounded.cube (hf : OneBounded f) (h : Fin k → V) : OneBounded (UFive.cube k f h) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (hf.deriv _) _

theorem deriv_comm (u v : V) (f : V → ℂ) :
    deriv u (deriv v f) = deriv v (deriv u f) := by
  funext x
  simp only [deriv, map_mul, starRingEnd_self_apply, add_right_comm x u v]
  ring

theorem cube_deriv (u : V) (f : V → ℂ) (h : Fin k → V) :
    cube k (deriv u f) h = deriv u (cube k f h) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [cube, cube, deriv_comm _ u, ih]

theorem delta_comm (u v : V) (P : V → UnitAddCircle) :
    delta u (delta v P) = delta v (delta u P) := by
  funext x
  simp only [delta, add_right_comm x u v]
  abel

theorem diff_delta (u : V) (P : V → UnitAddCircle) (h : Fin k → V) :
    diff k (delta u P) h = delta u (diff k P h) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => rw [diff, diff, delta_comm _ u, ih]

theorem diff_sub (P Q : V → UnitAddCircle) (h : Fin k → V) :
    diff k (P-Q) h = diff k P h - diff k Q h := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    have H (u : V) : delta u (P-Q) = delta u P - delta u Q := by
      funext x
      simp only [delta, Pi.sub_apply]
      abel
    rw [diff, H, ih, diff, diff]

theorem diff_translate (P : V → UnitAddCircle) (u : V) (h : Fin k → V) :
    diff k (fun x => P (x+u)) h = fun x => diff k P h (x+u) := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    have H (v : V) : delta v (fun x => P (x+u)) = fun x => delta v P (x+u) := by
      funext x
      simp only [delta, add_right_comm x v u]
    rw [diff, H, ih, diff]

theorem diff_phase_mul (f : V → ℂ) (P : V → UnitAddCircle) (h : Fin k → V) :
    cube k (fun x => f x * phase (P x)) h =
      fun x => cube k f h x * phase (diff k P h x) := by
  induction k generalizing f P with
  | zero => rfl
  | succ k ih =>
    have H (u : V) : deriv u (fun x => f x * phase (P x)) =
        fun x => deriv u f x * phase (delta u P x) := by
      funext x
      simp only [deriv, delta, phase_sub, map_mul]
      ring
    rw [cube, H, ih, cube, diff]

@[simp] theorem diff_zero (h : Fin k → V) : diff k 0 h = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H (v : V) : delta v 0 = 0 := by ext; simp [delta]
    rw [diff, H, ih]

@[simp] theorem cube_one (h : Fin k → V) : cube k 1 h = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have H (v : V) : deriv v 1 = 1 := by ext; simp [deriv]
    rw [cube, H, ih]

theorem Degree.zero : Degree k (0 : V → UnitAddCircle) := by
  intro h x
  simp

theorem Degree.sub (hP : Degree k P) (hQ : Degree k Q) : Degree k (P-Q) := by
  intro h x
  rw [diff_sub, Pi.sub_apply, hP h x, hQ h x, sub_self]

theorem Degree.neg (hP : Degree k P) : Degree k (-P) := by
  simpa only [zero_sub] using Degree.zero.sub hP

theorem Degree.add_const (hP : Degree k P) (t : UnitAddCircle) :
    Degree k (fun x => P x + t) := by
  intro h x
  have H (u : V) : delta u (fun x => P x + t) = delta u P := by
    ext
    simp [delta]
  rw [diff, H]
  exact hP h x

theorem Degree.delta (hP : Degree (k+1) P) (u : V) : Degree k (UFive.delta u P) := by
  intro h x
  simpa only [diff_cons] using hP (Fin.cons u h) x

theorem Degree.raise (hP : Degree k P) : Degree (k+1) P := by
  intro h x
  rw [diff, diff_delta, UFive.delta, hP, hP, sub_self]

variable [Fintype V]

/-- The order-`k` cube average, with no root taken. -/
def mass (k : ℕ) (f : V → ℂ) : ℝ := (𝔼 h, 𝔼 x, cube k f h x).re

def corr (f : V → ℂ) (P : V → UnitAddCircle) : ℂ :=
  𝔼 x, f x * phase (-P x)

omit [AddCommGroup V] in
theorem corr_add_const (f : V → ℂ) (P : V → UnitAddCircle) (t : UnitAddCircle) :
    corr f (fun x => P x + t) = corr f P * phase (-t) := by
  rw [corr, corr, Finset.expect_mul]
  exact mean_congr fun x => by rw [neg_add, phase_add, mul_assoc]

theorem corr_pos_phase (hP : Degree k P) :
    ∃ Q : V → UnitAddCircle, Degree k Q ∧ corr f Q = ↑‖corr f P‖ := by
  obtain ⟨t, ht⟩ := rotate (corr f P)
  exact ⟨_, hP.add_const t, (corr_add_const _ _ _).trans ht⟩

theorem mass_succ (k : ℕ) (f : V → ℂ) :
    mass (k+1) f = 𝔼 u, mass k (deriv u f) := by
  simp only [mass, mean_cons (k := k), cube_cons, Complex.re_expect]

theorem mass_le_one (hf : OneBounded f) (k : ℕ) : mass k f ≤ 1 := by
  unfold mass
  rw [Complex.re_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  rw [Complex.re_expect]
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    (Complex.re_le_norm _).trans (hf.cube h x)

/-- Autocorrelation at a uniform shift. -/
theorem mean_deriv (f : V → ℂ) :
    𝔼 u, 𝔼 x, deriv u f x = (↑(‖𝔼 x, f x‖^2) : ℂ) := by
  rw [mean_norm_sq, mean_comm, mean_comm (fun i j => f i * conj (f j))]
  exact mean_congr fun x => mean_shift x (fun y => f y * conj (f x))

theorem mass_one (f : V → ℂ) : mass 1 f = ‖𝔼 x, f x‖^2 := by
  have H (u : V) : mass 0 (deriv u f) = (𝔼 x, deriv u f x).re := by
    simp only [mass, cube, Fintype.expect_const]
  simp only [mass_succ, H, ← Complex.re_expect, mean_deriv, Complex.ofReal_re]

theorem mean_le_mass (k : ℕ) (f : V → ℂ) :
    ‖𝔼 x, f x‖ ^ (2^(k+1)) ≤ mass (k+1) f := by
  induction k generalizing f with
  | zero => simp [mass_one]
  | succ k ih =>
    rw [mass_succ, pow_succ 2, pow_mul]
    have hsq : ‖𝔼 x, f x‖^2 = 𝔼 u, (𝔼 x, deriv u f x).re := by
      rw [← Complex.re_expect, mean_deriv, Complex.ofReal_re]
    have h : ‖𝔼 x, f x‖^2 ≤ 𝔼 u, ‖𝔼 x, deriv u f x‖ := by
      rw [hsq]
      exact mean_mono fun _ => Complex.re_le_norm _
    have j (d : ℕ) (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) :
        (𝔼 i, g i)^(2^d) ≤ 𝔼 i, (g i)^(2^d) := by
      induction d generalizing g with
      | zero => simp
      | succ d hd =>
        simp only [pow_succ 2, pow_mul]
        exact (pow_le_pow_left₀ (pow_nonneg (mean_nonneg hg) _) (hd g hg) _).trans (mean_sq_le _)
    rw [← pow_mul, mul_comm, pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) h (2^(k+1))).trans
    exact (j (k+1) _ (fun _ => norm_nonneg _)).trans (mean_mono fun u => ih (deriv u f))

end UFive
