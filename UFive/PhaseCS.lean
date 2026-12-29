-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Calculus

@[expose] public section

/-!
Two applications of Cauchy–Schwarz. All averages are uniform on the full product.
The first pairing uses `u, u+h` and the base point `z=x+u`.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace UFive

variable {V : Type*} [AddCommGroup V] [Fintype V]

def paired (w : V → V → ℂ) (h u z : V) : ℂ :=
  w u (z-u) * conj (w (u+h) (z-u))

theorem first_square (f : V → ℂ) (w : V → V → ℂ) :
    (↑(𝔼 x, ‖𝔼 u, f (x+u) * w u x‖^2) : ℂ) =
      𝔼 h, 𝔼 z, (f z * conj (f (z+h))) * 𝔼 u, paired w h u z := by
  rw [Complex.ofReal_expect]
  simp_rw [mean_norm_sq]
  rw [mean_comm]
  calc
    _ = 𝔼 u, 𝔼 h, 𝔼 z, (f z * conj (f (z+h))) * paired w h u z := by
      refine mean_congr fun u => ?_
      rw [mean_comm]
      rw [← mean_shift u (fun t => 𝔼 x, f (x+u) * w u x * conj (f (x+t) * w t x))]
      refine mean_congr fun h => ?_
      refine Fintype.expect_equiv (Equiv.addRight u) _ _ (fun x => ?_)
      change f (x+u) * w u x * conj (f (x+(u+h)) * w (u+h) x) =
        f (x+u) * conj (f (x+u+h)) * paired w h u (x+u)
      rw [paired, add_sub_cancel_right, map_mul, add_assoc]
      ring
    _ = _ := by
      rw [mean_comm]
      refine mean_congr fun h => ?_
      rw [mean_comm]
      simp only [Finset.mul_expect]

omit [AddCommGroup V] in
theorem second_square (g : V → V → V → ℂ) :
    𝔼 h, 𝔼 z, ‖𝔼 u, g h u z‖^2 ≤
      𝔼 h, 𝔼 u, 𝔼 v, ‖𝔼 z, g h u z * conj (g h v z)‖ := by
  apply mean_mono
  intro h
  have H (z : V) : ‖𝔼 u, g h u z‖^2 =
      (𝔼 u, 𝔼 v, g h u z * conj (g h v z)).re :=
    congrArg Complex.re (mean_norm_sq (fun u => g h u z))
  simp_rw [H]
  rw [← Complex.re_expect, mean_comm, Complex.re_expect]
  apply mean_mono
  intro u
  rw [mean_comm, Complex.re_expect]
  exact mean_mono fun _ => Complex.re_le_norm _

theorem discard_pair (f g : V → V → ℂ) (hf : ∀ i j, ‖f i j‖ ≤ 1) :
    ‖𝔼 i, 𝔼 j, f i j * g i j‖^2 ≤ 𝔼 i, 𝔼 j, ‖g i j‖^2 := by
  simpa only [mean_pair] using
    discard (fun z : V × V => f z.1 z.2) (fun z => g z.1 z.2) (fun _ => hf _ _)

theorem weighted_cs {f : V → ℂ} (hf : OneBounded f) (w : V → V → ℂ) :
    ‖𝔼 u, 𝔼 x, deriv u f x * w u x‖^4 ≤
      𝔼 h, 𝔼 u, 𝔼 v, ‖𝔼 z, paired w h u z * conj (paired w h v z)‖ := by
  have h₁ : ‖𝔼 u, 𝔼 x, deriv u f x * w u x‖^2 ≤
      𝔼 x, ‖𝔼 u, f (x+u) * w u x‖^2 := by
    rw [mean_comm]
    have H (x : V) : 𝔼 u, deriv u f x * w u x = conj (f x) * 𝔼 u, f (x+u) * w u x := by
      rw [Finset.mul_expect]
      exact mean_congr fun u => by rw [deriv]; ring
    simp_rw [H]
    exact discard _ _ fun x => by rw [Complex.norm_conj]; exact hf x
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  rw [← Complex.norm_of_nonneg (mean_nonneg (fun x => sq_nonneg ‖𝔼 u, f (x+u) * w u x‖)),
    first_square]
  apply le_trans _ (second_square (paired w))
  refine discard_pair (fun h z => f z * conj (f (z+h))) _ ?_
  intro h z
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

def Active (X : V → Prop) (h u v : V) : Prop :=
  (X u ∧ X (u+h)) ∧ (X v ∧ X (v+h))

def gap (P : V → V → UnitAddCircle) (h u v : V) : V → UnitAddCircle :=
  ((fun z => P (u+h) (z-u)) - (fun z => P u (z-u))) -
    ((fun z => P (v+h) (z-v)) - (fun z => P v (z-v)))

def masked (X : V → Prop) (P : V → V → UnitAddCircle) (u x : V) : ℂ :=
  (ind (X u) : ℂ) * phase (-P u x)

def score (X : V → Prop) (P : V → V → UnitAddCircle) (h u v : V) : ℝ :=
  ind (Active X h u v) * ‖𝔼 z, phase (gap P h u v z)‖

theorem ind_and (E F : Prop) : ind (E ∧ F) = ind E * ind F := by
  by_cases h : E <;> simp [h]

omit [Fintype V] in
theorem paired_mask (X : V → Prop) (P : V → V → UnitAddCircle) (h u z : V) :
    paired (masked X P) h u z =
      (ind (X u ∧ X (u+h)) : ℂ) * phase (P (u+h) (z-u) - P u (z-u)) := by
  simp only [paired, masked, map_mul, Complex.conj_ofReal, phase_neg,
    starRingEnd_self_apply, ind_and, Complex.ofReal_mul, phase_sub]
  ring

theorem score_eq (X : V → Prop) (P : V → V → UnitAddCircle) (h u v : V) :
    ‖𝔼 z, paired (masked X P) h u z * conj (paired (masked X P) h v z)‖ =
      score X P h u v := by
  have H (z : V) : paired (masked X P) h u z * conj (paired (masked X P) h v z) =
      (ind (Active X h u v) : ℂ) * phase (gap P h u v z) := by
    simp only [paired_mask, map_mul, Complex.conj_ofReal, gap, Pi.sub_apply,
      phase_sub, Active, ind_and, Complex.ofReal_mul]
    ring
  simp_rw [H]
  rw [← Finset.mul_expect, norm_mul, Complex.norm_of_nonneg (ind_nonneg _), score]

theorem phase_cs {f : V → ℂ} (hf : OneBounded f) (X : V → Prop)
    (P : V → V → UnitAddCircle) :
    ‖𝔼 u, (ind (X u) : ℂ) * corr (deriv u f) (P u)‖^4 ≤
      𝔼 h, 𝔼 u, 𝔼 v, score X P h u v := by
  have H (u : V) : 𝔼 x, deriv u f x * masked X P u x =
      (ind (X u) : ℂ) * corr (deriv u f) (P u) := by
    rw [corr, Finset.mul_expect]
    exact mean_congr fun x => by rw [masked]; ring
  simpa only [H, score_eq] using weighted_cs hf (masked X P)

theorem score_le_one (X : V → Prop) (P : V → V → UnitAddCircle) (h u v : V) :
    score X P h u v ≤ 1 := by
  rw [score]
  by_cases e : Active X h u v
  · rw [ind_of_true e, one_mul]
    exact (mean_norm_le _).trans (Finset.expect_le Finset.univ_nonempty fun _ _ =>
      (norm_phase _).le)
  · rw [ind_of_false e, zero_mul]
    exact zero_le_one

end UFive
