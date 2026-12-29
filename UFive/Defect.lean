-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Inputs
public import UFive.Rank

@[expose] public section

/-!
Select cubic phases for the good derivatives, rotate their constants, then extract
many parallelograms of small trilinear defect using the two squarings.
-/

noncomputable section

open scoped BigOperators

namespace UFive

variable {p n c t w s R : ℕ} [Fact p.Prime]

/-- Every selected derivative has real correlation at least `q p (c*t)`.
We allow `P` to equal zero at unselected indices. -/
theorem select_cubics (h4 : OrderFour p c) (ht : 2 ≤ t) {f : Vec p n → ℂ}
    (hf : OneBounded f) (hm : 2 * q p t ≤ mass 5 f) :
    ∃ (X : Vec p n → Prop) (P : Vec p n → Vec p n → UnitAddCircle)
      (M : Vec p n → Form p (Vec p n) 3),
      (∀ u, Top (P u) (M u)) ∧ (q p t ≤ 𝔼 u, ind (X u)) ∧
        ∀ u, X u → q p (c*t) ≤ (corr (deriv u f) (P u)).re := by
  let X (u : Vec p n) := q p t ≤ mass 4 (deriv u f)
  have hc : q p t ≤ 𝔼 u, ind (X u) := by
    rw [mass_succ] at hm
    exact heavy (q_pos _ _) _ hm fun u => mass_le_one (hf.deriv u) 4
  have H (u : Vec p n) : ∃ P : Vec p n → UnitAddCircle, Degree 3 P ∧
      (X u → q p (c*t) ≤ (corr (deriv u f) P).re) := by
    by_cases h : X u
    · have hp : (q p t)^16 ≤ mass 4 (deriv u f) := by
        rw [← q_mul]
        exact (q_le.mpr (by omega : t ≤ t*16)).trans h
      obtain ⟨P, hd, he⟩ := h4 n _ _ (hf.deriv u) (q_pos p t) (q_lt_half p ht) hp
      obtain ⟨Q, hQ, hrot⟩ := corr_pos_phase (f := deriv u f) hd
      exact ⟨Q, hQ, fun _ => by rw [hrot, Complex.ofReal_re, q_mul']; exact he⟩
    · exact ⟨0, Degree.zero, fun hx => (h hx).elim⟩
  choose P hP hcorr using H
  choose M hM using fun u => Degree.exists_top (p := p) (hP u)
  exact ⟨X, P, M, hM, hc, hcorr⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
  {X : V → Prop} {P : V → V → UnitAddCircle} {M : V → Form p V 3}

theorem gap_top (hM : ∀ u, Top (P u) (M u)) (h u v : V) :
    Top (gap P h u v) (defect M h u v) := by
  simpa only [gap, defect, sub_eq_add_neg] using
    (((hM (u+h)).translate (-u)).sub ((hM u).translate (-u))).sub
      (((hM (v+h)).translate (-v)).sub ((hM v).translate (-v)))

variable [Fintype V] {f : V → ℂ}

omit [Module (ZMod p) V] in
theorem energy (hX : q p t ≤ 𝔼 u, ind (X u))
    (hP : ∀ u, X u → q p s ≤ (corr (deriv u f) (P u)).re) :
    q p (t+s) ≤ ‖𝔼 u, (ind (X u) : ℂ) * corr (deriv u f) (P u)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_expect, q_add]
  apply (mul_le_mul_of_nonneg_right hX (q_pos p s).le).trans
  rw [Finset.expect_mul]
  refine mean_mono fun u => ?_
  by_cases h : X u
  · rw [ind_of_true h, Complex.ofReal_one, one_mul, one_mul]
    exact hP u h
  · simp [h]

theorem large_score_good (hM : ∀ u, Top (P u) (M u)) {h u v : V}
    (hs : q p s ≤ score X P h u v) (hR : 5*(8*s+1) ≤ R) :
    Good X M R h u v := by
  have ha : Active X h u v := by
    by_contra ht
    rw [score, ind_of_false ht, zero_mul] at hs
    exact (q_pos p s).not_ge hs
  rw [score, ind_of_true ha, one_mul] at hs
  refine ⟨ha, (bias_to_slice (r := 8*s) _ ?_).mono hR⟩
  rw [← phase_mass (gap_top hM h u v), q_mul']
  exact (pow_le_pow_left₀ (q_pos p s).le hs 8).trans
    (mean_le_mass 2 (fun z => phase (gap P h u v z)))

/-- Ordered additive quadruples, counted in the unrestricted triple sample space.
The budget permits an additive constant in the analytic-to-slice comparison. -/
theorem many_good (hf : OneBounded f) (hM : ∀ u, Top (P u) (M u))
    (he : q p w ≤ ‖𝔼 u, (ind (X u) : ℂ) * corr (deriv u f) (P u)‖)
    (hR : 5*(8*(4*w+1)+1) ≤ R) :
    q p R ≤ 𝔼 h, 𝔼 u, 𝔼 v, ind (Good X M R h u v) := by
  let g (z : V × V × V) := score X P z.1 z.2.1 z.2.2
  have hs : q p (4*w) ≤ 𝔼 z, g z := by
    rw [q_mul']
    simp only [g, mean_pair]
    exact (pow_le_pow_left₀ (q_pos p w).le he 4).trans (phase_cs hf X P)
  have hh := q_heavy g hs (fun z => score_le_one X P z.1 z.2.1 z.2.2)
  simp only [g, mean_pair] at hh
  apply ((q_le (p := p)).mpr (by omega : 4*w+1 ≤ R)).trans
  apply hh.trans
  exact mean_mono fun _ => mean_mono fun _ => mean_mono fun _ =>
    ind_mono fun H => large_score_good hM H hR

end UFive
