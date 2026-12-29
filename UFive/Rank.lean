-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Compression
public import UFive.Slices

@[expose] public section

/-!
A self-contained linear comparison from trilinear analytic rank to slice rank.
We select a kernel by averaging a difference of two quantities. The resulting
integer bound `5*(r+1)` suffices for the inverse theorem, without logarithms.
-/

noncomputable section

open scoped BigOperators
open Module Classical

namespace UFive

variable {p r : ℕ} [Fact p.Prime] {A B C V : Type*}
  [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [AddCommGroup C] [Module (ZMod p) C] [AddCommGroup V] [Module (ZMod p) V]

/-- View a two-form as a map to the dual space. -/
def asMatrix (T : Form p V 2) : V →ₗ[ZMod p] Dual (ZMod p) V :=
  (AddMonoidHom.mk' (fun b => head (T.curryLeft b) 0) (by
    intro b c
    apply LinearMap.ext
    intro x
    rw [LinearMap.add_apply, map_add]
    change (T.curryLeft b + T.curryLeft c) (Fin.cons x 0) = _
    rw [add_apply]
    rfl)).toZModLinearMap p

theorem asMatrix_eval (T : Form p V 2) (b c : V) :
    asMatrix T b c = T (Fin.cons b (Fin.cons c 0)) := rfl

/-- View a three-form as a family of matrices indexed by its first slot. -/
def asFamily (T : Form p V 3) : Family p V V (Dual (ZMod p) V) :=
  (AddMonoidHom.mk' (fun a => asMatrix (T.curryLeft a)) (by
    intro a b
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [LinearMap.add_apply, LinearMap.add_apply, asMatrix_eval, map_add, add_apply,
      asMatrix_eval, asMatrix_eval])).toZModLinearMap p

theorem asFamily_eval (T : Form p V 3) (a b c : V) :
    asFamily T a b c = T (Fin.cons a (Fin.cons b (Fin.cons c 0))) := rfl

theorem asFamily_tuple (T : Form p V 3) (t : Fin 3 → V) :
    asFamily T (t 0) (t 1) (t 2) = T t := by
  rw [asFamily_eval]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem bias_three [Fintype V] (T : Form p V 3) :
    bias T = 𝔼 b, 𝔼 a, ind (asFamily T a b = 0) := by
  rw [bias, mean_cons, Complex.re_expect, mean_comm (fun b a => ind (asFamily T a b = 0))]
  refine mean_congr fun a => ?_
  rw [mean_cons, Complex.re_expect]
  refine mean_congr fun b => ?_
  rw [mean_cons]
  have H (c : V) (t : Fin 0 → V) :
      T (Fin.cons a (Fin.cons b (Fin.cons c t))) = asFamily T a b c := by
    rw [Subsingleton.elim t 0]
    rfl
  simp only [H, Fintype.expect_const, mean_chi, Complex.ofReal_re]

variable [Fintype A]

def moment (T : Family p A B C) : ℝ := 𝔼 a, (p : ℝ)^(rk (T a))

theorem moment_nonneg (T : Family p A B C) : 0 ≤ moment T :=
  mean_nonneg fun _ => by positivity

theorem moment_rank (T : Family p A B C) (h : q p r * moment T ≤ 1) :
    meanRank T ≤ r := by
  have H : (𝔼 a, ((rk (T a) : ℝ) + 1)) ≤
      𝔼 a, ((r : ℝ) + q p r * (p : ℝ)^(rk (T a))) :=
    mean_mono fun a => rank_tangent p r (rk (T a))
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    Fintype.expect_const, ← Finset.mul_expect] at H
  unfold moment at h
  unfold meanRank
  linarith

variable [Fintype B]

/-- The expected *unnormalized* moment on the random kernel is exactly one. -/
theorem kernel_moment (T : Family p A B C) :
    𝔼 b, q p (codim (T.flip b).ker) * moment (T.domRestrict (T.flip b).ker) = 1 := by
  calc
    _ = 𝔼 b, 𝔼 a, ind (T a b = 0) * (p : ℝ)^(rk (T a)) := by
      exact mean_congr fun b =>
        (subspace_mean (T.flip b).ker (fun a => (p : ℝ)^(rk (T a)))).symm
    _ = 1 := by
      rw [mean_comm]
      simp only [← Finset.expect_mul, kernel_density, q_cancel, Fintype.expect_const]

/-- The same kernel has small codimension and small conditional mean rank. -/
theorem select_kernel (T : Family p A B C)
    (h : q p r ≤ 𝔼 b, 𝔼 a, ind (T a b = 0)) :
    ∃ H : Submodule (ZMod p) A, codim H ≤ r+1 ∧ meanRank (T.domRestrict H) ≤ (r+1 : ℕ) := by
  have hm : q p r ≤ 𝔼 b, q p (codim (T.flip b).ker) :=
    h.trans_eq (mean_congr fun b => subspace_density (T.flip b).ker)
  have he : q p (r+1) ≤ 𝔼 b, (q p (codim (T.flip b).ker) -
      q p (r+1) * (q p (codim (T.flip b).ker) * moment (T.domRestrict (T.flip b).ker))) := by
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, kernel_moment]
    linarith [q_double p r]
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty he
  let H := (T.flip b).ker
  let J := moment (T.domRestrict H)
  change q p (r+1) ≤ q p (codim H) - q p (r+1) * (q p (codim H) * J) at hb
  have hp := q_pos p (r+1)
  have hd := q_pos p (codim H)
  refine ⟨H, (q_le (p := p)).mp ?_, moment_rank _ ?_⟩
  · have hJ : 0 ≤ J := moment_nonneg _
    exact hb.trans (sub_le_self _ (mul_nonneg hp.le (mul_nonneg hd.le hJ)))
  · change q p (r+1) * J ≤ 1
    apply (mul_le_mul_iff_right₀ hd).mp
    nlinarith

/-- Linear analytic-to-slice comparison, including the zero-dimensional case. -/
theorem bias_to_slice [Fintype V] (T : Form p V 3) (h : q p r ≤ bias T) :
    Part T (5 * (r+1)) := by
  rw [bias_three] at h
  obtain ⟨H, hc, hr⟩ := select_kernel (asFamily T) h
  obtain ⟨J, W, hcost, hw⟩ := mean_rank_cuts ((asFamily T).domRestrict H)
  have hK : codim W.dualCoannihilator = finrank (ZMod p) W := by
    rw [codim, ← Subspace.finrank_add_finrank_dualCoannihilator_eq W, Nat.add_sub_cancel]
  have h₀ : codim J + finrank (ZMod p) W ≤ 4 * (r+1) := by
    exact_mod_cast hcost.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  apply (three_cuts T H J W.dualCoannihilator ?_).mono
  · rw [hK]
    omega
  · intro t h0 h1 h2
    rw [← asFamily_tuple]
    exact (Submodule.mem_dualCoannihilator _).mp h2 _ (hw ⟨t 0,h0⟩ _ h1)

end UFive
