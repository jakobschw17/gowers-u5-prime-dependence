-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Density

@[expose] public section

/-!
Compression of a linear family of matrices. We use only two translates, including
in characteristic two. Their ranges contain both the pivot range in their sum
and the image of the pivot kernel in their intersection. Rank-nullity then pays
for the two restrictions by the drop in mean rank.
-/

noncomputable section

open scoped BigOperators
open Module

namespace UFive

variable {p : ℕ} [Fact p.Prime] {A B C : Type*}
  [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [AddCommGroup C] [Module (ZMod p) C]

abbrev Family (p : ℕ) (A B C : Type*) [AddCommGroup A] [Module (ZMod p) A]
    [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup C] [Module (ZMod p) C] :=
  A →ₗ[ZMod p] B →ₗ[ZMod p] C

variable [FiniteDimensional (ZMod p) C]

theorem projected_rank (Q : C →ₗ[ZMod p] C) (D : Submodule (ZMod p) C) :
    finrank (ZMod p) (D.map Q) + finrank (ZMod p) ↥(D ⊓ Q.ker) = finrank (ZMod p) D := by
  rw [← Submodule.map_comap_subtype D Q.ker, Submodule.finrank_map_subtype_eq,
    ← LinearMap.ker_domRestrict, ← LinearMap.range_domRestrict]
  exact (Q.domRestrict D).finrank_range_add_finrank_ker

theorem preimage_cost (Q : C →ₗ[ZMod p] C) (W : Submodule (ZMod p) C) :
    finrank (ZMod p) (W.comap Q) ≤ finrank (ZMod p) W + finrank (ZMod p) Q.ker := by
  rw [← projected_rank Q (W.comap Q)]
  exact Nat.add_le_add (Submodule.finrank_mono (Submodule.map_comap_le _ _))
    (Submodule.finrank_mono inf_le_right)

/-- Compress the domain to the pivot kernel and the codomain modulo the pivot range. -/
theorem rank_drop (M N : B →ₗ[ZMod p] C) (P : B →ₗ[ZMod p] B) (Q : C →ₗ[ZMod p] C)
    (hp : P.range = M.ker) (hq : Q.ker = M.range) :
    2 * rk (Q.comp (N.comp P)) + rk M ≤ rk N + rk (N+M) := by
  let R := N.range ⊔ (N+M).range
  let I := N.range ⊓ (N+M).range
  let D := (N.comp P).range
  have hd : D ≤ I := by
    rintro _ ⟨x, rfl⟩
    have H : M (P x) = 0 := LinearMap.mem_ker.mp (hp ▸ P.mem_range_self x)
    refine ⟨N.mem_range_self _, P x, ?_⟩
    rw [LinearMap.add_apply, H, add_zero]
    rfl
  have hm : M.range ≤ R := by
    rintro _ ⟨x, rfl⟩
    have h₀ : N x ∈ R := (le_sup_left : N.range ≤ R) (N.mem_range_self _)
    have h₁ : (N+M) x ∈ R := (le_sup_right : (N+M).range ≤ R) ((N+M).mem_range_self _)
    simpa only [LinearMap.add_apply, add_sub_cancel_left] using R.sub_mem h₁ h₀
  have hd' : D ≤ R := hd.trans (inf_le_left.trans le_sup_left)
  have h₁ : rk (Q.comp (N.comp P)) ≤ finrank (ZMod p) I := by
    rw [rk, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono hd)
  have h₂ : rk (Q.comp (N.comp P)) + rk M ≤ finrank (ZMod p) R := by
    rw [rk, LinearMap.range_comp]
    have H := projected_rank Q R
    rw [hq, inf_eq_right.mpr hm] at H
    rw [← H]
    have hb : finrank (ZMod p) (D.map Q) ≤ finrank (ZMod p) (R.map Q) :=
      Submodule.finrank_mono (Submodule.map_mono hd')
    exact Nat.add_le_add hb le_rfl
  have hs : finrank (ZMod p) R + finrank (ZMod p) I = rk N + rk (N+M) :=
    Submodule.finrank_sup_add_finrank_inf_eq _ _
  omega

variable [Fintype A]

def meanRank (T : Family p A B C) : ℝ := 𝔼 a, (rk (T a) : ℝ)

def compressed (T : Family p A B C) (P : B →ₗ[ZMod p] B) (Q : C →ₗ[ZMod p] C) :
    Family p A B C :=
  (AddMonoidHom.mk' (fun a => Q.comp ((T a).comp P)) (by
    intro x y
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add])).toZModLinearMap p

theorem mean_drop (T : Family p A B C) (a : A) (P : B →ₗ[ZMod p] B) (Q : C →ₗ[ZMod p] C)
    (hp : P.range = (T a).ker) (hq : Q.ker = (T a).range) :
    2 * meanRank (compressed T P Q) + (rk (T a) : ℝ) ≤ 2 * meanRank T := by
  have H : (𝔼 x, (2 * (rk (compressed T P Q x) : ℝ) + (rk (T a) : ℝ))) ≤
      (𝔼 x, ((rk (T x) : ℝ) + (rk (T (x+a)) : ℝ))) := by
    apply mean_mono
    intro x
    rw [map_add]
    exact_mod_cast rank_drop (T a) (T x) P Q hp hq
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, mean_shift' a (fun x => (rk (T x) : ℝ)), ← two_mul] at H
  exact H

omit [FiniteDimensional (ZMod p) C] in
theorem meanRank_lt {T S : Family p A B C} (h : meanRank S < meanRank T) :
    (∑ a, rk (S a)) < ∑ a, rk (T a) := by
  unfold meanRank at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    div_lt_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

variable [FiniteDimensional (ZMod p) B]

/-- Every matrix in the family sends a common large subspace into a common small
subspace. The total cost is at most four times the original mean rank. -/
theorem mean_rank_cuts (T : Family p A B C) :
    ∃ (U : Submodule (ZMod p) B) (W : Submodule (ZMod p) C),
      (codim U : ℝ) + finrank (ZMod p) W ≤ 4 * meanRank T ∧
      ∀ a x, x ∈ U → T a x ∈ W := by
  generalize hn : (∑ a, rk (T a)) = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases h : ∀ a, T a = 0
    · refine ⟨⊤, ⊥, ?_, by intro a x _; simp [h]⟩
      have h₀ : 0 ≤ meanRank T := mean_nonneg fun _ => Nat.cast_nonneg _
      simpa only [codim, finrank_top, Nat.sub_self, finrank_bot, Nat.cast_zero, add_zero] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) h₀
    obtain ⟨a, ha⟩ := not_forall.mp h
    obtain ⟨J, hj⟩ := (T a).ker.exists_isCompl
    obtain ⟨K, hk⟩ := (T a).range.exists_isCompl
    let P := (T a).ker.projection J hj
    let Q := K.projection (T a).range hk.symm
    let S := compressed T P Q
    have hp : P.range = (T a).ker := Submodule.range_projection hj
    have hq : Q.ker = (T a).range := Submodule.ker_projection hk.symm
    have hd : 2 * meanRank S + (rk (T a) : ℝ) ≤ 2 * meanRank T := mean_drop T a P Q hp hq
    have hpos : (0 : ℝ) < rk (T a) := by
      exact_mod_cast Nat.pos_of_ne_zero
        (show rk (T a) ≠ 0 from (Submodule.finrank_eq_zero.not.mpr
          (LinearMap.range_eq_bot.not.mpr ha)))
    have hlt : meanRank S < meanRank T := by linarith
    have hs : (∑ x, rk (S x)) < n := (meanRank_lt hlt).trans_eq hn
    obtain ⟨U, W, hcost, hw⟩ := ih _ hs S rfl
    refine ⟨U ⊓ (T a).ker, W.comap Q, ?_, ?_⟩
    · have hU := codim_inf U (T a).ker
      rw [codim_ker] at hU
      have hW := preimage_cost Q W
      rw [hq] at hW
      have b : ((codim (U ⊓ (T a).ker) : ℝ) + finrank (ZMod p) (W.comap Q)) ≤
          ((codim U : ℝ) + rk (T a)) + (finrank (ZMod p) W + (rk (T a) : ℝ)) := by
        exact_mod_cast Nat.add_le_add hU hW
      linarith
    · intro x y hy
      have H : Q (T x (P y)) ∈ W := hw x y hy.1
      rw [Submodule.projection_apply_of_mem_left hj hy.2] at H
      exact H

end UFive
