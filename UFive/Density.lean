-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Scale
public import UFive.Top

@[expose] public section

/-! Cardinalities and conditional averages on prime-field subspaces. -/

noncomputable section

open scoped BigOperators
open Module Classical

namespace UFive

variable {p : ℕ} [Fact p.Prime] {V W : Type*}
  [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

def codim (H : Submodule (ZMod p) V) := finrank (ZMod p) V - finrank (ZMod p) H

def rk (L : V →ₗ[ZMod p] W) := finrank (ZMod p) L.range

theorem codim_ker [FiniteDimensional (ZMod p) V] (L : V →ₗ[ZMod p] W) :
    codim L.ker = rk L := by
  rw [codim, ← L.finrank_range_add_finrank_ker, Nat.add_sub_cancel]
  rfl

theorem codim_inf [FiniteDimensional (ZMod p) V] (H J : Submodule (ZMod p) V) :
    codim (H ⊓ J) ≤ codim H + codim J := by
  unfold codim
  have h := H.finrank_sup_add_finrank_inf_eq J
  have h' := (H ⊔ J).finrank_le
  omega

variable [Fintype V]

theorem subspace_mean (H : Submodule (ZMod p) V) (f : V → ℝ) :
    𝔼 x, ind (x ∈ H) * f x = q p (codim H) * 𝔼 x : H, f x := by
  have hs : ∑ x, ind (x ∈ H) * f x = ∑ x : H, f x := by
    calc
      _ = ∑ x, if x ∈ H then f x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x ∈ H <;> simp [hx]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp) f
  have hc : (Fintype.card V : ℝ) = (p : ℝ)^(codim H) * Fintype.card H := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V),
      Module.card_eq_pow_finrank (K := ZMod p) (V := H), ZMod.card,
      Nat.cast_pow, Nat.cast_pow, ← pow_add, codim, Nat.sub_add_cancel H.finrank_le]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hs, hc, q, inv_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem subspace_density (H : Submodule (ZMod p) V) :
    𝔼 x, ind (x ∈ H) = q p (codim H) := by
  simpa only [mul_one, Fintype.expect_const] using subspace_mean H (fun _ => 1)

theorem kernel_density (L : V →ₗ[ZMod p] W) :
    𝔼 x, ind (L x = 0) = q p (rk L) := by
  rw [← codim_ker, ← subspace_density]
  exact mean_congr fun _ => rfl

theorem linear_density (L : V →ₗ[ZMod p] ZMod p) :
    q p 1 ≤ 𝔼 x, ind (L x = 0) := by
  rw [kernel_density, q_le]
  exact L.range.finrank_le.trans (Module.finrank_self _).le

end UFive
