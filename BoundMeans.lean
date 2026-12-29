-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundDigits
public import UFive.Calculus

@[expose] public section

noncomputable section

open scoped BigOperators
open Classical UFive

namespace Obstruction

variable {p t n : ℕ} [Fact p.Prime]

def support (p t n : ℕ) (g : FourBlocks p n) : Prop := g.1 ∈ domain p t n

theorem on_domain (h : 4*t^2 ≤ p) {K : Type*} [AddCommMonoid K] (f : Block p n → K) :
    (∑ x, if x ∈ domain p t n then f x else 0) = ∑ q : Pair t n, f (encode p q) := by
  symm
  apply Fintype.sum_of_injective (encode p) (encode_inj h)
  · intro x hx
    exact ite_eq_right hx
  · intro q
    exact (ite_eq_left (show encode p q ∈ domain p t n from ⟨q,rfl⟩)).symm

theorem card_pair (t n : ℕ) : Fintype.card (Pair t n) = (t^2)^n := by
  simp only [Pair, Digits, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, sq, mul_pow]

theorem card_block (p n : ℕ) [NeZero p] : Fintype.card (Block p n) = p^n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem drop_factor (h : 4*t^2 ≤ p) (f : Block p n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, if x ∈ domain p t n then f x else 0) ≤ 𝔼 q : Pair t n, f (encode p q) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, on_domain h f]
  have hcard := Fintype.card_le_of_injective _ (encode_inj (n := n) h)
  have hc : 0 < Fintype.card (Block p n) := Fintype.card_pos
  rcases Nat.eq_zero_or_pos (Fintype.card (Pair t n)) with z|z
  · have := Fintype.card_eq_zero_iff.mp z
    simp
  exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun x _ => hf _) (by positivity)
    (by exact_mod_cast hcard)

theorem density (h : 4*t^2 ≤ p) :
    (𝔼 g : FourBlocks p n, if support p t n g then (1:ℂ) else 0) = ((t:ℂ)^2 / p)^n := by
  rw [mean_pair]
  change (𝔼 i : Block p n, 𝔼 _ : Block p n × Block p n × Block p n,
    if i ∈ domain p t n then (1:ℂ) else 0) = _
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, on_domain h (fun _ => (1:ℂ))]
  simp [div_pow, sq, mul_pow]

theorem density_lower (h : 4*t^2 ≤ p) (hp : p ≤ 16*t^2) :
    (1/16:ℝ)^n ≤ ‖𝔼 g : FourBlocks p n, if support p t n g then (1:ℂ) else 0‖ := by
  rw [density h, norm_pow, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply pow_le_pow_left₀ (by norm_num)
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).pos)]
  rw [one_mul,mul_comm]
  exact_mod_cast hp

end Obstruction
