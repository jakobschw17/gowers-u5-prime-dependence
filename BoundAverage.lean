-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundCount

@[expose] public section

/-! Average over the two free directions, whose coordinates are independent. -/

noncomputable section

open scoped BigOperators
open Classical UFive

namespace Obstruction

variable {p n t : ℕ} [Fact p.Prime]

theorem mean_product (f : Fin n → ZMod p → ℝ) :
    (𝔼 x : Block p n, ∏ i, f i (x i)) = ∏ i, 𝔼 z, f i z := by
  simp only [Fintype.expect_eq_sum_div_card,card_block,ZMod.card,Nat.cast_pow,
    Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem base_bound (ht : 1 ≤ t) (h : 4*t^2 ≤ p) :
    (𝔼 u : ZMod p, 𝔼 v, (size t u v : ℝ)) ≤ 2 := by
  have hh : 2*(t:ℝ) < p := by exact_mod_cast small_t ht h
  have hz : (𝔼 u : ZMod p, if u = 0 then (t:ℝ) else 0) = (t:ℝ)/p := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  calc
    _ ≤ 𝔼 u : ZMod p, 𝔼 v : ZMod p,
        ((1:ℝ) + (if u = 0 then (t:ℝ) else 0) + (if v = 0 then (t:ℝ) else 0)) := by
      refine mean_mono fun u => mean_mono fun v => ?_
      by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [size,hu,hv]
      linarith
    _ = 1 + t / (p:ℝ) + t / (p:ℝ) := by
      simp only [Finset.expect_add_distrib,Fintype.expect_const,hz]
    _ ≤ 2 := by
      have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      linarith [(div_lt_iff₀ hp).mpr (by linarith : (t:ℝ) < 1 / 2 * p)]

theorem entries_bound (ht : 1 ≤ t) (h : 4*t^2 ≤ p) :
    (𝔼 u : Block p n, 𝔼 v : Block p n, ∏ i, (size t (u i) (v i) : ℝ)) ≤ 2^n := by
  have he (u : Block p n) := mean_product (p := p) (fun i v => (size t (u i) v : ℝ))
  simp only [he]
  rw [mean_product (fun _ : Fin n => fun u : ZMod p => 𝔼 v, (size t u v : ℝ))]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (mean_nonneg fun _ => mean_nonneg fun _ => by positivity)
    (base_bound ht h) n

theorem upper (ht : 1 ≤ t) (h : 4*t^2 ≤ p)
    {P : FourBlocks p n → UnitAddCircle} (hp : quartic P) :
    correlation (exampleFn p t n) P ^ 32 ≤ (4/(t:ℝ))^n := by
  have hd : Degree 4 P := by
    intro w x
    exact hp (w 0) (w 1) (w 2) (w 3) (w 4) x
  obtain ⟨T,htop⟩ := hd.exists_top (p := p)
  let r (u v x : Block p n) := hitRate t u v (L T u v) x
  have hc : correlation (exampleFn p t n) P ^ 16 ≤
      𝔼 u, 𝔼 v, 𝔼 x, r u v x := corr_step h htop
  rw [show 32 = 16*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hc 2).trans ?_
  calc
    _ ≤ 𝔼 u, 𝔼 v, 𝔼 x, (r u v x)^2 := by
      refine (mean_sq_le _).trans (mean_mono fun u => ?_)
      exact (mean_sq_le _).trans (mean_mono fun v => mean_sq_le _)
    _ ≤ 𝔼 u : Block p n, 𝔼 v : Block p n,
        (2/(t:ℝ))^n * ∏ i, (size t (u i) (v i) : ℝ) := by
      refine mean_mono fun u => mean_mono fun v => ?_
      rw [← Fintype.expect_const (ι := Block p n)
        ((2/(t:ℝ))^n * ∏ i, (size t (u i) (v i) : ℝ))]
      exact mean_mono fun x => hit_bound u v (L T u v) x ht h
    _ ≤ (2/(t:ℝ))^n * 2^n := by
      simp only [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (entries_bound ht h) (by positivity)
    _ = (4/(t:ℝ))^n := by rw [← mul_pow]; congr 1; ring

theorem examples : Examples := by
  intro p hprime t ht h hp n
  exact ⟨exampleFn p t n,example_bounded,fifth_lower h hp,fun _ => upper ht h⟩

end Obstruction
