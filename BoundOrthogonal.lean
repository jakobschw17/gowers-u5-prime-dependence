-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundCS
public import BoundWave

@[expose] public section

/-! Orthogonality in the fourth direction. -/

noncomputable section

open scoped BigOperators ComplexConjugate
open Classical UFive

namespace Obstruction

variable {p n t : ℕ} [Fact p.Prime]

def hit (t : ℕ) (u v : Block p n) (M : Block p n →ₗ[ZMod p] Block p n)
    (x y : Block p n) :=
  J u v (digit t y - digit t x) = M (y-x)

def hitRate (t : ℕ) (u v : Block p n) (M : Block p n →ₗ[ZMod p] Block p n)
    (x : Block p n) :=
  𝔼 q : Pair t n, ind (hit t u v M x (encode p q))

variable {T : Form p (FourBlocks p n) 4} {P : FourBlocks p n → UnitAddCircle}

theorem orthogonal (t : ℕ) (htop : Top P T) (u v h : Block p n) (g : FourBlocks p n) :
    (𝔼 w, cube 4 (fun y => exampleFn p t n y * phase ((-P) y)) (dirs u v h w) g).re ≤
    if g.1+h ∈ domain p t n then ind (hit t u v (L T u v) g.1 (g.1+h)) else 0 := by
  let q := J u v (digit t (g.1+h) - digit t g.1)
  let R := lin q - lastMap T u v h
  by_cases a : g.1 ∈ domain p t n ∧ g.1+h ∈ domain p t n
  · have eq (w : Block p n) :
        cube 4 (fun y => exampleFn p t n y * phase ((-P) y)) (dirs u v h w) g =
        chi (R w) := by
      simp only [diff_phase_mul _ (-P), mixed, ite_eq_left a, htop.neg _ _]
      change chi (lin q w) * phase (ZMod.toAddCircle (-T (dirs u v h w))) =
        chi (lin q w - T (dirs u v h w))
      rw [map_neg,phase_neg,chi_sub]
      rfl
    simp only [eq,mean_chi R,Complex.ofReal_re,ite_eq_left a.2]
    apply ind_mono
    intro he
    unfold hit
    rw [add_sub_cancel_left]
    exact extract T u v h q he
  have ez (w : Block p n) :
      cube 4 (fun y => exampleFn p t n y * phase ((-P) y)) (dirs u v h w) g = 0 := by
    simp only [diff_phase_mul _ (-P), mixed, ite_eq_right a, zero_mul]
  simp only [ez, Fintype.expect_const, Complex.zero_re]
  split
  · exact ind_nonneg _
  · exact le_rfl

theorem shifted_mean (d : 4*t^2 ≤ p) (htop : Top P T) (u v : Block p n) :
    (𝔼 h, (𝔼 g, 𝔼 w, cube 4 (fun y => exampleFn p t n y * phase ((-P) y))
          (dirs u v h w) g).re) ≤ 𝔼 x, hitRate t u v (L T u v) x := by
  simp only [Complex.re_expect]
  rw [mean_comm, mean_pair]
  apply mean_mono
  intro x
  let f (y : Block p n) := ind (hit t u v (L T u v) x y)
  have he := drop_factor d f (fun _ => ind_nonneg _)
  rw [← mean_shift x (fun y => if y ∈ domain p t n then f y else 0)] at he
  apply le_trans _ he
  rw [mean_comm]
  apply mean_mono
  intro h
  rw [← Fintype.expect_const (ι := Block p n × Block p n × Block p n)
    (if x+h ∈ domain p t n then f (x+h) else 0)]
  refine mean_mono fun j => ?_
  rw [← Complex.re_expect]
  exact orthogonal t htop u v h (x,j)

theorem corr_step (d : 4*t^2 ≤ p) (htop : Top P T) :
    correlation (exampleFn p t n) P ^ 16 ≤
      𝔼 u, 𝔼 v, 𝔼 x, hitRate t u v (L T u v) x := by
  have H := four_steps (fun y => exampleFn p t n y * phase ((-P) y)) second third first fourth
  refine H.trans (mean_mono fun u => mean_mono fun v => ?_)
  exact shifted_mean d htop u v

end Obstruction
