-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundMeans
public import UFive.Polarization

@[expose] public section

/-! Local Freiman lifting and the fifth moment. -/

noncomputable section

open scoped BigOperators ComplexConjugate
open Classical UFive

namespace Obstruction

section Local

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def moves (S : V → Prop) (φ : V → W) :=
  ∀ h : V, ∃ d : W, ∀ x : V, S x → S (x+h) → φ (x+h) = φ x + d

def restricted (S : V → Prop) (φ : V → W) (P : W → UnitAddCircle) (x : V) :=
  if S x then phase (P (φ x)) else 0

def mask (S : V → Prop) (x : V) : ℂ := if S x then 1 else 0

theorem cube_local {k : ℕ} (S : V → Prop) (φ : V → W) (P : W → UnitAddCircle)
    (hφ : moves S φ) (hP : ∀ (u : Fin k → W) x, diff k P u x = 0)
    (u : Fin k → V) :
    cube k (restricted S φ P) u = cube k (mask S) u := by
  induction k generalizing S P with
  | zero =>
    funext x
    have e : P (φ x) = 0 := hP (fun _ => 0) (φ x)
    simp [cube, restricted, mask, e]
  | succ k ih =>
    let T (x : V) := S x ∧ S (x+u 0)
    obtain ⟨d,hd⟩ := hφ (u 0)
    have hT : moves T φ := by
      intro g
      obtain ⟨s,hs⟩ := hφ g
      exact ⟨s,fun x a b => hs x a.1 b.1⟩
    have hD (v : Fin k → W) (x : W) : diff k (UFive.delta d P) v x = 0 := by
      simpa only [diff_cons] using hP (Fin.cons d v) x
    have hd1 : UFive.deriv (u 0) (restricted S φ P) = restricted T φ (UFive.delta d P) := by
      funext x
      by_cases a : S x
      · by_cases b : S (x+u 0)
        · simp only [UFive.deriv,restricted,T,a,b,and_self,ite_true,hd x a b,UFive.delta, phase_sub]
        · simp [UFive.deriv,restricted,T,b]
      · simp [UFive.deriv,restricted,T,a]
    have hd2 : UFive.deriv (u 0) (mask S) = mask T := by
      funext x
      by_cases a : S x <;> by_cases b : S (x+u 0) <;> simp [UFive.deriv,mask,T,a,b]
    rw [cube,cube,hd1,hd2]
    exact ih T _ hT hD _

end Local

variable {p n t : ℕ} [Fact p.Prime]

def liftDigits (t : ℕ) (g : FourBlocks p n) : FourBlocks p n := (digit t g.1,g.2)

theorem lift_moves (h : 4*t^2 ≤ p) : moves (support p t n) (liftDigits t) := by
  intro u
  by_cases e : ∃ g, support p t n g ∧ support p t n (g+u)
  · obtain ⟨g,b,c⟩ := e
    refine ⟨liftDigits t (g+u) - liftDigits t g,fun x a d => ?_⟩
    have H := digit_freiman h d b a c (by simp; abel)
    apply Prod.ext
    · change digit t (x+u).1 = digit t x.1 + (digit t (g+u).1 - digit t g.1)
      exact (eq_sub_of_add_eq H).trans (by abel)
    · change (x+u).2 = x.2 + ((g+u).2 - g.2)
      simp
  exact ⟨0,fun x a b => False.elim (e ⟨x,a,b⟩)⟩

def multilinear (p n : ℕ) [Fact p.Prime] : Form p (FourBlocks p n) 4 where
  toFun g := ∑ i, (g 0).1 i * (g 1).2.1 i * (g 2).2.2.1 i * (g 3).2.2.2 i
  map_update_add' := by
    intro inst g j x y
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    subst inst
    fin_cases j <;> simp [mul_add, add_mul]
  map_update_smul' := by
    intro inst g j c x
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    subst inst
    fin_cases j <;> simp [smul_eq_mul] <;> ring

def exampleFn (p t n : ℕ) [Fact p.Prime] : FourBlocks p n → ℂ :=
  restricted (support p t n) (liftDigits t) (diagonal (multilinear p n))

theorem example_bounded (x : FourBlocks p n) : ‖exampleFn p t n x‖ ≤ 1 := by
  unfold exampleFn restricted
  split <;> simp

set_option maxHeartbeats 600000 in
theorem fifth_lower (h : 4*t^2 ≤ p) (hp : p ≤ 16*t^2) :
    ((1/16:ℝ)^n)^32 ≤ Classic.moment (exampleFn p t n) := by
  change _ ≤ mass 5 (exampleFn p t n)
  have he : mass 5 (exampleFn p t n) = mass 5 (mask (support p t n)) := by
    unfold mass
    apply congrArg Complex.re
    refine Finset.expect_congr rfl ?_
    intro u _
    rw [exampleFn, cube_local _ _ _ (lift_moves h) (top_diagonal _).degree]
  rw [he]
  exact (pow_le_pow_left₀ (by positivity) (density_lower h hp) 32).trans
    (mean_le_mass 4 (mask (support p t n)))

end Obstruction
