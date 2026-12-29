-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundLocal
public import UFive.Twist

@[expose] public section

/-! Four independent directions and their contractions. -/

noncomputable section

open scoped BigOperators ComplexConjugate
open Classical UFive

namespace Obstruction

variable {p n : ℕ} [Fact p.Prime]

def first : Block p n →+ FourBlocks p n := AddMonoidHom.mk' (fun h => (h,0,0,0)) (by simp)
def second : Block p n →+ FourBlocks p n := AddMonoidHom.mk' (fun u => (0,u,0,0)) (by simp)
def third : Block p n →+ FourBlocks p n := AddMonoidHom.mk' (fun v => (0,0,v,0)) (by simp)
def fourth : Block p n →+ FourBlocks p n := AddMonoidHom.mk' (fun w => (0,0,0,w)) (by simp)

def dirs (u v h w : Block p n) : Fin 4 → FourBlocks p n :=
  ![second u, third v, first h, fourth w]

def J (u v : Block p n) : Block p n →ₗ[ZMod p] Block p n :=
  (AddMonoidHom.mk' (fun x i => x i * u i * v i : Block p n → Block p n)
    (by intro a b; funext i; simp [add_mul])).toZModLinearMap p

theorem J_apply (u v x : Block p n) (i : Fin n) : J u v x i = x i * u i * v i := rfl

def lin (q : Block p n) : Block p n →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun w : Block p n => ∑ i, q i * w i)
    (by intro a b; simp [mul_add, Finset.sum_add_distrib])).toZModLinearMap p

theorem lin_apply (q w : Block p n) : lin q w = ∑ i, q i * w i := rfl

theorem lin_single (q : Block p n) (i : Fin n) : lin q (Pi.single i 1) = q i := by
  simp [lin_apply,Pi.single_apply]

theorem lin_add (q r w : Block p n) : lin (q+r) w = lin q w + lin r w := by
  simp [lin_apply, add_mul, Finset.sum_add_distrib]

theorem lin_sub (q r w : Block p n) : lin (q-r) w = lin q w - lin r w := by
  simp [lin_apply, sub_mul, Finset.sum_sub_distrib]

variable (T : Form p (FourBlocks p n) 4)

theorem dirs_add_h (u v h k w : Block p n) :
    T (dirs u v (h+k) w) = T (dirs u v h w) + T (dirs u v k w) := by
  have eq (a : Block p n) : dirs u v a w =
      Function.update (dirs u v 0 w) 2 (first a) := by
    funext j
    fin_cases j <;> simp [dirs]
  rw [eq,eq h,eq k,map_add,T.map_update_add]

theorem dirs_add_w (u v h w s : Block p n) :
    T (dirs u v h (w+s)) = T (dirs u v h w) + T (dirs u v h s) := by
  have eq (a : Block p n) : dirs u v h a =
      Function.update (dirs u v h 0) 3 (fourth a) := by
    funext j
    fin_cases j <;> simp [dirs]
  rw [eq,eq w,eq s,map_add,T.map_update_add]

def lastMap (u v h : Block p n) : Block p n →ₗ[ZMod p] ZMod p :=
  (AddMonoidHom.mk' (fun w => T (dirs u v h w)) (dirs_add_w T u v h)).toZModLinearMap p

def L (u v : Block p n) : Block p n →ₗ[ZMod p] Block p n :=
  (AddMonoidHom.mk' (fun h i => T (dirs u v h (Pi.single i 1)))
    (by intro a b; funext i; exact dirs_add_h _ _ _ _ _ _)).toZModLinearMap p

theorem extract (u v h q : Block p n) (e : lin q - lastMap T u v h = 0) :
    q = L T u v h := by
  funext i
  rw [← lin_single q i, sub_eq_zero.mp e]
  rfl

end Obstruction
