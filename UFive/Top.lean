-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Calculus

@[expose] public section

/-!
Top tensors in prime characteristic. The phase itself always takes values in ℝ/ℤ.
Only **positive-order top differences** are identified with elements of the prime field.
-/

noncomputable section

open scoped ComplexConjugate

namespace UFive

abbrev Vec (p n : ℕ) := Fin n → ZMod p

abbrev Form (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] (k : ℕ) :=
  MultilinearMap (RingHom.id (ZMod p)) (fun _ : Fin k => V) (ZMod p)

variable {p k : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

def chi (a : ZMod p) : ℂ := phase (ZMod.toAddCircle a)

@[simp] theorem chi_zero : chi (0 : ZMod p) = 1 := by simp [chi]

@[simp] theorem norm_chi (a : ZMod p) : ‖chi a‖ = 1 := norm_phase _

theorem chi_add (a b : ZMod p) : chi (a+b) = chi a * chi b := by
  simp only [chi, map_add, phase_add]

theorem chi_sub (a b : ZMod p) : chi (a-b) = chi a * conj (chi b) := by
  simp only [chi, map_sub, phase_sub]

theorem chi_eq_one {a : ZMod p} : chi a = 1 ↔ a = 0 := by
  constructor
  · intro ha
    apply ZMod.toAddCircle_eq_zero.mp
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    exact ha.trans phase_zero.symm
  · intro ha
    rw [ha, chi_zero]

/-- View the circle image of an additive map on an elementary abelian group as a
field-valued linear functional. No assumption about classical polynomials is used. -/
theorem lift_linear (F : V →+ UnitAddCircle) :
    ∃ ℓ : V →ₗ[ZMod p] ZMod p, ∀ x, F x = ZMod.toAddCircle (ℓ x) := by
  have H (x : V) : ∃ a : ZMod p, F x = ZMod.toAddCircle a := by
    have Hx : p • F x = 0 := by
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (Fact.out : p.Prime).pos).mp Hx
    exact ⟨m, by rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hm.symm⟩
  choose L hL using H
  have ha (u v : V) : L (u+v) = L u + L v := by
    apply ZMod.toAddCircle_injective p
    rw [map_add, ← hL, ← hL, ← hL, map_add]
  exact ⟨(AddMonoidHom.mk' L ha).toZModLinearMap p, hL⟩

/-- An explicit witness for the top tensor. This includes independence of base point. -/
def Top (P : V → UnitAddCircle) (A : Form p V k) : Prop :=
  ∀ (h : Fin k → V) (x : V), diff k P h x = ZMod.toAddCircle (A h)

variable {P Q : V → UnitAddCircle} {A B : Form p V k}

theorem Top.degree (h : Top P A) : Degree k P := by
  intro t x
  rw [diff, diff_delta, delta, h, h, sub_self]

theorem Top.sub (h : Top P A) (g : Top Q B) : Top (P-Q) (A-B) := by
  intro t x
  rw [diff_sub, Pi.sub_apply, h, g, sub_apply, map_sub]

theorem Top.zero : Top (0 : V → UnitAddCircle) (0 : Form p V k) := by
  intro t x
  simp

theorem Top.neg (h : Top P A) : Top (-P) (-A) := by
  simpa only [zero_sub] using Top.zero.sub h

theorem Top.translate (h : Top P A) (u : V) : Top (fun x => P (x+u)) A := by
  intro t x
  rw [diff_translate]
  exact h _ _

omit [Fact p.Prime] [Module (ZMod p) V] in
theorem Degree.constant (h : Degree 0 P) (x y : V) : P x = P y := by
  have H : P (y+(x-y)) - P y = 0 := h (fun _ => x-y) y
  simpa using sub_eq_zero.mp H

/-- Top differences are multilinear over the prime field, even when the polynomial
is nonclassical and the order is at least the characteristic. -/
theorem Degree.exists_top (hP : Degree (k+1) P) : ∃ A : Form p V (k+1), Top P A := by
  induction k generalizing P with
  | zero =>
    have H (u v : V) : UFive.delta (u+v) P 0 = UFive.delta u P 0 + UFive.delta v P 0 := by
      rw [← (hP.delta v).constant u 0]
      simp only [UFive.delta, zero_add]
      abel
    obtain ⟨L, hL⟩ := lift_linear (p := p) (AddMonoidHom.mk' (fun u => UFive.delta u P 0) H)
    refine ⟨MultilinearMap.ofSubsingleton (RingHom.id (ZMod p)) V (ZMod p) (0 : Fin 1) L, ?_⟩
    exact fun h x => ((hP.delta (h 0)).constant x 0).trans (hL _)
  | succ k ih =>
    choose T hT using fun u : V => ih (hP.delta u)
    have H (u v : V) : T (u+v) = T u + T v := by
      apply MultilinearMap.ext
      intro t
      apply ZMod.toAddCircle_injective p
      rw [add_apply, map_add, ← hT _ t 0, ← hT u t 0, ← hT v t u,
        diff_delta, diff_delta, diff_delta]
      simp only [UFive.delta, zero_add]
      abel
    let L := (AddMonoidHom.mk' T H).toZModLinearMap p
    exact ⟨LinearMap.uncurryLeft (M := fun _ => V) L, fun t x => hT (t 0) (Fin.tail t) x⟩

end UFive
