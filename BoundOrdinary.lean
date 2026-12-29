-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundTotal

@[expose] public section

/-! The prime dependence obstruction for ordinary polynomials in the
coordinate formulation of the inverse conjecture. -/

noncomputable section

open scoped BigOperators
open Obstruction UFive

namespace Classic

variable {p n C : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem cube_equiv (e : V ≃ₗ[ZMod p] Block p n) (k : ℕ)
    (f : V → ℂ) (h : Fin k → V) (x : V) :
    cube k (f ∘ e.symm) (e ∘ h) (e x) = cube k f h x := by
  induction k generalizing f with
  | zero => simp [cube]
  | succ k ih =>
    rw [cube,cube]
    have he : UFive.deriv ((e ∘ h) 0) (f ∘ e.symm) = UFive.deriv (h 0) f ∘ e.symm := by
      ext y
      simp [UFive.deriv]
    rw [he]
    exact ih _ (Fin.tail h)

theorem moment_equiv [Fintype V] (e : V ≃ₗ[ZMod p] Block p n) (f : V → ℂ) :
    moment f = moment (f ∘ e.symm) := by
  change mass 5 f = mass 5 (f ∘ e.symm)
  unfold mass
  congr 1
  apply Fintype.expect_equiv ((Equiv.refl (Fin 5)).arrowCongr e.toEquiv)
  intro h
  apply Fintype.expect_equiv e.toEquiv
  intro x
  exact (cube_equiv e 5 f h x).symm

theorem generalize {A : ℝ} (h : WithPrefactor p C A) : HasPower p C A := by
  intro V _ _ _ f hf δ hδ hsmall hu
  let e := (Module.finBasis (ZMod p) V).equivFun
  rw [moment_equiv e] at hu
  obtain ⟨P,hP,hc⟩ := h _ _ (fun x => hf (e.symm x)) δ hδ hsmall hu
  refine ⟨fun x => ZMod.toAddCircle (MvPolynomial.eval (e x) P),?_,?_⟩
  · exact fun a b c d j x =>
      eval_degree e.toLinearMap P hP ![a,b,c,d,j] x
  refine hc.trans_eq ?_
  unfold correlation
  apply congrArg (‖·‖)
  symm
  apply Fintype.expect_equiv e.toEquiv
  intro x
  change f x * ((-ZMod.toAddCircle (MvPolynomial.eval (e x) P)).toCircle : ℂ) =
    f (e.symm (e x)) * ZMod.stdAddChar (-MvPolynomial.eval (e x) P)
  rw [e.symm_apply_apply,← map_neg]
  rfl

theorem prime_cost : PrimeCost := by
  intro p hprime C A ha h
  exact necessary p C A ha (generalize h)

theorem nonuniform : NonUniform := by
  rintro ⟨C,h⟩
  apply Obstruction.nonuniform
  refine ⟨C,?_⟩
  intro p hprime hp
  obtain ⟨A,ha,hA⟩ := h p hp
  exact ⟨A,ha,generalize hA⟩

#print axioms Classic.prime_cost
#print axioms Classic.nonuniform

end Classic
