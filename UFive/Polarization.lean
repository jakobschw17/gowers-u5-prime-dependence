-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Literal

@[expose] public section

/-!
Polarization over the prime field. The diagonal of a k-form has top tensor
equal to the sum of all k! permutations. Characteristic is unrestricted.
-/

noncomputable section

open Equiv Function U5Challenge

namespace UFive

variable {k : ℕ}

def toggle (j : Fin k) (ε : Fin k → Bool) := update ε j (!ε j)

theorem toggle_ne (j : Fin k) (ε : Fin k → Bool) : toggle j ε ≠ ε := by
  intro h
  have H := congrFun h j
  simp [toggle] at H

theorem toggle_toggle (j : Fin k) (ε : Fin k → Bool) : toggle j (toggle j ε) = ε := by
  simp [toggle, update_idem]

theorem even_toggle (j : Fin k) (ε : Fin k → Bool) :
    Even (weight (toggle j ε)) ↔ ¬Even (weight ε) := by
  have hw (η : Fin k → Bool) : weight η =
      (∑ i ∈ Finset.univ.erase j, if η i then (1 : ℕ) else 0) +
        (if η j then 1 else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  have H : (∑ i ∈ Finset.univ.erase j, if toggle j ε i then (1 : ℕ) else 0) =
      (∑ i ∈ Finset.univ.erase j, if ε i then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [toggle, update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hw, H, hw ε]
  have h : toggle j ε j = !ε j := update_self ..
  rw [h]
  cases e : ε j <;> simp [Nat.even_add_one]

/-- The extra symbol none denotes the base point of the cube. -/
def liftPerm (σ : Perm (Fin k)) (i : Fin k) : Option (Fin k) := some (σ i)

theorem liftPerm_inj : Injective (liftPerm (k := k)) := by
  intro σ τ h
  exact Equiv.ext fun i => Option.some.inj (congrFun h i)

theorem missing {r : Fin k → Option (Fin k)} (h : r ∉ Set.range liftPerm) :
    ∃ j : Fin k, ∀ i, r i ≠ some j := by
  by_contra! h'
  choose s hs using h'
  have hi : Injective s := by
    intro x y he
    exact Option.some.inj ((hs x).symm.trans ((congrArg r he).trans (hs y)))
  let σ : Perm (Fin k) := Equiv.ofBijective s ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  apply h
  refine ⟨σ.symm, ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  rw [liftPerm, Equiv.symm_apply_apply]
  exact (hs j).symm

variable {V : Type*} [AddCommGroup V]

def summand (h : Fin k → V) (x : V) (ε : Fin k → Bool) : Option (Fin k) → V
  | none => x
  | some i => if ε i then h i else 0

def signed (ε : Fin k → Bool) (a : UnitAddCircle) :=
  if Even (weight ε) then a else -a

theorem signed_sum {ι : Type*} [Fintype ι] (ε : Fin k → Bool) (f : ι → UnitAddCircle) :
    signed ε (∑ i, f i) = ∑ i, signed ε (f i) := by
  by_cases e : Even (weight ε) <;> simp [signed, e]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]

def diagonal (T : Form p V k) (x : V) : UnitAddCircle :=
  ZMod.toAddCircle (T (fun _ => x))

def symSum (T : Form p V k) : Form p V k :=
  ∑ σ : Perm (Fin k), T.domDomCongr σ

def polarizationTerm (T : Form p V k) (h : Fin k → V) (x : V)
    (r : Fin k → Option (Fin k)) (ε : Fin k → Bool) : UnitAddCircle :=
  signed ε (ZMod.toAddCircle (T (fun i => summand h x ε (r i))))

theorem expand_vertex (T : Form p V k) (h : Fin k → V) (x : V) (ε : Fin k → Bool) :
    signed ε (diagonal T (vertex x h ε)) = ∑ r, polarizationTerm T h x r ε := by
  have hv : vertex x h ε = ∑ j, summand h x ε j := by
    rw [Fintype.sum_option]
    rfl
  unfold diagonal
  rw [hv, T.map_sum (α := fun _ => Option (Fin k)) (fun _ => summand h x ε), map_sum, signed_sum]
  rfl

theorem missing_cancels (T : Form p V k) (h : Fin k → V) (x : V)
    {r : Fin k → Option (Fin k)} (hr : r ∉ Set.range liftPerm) :
    ∑ ε, polarizationTerm T h x r ε = 0 := by
  obtain ⟨j, hj⟩ := missing hr
  refine Finset.sum_involution (fun ε _ => toggle j ε) ?_
    (fun ε _ _ => toggle_ne j ε) (fun _ _ => Finset.mem_univ _) (fun ε _ => toggle_toggle j ε)
  intro ε _
  have H : (fun i => summand h x (toggle j ε) (r i)) = fun i => summand h x ε (r i) := by
    funext i
    cases e : r i with
    | none => rfl
    | some a =>
      have hne : a ≠ j := by rintro rfl; exact hj i e
      simp only [summand, toggle, update_of_ne hne]
  simp only [polarizationTerm, H, signed, even_toggle]
  by_cases e : Even (weight ε) <;> simp [e]

theorem permutation_survives (T : Form p V k) (h : Fin k → V) (x : V)
    (σ : Perm (Fin k)) :
    ∑ ε, polarizationTerm T h x (liftPerm σ) ε =
      signed (fun _ : Fin k => true) (ZMod.toAddCircle (T.domDomCongr σ h)) := by
  rw [Fintype.sum_eq_single (fun _ : Fin k => true)]
  · rfl
  · intro ε he
    obtain ⟨j, hj⟩ : ∃ j : Fin k, ε j ≠ true := by
      by_contra! hh
      exact he (funext hh)
    obtain ⟨i, rfl⟩ := σ.surjective j
    have H : summand h x ε (liftPerm σ i) = 0 := by simp [liftPerm, summand, hj]
    rw [polarizationTerm, T.map_coord_zero i H, map_zero]
    simp [signed]

theorem top_diagonal (T : Form p V k) : Top (diagonal T) (symSum T) := by
  intro h x
  have H : alternating (diagonal T) h x =
      signed (fun _ : Fin k => true) (ZMod.toAddCircle (symSum T h)) := by
    change (∑ ε, signed ε (diagonal T (vertex x h ε))) = _
    simp_rw [expand_vertex]
    rw [Finset.sum_comm, symSum, sum_apply, map_sum, signed_sum]
    exact (Fintype.sum_of_injective liftPerm liftPerm_inj _ _
      (fun r hr => missing_cancels T h x hr)
      (fun σ => (permutation_survives T h x σ).symm)).symm
  have hw : weight (fun _ : Fin k => true) = k := by simp [weight]
  by_cases e : Even k <;> simpa only [alternating_eq, signed, hw, e, ite_true, ite_false,
    neg_inj] using H

end UFive
