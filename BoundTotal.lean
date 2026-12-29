-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundFinal
public import BoundClassicSpec

@[expose] public section

/-! Any ordinary polynomial of total degree ≤ k gives a circle polynomial
of degree ≤ k, including after a linear change of coordinates, for every prime. -/

noncomputable section

open scoped BigOperators
open MvPolynomial UFive

namespace Obstruction

variable {p n k d : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem prod_words (m : Fin n →₀ ℕ) (x : Block p n) :
    (m.toMultiset.map x).prod = m.prod (fun i a => x i ^ a) := by
  refine m.induction ?_ ?_
  · simp
  intro i a s _ _ ih
  rw [Finsupp.toMultiset_add,Multiset.map_add,Multiset.prod_add,ih,
    Finsupp.toMultiset_single,Multiset.map_nsmul,Multiset.prod_nsmul,
    Multiset.map_singleton,Multiset.prod_singleton,Finsupp.prod_add_index'
    (fun j => pow_zero (x j)) (fun j => pow_add (x j)),Finsupp.prod_single_index]
  exact pow_zero (x i)

theorem prod_list (m : Fin n →₀ ℕ) (x : Block p n) :
    m.prod (fun i a => x i ^ a) =
      ∏ j : Fin m.toMultiset.toList.length, x (m.toMultiset.toList.get j) := by
  rw [← prod_words, ← List.prod_ofFn]
  let L := m.toMultiset.toList
  have he : List.ofFn (fun j => x (L.get j)) = L.map x := by
    simpa only [List.ofFn_get,Function.comp_def] using (List.map_ofFn (f := L.get) (g := x)).symm
  rw [he,← Multiset.prod_coe, ← Multiset.map_coe]
  exact congrArg (fun s : Multiset (Fin n) => (s.map x).prod) (Multiset.coe_toList _).symm

theorem degree_raise {P : V → UnitAddCircle} (hp : Degree k P) (h : k ≤ d) :
    Degree d P := by
  induction d, h using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ih.raise

theorem mono_degree (e : V →ₗ[ZMod p] Block p n) (m : Fin n →₀ ℕ) (c : ZMod p)
    (hd : (m.sum fun _ b => b) ≤ k) :
    Degree k (fun x => ZMod.toAddCircle (eval (e x) (monomial m c))) := by
  let L := m.toMultiset.toList
  let B : Form p V L.length :=
    c • (MultilinearMap.mkPiAlgebra (ZMod p) (Fin L.length) (ZMod p)).compLinearMap
      (fun i => (LinearMap.proj (L.get i)).comp e)
  have he : (fun x => ZMod.toAddCircle (eval (e x) (monomial m c))) = diagonal B := by
    funext x
    rw [eval_monomial,prod_list]
    rfl
  rw [he]
  refine degree_raise (top_diagonal B).degree ?_
  rw [show L.length = _ from Multiset.length_toList _,Finsupp.card_toMultiset]
  exact hd

theorem degree_sum {ι : Type} (s : Finset ι) (P : ι → V → UnitAddCircle)
    (h : ∀ i ∈ s, Degree k (P i)) : Degree k (fun x => ∑ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Degree.zero
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    have hh := h1.sub h2.neg
    rw [sub_neg_eq_add] at hh
    exact hh

theorem eval_degree (e : V →ₗ[ZMod p] Block p n) (P : MvPolynomial (Fin n) (ZMod p))
    (h : P.totalDegree ≤ k) :
    Degree k (fun x => ZMod.toAddCircle (eval (e x) P)) := by
  have he (x : V) : ZMod.toAddCircle (eval (e x) P) =
      ∑ m ∈ P.support, ZMod.toAddCircle (eval (e x) (monomial m (P.coeff m))) := by
    conv => lhs; rw [P.as_sum,map_sum,map_sum]
  simp_rw [he]
  exact degree_sum _ _ (fun m hm => mono_degree e m _ ((le_totalDegree hm).trans h))

end Obstruction
