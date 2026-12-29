-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import UFive.Partition

@[expose] public section

/-! A trilinear form zero on a product of subspaces is a sum of at most the
total codimension many slices. We construct those slices using three projections. -/

noncomputable section

open Function Module

namespace UFive

variable {p k : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Insert an endomorphism at a single slot. -/
def replaceSlot (A : Form p V k) (i : Fin k) (D : V →ₗ[ZMod p] V) : Form p V k :=
  A.compLinearMap (update (fun _ => LinearMap.id) i D)

theorem replaceSlot_apply (A : Form p V k) (i : Fin k) (D : V →ₗ[ZMod p] V)
    (h : Fin k → V) : replaceSlot A i D h = A (update h i (D (h i))) := by
  rw [replaceSlot, MultilinearMap.compLinearMap_apply]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

def slotHom (A : Form p V k) (i : Fin k) :
    (V →ₗ[ZMod p] V) →+ Form p V k :=
  AddMonoidHom.mk' (replaceSlot A i) (by
    intro D E
    apply MultilinearMap.ext
    intro h
    simp only [replaceSlot_apply, add_apply, LinearMap.add_apply, MultilinearMap.map_update_add])

theorem singleton_atom [Nontrivial (Fin k)] (A : Form p V k) (i : Fin k)
    (L : V →ₗ[ZMod p] ZMod p) (x : V) :
    Atom (replaceSlot A i (L.smulRight x)) := by
  refine ⟨{i}, ⟨i, rfl⟩, exists_ne i, fun h => L (h i), fun h => A (update h i x),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j hj h u v
    obtain rfl : j = i := hj
    simp
  · intro j hj h u
    have hij : i ≠ j := Ne.symm hj
    simp only [update_of_ne hij]
  · intro j hj h u v
    have hji : j ≠ i := hj
    simp only [update_comm hji, MultilinearMap.map_update_add]
  · intro j hj h u
    obtain rfl : j = i := by simpa using hj
    simp only [update_idem]
  · intro h
    rw [replaceSlot_apply, LinearMap.smulRight_apply, MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul]

variable [FiniteDimensional (ZMod p) V]

/-- A rank-`r` endomorphism is a sum of `r` maps with one-dimensional range at most. -/
theorem range_expansion (D : V →ₗ[ZMod p] V) :
    ∃ (L : Fin (rk D) → V →ₗ[ZMod p] ZMod p) (v : Fin (rk D) → V),
      D = ∑ i, (L i).smulRight (v i) := by
  let b := finBasis (ZMod p) D.range
  refine ⟨fun i => (b.coord i).comp D.rangeRestrict, fun i => (b i : V), ?_⟩
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  have H := congrArg D.range.subtype (b.sum_repr (D.rangeRestrict x))
  rw [map_sum] at H
  exact H.symm

theorem replaceSlot_rank [Nontrivial (Fin k)] (A : Form p V k) (i : Fin k)
    (D : V →ₗ[ZMod p] V) : Part (replaceSlot A i D) (rk D) := by
  obtain ⟨L, v, h⟩ := range_expansion D
  change Part (slotHom A i D) (rk D)
  nth_rw 1 [h]
  rw [map_sum]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Part.sum Finset.univ (fun j => slotHom A i ((L j).smulRight (v j)))
      (fun j => singleton_atom A i (L j) (v j))

theorem projectSlot [Nontrivial (Fin k)] (A : Form p V k) (i : Fin k)
    (H : Submodule (ZMod p) V) :
    ∃ D : V →ₗ[ZMod p] V, (∀ x, D x ∈ H) ∧
      Part (A - replaceSlot A i D) (codim H) := by
  obtain ⟨J, h⟩ := H.exists_isCompl
  let D := H.projection J h
  let E := J.projection H h.symm
  have he : rk E = codim H := by rw [← codim_ker, Submodule.ker_projection h.symm]
  refine ⟨D, fun x => ?_, ?_⟩
  · exact (Submodule.range_projection h ▸ D.mem_range_self x : D x ∈ H)
  · have hs : A - replaceSlot A i D = replaceSlot A i E := by
      apply MultilinearMap.ext
      intro t
      rw [sub_apply, replaceSlot_apply, replaceSlot_apply, sub_eq_iff_eq_add,
        ← MultilinearMap.map_update_add, add_comm, Submodule.projection_add_projection_eq_self h,
        update_eq_self]
    rw [hs, ← he]
    exact replaceSlot_rank _ _ _

/-- Conversion from three cuts to an actual partition-rank presentation. -/
theorem three_cuts (A : Form p V 3) (H J K : Submodule (ZMod p) V)
    (h : ∀ t : Fin 3 → V, t 0 ∈ H → t 1 ∈ J → t 2 ∈ K → A t = 0) :
    Part A (codim H + codim J + codim K) := by
  obtain ⟨D, hd, hD⟩ := projectSlot A 0 H
  obtain ⟨E, he, hE⟩ := projectSlot (replaceSlot A 0 D) 1 J
  obtain ⟨F, hf, hF⟩ := projectSlot (replaceSlot (replaceSlot A 0 D) 1 E) 2 K
  have hz : replaceSlot (replaceSlot (replaceSlot A 0 D) 1 E) 2 F = 0 := by
    apply MultilinearMap.ext
    intro t
    rw [replaceSlot_apply, replaceSlot_apply, replaceSlot_apply, zero_apply]
    apply h
    · simp [hd]
    · simp [he]
    · simp [hf]
  rw [hz, sub_zero] at hF
  simpa only [sub_add_sub_cancel, sub_add_cancel] using (hD.add hE).add hF

end UFive
