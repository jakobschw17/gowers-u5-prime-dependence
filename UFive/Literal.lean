-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import CubeSpec
public import UFive.Reduction

@[expose] public section

/-!
Comparison to the literal 32-vertex challenge. The parity convention in the
challenge conjugates the product in odd orders and negates the alternating sum.
Both conversions are shown at every order, before taking averages.
-/

noncomputable section

open scoped BigOperators ComplexConjugate
open U5Challenge

namespace UFive

variable {V : Type*} [AddCommGroup V] {k : ℕ}

theorem weight_true (ε : Fin k → Bool) : weight (Fin.cons true ε) = weight ε + 1 := by
  rw [weight, Fin.sum_univ_succ]
  simp [weight, Nat.add_comm]

theorem weight_false (ε : Fin k → Bool) : weight (Fin.cons false ε) = weight ε := by
  rw [weight, Fin.sum_univ_succ]
  simp [weight]

theorem vertex_true (ε : Fin k → Bool) (x u : V) (h : Fin k → V) :
    vertex x (Fin.cons u h) (Fin.cons true ε) = vertex x h ε + u := by
  simp [vertex, Fin.sum_univ_succ]
  abel

theorem vertex_false (ε : Fin k → Bool) (x u : V) (h : Fin k → V) :
    vertex x (Fin.cons u h) (Fin.cons false ε) = vertex x h ε := by
  simp [vertex, Fin.sum_univ_succ]

theorem product_cons (f : V → ℂ) (u : V) (h : Fin k → V) (x : V) :
    product f (Fin.cons u h) x = conj (product (deriv u f) h x) := by
  let F (ε : Fin (k+1) → Bool) :=
    if Even (weight ε) then f (vertex x (Fin.cons u h) ε) else
      conj (f (vertex x (Fin.cons u h) ε))
  change (∏ ε, F ε) = _
  rw [← Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Bool))
    (fun z => F (Fin.cons z.1 z.2)) F (by intro i; rfl), Fintype.prod_prod_type,
    Fintype.prod_bool, ← Finset.prod_mul_distrib, product, map_prod]
  apply Finset.prod_congr rfl
  intro ε _
  simp only [F, vertex_true, vertex_false, weight_true, weight_false, Nat.even_add_one]
  by_cases e : Even (weight ε)
  · simp only [e, not_true_eq_false, ite_false, ite_true, deriv, map_mul, starRingEnd_self_apply]
  · simp only [e, not_false_eq_true, ite_false, ite_true, deriv, starRingEnd_self_apply]

theorem alternating_cons (P : V → UnitAddCircle) (u : V) (h : Fin k → V) (x : V) :
    alternating P (Fin.cons u h) x = -alternating (delta u P) h x := by
  let F (ε : Fin (k+1) → Bool) :=
    if Even (weight ε) then P (vertex x (Fin.cons u h) ε) else
      -P (vertex x (Fin.cons u h) ε)
  change (∑ ε, F ε) = _
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => Bool))
    (fun z => F (Fin.cons z.1 z.2)) F (by intro i; rfl), Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib, alternating, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro ε _
  simp only [F, vertex_true, vertex_false, weight_true, weight_false, Nat.even_add_one]
  by_cases e : Even (weight ε)
  · simp only [e, not_true_eq_false, ite_false, ite_true, delta]
    abel
  · simp only [e, not_false_eq_true, ite_false, ite_true, delta]
    abel

theorem product_eq (f : V → ℂ) (h : Fin k → V) (x : V) :
    product f h x = if Even k then cube k f h x else conj (cube k f h x) := by
  induction k generalizing f with
  | zero => simp [product, weight, vertex, cube]
  | succ k ih =>
    nth_rw 1 [← Fin.cons_self_tail h]
    rw [product_cons, ih, cube]
    by_cases e : Even k <;> simp [Nat.even_add_one, e]

theorem alternating_eq (P : V → UnitAddCircle) (h : Fin k → V) (x : V) :
    alternating P h x = if Even k then diff k P h x else -diff k P h x := by
  induction k generalizing P with
  | zero => simp [alternating, weight, vertex, diff]
  | succ k ih =>
    nth_rw 1 [← Fin.cons_self_tail h]
    rw [alternating_cons, ih, diff]
    by_cases e : Even k <;> simp [Nat.even_add_one, e]

theorem degree_four_iff (P : V → UnitAddCircle) :
    (∀ (h : Fin 5 → V) (x : V), alternating P h x = 0) ↔ Degree 4 P := by
  simp only [alternating_eq, show ¬Even 5 by decide, ite_false, neg_eq_zero]
  rfl

variable [Fintype V]

theorem literal_mass (f : V → ℂ) :
    (𝔼 h : Fin 5 → V, 𝔼 x, product f h x).re = mass 5 f := by
  simp only [product_eq, show ¬Even 5 by decide, ite_false, ← mean_conj, Complex.conj_re, mass]

omit [AddCommGroup V] in
theorem literal_corr (f : V → ℂ) (P : V → UnitAddCircle) :
    𝔼 x, f x * conj ((P x).toCircle : ℂ) = corr f P := by
  simp only [corr, phase_neg]
  rfl

/-- At every positive order the conventional complex cube average is real. -/
theorem literal_real (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (f : V → ℂ) (k : ℕ) :
    (𝔼 h : Fin (k+1) → V, 𝔼 x, product f h x) = ↑(mass (k+1) f) := by
  have H := cTwist_real f (0 : Form p V (k+1))
  rw [twist_zero] at H
  simp only [cTwist, zero_apply, chi_zero, mul_one] at H
  by_cases e : Even (k+1)
  · simp only [product_eq, e, ite_true, H]
  · simp only [product_eq, e, ite_false, ← mean_conj, H, Complex.conj_ofReal]

theorem literal_nonneg (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (f : V → ℂ) :
    0 ≤ (𝔼 h : Fin 5 → V, 𝔼 x, product f h x).re := by
  rw [literal_mass, ← twist_zero (p := p)]
  exact twist_nonneg _ _

/-- Exact statement comparison. Neither direction assumes any of the three inputs. -/
theorem literal_iff (p C : ℕ) [Fact p.Prime] : Statement p C ↔ OrderFive p C := by
  simp only [Statement, OrderFive, OneBounded, literal_mass, degree_four_iff, literal_corr]

/-- The three local hypotheses at a single prime imply the literal 32-vertex statement. -/
theorem literal_reduction {p c a b : ℕ} [Fact p.Prime] (hc : 1 ≤ c)
    (h4 : OrderFour p c) (ha : AffineThree p a) (hb : Quartic p b) :
    Statement p (exponent p c a b) :=
  (literal_iff _ _).mpr (reduction hc h4 ha hb)

/-- All constants may depend on p and are fixed before choosing the dimension. -/
theorem all_primes
    (four : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ c : ℕ, 1 ≤ c ∧ OrderFour p c)
    (affine : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ a : ℕ, AffineThree p a)
    (structural : ∀ p : ℕ, ∀ [Fact p.Prime], ∃ b : ℕ, Quartic p b) :
    U5Challenge.Target := by
  intro p hp
  obtain ⟨c, hc, h4⟩ := four p
  obtain ⟨a, ha⟩ := affine p
  obtain ⟨b, hb⟩ := structural p
  exact ⟨_, exponent_pos p a b hc, literal_reduction hc h4 ha hb⟩

end UFive
