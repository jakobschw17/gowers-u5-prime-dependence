-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundAverage

@[expose] public section

/-!
Amplify the one-block obstruction. We even allow a prime-dependent
multiplicative constant in front of the correlation bound.
-/

noncomputable section

open scoped BigOperators
open Filter

namespace Obstruction

theorem select_t {p : ℕ} (h : 4 ≤ p) :
    ∃ t : ℕ, 1 ≤ t ∧ 4*t^2 ≤ p ∧ p ≤ 16*t^2 := by
  let t := (p/4).sqrt
  have ht : 1 ≤ t := Nat.le_sqrt.mpr (by omega)
  have hlo : t*t*4 ≤ p := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mp (Nat.sqrt_le _)
  have hhi : p < t.succ*t.succ*4 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp (Nat.lt_succ_sqrt _)
  refine ⟨t,ht,by nlinarith,?_⟩
  have hv := Nat.mul_le_mul (by omega : t.succ ≤ 2*t) (by omega : t.succ ≤ 2*t)
  nlinarith

theorem amplification {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d)
    (h : ∀ n : ℕ, 1 ≤ n → a * d^n ≤ b^n) : d ≤ b := by
  by_contra! hlt
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hd.le)
    ((div_lt_one hd).mpr hlt)
  obtain ⟨n,hs,hn⟩ := ((ht.eventually (gt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
  rw [div_pow,div_lt_iff₀ (by positivity)] at hs
  exact hs.not_ge (h n hn)

theorem power_limit {p t C : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (h : 4*t^2 ≤ p)
    (hp : p ≤ 16*t^2) {A : ℝ} (ha : 0 < A) (hc : HasPower p C A) :
    (1/16:ℝ)^(C*32) ≤ 4/(t:ℝ) := by
  refine amplification (a := A^32) (by positivity) (by positivity) (by positivity) ?_
  intro n hn
  obtain ⟨f,hf,hl,hu⟩ := examples p t ht h hp n
  have hs : (1/16:ℝ)^n < 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 16) (by norm_num) hn).trans_lt
      (by norm_num)
  obtain ⟨P,hP,hb⟩ := hc _ f hf _ (by positivity) hs hl
  have he := (pow_le_pow_left₀ (by positivity) hb 32).trans (hu P hP)
  rw [mul_pow,← pow_mul,← pow_mul, Nat.mul_comm n, pow_mul _ (C * 32)] at he
  exact he

theorem necessary : Necessary := by
  intro p hprime C A ha hc
  by_cases h : 4 ≤ p
  · obtain ⟨t,ht,hl,hu⟩ := select_t h
    have e := power_limit ht hl hu ha hc
    have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
    rw [one_div, inv_pow, inv_eq_one_div,div_le_div_iff₀ (by positivity) ht',one_mul] at e
    have hl' : t ≤ 4 * (16:ℕ)^(C*32) := by exact_mod_cast e
    refine hu.trans ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hl' 2)).trans_eq ?_)
    rw [show (16:ℕ) = 2^4 from rfl,show (4:ℕ) = 2^2 from rfl,
      ← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add]
    congr 1
    ring
  exact (by omega : p ≤ 2^8).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem nonuniform : NonUniform := by
  rintro ⟨C,h⟩
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2^(8+256*C)+5)
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A,ha,hA⟩ := h p (by have := Nat.le_add_left 5 (2^(8+256*C)); omega)
  have := necessary p C A ha hA
  omega

#print axioms Obstruction.examples
#print axioms Obstruction.necessary
#print axioms Obstruction.nonuniform

end Obstruction
