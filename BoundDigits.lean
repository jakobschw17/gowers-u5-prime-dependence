-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundSpec
public import UFive.Mean

@[expose] public section

noncomputable section

open scoped BigOperators
open Classical

namespace Obstruction

variable {p t n : ℕ} [Fact p.Prime]

abbrev Digits (t n : ℕ) := Fin n → Fin t
abbrev Pair (t n : ℕ) := Digits t n × Digits t n

def embed (p : ℕ) (a : Digits t n) : Block p n := fun i => (a i).val

def encode (p : ℕ) (q : Pair t n) : Block p n :=
  embed p q.1 + ((2*t : ℕ) : ZMod p) • embed p q.2

def domain (p t n : ℕ) : Set (Block p n) := Set.range (@encode t n p)

def digit (t : ℕ) : Block p n → Block p n :=
  Function.extend (encode p : Pair t n → Block p n) (fun q => embed p q.1) (fun _ => 0)

def word (q : Pair t n) (i : Fin n) : ℕ := (q.1 i).val + 2*t*(q.2 i).val

theorem encode_eq (q : Pair t n) (i : Fin n) : encode p q i = (word q i : ZMod p) := by
  simp [encode, embed, word, smul_eq_mul]

theorem word_lt (q : Pair t n) (i : Fin n) : word q i < 2*t^2 := by
  have a := (q.1 i).isLt
  have b := (q.2 i).isLt
  have m := Nat.mul_le_mul_left (2*t) b
  rw [Nat.mul_succ] at m
  unfold word
  nlinarith only [a,m]

theorem sum_words (h : 4*t^2 ≤ p) {q r s v : Pair t n}
    (e : encode p q + encode p r = encode p s + encode p v) (i : Fin n) :
    word q i + word r i = word s i + word v i := by
  have eq := congrFun e i
  simp only [Pi.add_apply, encode_eq, ← Nat.cast_add] at eq
  have bound (a b : Pair t n) : word a i + word b i < p := by
    have := word_lt a i
    have := word_lt b i
    omega
  have a := congrArg ZMod.val eq
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (bound q r),
    Nat.mod_eq_of_lt (bound s v)] at a

theorem sum_digits (h : 4*t^2 ≤ p) {q r s v : Pair t n}
    (e : encode p q + encode p r = encode p s + encode p v) (i : Fin n) :
    (q.1 i).val + (r.1 i).val = (s.1 i).val + (v.1 i).val ∧
    (q.2 i).val + (r.2 i).val = (s.2 i).val + (v.2 i).val := by
  have eq := sum_words h e i
  have dec (a b : Pair t n) :
      (word a i + word b i) / (2*t) = (a.2 i).val + (b.2 i).val := by
    have ha := (a.1 i).isLt
    have hb := (b.1 i).isLt
    apply Nat.div_eq_of_lt_le
    · unfold word
      nlinarith
    · unfold word
      nlinarith
  have b := (dec q r).symm.trans ((congrArg (· / (2*t)) eq).trans (dec s v))
  have m := congrArg (fun z => 2*t*z) b
  simp only [Nat.mul_add] at m
  unfold word at eq
  exact ⟨by omega,b⟩

theorem encode_inj (h : 4*t^2 ≤ p) : Function.Injective (encode p : Pair t n → Block p n) := by
  intro q r e
  have w (i : Fin n) := sum_digits h (congrArg (· + encode p r) e) i
  exact Prod.ext (funext fun i => Fin.ext (Nat.add_right_cancel (w i).1))
    (funext fun i => Fin.ext (Nat.add_right_cancel (w i).2))

theorem digit_encode (h : 4*t^2 ≤ p) (a : Pair t n) :
    digit t (encode p a) = embed p a.1 :=
  (encode_inj h).extend_apply (fun q => embed p q.1) (fun _ => 0) a

theorem digit_freiman (h : 4*t^2 ≤ p) {a b c d : Block p n}
    (ha : a ∈ domain p t n) (hb : b ∈ domain p t n) (hc : c ∈ domain p t n)
    (hd : d ∈ domain p t n) (e : a+b = c+d) :
    digit t a + digit t b = digit t c + digit t d := by
  obtain ⟨q,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hb
  obtain ⟨s,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  simp only [digit_encode h]
  funext i
  simp only [Pi.add_apply, embed, ← Nat.cast_add, (sum_digits h e i).1]

omit [Fact p.Prime] in
theorem small_t (ht : 1 ≤ t) (h : 4*t^2 ≤ p) : 2*t < p := by
  nlinarith

theorem letters_inj (h : 4*t^2 ≤ p) : Function.Injective (fun i : Fin t => (i.val : ZMod p)) := by
  intro i j e
  have ht : 1 ≤ t := Nat.zero_lt_of_lt i.isLt
  have m := small_t ht h
  have a := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i.val < p),
    Nat.mod_eq_of_lt (by omega : j.val < p)] at a
  exact Fin.ext a

theorem radix_ne (ht : 1 ≤ t) (h : 4*t^2 ≤ p) : ((2*t : ℕ) : ZMod p) ≠ 0 := by
  intro eq
  have a := congrArg ZMod.val eq
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (small_t ht h)] at a
  omega

end Obstruction
