-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundOrthogonal

@[expose] public section

/-! Counting two solutions at a time. The sum in the third record is taken
over the integers, and digits on the diagonal zero set are also saved. -/

noncomputable section

open scoped BigOperators
open Classical UFive

namespace Obstruction

variable {p n t : ℕ} [Fact p.Prime]

def size (t : ℕ) (u v : ZMod p) : ℕ := if u*v = 0 then t else 1

abbrev Saved (t : ℕ) (u v : Block p n) := (i : Fin n) → Fin (size t (u i) (v i))

def save (u v : Block p n) (a : Digits t n) : Saved t u v :=
  fun i => if h : u i * v i = 0 then ⟨(a i).val,by simp [size,h]⟩
            else ⟨0,by simp [size,h]⟩

def plusDigits (a d : Digits t n) : Digits (2*t) n :=
  fun i => ⟨(a i).val + (d i).val, by omega⟩

theorem embed_plus (a d : Digits t n) :
    embed p (plusDigits a d) = embed p a + embed p d := by
  ext i
  simp [embed,plusDigits]

variable (u v : Block p n) (M : Block p n →ₗ[ZMod p] Block p n) (x : Block p n)

abbrev Solutions (t : ℕ) :=
  {q : Pair t n // hit t u v M x (encode p q)}

def record (q : Solutions u v M x t × Solutions u v M x t) :
    Digits t n × Digits t n × Digits (2*t) n × Saved t u v :=
  (q.1.val.2, q.2.val.1, plusDigits q.1.val.1 q.2.val.2, save u v q.1.val.1)

theorem equation (h : 4*t^2 ≤ p) {a b : Digits t n}
    (e : hit t u v M x (encode p (a,b))) :
    J u v (embed p a) - J u v (digit t x) =
    M (embed p a) + ((2*t : ℕ) : ZMod p) • M (embed p b) - M x := by
  unfold hit at e
  rw [digit_encode h] at e
  simp only [encode,map_sub,map_add,map_smul] at e
  exact e

theorem record_inj (ht : 1 ≤ t) (h : 4*t^2 ≤ p) :
    Function.Injective (record (t := t) u v M x) := by
  rintro ⟨⟨⟨a,b⟩,ha⟩,⟨⟨c,d⟩,hc⟩⟩ ⟨⟨⟨a',b'⟩,ha'⟩,⟨⟨c',d'⟩,hc'⟩⟩ e
  simp only [record,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,hs,hz⟩ := e
  have hd : M (embed p d) = M (embed p d') :=
    (smul_right_inj (radix_ne ht h)).mp <| add_left_cancel <| sub_left_inj.mp <|
      (equation u v M x h hc).symm.trans (equation u v M x h hc')
  have hin := congrArg (fun q => M (embed p q)) hs
  simp only [embed_plus,map_add,hd] at hin
  have hm := add_right_cancel hin
  have eq := equation u v M x h ha
  rw [hm,← equation u v M x h ha'] at eq
  have he := sub_left_inj.mp eq
  have h1 : a = a' := by
    funext i
    by_cases h0 : u i * v i = 0
    · have hval := congrArg Fin.val (congrFun hz i)
      simp only [save,dite_eq_left h0] at hval
      exact Fin.ext hval
    · have hj := congrFun he i
      simp only [J_apply,mul_assoc] at hj
      exact letters_inj h <| mul_right_cancel₀ h0 hj
  subst a'
  have h2 : d = d' := by
    funext i
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun hs i)))
  subst d'
  rfl

theorem solution_count (ht : 1 ≤ t) (h : 4*t^2 ≤ p) :
    Fintype.card (Solutions u v M x t) ^ 2 ≤
      t^n * (t^n * ((2*t)^n * ∏ i, size t (u i) (v i))) := by
  have he := Fintype.card_le_of_injective _ (record_inj u v M x ht h)
  simpa only [Fintype.card_prod,Digits,Saved,Fintype.card_fun,
    Fintype.card_pi,Fintype.card_fin,sq] using he

theorem hit_eq (t : ℕ) : hitRate t u v M x =
    (Fintype.card (Solutions u v M x t) : ℝ) / ((t:ℝ)^2)^n := by
  simp only [hitRate,Fintype.expect_eq_sum_div_card,ind,Finset.sum_boole,card_pair,
    Nat.cast_pow,Solutions,Fintype.card_subtype]

theorem hit_bound (ht : 1 ≤ t) (h : 4*t^2 ≤ p) :
    hitRate t u v M x ^ 2 ≤ (2/(t:ℝ))^n * ∏ i, (size t (u i) (v i) : ℝ) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [hit_eq,div_pow,div_le_iff₀ (by positivity)]
  have he : (Fintype.card (Solutions u v M x t) : ℝ)^2 ≤
      (t:ℝ)^n * ((t:ℝ)^n * ((2*(t:ℝ))^n * ∏ i, (size t (u i) (v i) : ℝ))) := by
    exact_mod_cast solution_count u v M x ht h
  refine he.trans_eq ?_
  rw [div_pow,mul_pow,← pow_mul (t:ℝ) 2 n, Nat.mul_comm 2 n,pow_mul]
  field_simp

end Obstruction
