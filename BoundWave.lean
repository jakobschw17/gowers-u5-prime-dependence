-- Ported from polynomial-gowers-u5 (2656ca5d) to Lean 4.36.0. See NOTICE.md.
module

public import BoundAxes

@[expose] public section

/-! Exact mixed derivative of the restricted phase. -/

noncomputable section

open scoped BigOperators ComplexConjugate
open Classical UFive

namespace Obstruction

variable {p n : ℕ} [Fact p.Prime]

def wave (t : ℕ) (x y z w : Block p n) : ℂ :=
  if x ∈ domain p t n then chi (lin (J y z (digit t x)) w) else 0

theorem wave_eval (t : ℕ) (g : FourBlocks p n) :
    exampleFn p t n g = wave t g.1 g.2.1 g.2.2.1 g.2.2.2 := rfl

theorem turnY (t : ℕ) (u : Block p n) :
    UFive.deriv (second u) (exampleFn p t n) =
    fun g => wave t g.1 u g.2.2.1 g.2.2.2 := by
  funext g
  rcases g with ⟨x,y,z,w⟩
  have eq : J (y+u) z (digit t x) = J y z (digit t x) + J u z (digit t x) := by
    funext i
    simp [J_apply,mul_add,add_mul]
  rw [UFive.deriv,wave_eval,wave_eval]
  change wave t (x+0) (y+u) (z+0) (w+0) * conj (wave t x y z w) = wave t x u z w
  by_cases a : x ∈ domain p t n <;> simp [wave,a,← chi_sub,eq,lin_add]

theorem turnZ (t : ℕ) (u v : Block p n) :
    UFive.deriv (third v) (UFive.deriv (second u) (exampleFn p t n)) =
    fun g => wave t g.1 u v g.2.2.2 := by
  rw [turnY]
  funext g
  rcases g with ⟨x,y,z,w⟩
  have eq : J u (z+v) (digit t x) = J u z (digit t x) + J u v (digit t x) := by
    funext i
    simp [J_apply,mul_add]
  rw [UFive.deriv]
  change wave t (x+0) u (z+v) (w+0) * conj (wave t x u z w) = wave t x u v w
  by_cases a : x ∈ domain p t n <;> simp [wave,a,← chi_sub,eq,lin_add]

theorem turnW (t : ℕ) (u v w : Block p n) :
    UFive.deriv (fourth w) (UFive.deriv (third v)
       (UFive.deriv (second u) (exampleFn p t n))) =
    fun g => wave t g.1 u v w := by
  rw [turnZ]
  funext g
  rw [UFive.deriv]
  change wave t (g.1+0) u v (g.2.2.2+w) * conj (wave t g.1 u v g.2.2.2) = wave t g.1 u v w
  by_cases a : g.1 ∈ domain p t n <;> simp [wave,a,← chi_sub]

theorem mixed (t : ℕ) (u v h w : Block p n) (g : FourBlocks p n) :
    cube 4 (exampleFn p t n) (dirs u v h w) g =
      if g.1 ∈ domain p t n ∧ g.1+h ∈ domain p t n then
        chi (lin (J u v (digit t (g.1+h) - digit t g.1)) w)
      else 0 := by
  change UFive.deriv (fourth w) (UFive.deriv (first h) (UFive.deriv (third v)
    (UFive.deriv (second u) (exampleFn p t n)))) g = _
  rw [deriv_comm,turnW,UFive.deriv]
  change wave t (g.1+h) u v w * conj (wave t g.1 u v w) = _
  by_cases a : g.1 ∈ domain p t n <;> by_cases b : g.1+h ∈ domain p t n <;>
    simp [wave,a,b,← chi_sub,lin_sub]

end Obstruction
