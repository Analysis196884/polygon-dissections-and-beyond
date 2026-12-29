import Std
/-! The counting part of the local repair proof. The construction of a
minimal Tutte obstruction and the two local estimates are separate obligations. -/
namespace Polygon.Growth

theorem strict_growth (s t u : Nat) (indep : 31*s ≤ 30*u) (cuts : 8*s+10*t ≤ 8*u) :
    155*(s+t) ≤ 154*u := by omega

theorem independent_estimate (s n p : Nat)
    (charge : 2*s ≤ 6*5*p) (surplus : 2*s + p ≤ 2*n) :
    31*s ≤ 30*n := by omega

def R := 49153

set_option exponentiation.threshold 5000
theorem final_gap : 154^4096 * (12*(2*R+1)^2) < 155^4096 := by
  decide +kernel

/-- U j counts the obstruction vertices at graph distance at most 12*j. -/
theorem impossible (U : Nat → Nat)
    (start : 1 ≤ U 0) (upper : U 4096 ≤ 12*(2*R+1)^2)
    (step : ∀ j, j < 4096 → ∃ s t : Nat, U j + 2 ≤ s+t ∧
       31*s ≤ 30*U (j+1) ∧ 8*s+10*t ≤ 8*U (j+1)) : False := by
  have grow : ∀ n, n ≤ 4096 → 155^n ≤ 154^n * U n := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      intro h
      obtain ⟨s,t,hst,hi,hc⟩ := step n h
      have hu : U n * 155 ≤ 154 * U (n+1) := by
        have hh := strict_growth s t (U (n+1)) hi hc
        omega
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc (154^n)]
      exact Nat.le_trans (Nat.mul_le_mul_right 155 (ih (by omega)))
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu)
  exact Nat.not_le_of_lt final_gap
    (Nat.le_trans (grow _ (Nat.le_refl 4096)) (Nat.mul_le_mul_left _ upper))

end Polygon.Growth
