import Std

namespace HyperfactorialEleven

/-- The product of k^k for k from 1 through n, with empty product 1. -/
def hyper : Nat → Nat
  | 0 => 1
  | n + 1 => hyper n * (n + 1) ^ (n + 1)

theorem hyper_pos (n : Nat) : 0 < hyper n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.pow_pos (Nat.succ_pos n))

theorem eleven_dvd (n : Nat) (hn : 11 ≤ n) : 11 ∣ hyper n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 11 ≤ n
    · obtain ⟨q, hq⟩ := ih h
      exact ⟨q * (n + 1) ^ (n + 1), by rw [hyper, hq, Nat.mul_assoc]⟩
    · have hten : n = 10 := by omega
      subst n
      decide

/-- Every hyperfactorial plus eleven has a proper divisor. -/
theorem composite (n : Nat) (hn : 1 ≤ n) :
    ∃ d : Nat, 1 < d ∧ d < hyper n + 11 ∧ d ∣ hyper n + 11 := by
  by_cases h : 11 ≤ n
  · obtain ⟨q, hq⟩ := eleven_dvd n h
    have hp := hyper_pos n
    exact ⟨11, by decide, by omega, q + 1, by rw [hq, Nat.mul_add, Nat.mul_one]⟩
  · have casesN : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
        n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases casesN with h | h | h | h | h | h | h | h | h | h <;> subst n
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨3, by decide, by decide, by decide⟩
    · exact ⟨7, by decide, by decide, by decide⟩
    · exact ⟨17, by decide, by decide, by decide⟩
    · exact ⟨19, by decide, by decide, by decide⟩
    · exact ⟨13, by decide, by decide, by decide⟩
    · exact ⟨17, by decide, by decide, by decide⟩
    · exact ⟨17, by decide, by decide, by decide⟩
    · exact ⟨310361, by decide, by decide, by decide⟩
    · exact ⟨17, by decide, by decide, by decide⟩

end HyperfactorialEleven
