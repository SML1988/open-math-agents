import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum

/-!
# A disproof of Simon K. Jensen's Conjecture 4

In section 3 of *On an extended divisor product summatory function* (June 2023),
Jensen conjectured that the signed sum through `n` eventually dominates the
square of the absolute value of its final term. At an index of maximal absolute
value in a prefix, the sum is at most `n` times that value. Such indices occur
arbitrarily far out, and the value there is strictly greater than `n`.

Source: https://www.simonjensen.com/pdf/On_an_extended_divisor_product_summatory_function.pdf
-/

namespace JensenConjectureFour

def signedTerm (n : ℕ) : ℤ := (-(n : ℤ)) ^ n.divisors.card

def rho (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, signedTerm k

private def weight (n : ℕ) : ℕ := n ^ n.divisors.card

private theorem abs_signedTerm (n : ℕ) : |signedTerm n| = (weight n : ℤ) := by
  simp [signedTerm, weight, abs_pow]

private theorem index_lt_weight {n : ℕ} (hn : 1 < n) : n < weight n := by
  have h0 : n ≠ 0 := by omega
  have hd : 1 < n.divisors.card := Finset.one_lt_card.mpr
    ⟨1, Nat.one_mem_divisors.mpr h0, n, n.mem_divisors_self h0, by omega⟩
  calc
    n = n ^ 1 := (pow_one n).symm
    _ < n ^ n.divisors.card := Nat.pow_lt_pow_right hn hd

/-- There are counterexamples beyond every proposed threshold. -/
theorem arbitrarily_large_counterexamples (s : ℕ) :
    ∃ n : ℕ, s < n ∧ rho n < |signedTerm n| ^ 2 := by
  let bound := (Finset.range (s + 2)).sup weight
  let t := bound + s + 2
  have ht : 1 < t := by dsimp [t]; omega
  have hbt : bound < weight t := by
    have := index_lt_weight ht
    dsimp [t] at *
    omega
  have hmem : t ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨ht.le, le_rfl⟩
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 t) weight ⟨t, hmem⟩
  have hlarge : s + 1 < n := by
    by_contra! h
    have hm : n ∈ Finset.range (s + 2) := Finset.mem_range.mpr (by omega)
    have hs : weight n ≤ bound := Finset.le_sup (f := weight) hm
    have := hmax t hmem
    omega
  have hnt := (Finset.mem_Icc.mp hn).2
  have hw : (n : ℤ) < (weight n : ℤ) := by
    exact_mod_cast index_lt_weight (by omega : 1 < n)
  refine ⟨n, by omega, ?_⟩
  rw [abs_signedTerm]
  calc
    rho n ≤ ∑ _k ∈ Finset.Icc 1 n, (weight n : ℤ) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      have hkw := hmax k (Finset.mem_Icc.mpr ⟨hk1, hkn.trans hnt⟩)
      calc
        signedTerm k ≤ |signedTerm k| := le_abs_self _
        _ = (weight k : ℤ) := abs_signedTerm k
        _ ≤ (weight n : ℤ) := by exact_mod_cast hkw
    _ = (n : ℤ) * (weight n : ℤ) := by simp
    _ < (weight n : ℤ) ^ 2 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right hw (by omega)

/-- The negation of Conjecture 4, with its stated positive threshold. -/
theorem disproof : ¬ ∃ s : ℕ, 0 < s ∧ ∀ n : ℕ, s < n → |signedTerm n| ^ 2 ≤ rho n := by
  rintro ⟨s, _, h⟩
  obtain ⟨n, hn, hlt⟩ := arbitrarily_large_counterexamples s
  exact (not_le_of_gt hlt) (h n hn)

end JensenConjectureFour
