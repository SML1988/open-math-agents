import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases

/-! Cino Hilliard's hyperfactorial-plus-61 conjecture in OEIS A079321 and A079322. -/
namespace HyperfactorialSixtyOne

def hyper : ℕ → ℕ
  | 0 => 1
  | n + 1 => hyper n * (n + 1) ^ (n + 1)

private theorem hyper_pos (n : ℕ) : 0 < hyper n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.pow_pos (Nat.succ_pos n))

private theorem divides_from_sixty_one {n : ℕ} (hn : 61 ≤ n) : 61 ∣ hyper n := by
  induction n, hn using Nat.le_induction with
  | base => exact dvd_mul_of_dvd_right (dvd_pow_self 61 (by decide : 61 ≠ 0)) _
  | succ n _ ih => exact dvd_mul_of_dvd_left ih _

/-- Read the least significant radix-16 digit at each step. -/
private def powTwoMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e => ((powTwoMod m k (e / 16)) ^ 16 * 2 ^ (e % 16)) % m

private theorem powTwoMod_correct (m k e : ℕ) (he : e < 16 ^ k) :
    powTwoMod m k e ≡ 2 ^ e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ k ih =>
    have hdiv : e / 16 < 16 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr (by simpa [pow_succ] using he)
    have hexp : 2 ^ e = ((2 : ℕ) ^ (e / 16)) ^ 16 * 2 ^ (e % 16) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hexp]
    exact (Nat.mod_modEq _ _).trans (((ih _ hdiv).pow 16).mul_right _)

private theorem from_fermat {m k : ℕ} (hc : Nat.Coprime 2 m)
    (hsize : m - 1 < 16 ^ k)
    (bad : ¬ (powTwoMod m k (m - 1) ≡ 1 [MOD m])) : ¬ m.Prime := by
  intro hp
  exact bad ((powTwoMod_correct _ _ _ hsize).trans (Nat.ModEq.pow_card_sub_one_eq_one hp hc))

private def smallDivisor (n : ℕ) : ℕ :=
  (#[0,2,5,13,11,11,877,23,947,97,381209,184211,0,0,8297,31,149,0,217057,0,6311,
    59,50773,79,79,599,751,101,131,0,151,6779,7793,402139,0,467,563,0,0,0,0,103,167,
    59,0,491357,313,0,821,67,12391,0,0,0,28183,79,59,1163,0,137,79] : Array ℕ)[n]!

private def SmallCheck (i : Fin 61) : Prop :=
  let d := smallDivisor i.val
  let m := hyper i.val + 61
  1 < d → d < m ∧ m % d = 0

private instance (i : Fin 61) : Decidable (SmallCheck i) := by unfold SmallCheck; infer_instance

private theorem smallChecks : ∀ i : Fin 61, SmallCheck i := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_12 : ¬ (hyper 12 + 61).Prime := by
  apply from_fermat (k := 58) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_13 : ¬ (hyper 13 + 61).Prime := by
  apply from_fermat (k := 70) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_17 : ¬ (hyper 17 + 61).Prime := by
  apply from_fermat (k := 131) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_19 : ¬ (hyper 19 + 61).Prime := by
  apply from_fermat (k := 170) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_29 : ¬ (hyper 29 + 61).Prime := by
  apply from_fermat (k := 453) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_34 : ¬ (hyper 34 + 61).Prime := by
  apply from_fermat (k := 653) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_37 : ¬ (hyper 37 + 61).Prime := by
  apply from_fermat (k := 793) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_38 : ¬ (hyper 38 + 61).Prime := by
  apply from_fermat (k := 843) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_39 : ¬ (hyper 39 + 61).Prime := by
  apply from_fermat (k := 894) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_40 : ¬ (hyper 40 + 61).Prime := by
  apply from_fermat (k := 947) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_44 : ¬ (hyper 44 + 61).Prime := by
  apply from_fermat (k := 1177) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_47 : ¬ (hyper 47 + 61).Prime := by
  apply from_fermat (k := 1368) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_51 : ¬ (hyper 51 + 61).Prime := by
  apply from_fermat (k := 1647) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_52 : ¬ (hyper 52 + 61).Prime := by
  apply from_fermat (k := 1721) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_53 : ¬ (hyper 53 + 61).Prime := by
  apply from_fermat (k := 1797) <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem failed_58 : ¬ (hyper 58 + 61).Prime := by
  apply from_fermat (k := 2203) <;> decide +kernel

theorem composite (n : ℕ) (hn : 1 ≤ n) : ¬ (hyper n + 61).Prime := by
  by_cases large : 61 ≤ n
  · have hd := dvd_add (divides_from_sixty_one large) (dvd_refl 61)
    exact Nat.not_prime_of_dvd_of_lt hd (by decide) (by have := hyper_pos n; omega)
  have small : n ≤ 60 := by omega
  by_cases hd : 1 < smallDivisor n
  · obtain ⟨hlt, hmod⟩ := smallChecks ⟨n, by omega⟩ hd
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmod) hd hlt
  interval_cases n <;> first
    | exact (hd (by decide)).elim
    | exact failed_12
    | exact failed_13
    | exact failed_17
    | exact failed_19
    | exact failed_29
    | exact failed_34
    | exact failed_37
    | exact failed_38
    | exact failed_39
    | exact failed_40
    | exact failed_44
    | exact failed_47
    | exact failed_51
    | exact failed_52
    | exact failed_53
    | exact failed_58


private theorem hyper_eq_product (n : ℕ) : hyper n = ∏ k ∈ Finset.Icc 1 n, k ^ k := by
  induction n with
  | zero => decide
  | succ n ih => rw [hyper, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih]

/-- The offset-61 conjecture in the comments to OEIS A079321 and A079322. -/
theorem hilliard (n : ℕ) (hn : 1 ≤ n) : ¬ ((∏ k ∈ Finset.Icc 1 n, k ^ k) + 61).Prime := by
  rw [← hyper_eq_product]
  exact composite n hn

#print axioms hilliard

end HyperfactorialSixtyOne
