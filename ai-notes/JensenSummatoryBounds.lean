module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.FieldSimp
public section

/-! Quantitative divisor comparisons for Simon K. Jensen’s Conjectures 2 and 3.
The comparison using the largest odd prime factor is adapted from our proof of Conjecture 1. -/

namespace JensenSummatoryBounds

private abbrev tau (n : ℕ) := n.divisors.card

private theorem tau_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) : tau (p ^ a) = a + 1 := by
  simp [tau, Nat.divisors_prime_pow hp]

private theorem tau_pow_factor {p r : ℕ} (hp : p.Prime) (hr : ¬ p ∣ r) (a : ℕ) :
    tau (p ^ a * r) = (a + 1) * tau r := by
  rw [show tau (p ^ a * r) = tau (p ^ a) * tau r from
    ((hp.coprime_iff_not_dvd.mpr hr).pow_left a).card_divisors_mul, tau_prime_pow hp]

private theorem square_of_odd_tau (n : ℕ) : Odd (tau n) → ∃ s : ℕ, n = s * s := by
  induction n using Nat.recOnPrimePow with
  | zero => exact fun _ => ⟨0, rfl⟩
  | one => exact fun _ => ⟨1, rfl⟩
  | prime_pow_mul r p a hp hr _ ih =>
    intro h
    rw [tau_pow_factor hp hr, Nat.odd_mul] at h
    obtain ⟨s, hs⟩ := ih h.2
    obtain ⟨j, hj⟩ := h.1
    have ha : a = j + j := by omega
    refine ⟨p ^ j * s, ?_⟩
    rw [ha, pow_add, hs]
    ring

private theorem tau_two_factors {p r : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (h2r : ¬ 2 ∣ r) (hpr : ¬ p ∣ r) (a b : ℕ) :
    tau (2 ^ a * (p ^ b * r)) = (a + 1) * (b + 1) * tau r := by
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_right b
  have hn : ¬ 2 ∣ p ^ b * r :=
    Nat.prime_two.coprime_iff_not_dvd.mp (hc.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr h2r))
  rw [tau_pow_factor Nat.prime_two hn, tau_pow_factor hp hpr, Nat.mul_assoc]

private def NearGain (n m : ℕ) : Prop := n ≤ 2 * m ∧ 16 * tau n ≤ 15 * tau m

private theorem replace_by_two {p r a b j : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p)
    (h2r : ¬ 2 ∣ r) (hpr : ¬ p ∣ r) (hr : 0 < r)
    (hlo : 2 ^ j < p) (hhi : p ≤ 2 * 2 ^ j)
    (_hn : 65536 ≤ 2 ^ a * (p ^ (b + 1) * r))
    (hgain : 16 * ((a + 1) * (b + 2)) ≤ 15 * ((a + j + 1) * (b + 1))) :
    ∃ m : ℕ, 0 < m ∧ m < 2 ^ a * (p ^ (b + 1) * r) ∧
      NearGain (2 ^ a * (p ^ (b + 1) * r)) m := by
  let c := 2 ^ a * (p ^ b * r)
  let m := 2 ^ (a + j) * (p ^ b * r)
  have hpos := hp.pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hn' : 2 ^ a * (p ^ (b + 1) * r) = c * p := by dsimp [c]; rw [pow_succ]; ring
  have hm' : m = c * 2 ^ j := by dsimp [m, c]; rw [pow_add]; ring
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · rw [hm', hn']; exact Nat.mul_lt_mul_of_pos_left hlo hc
  · rw [hm', hn']; calc
      _ ≤ c * (2 * 2 ^ j) := Nat.mul_le_mul_left _ hhi
      _ = _ := by ring
  · dsimp [m]
    rw [tau_two_factors hp hodd h2r hpr, tau_two_factors hp hodd h2r hpr]
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (tau r) hgain

private theorem replace_by_new_prime {p q r a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd : ¬ 2 ∣ p) (h2r : ¬ 2 ∣ r) (hpr : ¬ p ∣ r) (hr : 0 < r)
    (hlo : p < q) (hhi : q < 2 * p) (hqN : ¬ q ∣ 2 ^ (a + 1) * (p ^ (b + 1) * r))
    (_hn : 65536 ≤ 2 ^ (a + 1) * (p ^ (b + 1) * r))
    (hgain : 16 * ((a + 2) * (b + 2)) ≤ 15 * (2 * ((a + 1) * (b + 1)))) :
    ∃ m : ℕ, 0 < m ∧ m < 2 ^ (a + 1) * (p ^ (b + 1) * r) ∧
      NearGain (2 ^ (a + 1) * (p ^ (b + 1) * r)) m := by
  let c := 2 ^ a * (p ^ b * r)
  have hp' := hp.pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hN : 2 ^ (a + 1) * (p ^ (b + 1) * r) = c * (2 * p) := by
    dsimp [c]; simp only [pow_succ]; ring
  have hqc : ¬ q ∣ c := fun h => hqN (hN ▸ dvd_mul_of_dvd_left h _)
  have hcount : tau (q * c) = 2 * tau c := by
    simpa using tau_pow_factor hq hqc 1
  have hm := Nat.mul_pos hq.pos hc
  refine ⟨q * c, hm, ?_, ?_, ?_⟩
  · rw [hN, Nat.mul_comm q c]; exact Nat.mul_lt_mul_of_pos_left hhi hc
  · rw [hN]; calc
      _ ≤ c * (2 * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlo.le)
      _ = _ := by ring
  · rw [hcount, tau_two_factors hp hodd h2r hpr]
    dsimp [c]
    rw [tau_two_factors hp hodd h2r hpr]
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right (tau r) hgain

private theorem mixed_gain {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 3 ≤ a ∨ 3 ≤ b) :
    16 * ((a + 2) * (b + 2)) ≤ 15 * (2 * ((a + 1) * (b + 1))) := by
  rcases h with h | h
  · have i : 4 * (a + 2) ≤ 5 * (a + 1) := by omega
    have j : 2 * (b + 2) ≤ 3 * (b + 1) := by omega
    nlinarith only [Nat.mul_le_mul i j]
  · have i : 2 * (a + 2) ≤ 3 * (a + 1) := by omega
    have j : 4 * (b + 2) ≤ 5 * (b + 1) := by omega
    nlinarith only [Nat.mul_le_mul i j]

private theorem dyadic_below {p : ℕ} (hp : 3 ≤ p) (ho : ¬ 2 ∣ p) :
    ∃ j : ℕ, 1 ≤ j ∧ (5 ≤ p → 2 ≤ j) ∧ 2 ^ j < p ∧ p ≤ 2 * 2 ^ j := by
  let j := Nat.log 2 p
  have low : 2 ^ j ≤ p := Nat.pow_log_le_self 2 (by omega)
  have high : p < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hj : 1 ≤ j := by
    by_contra! h
    have he : j = 0 := by omega
    rw [he] at high
    norm_num at high
    omega
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · intro h5
    by_contra! h
    have he : j = 1 := by omega
    rw [he] at high
    norm_num at high
    omega
  · refine lt_of_le_of_ne low ?_
    intro he
    exact ho (he ▸ dvd_pow_self 2 (by omega : j ≠ 0))
  · rw [pow_succ] at high
    omega

private theorem pure_two {a : ℕ} (hn : 65536 ≤ 2 ^ a) :
    ∃ m : ℕ, 0 < m ∧ m < 2 ^ a ∧ NearGain (2 ^ a) m := by
  have ha : 4 ≤ a := by
    by_contra! h
    interval_cases a <;> norm_num at hn
  let b := a - 2
  have hab : a = b + 2 := by dsimp [b]; omega
  have hpow : 2 ^ a = 4 * 2 ^ b := by rw [hab, pow_add]; ring
  have hb : 0 < 2 ^ b := by positivity
  have hm : 0 < 3 * 2 ^ b := by positivity
  refine ⟨3 * 2 ^ b, hm, ?_, ?_, ?_⟩
  · omega
  · omega
  · have hcop := (show Nat.Coprime 3 2 by decide).pow_right b
    rw [show tau (3 * 2 ^ b) = tau 3 * tau (2 ^ b) from hcop.card_divisors_mul,
      tau_prime_pow Nat.prime_two, tau_prime_pow Nat.prime_two]
    have three : tau 3 = 2 := by simpa using tau_prime_pow (by decide : Nat.Prime 3) 1
    rw [three]
    omega

private theorem large_case {n : ℕ} (hn : 65536 ≤ n) (hnodd : Odd (tau n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ NearGain n m := by
  obtain ⟨a, s, h2s, hs⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide)
  have hspos : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    simp [he] at hs
    omega
  by_cases hs1 : s = 1
  · rw [hs1, mul_one] at hs
    rw [hs] at hn ⊢
    exact pure_two hn
  have hset : s.primeFactors.Nonempty :=
    ⟨s.minFac, (Nat.minFac_prime hs1).mem_primeFactors (Nat.minFac_dvd s) hspos.ne'⟩
  let p := s.primeFactors.max' hset
  obtain ⟨hp, hps, _⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem s.primeFactors hset)
  change p.Prime at hp
  change p ∣ s at hps
  have hmax {q : ℕ} (hq : q.Prime) (hqs : q ∣ s) : q ≤ p :=
    Finset.le_max' _ _ (hq.mem_primeFactors hqs hspos.ne')
  have hodd : ¬ 2 ∣ p := fun h => h2s (h.trans hps)
  have hpne : p ≠ 2 := by rintro he; apply hodd; rw [he]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨B, r, hpr, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd hspos.ne' p hp.ne_one
  have h2r : ¬ 2 ∣ r := fun h => h2s (hfac ▸ dvd_mul_of_dvd_right h _)
  have hr : 0 < r := by
    by_contra! h
    have he : r = 0 := by omega
    simp [he] at hfac
    omega
  have hnfac : n = 2 ^ a * (p ^ B * r) := hs.trans (congrArg (fun z => 2 ^ a * z) hfac)
  rw [hnfac, tau_two_factors hp hodd h2r hpr, Nat.odd_mul, Nat.odd_mul] at hnodd
  obtain ⟨u, hu⟩ := hnodd.1.1
  obtain ⟨v, hv⟩ := hnodd.1.2
  rw [hnfac] at hn ⊢
  cases B with
  | zero => simp only [pow_zero, one_mul] at hfac; exact (hpr (hfac ▸ hps)).elim
  | succ b =>
    have hb : 1 ≤ b := by omega
    obtain ⟨j, hj, hj5, hlow, hhigh⟩ := dyadic_below hp3 hodd
    cases a with
    | zero =>
      apply replace_by_two hp hodd h2r hpr hr hlow hhigh hn
      have hmul := Nat.mul_le_mul_right (b + 1) (show 30 ≤ 15 * (0 + j + 1) by omega)
      nlinarith only [hmul, hb]
    | succ a =>
      have ha : 1 ≤ a := by omega
      by_cases big : 3 ≤ a ∨ 3 ≤ b
      · obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
        have hqne : q ≠ 2 := by omega
        have h2q : ¬ 2 ∣ q := fun h => hqne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
        have hstrict : q < 2 * p := lt_of_le_of_ne hqle (by
          intro he
          exact h2q (he ▸ dvd_mul_right 2 p))
        apply replace_by_new_prime hp hq hodd h2r hpr hr hpq hstrict _ hn (mixed_gain ha hb big)
        rw [← hfac]
        intro hd
        rcases hq.dvd_mul.mp hd with h | h
        · exact hqne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
        · exact hpq.not_ge (hmax hq h)
      · have ea : a = 1 := by omega
        have eb : b = 1 := by omega
        subst a; subst b
        have hp5 : 5 ≤ p := by
          by_contra! hsmall
          have h3 : p = 3 := by rcases hp.eq_two_or_odd with h | h <;> omega
          have hr1 : r = 1 := by
            by_contra hr1
            have ht := Nat.minFac_prime hr1
            have hd := Nat.minFac_dvd r
            have hle := hmax ht (hfac ▸ dvd_mul_of_dvd_right hd _)
            have hl := ht.two_le
            have hor : r.minFac = 2 ∨ r.minFac = p := by omega
            rcases hor with e | e
            · exact h2r (e ▸ hd)
            · exact hpr (e ▸ hd)
          norm_num [h3, hr1] at hn
        apply replace_by_two hp hodd h2r hpr hr hlow hhigh hn
        have := hj5 hp5
        omega

private theorem power_gain {n m : ℕ} (hn : 4194304 ≤ n) (hm : 0 < m)
    (hnear : n ≤ 2 * m) (hcount : 22 * (tau n + 2) ≤ 21 * tau m) :
    n ^ (tau n + 2) ≤ m ^ tau m := by
  have hh : 4194304 * n ^ 21 ≤ n ^ 22 := by
    calc
      _ ≤ n * n ^ 21 := Nat.mul_le_mul_right _ hn
      _ = _ := by ring
  have ht := Nat.pow_le_pow_left hnear 22
  rw [mul_pow] at ht
  norm_num1 at ht
  have hb : n ^ 21 ≤ m ^ 22 := by omega
  have hc : (n ^ (tau n + 2)) ^ 21 ≤ (m ^ tau m) ^ 21 := by
    calc
      _ = (n ^ 21) ^ (tau n + 2) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (m ^ 22) ^ (tau n + 2) := Nat.pow_le_pow_left hb _
      _ = m ^ (22 * (tau n + 2)) := (pow_mul _ _ _).symm
      _ ≤ m ^ (21 * tau m) := Nat.pow_le_pow_right hm hcount
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_left (by decide : 21 ≠ 0)).mp hc

private def fastTau (n : ℕ) : ℕ := n.primeFactors.prod (n.factorization · + 1)

private theorem large_weight_gain {n : ℕ} (hn : 4194304 ≤ n) (ho : Odd (tau n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n ^ (tau n + 2) ≤ m ^ tau m := by
  by_cases hd : 110 ≤ tau n
  · obtain ⟨m, hm, hlt, hnear, hg⟩ := large_case (by omega : 65536 ≤ n) ho
    exact ⟨m, hm, hlt, power_gain hn hm hnear (by omega)⟩
  · let m := 83160 * ((n - 1) / 83160)
    have hlo : n - 1 = m + (n - 1) % 83160 := by
      dsimp [m]
      omega
    have hr := Nat.mod_lt (n - 1) (by decide : 0 < 83160)
    have hm : 0 < m := by omega
    have hf : 83160 ∣ m := ⟨_, rfl⟩
    have h128 : tau 83160 = 128 := by
      rw [show tau 83160 = fastTau 83160 from Nat.card_divisors (by decide)]
      decide +kernel
    have hdvd := Finset.card_le_card (Nat.divisors_subset_of_dvd hm.ne' hf)
    change tau 83160 ≤ tau m at hdvd
    exact ⟨m, hm, by omega, power_gain hn hm (by omega) (by omega)⟩


private def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,a) :: rest => p ^ a * factorValue rest

private def factorCount (d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,a) :: rest => (a * d + 1) * factorCount d rest

private def noSmallFactor (p : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (p < d * d)
  | fuel + 1, d =>
    if p < d * d then true else decide (p % d ≠ 0) && noSmallFactor p fuel (d + 1)

private theorem noSmallFactor_sound {p q : ℕ} (fuel d : ℕ)
    (h : noSmallFactor p fuel d = true) (hd : d ≤ q) (hq : q * q ≤ p) : ¬ q ∣ p := by
  induction fuel generalizing d with
  | zero =>
    simp only [noSmallFactor, decide_eq_true_eq] at h
    have hsq := Nat.mul_le_mul hd hd
    omega
  | succ fuel ih =>
    simp only [noSmallFactor] at h
    split at h
    · have hsq := Nat.mul_le_mul hd hd
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases he : d = q
      · subst q
        exact fun hdiv => h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 (by omega)

private def primeCheck (p : ℕ) := decide (2 ≤ p) && noSmallFactor p 45 2

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hc
  have hl : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hu : p.minFac * p.minFac ≤ p := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < p) hc
  exact noSmallFactor_sound 45 2 h.2 hl hu (Nat.minFac_dvd p)

private def factorChecks : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_) :: rest => primeCheck p && decide (factorValue rest % p ≠ 0) && factorChecks rest

private theorem factorCount_correct (fs : List (ℕ × ℕ)) (d : ℕ) (hf : factorChecks fs = true) :
    tau ((factorValue fs) ^ d) = factorCount d fs := by
  induction fs with
  | nil => simp [factorValue, factorCount, tau]
  | cons pair rest ih =>
    obtain ⟨p, a⟩ := pair
    simp only [factorChecks, Bool.and_eq_true, decide_eq_true_eq] at hf
    have hp := primeCheck_sound hf.1.1
    have hc : ¬ p ∣ (factorValue rest) ^ d := fun h =>
      hf.1.2 (Nat.mod_eq_zero_of_dvd (hp.dvd_of_dvd_pow h))
    simp only [factorValue, factorCount, mul_pow, ← pow_mul]
    rw [tau_pow_factor hp hc, ih hf.2]

/- The finite table is checked from factorizations of integers below 2048.
   The search only proposes factors. Every product, primality and coprimality
   condition is checked again before its divisor count is used. -/
private def stripFactor (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if m % p = 0 then let (a, r) := stripFactor p fuel (m / p); (a + 1, r)
    else (0, m)

private def trialFactors : List ℕ → ℕ → List (ℕ × ℕ)
  | [], m => if 1 < m then [(m, 1)] else []
  | p :: ps, m =>
    if m ≤ 1 then [] else if m < p * p then [(m, 1)] else
    let (a, r) := stripFactor p 11 m
    if a = 0 then trialFactors ps r else (p, a) :: trialFactors ps r

private def smallFactors (s : ℕ) := trialFactors [2,3,5,7,11,13,17,19,23,29,31,37,41,43] s


private structure Block where
  lo : ℕ
  hi : ℕ
  witness : ℕ
  cap : ℕ
  factors : List (ℕ × ℕ)
  deriving Inhabited

private def block (i : Fin 15) : Block :=
  (#[⟨13, 17, 168, 9, [(2, 3), (3, 1), (7, 1)]⟩,
    ⟨18, 23, 240, 15, [(2, 4), (3, 1), (5, 1)]⟩,
    ⟨24, 26, 540, 21, [(2, 2), (3, 3), (5, 1)]⟩,
    ⟨27, 30, 720, 27, [(2, 4), (3, 2), (5, 1)]⟩,
    ⟨31, 41, 840, 25, [(2, 3), (3, 1), (5, 1), (7, 1)]⟩,
    ⟨42, 59, 1680, 27, [(2, 4), (3, 1), (5, 1), (7, 1)]⟩,
    ⟨60, 63, 3360, 45, [(2, 5), (3, 1), (5, 1), (7, 1)]⟩,
    ⟨64, 83, 3960, 35, [(2, 3), (3, 2), (5, 1), (11, 1)]⟩,
    ⟨84, 119, 5040, 45, [(2, 4), (3, 2), (5, 1), (7, 1)]⟩,
    ⟨120, 179, 13860, 63, [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1)]⟩,
    ⟨180, 359, 30240, 81, [(2, 5), (3, 3), (5, 1), (7, 1)]⟩,
    ⟨360, 448, 110880, 135, [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1)]⟩,
    ⟨449, 839, 196560, 135, [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1)]⟩,
    ⟨840, 1259, 665280, 189, [(2, 6), (3, 3), (5, 1), (7, 1), (11, 1)]⟩,
    ⟨1260, 2047, 1441440, 243, [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]⟩] : Array Block)[i.val]!

private def blockIndex (s : ℕ) : Fin 15 :=
  if s ≤ 17 then 0 else
  if s ≤ 23 then 1 else
  if s ≤ 26 then 2 else
  if s ≤ 30 then 3 else
  if s ≤ 41 then 4 else
  if s ≤ 59 then 5 else
  if s ≤ 63 then 6 else
  if s ≤ 83 then 7 else
  if s ≤ 119 then 8 else
  if s ≤ 179 then 9 else
  if s ≤ 359 then 10 else
  if s ≤ 448 then 11 else
  if s ≤ 839 then 12 else
  if s ≤ 1259 then 13 else 14

private def WeightEntry (i : Fin 15) : Prop :=
  let b := block i
  0 < b.witness ∧ b.witness < b.lo * b.lo ∧ factorChecks b.factors = true ∧
    factorValue b.factors = b.witness ∧
    (b.hi * b.hi) ^ (b.cap + 2) ≤ b.witness ^ factorCount 1 b.factors

private instance (i : Fin 15) : Decidable (WeightEntry i) := by unfold WeightEntry; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem block_weights : ∀ i : Fin 15, WeightEntry i := by decide +kernel

private def CountEntry (s : ℕ) : Prop :=
  let b := block (blockIndex s)
  let fs := smallFactors s
  s < 13 ∨ (b.lo ≤ s ∧ s ≤ b.hi ∧ factorChecks fs = true ∧ factorValue fs = s ∧
    factorCount 2 fs ≤ b.cap)

private instance (s : ℕ) : Decidable (CountEntry s) := by unfold CountEntry; infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice00 : ∀ i : Fin 64, CountEntry (64 * 0 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice01 : ∀ i : Fin 64, CountEntry (64 * 1 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice02 : ∀ i : Fin 64, CountEntry (64 * 2 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice03 : ∀ i : Fin 64, CountEntry (64 * 3 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice04 : ∀ i : Fin 64, CountEntry (64 * 4 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice05 : ∀ i : Fin 64, CountEntry (64 * 5 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice06 : ∀ i : Fin 64, CountEntry (64 * 6 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice07 : ∀ i : Fin 64, CountEntry (64 * 7 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice08 : ∀ i : Fin 64, CountEntry (64 * 8 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice09 : ∀ i : Fin 64, CountEntry (64 * 9 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice10 : ∀ i : Fin 64, CountEntry (64 * 10 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice11 : ∀ i : Fin 64, CountEntry (64 * 11 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice12 : ∀ i : Fin 64, CountEntry (64 * 12 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice13 : ∀ i : Fin 64, CountEntry (64 * 13 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice14 : ∀ i : Fin 64, CountEntry (64 * 14 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice15 : ∀ i : Fin 64, CountEntry (64 * 15 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice16 : ∀ i : Fin 64, CountEntry (64 * 16 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice17 : ∀ i : Fin 64, CountEntry (64 * 17 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice18 : ∀ i : Fin 64, CountEntry (64 * 18 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice19 : ∀ i : Fin 64, CountEntry (64 * 19 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice20 : ∀ i : Fin 64, CountEntry (64 * 20 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice21 : ∀ i : Fin 64, CountEntry (64 * 21 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice22 : ∀ i : Fin 64, CountEntry (64 * 22 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice23 : ∀ i : Fin 64, CountEntry (64 * 23 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice24 : ∀ i : Fin 64, CountEntry (64 * 24 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice25 : ∀ i : Fin 64, CountEntry (64 * 25 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice26 : ∀ i : Fin 64, CountEntry (64 * 26 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice27 : ∀ i : Fin 64, CountEntry (64 * 27 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice28 : ∀ i : Fin 64, CountEntry (64 * 28 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice29 : ∀ i : Fin 64, CountEntry (64 * 29 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice30 : ∀ i : Fin 64, CountEntry (64 * 30 + i.val) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem countSlice31 : ∀ i : Fin 64, CountEntry (64 * 31 + i.val) := by decide +kernel

private theorem block_counts (s : Fin 2048) : CountEntry s.val := by
  let b : Fin 32 := ⟨s.val / 64, by omega⟩
  let i : Fin 64 := ⟨s.val % 64, Nat.mod_lt _ (by decide)⟩
  suffices h : ∀ c : ℕ, c < 32 → CountEntry (64 * c + i.val) by
    have he : 64 * b.val + i.val = s.val := by dsimp [b, i]; omega
    exact he ▸ h b.val b.isLt
  intro c hc
  interval_cases c
  · exact countSlice00 i
  · exact countSlice01 i
  · exact countSlice02 i
  · exact countSlice03 i
  · exact countSlice04 i
  · exact countSlice05 i
  · exact countSlice06 i
  · exact countSlice07 i
  · exact countSlice08 i
  · exact countSlice09 i
  · exact countSlice10 i
  · exact countSlice11 i
  · exact countSlice12 i
  · exact countSlice13 i
  · exact countSlice14 i
  · exact countSlice15 i
  · exact countSlice16 i
  · exact countSlice17 i
  · exact countSlice18 i
  · exact countSlice19 i
  · exact countSlice20 i
  · exact countSlice21 i
  · exact countSlice22 i
  · exact countSlice23 i
  · exact countSlice24 i
  · exact countSlice25 i
  · exact countSlice26 i
  · exact countSlice27 i
  · exact countSlice28 i
  · exact countSlice29 i
  · exact countSlice30 i
  · exact countSlice31 i

private theorem weight_gain {n : ℕ} (hn : 169 ≤ n) (ho : Odd (tau n)) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ n ^ (tau n + 2) ≤ m ^ tau m := by
  by_cases hlarge : 4194304 ≤ n
  · exact large_weight_gain hlarge ho
  obtain ⟨s, rfl⟩ := square_of_odd_tau n ho
  have hlow : 13 ≤ s := by
    by_contra! h
    have := Nat.mul_le_mul (show s ≤ 12 by omega) (show s ≤ 12 by omega)
    omega
  have hhigh : s < 2048 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  let b := block (blockIndex s)
  let fs := smallFactors s
  have hv := block_counts ⟨s, hhigh⟩
  change s < 13 ∨ (b.lo ≤ s ∧ s ≤ b.hi ∧ factorChecks fs = true ∧ factorValue fs = s ∧
    factorCount 2 fs ≤ b.cap) at hv
  obtain ⟨hl, hh, hfs, hs, hcap⟩ := hv.resolve_left (by omega)
  have hw := block_weights (blockIndex s)
  change 0 < b.witness ∧ b.witness < b.lo * b.lo ∧ factorChecks b.factors = true ∧
    factorValue b.factors = b.witness ∧
    (b.hi * b.hi) ^ (b.cap + 2) ≤ b.witness ^ factorCount 1 b.factors at hw
  obtain ⟨hmpos, hmlt, hmf, hmv, hweight⟩ := hw
  have ht : tau (s * s) = factorCount 2 fs := by
    simpa only [hs, pow_two] using factorCount_correct fs 2 hfs
  have hmt : tau b.witness = factorCount 1 b.factors := by
    simpa only [hmv, pow_one] using factorCount_correct b.factors 1 hmf
  have hpos : 0 < b.hi * b.hi := Nat.mul_pos (by omega) (by omega)
  refine ⟨b.witness, hmpos, hmlt.trans_le (Nat.mul_le_mul hl hl), ?_⟩
  calc
    (s * s) ^ (tau (s * s) + 2) ≤ (b.hi * b.hi) ^ (tau (s * s) + 2) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul hh hh) _
    _ ≤ (b.hi * b.hi) ^ (b.cap + 2) := Nat.pow_le_pow_right hpos (by omega)
    _ ≤ b.witness ^ factorCount 1 b.factors := hweight
    _ = b.witness ^ tau b.witness := by rw [hmt]


def signedTerm (n : ℕ) : ℤ := (-(n : ℤ)) ^ tau n

def rho (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, signedTerm (j + 1)

private def weight (n : ℕ) := n ^ tau n

private theorem abs_term (n : ℕ) : |signedTerm n| = (weight n : ℤ) := by
  simp [signedTerm, weight, abs_pow]

private theorem even_term {n : ℕ} (he : Even (tau n)) : signedTerm n = (weight n : ℤ) := by
  simp [signedTerm, weight, he.neg_pow]

private theorem odd_term {n : ℕ} (ho : Odd (tau n)) : signedTerm n = -(weight n : ℤ) := by
  simp [signedTerm, weight, ho.neg_pow]

private theorem rho_succ (n : ℕ) : rho (n + 1) = rho n + signedTerm (n + 1) := by
  simp [rho, Finset.sum_range_succ]

private def fastTerm (n : ℕ) : ℤ := (-(n : ℤ)) ^ fastTau n

private def fastRho : ℕ → ℤ
  | 0 => 0
  | n + 1 => fastRho n + fastTerm (n + 1)

private theorem fastTerm_eq {n : ℕ} (hn : n ≠ 0) : fastTerm n = signedTerm n := by
  unfold fastTerm signedTerm
  rw [show tau n = fastTau n from Nat.card_divisors hn]

private theorem fastRho_eq (n : ℕ) : fastRho n = rho n := by
  induction n with
  | zero => simp [rho, fastRho]
  | succ n ih => rw [fastRho, rho_succ, ih, fastTerm_eq (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem early_checks : ∀ j : Fin 169, let n := j.val
    (48 ≤ n → 0 < fastRho n) ∧ (49 ≤ n → |fastTerm n| < fastRho n) ∧
    (0 < n → n < 168 → n ^ fastTau n < 168 ^ fastTau 168) := by
  decide +kernel

private theorem small_positive {n : ℕ} (hl : 48 ≤ n) (hh : n ≤ 168) : 0 < rho n := by
  rw [← fastRho_eq]
  exact (early_checks ⟨n, by omega⟩).1 hl

private theorem initial_max {k : ℕ} (hk : 0 < k) (hlt : k < 168) : weight k < weight 168 := by
  have h := (early_checks ⟨k, by omega⟩).2.2 hk hlt
  simpa only [weight, tau, Nat.card_divisors hk.ne', Nat.card_divisors (by decide : 168 ≠ 0), fastTau] using h

private theorem tau168 : Even (tau 168) := by
  rw [show tau 168 = fastTau 168 from Nat.card_divisors (by decide)]
  decide +kernel

private def carry (M k : ℕ) : ℤ := ((M / k : ℕ) : ℤ)

private theorem debit {M k L : ℕ} (hk : 0 < k) (hL : (k + 1) ^ 2 * L ≤ M) :
    L + M / (k + 1) ≤ M / k := by
  have hq : L * (k + 1) ≤ M / (k + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hL)
  apply (Nat.le_div_iff_mul_le hk).mpr
  calc
    (L + M / (k + 1)) * k = L * k + M / (k + 1) * k := Nat.add_mul _ _ _
    _ ≤ M / (k + 1) + M / (k + 1) * k := by
      exact Nat.add_le_add_right ((Nat.mul_le_mul_left L (Nat.le_succ k)).trans hq) _
    _ = (M / (k + 1)) * (k + 1) := by ring
    _ ≤ M := Nat.div_mul_le_self M (k + 1)

private theorem carry_step (M : ℕ) {k : ℕ} (hk : 0 < k) : carry M (k + 1) ≤ carry M k := by
  have h := debit (M := M) (L := 0) hk (by simp)
  simp only [zero_add] at h
  unfold carry
  exact_mod_cast h

private theorem telescope (M lo hi : ℕ) (hle : lo ≤ hi)
    (h : ∀ k, lo ≤ k → k < hi → carry M (k + 1) - carry M k ≤ signedTerm (k + 1)) :
    rho lo - carry M lo ≤ rho hi - carry M hi := by
  have aux : ∀ i, lo ≤ i → i ≤ hi → rho lo - carry M lo ≤ rho i - carry M i := by
    intro i hil
    induction i, hil using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hlo ih =>
      intro hhi
      have prev := ih (by omega)
      have step := h i hlo (by omega)
      rw [rho_succ]
      omega
  exact aux hi hle le_rfl

private theorem large_sum {n : ℕ} (hn : 168 ≤ n)
    (gain : ∀ {k : ℕ}, 169 ≤ k → Odd (tau k) →
      ∃ j : ℕ, 0 < j ∧ j < k ∧ k ^ (tau k + 2) ≤ j ^ tau j) :
    0 < rho n ∧ (Odd (tau n) → |signedTerm n| < rho n) := by
  have h168 : 168 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by decide, hn⟩
  obtain ⟨m, hmem, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) weight ⟨168, h168⟩
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hmem
  have hm : 168 ≤ m := by
    by_contra! hs
    exact (initial_max (by omega) hs).not_ge (hmax 168 h168)
  let M := weight m
  have hM : 0 < M := Nat.pow_pos (by omega : 0 < m)
  have pay {k : ℕ} (hk : 168 ≤ k) (hkn : k ≤ n) (ho : Odd (tau k)) : k ^ 2 * weight k ≤ M := by
    have hne : k ≠ 168 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) tau168
    obtain ⟨j, hj, hjk, hw⟩ := gain (by omega : 169 ≤ k) ho
    calc
      k ^ 2 * weight k = k ^ (tau k + 2) := by rw [pow_add, Nat.mul_comm]; rfl
      _ ≤ weight j := hw
      _ ≤ M := hmax j (Finset.mem_Icc.mpr ⟨hj, hjk.le.trans hkn⟩)
  have twice {k : ℕ} (hk : 168 ≤ k) (hkn : k ≤ n) (ho : Odd (tau k)) : 2 * weight k ≤ M := by
    have sq := Nat.pow_le_pow_left (by omega : 2 ≤ k) 2
    exact (Nat.mul_le_mul_right _ (show 2 ≤ k ^ 2 by omega)).trans (pay hk hkn ho)
  have peak : signedTerm m = (M : ℤ) := by
    rcases Nat.even_or_odd (tau m) with he | ho
    · exact even_term he
    · have h := twice hm hmn ho
      change 2 * M ≤ M at h
      omega
  have charge {k : ℕ} (hk : 167 ≤ k) (hkn : k < n) :
      carry M (k + 1) - carry M k ≤ signedTerm (k + 1) := by
    rcases Nat.even_or_odd (tau (k + 1)) with he | ho
    · rw [even_term he]
      exact (sub_nonpos.mpr (carry_step M (by omega))).trans (Int.natCast_nonneg _)
    · have h := debit (by omega : 0 < k) (pay (by omega : 168 ≤ k + 1) (by omega) ho)
      have hz : (weight (k + 1) : ℤ) + carry M (k + 1) ≤ carry M k := by
        unfold carry
        exact_mod_cast h
      rw [odd_term ho]
      omega
  have left := telescope M 167 (m - 1) (by omega) (fun k hk hkm => charge hk (by omega))
  have right := telescope M m n hmn (fun k hmk hkn => charge (by omega) hkn)
  have hmEq : m - 1 + 1 = m := by omega
  have step := rho_succ (m - 1)
  rw [hmEq, peak] at step
  have hc := carry_step M (by omega : 0 < m - 1)
  rw [hmEq] at hc
  have hnonneg : 0 ≤ carry M n := Int.natCast_nonneg _
  have hinit := small_positive (n := 167) (by decide) (by decide)
  have hbudgetNat : 2 * (M / 167) ≤ M := by omega
  have hbudget : 2 * carry M 167 ≤ (M : ℤ) := by
    unfold carry
    exact_mod_cast hbudgetNat
  have keep : (M : ℤ) < 2 * rho n := by omega
  refine ⟨by omega, ?_⟩
  intro ho
  have htwice : 2 * (weight n : ℤ) ≤ (M : ℤ) := by exact_mod_cast twice hn le_rfl ho
  rw [abs_term]
  omega

/-- Conjecture 2 of Simon K. Jensen, section 3 (June 2023). -/
theorem conjecture_two (n : ℕ) (hn : 47 < n) : 0 < rho n := by
  by_cases h : 168 ≤ n
  · exact (large_sum h @weight_gain).1
  · exact small_positive (by omega) (by omega)

/-- Conjecture 3 of the same paper. -/
theorem conjecture_three (n : ℕ) (hn : 48 < n) : |signedTerm n| < rho n := by
  by_cases h : n ≤ 168
  · have hc := (early_checks ⟨n, by omega⟩).2.1 (by omega : 49 ≤ n)
    simpa only [fastTerm_eq (by omega : n ≠ 0), fastRho_eq] using hc
  · rcases Nat.even_or_odd (tau n) with he | ho
    · have hlast := rho_succ (n - 1)
      rw [show n - 1 + 1 = n by omega, even_term he] at hlast
      rw [abs_term]
      have := conjecture_two (n - 1) (by omega)
      omega
    · exact (large_sum (n := n) (by omega) @weight_gain).2 ho

end JensenSummatoryBounds
