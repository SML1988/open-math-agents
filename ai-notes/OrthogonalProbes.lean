module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public section

/-! A special case of https://mathoverflow.net/questions/482432.
The definitions below agree with the project's `statements/mo-482432.lean`. -/

namespace OMA.S_mo_482432

abbrev Vec (m n : ℕ) := Fin n → ZMod m

def pairing {m n : ℕ} (p q : Vec m n) : ZMod m :=
  ∑ i, ∑ j, p i * (if i < j then 1 else if j < i then -1 else 0) * q j

def values {m n : ℕ} (P Q : Finset (Vec m n)) : Set (Vec m n) :=
  {v | ∃ p ∈ P, ∃ q ∈ Q, pairing p q ≠ 0 ∧ (v = p + q ∨ v = p - q)}

private theorem pairing_add_left {m n : ℕ} (p q r : Vec m n) :
    pairing (p + q) r = pairing p r + pairing q r := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- A pairwise orthogonal family of probing vectors suffices whenever it covers `P`. -/
theorem orthogonal_cover {m n : ℕ} [NeZero m] (P Q T : Finset (Vec m n))
    (hsub : T ⊆ Q) (horth : ∀ q ∈ T, ∀ r ∈ T, pairing q r = 0)
    (hcover : ∀ p ∈ P, ∃ q ∈ T, pairing p q ≠ 0) :
    P.card ≤ (values P Q).ncard := by
  classical
  let active (p : Vec m n) := T.filter (fun q => pairing p q ≠ 0)
  let pick (s : Finset (Vec m n)) : Vec m n := if h : s.Nonempty then h.choose else 0
  let dir (p : Vec m n) := pick (active p)
  have hdir (p) (hp : p ∈ P) : dir p ∈ active p := by
    obtain ⟨q, hq, hpq⟩ := hcover p hp
    have hn : (active p).Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hpq⟩⟩
    simpa only [dir, pick, dif_pos hn] using hn.choose_spec
  have hinv (p) (hp : p ∈ P) : active (p + dir p) = active p := by
    have hd := (Finset.mem_filter.mp (hdir p hp)).1
    ext r
    by_cases hr : r ∈ T
    · simp [active, hr, pairing_add_left, horth (dir p) hd r hr]
    · simp [active, hr]
  rw [← Set.ncard_coe_finset P]
  apply Set.ncard_le_ncard_of_injOn (fun p => p + dir p)
  · intro p hp
    obtain ⟨hq, hn⟩ := Finset.mem_filter.mp (hdir p hp)
    exact ⟨p, hp, dir p, hsub hq, hn, Or.inl rfl⟩
  · intro p hp r hr heq
    have ha : active p = active r :=
      (hinv p hp).symm.trans ((congrArg active heq).trans (hinv r hr))
    change p + dir p = r + dir r at heq
    rw [show dir p = dir r from congrArg pick ha] at heq
    exact add_right_cancel heq

#print axioms orthogonal_cover

end OMA.S_mo_482432
