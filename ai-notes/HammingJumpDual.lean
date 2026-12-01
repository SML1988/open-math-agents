import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Rev

namespace OMA.S_mo_491521

def jumps {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j)).card

def volume (n k d : ℕ) (y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d)).card

def twistBit (i : ℕ) (x : Fin 2) : Fin 2 := if i % 2 = 0 then x else x.rev

def twist {n} (x : Fin n → Fin 2) : Fin n → Fin 2 := fun i => twistBit i.val (x i)

theorem twist_involutive {n} : Function.Involutive (@twist n) := by
  intro x
  funext i
  by_cases h : i.val % 2 = 0 <;> simp [twist, twistBit, h]

theorem twist_hamming {n} (x y : Fin n → Fin 2) :
    hammingDist (twist x) (twist y) = hammingDist x y := by
  apply hammingDist_comp (fun i : Fin n => twistBit i.val) (x := x) (y := y)
  intro i
  by_cases h : i.val % 2 = 0
  · intro a b e
    simpa [twistBit, h] using e
  · intro a b e
    simpa [twistBit, h] using congrArg Fin.rev e

private theorem twist_ne {n} (x : Fin n → Fin 2) (i j : Fin n) (h : j.val = i.val+1) :
    twist x i ≠ twist x j ↔ x i = x j := by
  have h₁ : ∀ a b : Fin 2, a ≠ b.rev ↔ a = b := by decide
  have h₂ : ∀ a b : Fin 2, a.rev ≠ b ↔ a = b := by decide
  by_cases e : i.val % 2 = 0
  · have o : j.val % 2 ≠ 0 := by omega
    simpa [twist, twistBit, e, o] using h₁ (x i) (x j)
  · have o : j.val % 2 = 0 := by omega
    simpa [twist, twistBit, e, o] using h₂ (x i) (x j)

theorem jumps_twist {n} (x : Fin n → Fin 2) :
    jumps x + jumps (twist x) = n-1 := by
  cases n with
  | zero => simp [jumps]
  | succ n =>
    classical
    let E := (Finset.univ : Finset (Fin (n+1))).erase (Fin.last n)
    let p := fun i : Fin (n+1) => ∃ j : Fin (n+1), j.val = i.val+1 ∧ x i ≠ x j
    have left : jumps x = (E.filter p).card := by
      unfold jumps
      congr 1
      ext i
      simp only [E, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
      exact ⟨fun h => ⟨fun eq => by
        rcases h with ⟨j, hj, _⟩
        subst i
        simp at hj
        omega, h⟩, And.right⟩
    have right : jumps (twist x) = (E.filter (fun i => ¬ p i)).card := by
      unfold jumps
      congr 1
      ext i
      simp only [E, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, and_true, true_and]
      constructor
      · rintro ⟨j,hj,hx⟩
        refine ⟨fun eq => by subst i; simp at hj; omega, ?_⟩
        rintro ⟨l,hl,hn⟩
        have : l=j := Fin.ext (hl.trans hj.symm)
        subst l
        exact hn ((twist_ne x i j hj).mp hx)
      · rintro ⟨hi,hp⟩
        have hn : i.val ≠ n := fun he => hi (Fin.ext he)
        let j : Fin (n+1) := ⟨i.val+1, by omega⟩
        exact ⟨j,rfl,(twist_ne x i j rfl).mpr (by
          by_contra h
          exact hp ⟨j,rfl,h⟩)⟩
    rw [left, right, Finset.card_filter_add_card_filter_not]
    simp [E]

theorem volume_twist_dual {n k d : ℕ} (y : Fin n → Fin 2) (hk : k < n-1) :
    volume n k d y + volume n (n-2-k) d (twist y) =
      (Finset.univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d)).card := by
  classical
  let B := Finset.univ.filter (fun x : Fin n → Fin 2 => hammingDist x y ≤ d)
  let p := fun x : Fin n → Fin 2 => jumps x ≤ k
  have low : volume n k d y = (B.filter p).card := by
    unfold volume
    congr 1
    ext x
    simp [B, p, and_comm]
  have high : (B.filter (fun x => ¬p x)).card = volume n (n-2-k) d (twist y) := by
    apply Finset.card_bijective twist twist_involutive.bijective
    intro x
    simp only [B, p, Finset.mem_filter, Finset.mem_univ, true_and, twist_hamming]
    have := jumps_twist x
    omega
  rw [low, ← high, Finset.card_filter_add_card_filter_not]

#print axioms volume_twist_dual
end OMA.S_mo_491521
