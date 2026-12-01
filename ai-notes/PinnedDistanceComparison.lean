module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public section
scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
open Filter Finset
open scoped EuclideanGeometry

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
open Classical in
def H1 : Prop := ∀ (P : ℕ → Finset ℝ² → Prop),
  (∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², P n B →
  (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
    2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n) →
  n ^ 4 ≤ A * (Nat.log 2 n + 1) * (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card)^2) →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², P n B →
    (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ≤
        (n : ℝ).log.sqrt)).card ≤ n) →
    C * (n : ℝ) ^ 2 / (n : ℝ).log.sqrt ≤
      ∑ x ∈ B, ∑ y ∈ B.erase x,
        (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹


end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1

open Filter Finset
open scoped EuclideanGeometry

/-- Sum one divided by the size of each element's fiber, giving weight one to each image.
This is the fiber-counting identity used in the parent Erdős 604 reduction. -/
private theorem inv_fiber_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    (∑ y ∈ s, (((s.filter (fun z => f z = f y)).card : ℝ))⁻¹)
      = ((s.image f).card : ℝ) := by
  classical
  have hmap : ∀ y ∈ s, f y ∈ s.image f := fun _ hy => mem_image_of_mem f hy
  rw [← Finset.sum_fiberwise_of_maps_to' hmap
    (fun b => ((s.filter (fun z => f z = b)).card : ℝ)⁻¹)]
  calc
    _ = ∑ _b ∈ s.image f, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      have hpos := Finset.card_pos.mpr
        (show (s.filter (fun w => f w = f z)).Nonempty from ⟨z, mem_filter.mpr ⟨hz, rfl⟩⟩)
      simp [Finset.sum_const, nsmul_eq_mul, Nat.ne_of_gt hpos]
    _ = _ := by simp

private theorem binary_log_bound (n : ℕ) (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have hp : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  have htwo : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)
  linarith

private theorem compare_distance_estimates {n A D : ℕ} (hA : 0 < A)
    (hlog : 1 ≤ Real.log (n : ℝ)) (hbin : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n)
    (hN : n ^ 4 ≤ A * (Nat.log 2 n + 1) * D ^ 2) :
    (Real.sqrt (3 * (A : ℝ)))⁻¹ * (n : ℝ) ^ 2 / (Real.log n).sqrt ≤ (D : ℝ) := by
  let K := Real.sqrt (3 * (A : ℝ))
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  change K⁻¹ * (n : ℝ) ^ 2 / (Real.log n).sqrt ≤ (D : ℝ)
  have hR : (n : ℝ) ^ 4 ≤ (A : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (D : ℝ) ^ 2 := by
    exact_mod_cast hN
  have hL : (Nat.log 2 n : ℝ) + 1 ≤ 3 * Real.log n := by linarith
  have hK2 : K ^ 2 = 3 * (A : ℝ) := Real.sq_sqrt (by positivity)
  have hs2 := Real.sq_sqrt (show 0 ≤ Real.log (n : ℝ) by linarith)
  have hs : ((n : ℝ) ^ 2) ^ 2 ≤ (K * ((D : ℝ) * (Real.log n).sqrt)) ^ 2 := by
    calc
      _ = (n : ℝ) ^ 4 := by ring
      _ ≤ _ := hR
      _ ≤ (A : ℝ) * (3 * Real.log n) * (D : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg A)) (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, hK2, hs2]; ring
  have hlin := le_of_sq_le_sq hs
    (mul_nonneg hK.le (mul_nonneg (Nat.cast_nonneg D) (Real.sqrt_nonneg _)))
  rw [div_le_iff₀ (Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hlog))]
  rw [← div_eq_inv_mul, div_le_iff₀ hK]
  simpa only [mul_comm K] using hlin

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 := by
  classical
  intro P h
  obtain ⟨A, hA, hcount⟩ := h
  let K := Real.sqrt (3 * (A : ℝ))
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  refine ⟨K⁻¹, inv_pos.mpr hK, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hcount, hlarge, eventually_ge_atTop (1 : ℕ)] with n hc hlog hn
  intro B hP hreal
  have hbin := binary_log_bound n hn
  have cut (m : ℕ) (hm : 2 * m ^ 2 ≤ Nat.log 2 n) : (m : ℝ) ≤ (Real.log n).sqrt := by
    apply Real.le_sqrt_of_sq_le
    have hm' : 2 * (m : ℝ) ^ 2 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hm
    linarith
  let D := ∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card
  have hN := hc B hP (by
    intro x hx
    apply le_trans _ (hreal x hx)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hy, hm⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, cut _ hm⟩)
  change n ^ 4 ≤ A * (Nat.log 2 n + 1) * D ^ 2 at hN
  have hsum : (∑ x ∈ B, ∑ y ∈ B.erase x,
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹) = (D : ℝ) := by
    dsimp only [D]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact inv_fiber_sum (B.erase x) (fun y => dist y x)
  rw [hsum]
  exact compare_distance_estimates hA hlog hbin hN

#print axioms OMA.solution
