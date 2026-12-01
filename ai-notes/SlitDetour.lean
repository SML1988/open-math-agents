import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Set

namespace SlitDetour

theorem variation_lower_bound (p : ℝ → ℂ)
    (hc : ContinuousOn p (Icc 0 1))
    (hstart : p 0 = ⟨-10, -1⟩) (hfinish : p 1 = ⟨-10, 1⟩)
    (hplane : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Complex.slitPlane) :
    ENNReal.ofReal 10 ≤ eVariationOn p (Icc 0 1) := by
  have him : ContinuousOn (fun t => (p t).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn hc
  have hzero : (0 : ℝ) ∈ Icc (p 0).im (p 1).im := by
    rw [hstart, hfinish]
    constructor <;> norm_num
  obtain ⟨t, ht, himt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) him hzero
  have hpos : 0 < (p t).re := (hplane t ht).resolve_right (by simpa using himt)
  have hdist : (10 : ℝ) ≤ dist (p t) (p 0) := by
    rw [dist_eq_norm, hstart]
    have h := Complex.abs_re_le_norm (p t - (⟨-10, -1⟩ : ℂ))
    rw [Complex.sub_re] at h
    change |(p t).re - -10| ≤ _ at h
    linarith [le_abs_self ((p t).re - -10)]
  calc
    ENNReal.ofReal 10 ≤ ENNReal.ofReal (dist (p t) (p 0)) := ENNReal.ofReal_le_ofReal hdist
    _ = edist (p t) (p 0) := (edist_dist ..).symm
    _ ≤ eVariationOn p (Icc 0 1) := eVariationOn.edist_le p ht (by constructor <;> norm_num)

end SlitDetour
