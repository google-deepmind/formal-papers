module

public import PaperLib.Analysis.PlanarBiLipschitz.Basic

import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.Jordan.Unbounded
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Complex.PlaneSeparation.RiemannSphere
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.OnePoint

/-!
# Radial Disk-to-Square Maps and Deformed-Square Jordan Enclosure

This module develops explicit radial bi-Lipschitz homeomorphisms between Euclidean disks and
`EuclideanSpace.unitSquare`, together with the Jordan enclosure uniqueness theorem for deformed
unit squares:
1. The planar supremum norm `EuclideanSpace.supNorm` and the unit square
   `EuclideanSpace.unitSquare`, with interior, frontier, and centered `supNorm` characterizations,
   plus Brouwer invariance of interior and frontier on `unitSquare`.
2. Centered radial bi-Lipschitz homeomorphisms `EuclideanSpace.diskToSquare0` and
   `EuclideanSpace.squareToDisk0`, translated/rescaled maps `EuclideanSpace.halfDiskToUnitSquare`
   and `EuclideanSpace.unitDiskToUnitSquare`, and their inverses.
3. Jordan enclosure uniqueness `EuclideanSpace.eq_image_interior_unitSquare_of_frontier_eq` for
   bounded open planar sets sharing the boundary of a deformed unit square.

## Main declarations

- `EuclideanSpace.supNorm`, `EuclideanSpace.unitSquare`: planar supremum norm and unit square
  `[0, 1]²`, with `EuclideanSpace.interior_unitSquare`, `EuclideanSpace.frontier_unitSquare`,
  `EuclideanSpace.mem_unitSquare_iff_supNorm`, `EuclideanSpace.mem_frontier_unitSquare_iff_supNorm`,
  `EuclideanSpace.interior_image_unitSquare`, and `EuclideanSpace.frontier_image_unitSquare`.
- `EuclideanSpace.diskToSquare0`, `EuclideanSpace.squareToDisk0`,
  `EuclideanSpace.diskToSquare0Homeomorph`, `EuclideanSpace.halfDiskToUnitSquare`,
  `EuclideanSpace.unitSquareToHalfDisk`, `EuclideanSpace.unitDiskToUnitSquare`,
  `EuclideanSpace.unitSquareToUnitDisk`.
- `EuclideanSpace.eq_image_interior_unitSquare_of_frontier_eq`: Jordan enclosure uniqueness for
  bounded open sets sharing the boundary of a deformed unit square.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Function Metric Set TauCeti Topology
open scoped OnePoint

namespace EuclideanSpace

/-! ### 1. Planar Supremum Norm and Unit Square -/

/-- Supremum (`ℓ^∞`) norm `max |x 0| |x 1|` of a planar vector `x : EuclideanSpace ℝ (Fin 2)`. -/
def supNorm (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max |x 0| |x 1|

/-- Definitional unfolding of `EuclideanSpace.supNorm`. -/
theorem supNorm_def (x : EuclideanSpace ℝ (Fin 2)) : supNorm x = max |x 0| |x 1| :=
  rfl

@[simp, grind =]
theorem supNorm_zero : supNorm 0 = 0 := by
  simp [supNorm]

@[simp, grind =]
theorem supNorm_neg (x : EuclideanSpace ℝ (Fin 2)) : supNorm (-x) = supNorm x := by
  simp [supNorm]

@[simp, grind =]
theorem supNorm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    supNorm (c • x) = |c| * supNorm x := by
  simp [supNorm, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg c)]

@[simp]
theorem supNorm_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ supNorm x :=
  le_max_of_le_left (abs_nonneg (x 0))

/-- Coordinate bound `|x i| ≤ supNorm x` for `i : Fin 2`. -/
theorem abs_apply_le_supNorm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ supNorm x := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

@[simp, grind =]
theorem supNorm_eq_zero {x : EuclideanSpace ℝ (Fin 2)} : supNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : |x i| ≤ 0 := h ▸ abs_apply_le_supNorm x i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    exact supNorm_zero

/-- Positivity characterization `0 < supNorm x ↔ x ≠ 0`. -/
theorem supNorm_pos_iff {x : EuclideanSpace ℝ (Fin 2)} : 0 < supNorm x ↔ x ≠ 0 := by
  rw [← not_iff_not, not_lt, Decidable.not_not]
  exact ⟨fun h ↦ supNorm_eq_zero.mp (le_antisymm h (supNorm_nonneg x)),
    fun h ↦ by simp [h]⟩

/-- Symmetry `supNorm (x - y) = supNorm (y - x)`. -/
theorem supNorm_sub_comm (x y : EuclideanSpace ℝ (Fin 2)) :
    supNorm (x - y) = supNorm (y - x) := by
  rw [← neg_sub y x, supNorm_neg]

/-- Triangle inequality for `EuclideanSpace.supNorm`. -/
theorem supNorm_add_le (x y : EuclideanSpace ℝ (Fin 2)) :
    supNorm (x + y) ≤ supNorm x + supNorm y := by
  refine max_le ?_ ?_
  · exact (abs_add_le (x 0) (y 0)).trans
      (add_le_add (abs_apply_le_supNorm x 0) (abs_apply_le_supNorm y 0))
  · exact (abs_add_le (x 1) (y 1)).trans
      (add_le_add (abs_apply_le_supNorm x 1) (abs_apply_le_supNorm y 1))

/-- Reverse triangle inequality `|supNorm x - supNorm y| ≤ supNorm (x - y)`. -/
theorem abs_supNorm_sub_supNorm_le (x y : EuclideanSpace ℝ (Fin 2)) :
    |supNorm x - supNorm y| ≤ supNorm (x - y) := by
  rw [abs_sub_le_iff]
  constructor
  · have h := supNorm_add_le (x - y) y
    rw [sub_add_cancel] at h
    linarith
  · have h := supNorm_add_le (y - x) x
    rw [sub_add_cancel, supNorm_sub_comm y x] at h
    linarith

private lemma norm_sq_eq_add_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Lower bound `supNorm x ≤ ‖x‖` comparing the planar supremum and Euclidean norms. -/
theorem supNorm_le_norm (x : EuclideanSpace ℝ (Fin 2)) : supNorm x ≤ ‖x‖ := by
  have hsq := norm_sq_eq_add_sq x
  refine max_le ?_ ?_
  · refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [sq_abs, hsq]
    linarith [sq_nonneg (x 1)]
  · refine le_of_sq_le_sq ?_ (norm_nonneg x)
    rw [sq_abs, hsq]
    linarith [sq_nonneg (x 0)]

/-- Upper bound `‖x‖ ≤ √2 * supNorm x` comparing the Euclidean and planar supremum norms. -/
theorem norm_le_sqrt_two_mul_supNorm (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ Real.sqrt 2 * supNorm x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (supNorm_nonneg x))
  have h0 : x 0 ^ 2 ≤ supNorm x ^ 2 := by
    rw [← sq_abs (x 0)]
    exact sq_le_sq' (by linarith [abs_nonneg (x 0), supNorm_nonneg x]) (abs_apply_le_supNorm x 0)
  have h1 : x 1 ^ 2 ≤ supNorm x ^ 2 := by
    rw [← sq_abs (x 1)]
    exact sq_le_sq' (by linarith [abs_nonneg (x 1), supNorm_nonneg x]) (abs_apply_le_supNorm x 1)
  rw [norm_sq_eq_add_sq, mul_pow, Real.sq_sqrt zero_le_two]
  linarith

/-- Continuity of `EuclideanSpace.supNorm`. -/
theorem continuous_supNorm : Continuous supNorm := by
  unfold supNorm
  fun_prop

/-- The closed unit square `[0, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}

/-- Definitional unfolding of `EuclideanSpace.unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} :=
  rfl

@[simp, grind =]
theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1 :=
  Iff.rfl

/-- Positive witness: `0 ∈ unitSquare`. -/
theorem zero_mem_unitSquare : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare := by
  simp

/-- Negative witness: `!₂[2, 0] ∉ unitSquare`. -/
theorem not_mem_unitSquare_two_zero :
    (!₂[(2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ unitSquare := by
  simp

/-- The planar unit square `unitSquare` is nonempty. -/
theorem nonempty_unitSquare : unitSquare.Nonempty :=
  ⟨0, zero_mem_unitSquare⟩

/-- The planar unit square `unitSquare` is convex over `ℝ`. -/
theorem convex_unitSquare : Convex ℝ unitSquare := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Icc (0 : ℝ) 1 hx.1 hy.1 ha hb hab,
    convex_Icc (0 : ℝ) 1 hx.2 hy.2 ha hb hab⟩

/-- The planar unit square `unitSquare` is closed. -/
theorem isClosed_unitSquare : IsClosed unitSquare :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

/-- The planar unit square `unitSquare` is bounded. -/
theorem isBounded_unitSquare : IsBounded unitSquare := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
  have hs : supNorm x ≤ 1 := by
    refine max_le ?_ ?_
    · exact abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
    · exact abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2⟩
  calc ‖x‖ ≤ Real.sqrt 2 * supNorm x := norm_le_sqrt_two_mul_supNorm x
    _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 := mul_one _

/-- The planar unit square `unitSquare` is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare :=
  Metric.isCompact_of_isClosed_isBounded isClosed_unitSquare isBounded_unitSquare

/-- The interior of `unitSquare` is the open square `(0, 1)²`. -/
theorem interior_unitSquare :
    interior unitSquare = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo 0 1 ∧ x 1 ∈ Ioo 0 1} := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hnorm0 : ‖(!₂[ε / 2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = ε / 2 := by
      have hsq := norm_sq_eq_add_sq (!₂[ε / 2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))
      have h1 : ‖(!₂[ε / 2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (ε / 2) ^ 2 := by
        simpa using hsq
      exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp h1
    have hnorm1 : ‖(!₂[(0 : ℝ), ε / 2] : EuclideanSpace ℝ (Fin 2))‖ = ε / 2 := by
      have hsq := norm_sq_eq_add_sq (!₂[(0 : ℝ), ε / 2] : EuclideanSpace ℝ (Fin 2))
      have h1 : ‖(!₂[(0 : ℝ), ε / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (ε / 2) ^ 2 := by
        simpa using hsq
      exact sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp h1
    have hp0 : x + !₂[ε / 2, 0] ∈ unitSquare := hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm0]
      linarith
    have hm0 : x - !₂[ε / 2, 0] ∈ unitSquare := hball <| by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm0]
      linarith
    have hp1 : x + !₂[0, ε / 2] ∈ unitSquare := hball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm1]
      linarith
    have hm1 : x - !₂[0, ε / 2] ∈ unitSquare := hball <| by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm1]
      linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have := hm0.1.1; simp at this; linarith
    · have := hp0.1.2; simp at this; linarith
    · have := hm1.2.1; simp at this; linarith
    · have := hp1.2.2; simp at this; linarith
  · refine interior_maximal (fun x hx ↦ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩) ?_
    exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))

/-- Centered supremum-norm characterization of `unitSquare`:
`x ∈ unitSquare ↔ supNorm (x - !₂[1 / 2, 1 / 2]) ≤ 1 / 2`. -/
theorem mem_unitSquare_iff_supNorm {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ supNorm (x - !₂[1 / 2, 1 / 2]) ≤ 1 / 2 := by
  rw [mem_unitSquare_iff, supNorm_def, max_le_iff]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_le, mem_Icc]
  constructor
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Centered supremum-norm characterization of `interior unitSquare`:
`x ∈ interior unitSquare ↔ supNorm (x - !₂[1 / 2, 1 / 2]) < 1 / 2`. -/
theorem mem_interior_unitSquare_iff_supNorm {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interior unitSquare ↔ supNorm (x - !₂[1 / 2, 1 / 2]) < 1 / 2 := by
  rw [interior_unitSquare, mem_ofPred_eq, supNorm_def, max_lt_iff]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Explicit coordinate description of `frontier unitSquare`. -/
theorem frontier_unitSquare :
    frontier unitSquare =
      {x : EuclideanSpace ℝ (Fin 2) |
        (x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1) ∧ (x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1)} := by
  ext x
  rw [frontier, isClosed_unitSquare.closure_eq, interior_unitSquare, Set.mem_sdiff,
    mem_unitSquare_iff]
  simp only [mem_ofPred_eq, mem_Icc, mem_Ioo, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hbd⟩
    refine ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ?_⟩
    rcases hbd with (h | h) | (h | h)
    · exact Or.inl (le_antisymm h h0a)
    · exact Or.inr (Or.inl (le_antisymm h0b h))
    · exact Or.inr (Or.inr (Or.inl (le_antisymm h h1a)))
    · exact Or.inr (Or.inr (Or.inr (le_antisymm h1b h)))
  · rintro ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hbd⟩
    refine ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ?_⟩
    rcases hbd with h | h | h | h
    · exact Or.inl (Or.inl (le_of_eq h))
    · exact Or.inl (Or.inr (le_of_eq h.symm))
    · exact Or.inr (Or.inl (le_of_eq h))
    · exact Or.inr (Or.inr (le_of_eq h.symm))

/-- Centered supremum-norm characterization of `frontier unitSquare`:
`x ∈ frontier unitSquare ↔ supNorm (x - !₂[1 / 2, 1 / 2]) = 1 / 2`. -/
theorem mem_frontier_unitSquare_iff_supNorm {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ frontier unitSquare ↔ supNorm (x - !₂[1 / 2, 1 / 2]) = 1 / 2 := by
  rw [frontier, isClosed_unitSquare.closure_eq, Set.mem_sdiff, mem_unitSquare_iff_supNorm,
    mem_interior_unitSquare_iff_supNorm, not_lt]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Nonemptiness of `interior unitSquare`, witnessed by `!₂[1 / 2, 1 / 2]`. -/
theorem nonempty_interior_unitSquare : (interior unitSquare).Nonempty :=
  ⟨!₂[1 / 2, 1 / 2], by rw [mem_interior_unitSquare_iff_supNorm]; simp⟩

/-- The closure of `interior unitSquare` is `unitSquare`. -/
theorem closure_interior_unitSquare : closure (interior unitSquare) = unitSquare := by
  refine Subset.antisymm
    (closure_minimal interior_subset isClosed_unitSquare) (fun x hx ↦ ?_)
  rw [mem_closure_iff_seq_limit]
  let c₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  have hc₀ : c₀ ∈ interior unitSquare := by
    rw [mem_interior_unitSquare_iff_supNorm]
    simp [c₀]
  refine ⟨fun k : ℕ ↦ (1 - (1 : ℝ) / (k + 2)) • x + ((1 : ℝ) / (k + 2)) • c₀, fun k ↦ ?_, ?_⟩
  · have hkpos : (0 : ℝ) < k + 2 := by positivity
    have ht0 : (0 : ℝ) < 1 / (k + 2) := div_pos one_pos hkpos
    have ht1 : (1 : ℝ) / (k + 2) < 1 := (div_lt_one hkpos).mpr (by linarith)
    rw [interior_unitSquare] at hc₀ ⊢
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo] at hc₀ ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hc₀.1.1], by nlinarith [hx.1.2, hc₀.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hc₀.2.1], by nlinarith [hx.2.2, hc₀.2.2]⟩⟩
  · have htend0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / (k + 2)) • x + ((1 : ℝ) / (k + 2)) • c₀)
        atTop (𝓝 ((1 - (0 : ℝ)) • x + (0 : ℝ) • c₀)) :=
      ((tendsto_const_nhds.sub htend0).smul_const x).add (htend0.smul_const c₀)
    simpa using h1

section ImagePreservation

variable {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {K : ℝ}

/-- If `T` is continuous on `unitSquare`, then `T '' unitSquare` is compact. -/
theorem isCompact_image_unitSquare (hT_cont : ContinuousOn T unitSquare) :
    IsCompact (T '' unitSquare) :=
  isCompact_unitSquare.image_of_continuousOn hT_cont

/-- If `T` is continuous on `unitSquare`, then `T '' unitSquare` is closed. -/
theorem isClosed_image_unitSquare (hT_cont : ContinuousOn T unitSquare) :
    IsClosed (T '' unitSquare) :=
  (isCompact_image_unitSquare hT_cont).isClosed

/-- Brouwer invariance of interior on `unitSquare`: a map continuous and injective on `unitSquare`
satisfies `interior (T '' unitSquare) = T '' interior unitSquare`. -/
theorem interior_image_unitSquare (hT_cont : ContinuousOn T unitSquare)
    (hT_inj : InjOn T unitSquare) :
    interior (T '' unitSquare) = T '' interior unitSquare := by
  have hcomp : CompactSpace unitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  let e : unitSquare ≃ₜ T '' unitSquare :=
    Continuous.homeoOfEquivCompactToT2 (f := hT_inj.bijOn_image.equiv T)
      (hT_cont.mapsToRestrict hT_inj.bijOn_image.mapsTo)
  have he_val : ∀ p : unitSquare, (e p : EuclideanSpace ℝ (Fin 2)) = T p.val := fun _ ↦ rfl
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hx_int : x ∈ interior unitSquare :=
      (e.coe_apply_mem_interior_iff (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) rfl ⟨x, hx⟩).mp (by simpa [he_val] using hy)
    exact mem_image_of_mem T hx_int
  · exact interior_maximal (image_mono interior_subset)
      (isOpen_interior.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) (hT_cont.mono interior_subset)
        (hT_inj.mono interior_subset) rfl)

/-- Brouwer invariance of frontier on `unitSquare`: a map continuous and injective on `unitSquare`
satisfies `frontier (T '' unitSquare) = T '' frontier unitSquare`. -/
theorem frontier_image_unitSquare (hT_cont : ContinuousOn T unitSquare)
    (hT_inj : InjOn T unitSquare) :
    frontier (T '' unitSquare) = T '' frontier unitSquare := by
  rw [frontier, (isClosed_image_unitSquare hT_cont).closure_eq,
    interior_image_unitSquare hT_cont hT_inj, frontier, isClosed_unitSquare.closure_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx, rfl⟩, hy_not⟩
    exact ⟨x, ⟨hx, fun hx_int ↦ hy_not (mem_image_of_mem T hx_int)⟩, rfl⟩
  · rintro _ ⟨x, ⟨hx, hx_not⟩, rfl⟩
    refine ⟨mem_image_of_mem T hx, ?_⟩
    rintro ⟨z, hz_int, hTz⟩
    exact hx_not (hT_inj (interior_subset hz_int) hx hTz ▸ hz_int)

/-- Compactness of `T '' unitSquare` when `T` is symmetrically `K`-bi-Lipschitz on `unitSquare`. -/
theorem isCompact_image_unitSquare_of_symmBiLipschitzOnWith
    (hT : SymmBiLipschitzOnWith K T unitSquare) : IsCompact (T '' unitSquare) :=
  isCompact_image_unitSquare hT.continuousOn

/-- Closedness of `T '' unitSquare` when `T` is symmetrically `K`-bi-Lipschitz on `unitSquare`. -/
theorem isClosed_image_unitSquare_of_symmBiLipschitzOnWith
    (hT : SymmBiLipschitzOnWith K T unitSquare) : IsClosed (T '' unitSquare) :=
  isClosed_image_unitSquare hT.continuousOn

/-- Interior preservation `interior (T '' unitSquare) = T '' interior unitSquare` when `T` is
symmetrically `K`-bi-Lipschitz on `unitSquare`. -/
theorem interior_image_unitSquare_of_symmBiLipschitzOnWith
    (hT : SymmBiLipschitzOnWith K T unitSquare) :
    interior (T '' unitSquare) = T '' interior unitSquare :=
  interior_image_unitSquare hT.continuousOn hT.injOn

/-- Frontier preservation `frontier (T '' unitSquare) = T '' frontier unitSquare` when `T` is
symmetrically `K`-bi-Lipschitz on `unitSquare`. -/
theorem frontier_image_unitSquare_of_symmBiLipschitzOnWith
    (hT : SymmBiLipschitzOnWith K T unitSquare) :
    frontier (T '' unitSquare) = T '' frontier unitSquare :=
  frontier_image_unitSquare hT.continuousOn hT.injOn

end ImagePreservation

/-! ### 2. Radial Bi-Lipschitz Homeomorphisms Between Disks and the Unit Square -/

section DiskToSquare

/-- The centered radial disk-to-square map `x ↦ (‖x‖ / supNorm x) • x` (sending `0 ↦ 0`) on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diskToSquare0 (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if x = 0 then 0 else (‖x‖ / supNorm x) • x

/-- Definitional unfolding of `EuclideanSpace.diskToSquare0`. -/
theorem diskToSquare0_def (x : EuclideanSpace ℝ (Fin 2)) :
    diskToSquare0 x = if x = 0 then 0 else (‖x‖ / supNorm x) • x :=
  rfl

@[simp, grind =]
theorem diskToSquare0_zero : diskToSquare0 0 = 0 := by
  simp [diskToSquare0]

/-- Formula for `diskToSquare0 x` when `x ≠ 0`. -/
theorem diskToSquare0_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    diskToSquare0 x = (‖x‖ / supNorm x) • x := by
  simp [diskToSquare0, hx]

/-- The centered radial square-to-disk map `y ↦ (supNorm y / ‖y‖) • y` (sending `0 ↦ 0`) on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareToDisk0 (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if y = 0 then 0 else (supNorm y / ‖y‖) • y

/-- Definitional unfolding of `EuclideanSpace.squareToDisk0`. -/
theorem squareToDisk0_def (y : EuclideanSpace ℝ (Fin 2)) :
    squareToDisk0 y = if y = 0 then 0 else (supNorm y / ‖y‖) • y :=
  rfl

@[simp, grind =]
theorem squareToDisk0_zero : squareToDisk0 0 = 0 := by
  simp [squareToDisk0]

/-- Formula for `squareToDisk0 y` when `y ≠ 0`. -/
theorem squareToDisk0_of_ne_zero {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    squareToDisk0 y = (supNorm y / ‖y‖) • y := by
  simp [squareToDisk0, hy]

/-- `diskToSquare0` preserves radial norm-to-supNorm equality: `supNorm (diskToSquare0 x) = ‖x‖`. -/
@[simp, grind =]
theorem supNorm_diskToSquare0 (x : EuclideanSpace ℝ (Fin 2)) :
    supNorm (diskToSquare0 x) = ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hsp : 0 < supNorm x := supNorm_pos_iff.mpr hx
    rw [diskToSquare0_of_ne_zero hx, supNorm_smul,
      abs_of_nonneg (div_nonneg (norm_nonneg x) hsp.le), div_mul_cancel₀ _ hsp.ne']

/-- `squareToDisk0` preserves radial supNorm-to-norm equality: `‖squareToDisk0 y‖ = supNorm y`. -/
@[simp, grind =]
theorem norm_squareToDisk0 (y : EuclideanSpace ℝ (Fin 2)) :
    ‖squareToDisk0 y‖ = supNorm y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [squareToDisk0_of_ne_zero hy, norm_smul, Real.norm_of_nonneg
      (div_nonneg (supNorm_nonneg y) hnp.le), div_mul_cancel₀ _ hnp.ne']

/-- Left-inverse identity `squareToDisk0 (diskToSquare0 x) = x`. -/
@[simp, grind =]
theorem squareToDisk0_diskToSquare0 (x : EuclideanSpace ℝ (Fin 2)) :
    squareToDisk0 (diskToSquare0 x) = x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hsp : 0 < supNorm x := supNorm_pos_iff.mpr hx
    have hnp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hfx : diskToSquare0 x ≠ 0 := by
      intro h0
      have := congrArg supNorm h0
      rw [supNorm_diskToSquare0, supNorm_zero, norm_eq_zero] at this
      exact hx this
    rw [squareToDisk0_of_ne_zero hfx, supNorm_diskToSquare0, diskToSquare0_of_ne_zero hx,
      smul_smul]
    have hcoeff : ‖x‖ / ‖(‖x‖ / supNorm x) • x‖ * (‖x‖ / supNorm x) = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg x) hsp.le)]
      field_simp [hsp.ne', hnp.ne']
    rw [hcoeff, one_smul]

/-- Right-inverse identity `diskToSquare0 (squareToDisk0 y) = y`. -/
@[simp, grind =]
theorem diskToSquare0_squareToDisk0 (y : EuclideanSpace ℝ (Fin 2)) :
    diskToSquare0 (squareToDisk0 y) = y := by
  by_cases hy : y = 0
  · subst hy; simp
  · have hsp : 0 < supNorm y := supNorm_pos_iff.mpr hy
    have hnp : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hgy : squareToDisk0 y ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_squareToDisk0, norm_zero, supNorm_eq_zero] at this
      exact hy this
    rw [diskToSquare0_of_ne_zero hgy, norm_squareToDisk0, squareToDisk0_of_ne_zero hy,
      smul_smul]
    have hcoeff : supNorm y / supNorm ((supNorm y / ‖y‖) • y) * (supNorm y / ‖y‖) = 1 := by
      rw [supNorm_smul, abs_of_nonneg (div_nonneg hsp.le hnp.le)]
      field_simp [hsp.ne', hnp.ne']
    rw [hcoeff, one_smul]

/-- Global `2 * (1 + √2)`-Lipschitz bound for `diskToSquare0` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_diskToSquare0_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖diskToSquare0 y - diskToSquare0 x‖ ≤ 2 * (1 + Real.sqrt 2) * ‖y - x‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [diskToSquare0_zero, sub_zero, sub_zero]
    by_cases hy : y = 0
    · subst hy; simp
    · have hsp : 0 < supNorm y := supNorm_pos_iff.mpr hy
      rw [diskToSquare0_of_ne_zero hy, norm_smul, Real.norm_of_nonneg
        (div_nonneg (norm_nonneg y) hsp.le), div_mul_eq_mul_div, mul_comm ‖y‖ ‖y‖]
      have h1 : ‖y‖ ≤ Real.sqrt 2 * supNorm y := norm_le_sqrt_two_mul_supNorm y
      have h2 : ‖y‖ / supNorm y ≤ Real.sqrt 2 := (div_le_iff₀ hsp).mpr h1
      have h3 : Real.sqrt 2 ≤ 2 * (1 + Real.sqrt 2) := by
        linarith [Real.sqrt_nonneg 2]
      calc (‖y‖ * ‖y‖) / supNorm y = (‖y‖ / supNorm y) * ‖y‖ := by ring
        _ ≤ Real.sqrt 2 * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)
        _ ≤ 2 * (1 + Real.sqrt 2) * ‖y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg y)
  · by_cases hy : y = 0
    · subst hy
      rw [diskToSquare0_zero, zero_sub, norm_neg, zero_sub, norm_neg]
      have hsp : 0 < supNorm x := supNorm_pos_iff.mpr hx
      rw [diskToSquare0_of_ne_zero hx, norm_smul, Real.norm_of_nonneg
        (div_nonneg (norm_nonneg x) hsp.le)]
      have h1 : ‖x‖ / supNorm x ≤ Real.sqrt 2 :=
        (div_le_iff₀ hsp).mpr (norm_le_sqrt_two_mul_supNorm x)
      have h2 : Real.sqrt 2 ≤ 2 * (1 + Real.sqrt 2) := by linarith [Real.sqrt_nonneg 2]
      exact (mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg x))
    · have hsx : 0 < supNorm x := supNorm_pos_iff.mpr hx
      have hsy : 0 < supNorm y := supNorm_pos_iff.mpr hy
      rw [diskToSquare0_of_ne_zero hx, diskToSquare0_of_ne_zero hy]
      have hsplit : (‖y‖ / supNorm y) • y - (‖x‖ / supNorm x) • x =
          (‖y‖ / supNorm y) • (y - x) +
            ((‖y‖ * (supNorm x - supNorm y)) / (supNorm x * supNorm y)) • x +
            ((‖y‖ - ‖x‖) / supNorm x) • x := by
        have hsx_ne : supNorm x ≠ 0 := hsx.ne'
        have hsy_ne : supNorm y ≠ 0 := hsy.ne'
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hsx_ne, hsy_ne]
        ring
      rw [hsplit]
      have hterm1 : ‖(‖y‖ / supNorm y) • (y - x)‖ ≤ Real.sqrt 2 * ‖y - x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg y) hsy.le)]
        have hle : ‖y‖ / supNorm y ≤ Real.sqrt 2 :=
          (div_le_iff₀ hsy).mpr (norm_le_sqrt_two_mul_supNorm y)
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have hterm2 : ‖((‖y‖ * (supNorm x - supNorm y)) / (supNorm x * supNorm y)) • x‖ ≤
          2 * ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (norm_nonneg y), abs_of_pos (mul_pos hsx hsy)]
        have hlip_s : |supNorm x - supNorm y| ≤ ‖y - x‖ := by
          rw [abs_sub_comm]
          exact (abs_supNorm_sub_supNorm_le y x).trans (supNorm_le_norm (y - x))
        have hrx : ‖x‖ / supNorm x ≤ Real.sqrt 2 :=
          (div_le_iff₀ hsx).mpr (norm_le_sqrt_two_mul_supNorm x)
        have hry : ‖y‖ / supNorm y ≤ Real.sqrt 2 :=
          (div_le_iff₀ hsy).mpr (norm_le_sqrt_two_mul_supNorm y)
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        calc (‖y‖ * |supNorm x - supNorm y|) / (supNorm x * supNorm y) * ‖x‖
            = (‖y‖ / supNorm y) * (‖x‖ / supNorm x) * |supNorm x - supNorm y| := by ring
          _ ≤ (Real.sqrt 2 * Real.sqrt 2) * ‖y - x‖ := by
              refine mul_le_mul (mul_le_mul hry hrx (by positivity) (Real.sqrt_nonneg 2))
                hlip_s (abs_nonneg _) (by positivity)
          _ = 2 * ‖y - x‖ := by rw [hsq2]
      have hterm3 : ‖((‖y‖ - ‖x‖) / supNorm x) • x‖ ≤ Real.sqrt 2 * ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hsx]
        have hlip_n : |‖y‖ - ‖x‖| ≤ ‖y - x‖ := abs_norm_sub_norm_le y x
        have hrx : ‖x‖ / supNorm x ≤ Real.sqrt 2 :=
          (div_le_iff₀ hsx).mpr (norm_le_sqrt_two_mul_supNorm x)
        calc (|‖y‖ - ‖x‖| / supNorm x) * ‖x‖
            = (‖x‖ / supNorm x) * |‖y‖ - ‖x‖| := by ring
          _ ≤ Real.sqrt 2 * ‖y - x‖ :=
              mul_le_mul hrx hlip_n (abs_nonneg _) (Real.sqrt_nonneg 2)
      have htri : ‖(‖y‖ / supNorm y) • (y - x) +
            ((‖y‖ * (supNorm x - supNorm y)) / (supNorm x * supNorm y)) • x +
            ((‖y‖ - ‖x‖) / supNorm x) • x‖ ≤
          ‖(‖y‖ / supNorm y) • (y - x)‖ +
            ‖((‖y‖ * (supNorm x - supNorm y)) / (supNorm x * supNorm y)) • x‖ +
            ‖((‖y‖ - ‖x‖) / supNorm x) • x‖ := norm_add₃_le
      linarith

/-- Global `3`-Lipschitz bound (and hence `(1 + 2 * √2)`-Lipschitz bound) for `squareToDisk0` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_squareToDisk0_sub_le_three (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖squareToDisk0 y - squareToDisk0 x‖ ≤ 3 * ‖y - x‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [squareToDisk0_zero, sub_zero, sub_zero, norm_squareToDisk0]
    exact (supNorm_le_norm y).trans (by linarith [norm_nonneg y])
  · by_cases hy : y = 0
    · subst hy
      rw [squareToDisk0_zero, zero_sub, norm_neg, zero_sub, norm_neg, norm_squareToDisk0]
      exact (supNorm_le_norm x).trans (by linarith [norm_nonneg x])
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [squareToDisk0_of_ne_zero hx, squareToDisk0_of_ne_zero hy]
      have hsplit : (supNorm y / ‖y‖) • y - (supNorm x / ‖x‖) • x =
          (supNorm y / ‖y‖) • (y - x) +
            ((supNorm y * (‖x‖ - ‖y‖)) / (‖x‖ * ‖y‖)) • x +
            ((supNorm y - supNorm x) / ‖x‖) • x := by
        have hnx_ne : ‖x‖ ≠ 0 := hnx.ne'
        have hny_ne : ‖y‖ ≠ 0 := hny.ne'
        ext i
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hnx_ne, hny_ne]
        ring
      rw [hsplit]
      have hterm1 : ‖(supNorm y / ‖y‖) • (y - x)‖ ≤ ‖y - x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (supNorm_nonneg y) hny.le)]
        have hle : supNorm y / ‖y‖ ≤ 1 := (div_le_one hny).mpr (supNorm_le_norm y)
        simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      have hterm2 : ‖((supNorm y * (‖x‖ - ‖y‖)) / (‖x‖ * ‖y‖)) • x‖ ≤ ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (supNorm_nonneg y), abs_of_pos (mul_pos hnx hny)]
        have hlip_n : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le y x
        have hrx : ‖x‖ / ‖x‖ = 1 := div_self hnx.ne'
        have hry : supNorm y / ‖y‖ ≤ 1 := (div_le_one hny).mpr (supNorm_le_norm y)
        calc (supNorm y * |‖x‖ - ‖y‖|) / (‖x‖ * ‖y‖) * ‖x‖
            = (supNorm y / ‖y‖) * (‖x‖ / ‖x‖) * |‖x‖ - ‖y‖| := by ring
          _ ≤ (1 * 1) * ‖y - x‖ := by
              rw [hrx]
              exact mul_le_mul (mul_le_mul hry le_rfl zero_le_one zero_le_one)
                hlip_n (abs_nonneg _) (by positivity)
          _ = ‖y - x‖ := by ring
      have hterm3 : ‖((supNorm y - supNorm x) / ‖x‖) • x‖ ≤ ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hnx]
        have hlip_s : |supNorm y - supNorm x| ≤ ‖y - x‖ :=
          (abs_supNorm_sub_supNorm_le y x).trans (supNorm_le_norm (y - x))
        calc (|supNorm y - supNorm x| / ‖x‖) * ‖x‖
            = |supNorm y - supNorm x| := div_mul_cancel₀ _ hnx.ne'
          _ ≤ ‖y - x‖ := hlip_s
      have htri : ‖(supNorm y / ‖y‖) • (y - x) +
            ((supNorm y * (‖x‖ - ‖y‖)) / (‖x‖ * ‖y‖)) • x +
            ((supNorm y - supNorm x) / ‖x‖) • x‖ ≤
          ‖(supNorm y / ‖y‖) • (y - x)‖ +
            ‖((supNorm y * (‖x‖ - ‖y‖)) / (‖x‖ * ‖y‖)) • x‖ +
            ‖((supNorm y - supNorm x) / ‖x‖) • x‖ := norm_add₃_le
      linarith

/-- `(1 + 2 * √2)`-Lipschitz bound for `squareToDisk0`, matching `lem:pbl-dts-disk-to-square(i)`. -/
theorem norm_squareToDisk0_sub_le (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖squareToDisk0 y - squareToDisk0 x‖ ≤ (1 + 2 * Real.sqrt 2) * ‖y - x‖ := by
  have h1 : (3 : ℝ) ≤ 1 + 2 * Real.sqrt 2 := by
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2)
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    linarith
  exact (norm_squareToDisk0_sub_le_three x y).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-- Global symmetric `2 * (1 + √2)`-bi-Lipschitz bound for `diskToSquare0` and `squareToDisk0` on
`EuclideanSpace ℝ (Fin 2)` (`lem:pbl-dts-disk-to-square(i)`). -/
theorem symmBiLipschitzWith_diskToSquare0 :
    SymmBiLipschitzWith (2 * (1 + Real.sqrt 2)) diskToSquare0 := by
  have hL : 0 < 2 * (1 + Real.sqrt 2) := by positivity
  have hsq : (3 : ℝ) ≤ 2 * (1 + Real.sqrt 2) := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2)
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    linarith
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hinv := (norm_squareToDisk0_sub_le_three (diskToSquare0 y) (diskToSquare0 x)).trans
      (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
    rw [squareToDisk0_diskToSquare0, squareToDisk0_diskToSquare0] at hinv
    exact (inv_mul_le_iff₀ hL).mpr hinv
  · rw [norm_sub_rev (diskToSquare0 x), norm_sub_rev x]
    exact norm_diskToSquare0_sub_le x y

/-- Global symmetric `2 * (1 + √2)`-bi-Lipschitz bound for `squareToDisk0`. -/
theorem symmBiLipschitzWith_squareToDisk0 :
    SymmBiLipschitzWith (2 * (1 + Real.sqrt 2)) squareToDisk0 := by
  have hL : 0 < 2 * (1 + Real.sqrt 2) := by positivity
  have hsq : (3 : ℝ) ≤ 2 * (1 + Real.sqrt 2) := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg 2)
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    linarith
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨hL, fun x y ↦ ⟨?_, ?_⟩⟩
  · have hinv := norm_diskToSquare0_sub_le (squareToDisk0 y) (squareToDisk0 x)
    rw [diskToSquare0_squareToDisk0, diskToSquare0_squareToDisk0] at hinv
    exact (inv_mul_le_iff₀ hL).mpr hinv
  · rw [norm_sub_rev (squareToDisk0 x), norm_sub_rev x]
    exact (norm_squareToDisk0_sub_le_three x y).trans
      (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))

/-- Global homeomorphism `EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)` realizing
`diskToSquare0` and `squareToDisk0` (`lem:pbl-dts-disk-to-square(i)`). -/
noncomputable def diskToSquare0Homeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := diskToSquare0
  invFun := squareToDisk0
  left_inv := squareToDisk0_diskToSquare0
  right_inv := diskToSquare0_squareToDisk0
  continuous_toFun := symmBiLipschitzWith_diskToSquare0.continuous
  continuous_invFun := symmBiLipschitzWith_squareToDisk0.continuous

/-- Translated radial bijection `x ↦ diskToSquare0 x + !₂[1 / 2, 1 / 2]` carrying
`closedBall 0 (1 / 2)` onto `unitSquare` (`lem:pbl-dts-disk-to-square(ii)`). -/
noncomputable def halfDiskToUnitSquare (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  diskToSquare0 x + !₂[1 / 2, 1 / 2]

/-- Inverse of `halfDiskToUnitSquare`: `y ↦ squareToDisk0 (y - !₂[1 / 2, 1 / 2])`. -/
noncomputable def unitSquareToHalfDisk (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  squareToDisk0 (y - !₂[1 / 2, 1 / 2])

theorem halfDiskToUnitSquare_def (x : EuclideanSpace ℝ (Fin 2)) :
    halfDiskToUnitSquare x = diskToSquare0 x + !₂[1 / 2, 1 / 2] :=
  rfl

theorem unitSquareToHalfDisk_def (y : EuclideanSpace ℝ (Fin 2)) :
    unitSquareToHalfDisk y = squareToDisk0 (y - !₂[1 / 2, 1 / 2]) :=
  rfl

@[simp, grind =]
theorem unitSquareToHalfDisk_halfDiskToUnitSquare (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareToHalfDisk (halfDiskToUnitSquare x) = x := by
  simp [unitSquareToHalfDisk, halfDiskToUnitSquare]

@[simp, grind =]
theorem halfDiskToUnitSquare_unitSquareToHalfDisk (y : EuclideanSpace ℝ (Fin 2)) :
    halfDiskToUnitSquare (unitSquareToHalfDisk y) = y := by
  simp [halfDiskToUnitSquare, unitSquareToHalfDisk]

/-- Global symmetric `2 * (1 + √2)`-bi-Lipschitz bound for `halfDiskToUnitSquare`. -/
theorem symmBiLipschitzWith_halfDiskToUnitSquare :
    SymmBiLipschitzWith (2 * (1 + Real.sqrt 2)) halfDiskToUnitSquare := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨by positivity, fun x y ↦ ?_⟩
  have h := (symmBiLipschitzWith_iff_norm.mp symmBiLipschitzWith_diskToSquare0).2 x y
  simpa only [halfDiskToUnitSquare, add_sub_add_right_eq_sub] using h

/-- Global symmetric `2 * (1 + √2)`-bi-Lipschitz bound for `unitSquareToHalfDisk`. -/
theorem symmBiLipschitzWith_unitSquareToHalfDisk :
    SymmBiLipschitzWith (2 * (1 + Real.sqrt 2)) unitSquareToHalfDisk := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨by positivity, fun x y ↦ ?_⟩
  have h := (symmBiLipschitzWith_iff_norm.mp symmBiLipschitzWith_squareToDisk0).2
    (x - !₂[1 / 2, 1 / 2]) (y - !₂[1 / 2, 1 / 2])
  simpa only [unitSquareToHalfDisk, sub_sub_sub_cancel_right] using h

theorem halfDiskToUnitSquare_mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    halfDiskToUnitSquare x ∈ unitSquare ↔
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
  rw [mem_unitSquare_iff_supNorm, halfDiskToUnitSquare, add_sub_cancel_right, supNorm_diskToSquare0,
    mem_closedBall_zero_iff]

theorem halfDiskToUnitSquare_mem_frontier_iff {x : EuclideanSpace ℝ (Fin 2)} :
    halfDiskToUnitSquare x ∈ frontier unitSquare ↔
      x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
  rw [mem_frontier_unitSquare_iff_supNorm, halfDiskToUnitSquare, add_sub_cancel_right,
    supNorm_diskToSquare0, mem_sphere_zero_iff_norm]

/-- `halfDiskToUnitSquare` maps `closedBall 0 (1 / 2)` bijectively onto `unitSquare`. -/
theorem bijOn_halfDiskToUnitSquare :
    BijOn halfDiskToUnitSquare (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) unitSquare := by
  refine ⟨fun x hx ↦ halfDiskToUnitSquare_mem_unitSquare_iff.mpr hx,
    symmBiLipschitzWith_halfDiskToUnitSquare.injective.injOn,
    fun y hy ↦ ⟨unitSquareToHalfDisk y, ?_, halfDiskToUnitSquare_unitSquareToHalfDisk y⟩⟩
  rwa [← halfDiskToUnitSquare_mem_unitSquare_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]

/-- `halfDiskToUnitSquare` maps `sphere 0 (1 / 2)` bijectively onto `frontier unitSquare`. -/
theorem bijOn_halfDiskToUnitSquare_frontier :
    BijOn halfDiskToUnitSquare (sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))
      (frontier unitSquare) := by
  refine ⟨fun x hx ↦ halfDiskToUnitSquare_mem_frontier_iff.mpr hx,
    symmBiLipschitzWith_halfDiskToUnitSquare.injective.injOn,
    fun y hy ↦ ⟨unitSquareToHalfDisk y, ?_, halfDiskToUnitSquare_unitSquareToHalfDisk y⟩⟩
  rwa [← halfDiskToUnitSquare_mem_frontier_iff, halfDiskToUnitSquare_unitSquareToHalfDisk]

/-- Rescaled radial bijection `x ↦ (1 / 2 : ℝ) • diskToSquare0 x + !₂[1 / 2, 1 / 2]` carrying
`closedBall 0 1` onto `unitSquare` (`lem:pbl-dts-disk-to-square(iii)`). -/
noncomputable def unitDiskToUnitSquare (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  halfDiskToUnitSquare ((1 / 2 : ℝ) • x)

/-- Inverse of `unitDiskToUnitSquare`: `y ↦ (2 : ℝ) • unitSquareToHalfDisk y`. -/
noncomputable def unitSquareToUnitDisk (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • unitSquareToHalfDisk y

theorem unitDiskToUnitSquare_def (x : EuclideanSpace ℝ (Fin 2)) :
    unitDiskToUnitSquare x = halfDiskToUnitSquare ((1 / 2 : ℝ) • x) :=
  rfl

theorem unitSquareToUnitDisk_def (y : EuclideanSpace ℝ (Fin 2)) :
    unitSquareToUnitDisk y = (2 : ℝ) • unitSquareToHalfDisk y :=
  rfl

@[simp, grind =]
theorem unitSquareToUnitDisk_unitDiskToUnitSquare (x : EuclideanSpace ℝ (Fin 2)) :
    unitSquareToUnitDisk (unitDiskToUnitSquare x) = x := by
  simp [unitSquareToUnitDisk, unitDiskToUnitSquare]

@[simp, grind =]
theorem unitDiskToUnitSquare_unitSquareToUnitDisk (y : EuclideanSpace ℝ (Fin 2)) :
    unitDiskToUnitSquare (unitSquareToUnitDisk y) = y := by
  simp [unitDiskToUnitSquare, unitSquareToUnitDisk]

/-- Global symmetric `10`-bi-Lipschitz bound for `unitDiskToUnitSquare`
(`lem:pbl-dts-disk-to-square(iii)`). -/
theorem symmBiLipschitzWith_unitDiskToUnitSquare :
    SymmBiLipschitzWith 10 unitDiskToUnitSquare := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨by norm_num, fun x y ↦ ⟨?_, ?_⟩⟩
  · have h := norm_squareToDisk0_sub_le_three
      (unitDiskToUnitSquare y - !₂[1 / 2, 1 / 2]) (unitDiskToUnitSquare x - !₂[1 / 2, 1 / 2])
    have h1 : ‖unitSquareToUnitDisk (unitDiskToUnitSquare x) -
          unitSquareToUnitDisk (unitDiskToUnitSquare y)‖ ≤
        6 * ‖unitDiskToUnitSquare x - unitDiskToUnitSquare y‖ := by
      have h2 : unitSquareToUnitDisk (unitDiskToUnitSquare x) -
            unitSquareToUnitDisk (unitDiskToUnitSquare y) =
          (2 : ℝ) • (squareToDisk0 (unitDiskToUnitSquare x - !₂[1 / 2, 1 / 2]) -
            squareToDisk0 (unitDiskToUnitSquare y - !₂[1 / 2, 1 / 2])) := by
        simp [unitSquareToUnitDisk, unitSquareToHalfDisk, smul_sub]
      rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [sub_sub_sub_cancel_right] at h
      linarith
    rw [unitSquareToUnitDisk_unitDiskToUnitSquare, unitSquareToUnitDisk_unitDiskToUnitSquare] at h1
    have h10 : ‖x - y‖ ≤ 10 * ‖unitDiskToUnitSquare x - unitDiskToUnitSquare y‖ := by
      linarith [norm_nonneg (unitDiskToUnitSquare x - unitDiskToUnitSquare y)]
    exact (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr h10
  · have h := norm_diskToSquare0_sub_le ((1 / 2 : ℝ) • y) ((1 / 2 : ℝ) • x)
    have h1 : unitDiskToUnitSquare x - unitDiskToUnitSquare y =
        diskToSquare0 ((1 / 2 : ℝ) • x) - diskToSquare0 ((1 / 2 : ℝ) • y) := by
      simp [unitDiskToUnitSquare, halfDiskToUnitSquare]
    have h2 : ‖(1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y‖ = (1 / 2 : ℝ) * ‖x - y‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [h1]
    rw [h2] at h
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [norm_nonneg (x - y)]

/-- `unitDiskToUnitSquare` maps `closedBall 0 1` bijectively onto `unitSquare`. -/
theorem bijOn_unitDiskToUnitSquare :
    BijOn unitDiskToUnitSquare (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) unitSquare := by
  have h1 : BijOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x)
      (closedBall 0 1) (closedBall 0 (1 / 2)) := by
    refine ⟨fun x hx ↦ ?_, (smul_right_injective _ (by norm_num)).injOn, fun y hy ↦ ⟨(2 : ℝ) • y,
      ?_, by simp⟩⟩
    · simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx ⊢
      linarith
    · simp only [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hy ⊢
      linarith
  exact bijOn_halfDiskToUnitSquare.comp h1

/-- `unitDiskToUnitSquare` maps `sphere 0 1` bijectively onto `frontier unitSquare`. -/
theorem bijOn_unitDiskToUnitSquare_frontier :
    BijOn unitDiskToUnitSquare (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (frontier unitSquare) := by
  have h1 : BijOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x)
      (sphere 0 1) (sphere 0 (1 / 2)) := by
    refine ⟨fun x hx ↦ ?_, (smul_right_injective _ (by norm_num)).injOn, fun y hy ↦ ⟨(2 : ℝ) • y,
      ?_, by simp⟩⟩
    · simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx ⊢
      linarith
    · simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hy ⊢
      linarith
  exact bijOn_halfDiskToUnitSquare_frontier.comp h1

/-- **Jordan enclosure uniqueness for a deformed unit square**:
if `T : ℝ² → ℝ²` is continuous and injective on `unitSquare` and `W ⊆ ℝ²` is a bounded open
set whose frontier equals `T '' frontier unitSquare`, then `W = T '' interior unitSquare` (and
`closure W = T '' unitSquare`). -/
theorem eq_image_interior_unitSquare_of_frontier_eq
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {W : Set (EuclideanSpace ℝ (Fin 2))}
    (hT_cont : ContinuousOn T unitSquare) (hT_inj : InjOn T unitSquare)
    (hW_open : IsOpen W) (hW_bdd : IsBounded W) (hW_fr : frontier W = T '' frontier unitSquare) :
    W = T '' interior unitSquare := by
  let eℂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := eℂ.toHomeomorph
  let C : Set ℂ := e '' (T '' frontier unitSquare)
  have hC_j : IsJordanCurve C := by
    let φ : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      (TauCeti.sphereCircleHomeomorph (0 : ℂ) one_pos).symm.trans
        (Homeomorph.subtype e.symm (fun z ↦ by
          simp only [mem_sphere_zero_iff_norm, e]
          have hnm : ‖eℂ.toHomeomorph.symm z‖ = ‖z‖ := eℂ.symm.norm_map z
          rw [hnm]))
    have hcirc : IsJordanCurve (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isJordanCurve_iff.mpr ⟨φ.symm⟩
    have hcont : ContinuousOn (e ∘ T ∘ unitDiskToUnitSquare)
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      refine e.continuous.comp_continuousOn ?_
      exact hT_cont.comp symmBiLipschitzWith_unitDiskToUnitSquare.continuous.continuousOn
        fun x hx ↦ bijOn_unitDiskToUnitSquare.mapsTo (sphere_subset_closedBall hx)
    have hinj : InjOn (e ∘ T ∘ unitDiskToUnitSquare)
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      refine e.injective.injOn.comp ?_ (mapsTo_univ _ _)
      refine hT_inj.comp ?_
        fun x hx ↦ bijOn_unitDiskToUnitSquare.mapsTo (sphere_subset_closedBall hx)
      exact symmBiLipschitzWith_unitDiskToUnitSquare.injective.injOn
    have himg : (e ∘ T ∘ unitDiskToUnitSquare) '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = C := by
      rw [image_comp, image_comp, bijOn_unitDiskToUnitSquare_frontier.image_eq]
    exact himg ▸ hcirc.image hcont hinj
  have hW_eq : e '' W = filledHull C \ C := by
    have hfr_eW : frontier (e '' W) = C := by
      rw [← e.image_frontier, hW_fr]
    have hb_eW : IsBounded (e '' W) := by
      rw [isBounded_iff_forall_norm_le] at hW_bdd ⊢
      obtain ⟨M, hM⟩ := hW_bdd
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa [e, eℂ.norm_map] using hM x hx
    exact (hfr_eW ▸ hC_j).eq_filledHull_sdiff_of_isOpen_of_isBounded
      (e.isOpen_image.mpr hW_open) hb_eW |>.trans (by rw [hfr_eW])
  have hImg_eq : e '' (T '' interior unitSquare) = filledHull C \ C := by
    have hopen : IsOpen (T '' interior unitSquare) := by
      rw [← interior_image_unitSquare hT_cont hT_inj]
      exact isOpen_interior
    have hbdd : IsBounded (T '' interior unitSquare) :=
      (isCompact_image_unitSquare hT_cont).isBounded.subset (image_mono interior_subset)
    have hfr : frontier (T '' interior unitSquare) = T '' frontier unitSquare := by
      rw [← interior_image_unitSquare hT_cont hT_inj]
      have hcl : closure (interior (T '' unitSquare)) = T '' unitSquare := by
        refine Subset.antisymm
          (closure_minimal interior_subset (isClosed_image_unitSquare hT_cont)) ?_
        have himg_cl : T '' closure (interior unitSquare) ⊆ closure (T '' interior unitSquare) :=
          ContinuousOn.image_closure (by rw [closure_interior_unitSquare]; exact hT_cont)
        rw [closure_interior_unitSquare] at himg_cl
        rwa [interior_image_unitSquare hT_cont hT_inj]
      rw [frontier, hcl, interior_interior, interior_image_unitSquare hT_cont hT_inj,
        frontier, isClosed_unitSquare.closure_eq]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, hy_not⟩
        exact ⟨x, ⟨hx, fun hx_int ↦ hy_not (mem_image_of_mem T hx_int)⟩, rfl⟩
      · rintro _ ⟨x, ⟨hx, hx_not⟩, rfl⟩
        refine ⟨mem_image_of_mem T hx, ?_⟩
        rintro ⟨z, hz_int, hTz⟩
        exact hx_not (hT_inj (interior_subset hz_int) hx hTz ▸ hz_int)
    have hfr_e : frontier (e '' (T '' interior unitSquare)) = C := by
      rw [← e.image_frontier, hfr]
    have hb_e : IsBounded (e '' (T '' interior unitSquare)) := by
      rw [isBounded_iff_forall_norm_le] at hbdd ⊢
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      simpa [e, eℂ.norm_map] using hM x hx
    exact (hfr_e ▸ hC_j).eq_filledHull_sdiff_of_isOpen_of_isBounded
      (e.isOpen_image.mpr hopen) hb_e |>.trans (by rw [hfr_e])
  exact e.injective.image_injective (hW_eq.trans hImg_eq.symm)

end DiskToSquare

end EuclideanSpace
