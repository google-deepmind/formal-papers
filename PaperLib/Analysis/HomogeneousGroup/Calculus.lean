module

public import PaperLib.Analysis.HomogeneousGroup.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Differential Calculus, Rapid-Decay Functions, Conjugation Hölder Bounds, and $L^1$ Moduli

This module develops smooth differential calculus and Schwartz-type rapid-decay analysis on
smooth homogeneous groups (`SmoothHomogeneousGroup`), building on the homogeneous quasi-norm,
dilations, and bi-invariant Haar measure in `PaperLib.Analysis.HomogeneousGroup.Defs`.

## Main declarations

- `HomogeneousGroup.minWeight`, `HomogeneousGroup.maxWeight`, `HomogeneousGroup.holderExp`,
  `HomogeneousGroup.abs_coords_le_rpow_homNorm`,
  `HomogeneousGroup.norm_coords_le_of_homNorm_le_one`,
  `HomogeneousGroup.homNorm_le_of_norm_coords_le`,
  `HomogeneousGroup.homNorm_le_of_norm_coords_le_one`: weight extremes, Hölder exponent
  $d_{\min} / d_{\max}$, and two-sided coordinate-norm comparisons.
- `HomogeneousGroup.mulCoords`, `HomogeneousGroup.invCoords`,
  `HomogeneousGroup.leftDiffOp`, `HomogeneousGroup.rightDiffOp`,
  `HomogeneousGroup.leftDiffOp_translate_left`, `HomogeneousGroup.rightDiffOp_translate_right`,
  `HomogeneousGroup.leftDiffOp_comp_dilation`, `HomogeneousGroup.rightDiffOp_comp_dilation`,
  `HomogeneousGroup.exists_norm_fderiv_mulCoords_right_zero_le`,
  `HomogeneousGroup.exists_norm_fderiv_mulCoords_left_zero_le`: coordinate group operations,
  invariant directional derivatives, translation invariance, dilation homogeneity, and polynomial
  growth of multiplication differentials.
- `HomogeneousGroup.IsSmoothRapidDecay` with `.continuous`, `.bound_rpow`, `.bound_fderiv_coords`,
  `.memLp`, `.integrable`, `.add`, `.smul`, `.conj`, `.comp_dilation`, `.translate_left`,
  `.translate_right`, `.bound_leftDiffOp`, `.bound_rightDiffOp`: smooth rapid-decay functions
  $\mathcal{S}(G)$, closure properties, $L^p$ integrability, and invariant derivative decay.
- `HomogeneousGroup.conjHolderConst`, `HomogeneousGroup.homNorm_conj_le`,
  `HomogeneousGroup.homNorm_conj_eq_of_commGroup`: global conjugation Hölder bound
  $|u^{-1} v u| \le C (1 + |u|)^{1 - \alpha} |v|^\alpha$ and exact abelian identity.
- `HomogeneousGroup.exists_lintegral_sub_left_mul_le`,
  `HomogeneousGroup.exists_lintegral_sub_right_mul_le`: global $L^1$ left- and right-translation
  moduli of continuity for smooth rapid-decay functions.
- `HomogeneousGroup.isSmoothRapidDecay_of_contDiff_hasCompactSupport`,
  `HomogeneousGroup.exists_isSmoothRapidDecay_ne_zero`,
  `HomogeneousGroup.not_isSmoothRapidDecay_const_one`,
  `HomogeneousGroup.exists_isSmoothRapidDecay_multiplicative_pi`,
  `HomogeneousGroup.exists_isSmoothRapidDecay_heisenberg`: compactly supported inclusion and
  nontrivial positive and negative witnesses on Euclidean and Heisenberg groups.

## References

* Duván Cardona, Julio Delgado, Michael Ruzhansky, *Boundedness of the dyadic maximal function
  on graded Lie groups*, arXiv:2301.08964 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

/-! ### Weight Extremes, Hölder Exponent, and Coordinate-Norm Comparisons -/

section WeightBounds

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- Each coordinate of $x \in G$ satisfies $|x_i| \le (2 |x|)^{d_i}$. -/
theorem abs_coords_le_rpow_homNorm (x : G) (i : Fin (dim G)) :
    |coords x i| ≤ (2 * homNorm x) ^ weights (G := G) i := by
  have hw : 0 < weights (G := G) i := weights_pos i
  have h1 : |coords x i| ^ (weights (G := G) i)⁻¹ ≤ 2 * homNorm x := by
    refine (?_ : _ ≤ rawHomNorm x).trans (rawHomNorm_le_two_mul_homNorm x)
    rw [rawHomNorm_def]
    exact Finset.single_le_sum (f := fun j ↦ |coords x j| ^ (weights (G := G) j)⁻¹)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
  calc |coords x i|
    _ = (|coords x i| ^ (weights (G := G) i)⁻¹) ^ weights (G := G) i := by
        rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hw.ne', Real.rpow_one]
    _ ≤ (2 * homNorm x) ^ weights (G := G) i :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 hw.le

/-- On any homogeneous group, $(1 + |x|)^{-L}$ has finite Haar integral whenever $L > Q$. -/
theorem lintegral_one_add_homNorm_rpow_lt_top {L : ℝ} (hL : homDim G < L) :
    (∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G) < ⊤ := by
  have hL_pos : 0 < L := homDim_nonneg.trans_lt hL
  have hunion : (Set.univ : Set G) = homBall (1 : G) 1 ∪ {x : G | 1 ≤ homNorm x} := by
    ext x; simp [lt_or_ge]
  have hball_le :
      ∫⁻ x in homBall (1 : G) 1, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G ≤
        unitBallVol G := by
    calc ∫⁻ x in homBall (1 : G) 1, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G
      _ ≤ ∫⁻ _ in homBall (1 : G) 1, (1 : ℝ≥0∞) ∂haarMeasure G := by
          refine setLIntegral_mono' (measurableSet_homBall 1 1) fun x _ ↦ ?_
          rw [← ENNReal.ofReal_one]
          have hle : (1 + homNorm x) ^ (-L) ≤ 1 := by
            simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
              (by linarith [homNorm_nonneg x]) (neg_nonpos.mpr hL_pos.le)
          exact ENNReal.ofReal_le_ofReal hle
      _ = unitBallVol G := by rw [setLIntegral_const, one_mul, unitBallVol_def]
  calc ∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G
    _ = ∫⁻ x in Set.univ, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G := by
        rw [setLIntegral_univ]
    _ ≤ (∫⁻ x in homBall (1 : G) 1, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G) +
          ∫⁻ x in {x : G | 1 ≤ homNorm x},
            ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G := by
        rw [hunion]; exact lintegral_union_le _ _ _
    _ ≤ unitBallVol G +
          ENNReal.ofReal (tailConst G L * (1 : ℝ) ^ (homDim G - L)) * unitBallVol G :=
        add_le_add hball_le (lintegral_one_add_homNorm_rpow_tail_le (G := G) hL zero_lt_one)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨unitBallVol_ne_top.lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top unitBallVol_ne_top.lt_top⟩

/-- Elementary quasi-triangle comparison for $1 + |x|$ under left multiplication. -/
theorem one_add_homNorm_le_mul_left (g x : G) :
    1 + homNorm x ≤ quasiTriangleConst G * (1 + homNorm g) * (1 + homNorm (g * x)) := by
  have hK : 1 ≤ quasiTriangleConst G := one_le_quasiTriangleConst (G := G)
  have htri : homNorm x ≤ quasiTriangleConst G * (homNorm g + homNorm (g * x)) := by
    have hx : x = g⁻¹ * (g * x) := by group
    conv_lhs => rw [hx]
    simpa [homNorm_inv] using homNorm_mul_le g⁻¹ (g * x)
  have hprod : 1 + homNorm g + homNorm (g * x) ≤ (1 + homNorm g) * (1 + homNorm (g * x)) := by
    nlinarith [homNorm_nonneg g, homNorm_nonneg (g * x)]
  nlinarith [homNorm_nonneg g, homNorm_nonneg (g * x)]

/-- Elementary quasi-triangle comparison for $1 + |x|$ under right multiplication. -/
theorem one_add_homNorm_le_mul_right (x g : G) :
    1 + homNorm x ≤ quasiTriangleConst G * (1 + homNorm g) * (1 + homNorm (x * g)) := by
  have hK : 1 ≤ quasiTriangleConst G := one_le_quasiTriangleConst (G := G)
  have htri : homNorm x ≤ quasiTriangleConst G * (homNorm (x * g) + homNorm g) := by
    have hx : x = (x * g) * g⁻¹ := by group
    conv_lhs => rw [hx]
    simpa [homNorm_inv] using homNorm_mul_le (x * g) g⁻¹
  have hprod : 1 + homNorm g + homNorm (x * g) ≤ (1 + homNorm g) * (1 + homNorm (x * g)) := by
    nlinarith [homNorm_nonneg g, homNorm_nonneg (x * g)]
  nlinarith [homNorm_nonneg g, homNorm_nonneg (x * g)]

variable [Nontrivial G]

variable (G) in
/-- Minimum dilation weight $d_{\min} = \min_i d_i$ of a nontrivial homogeneous group. -/
def minWeight : ℝ :=
  Finset.univ.inf' ⟨⟨0, dim_pos (G := G)⟩, Finset.mem_univ _⟩ (weights (G := G))

/-- Definitional unfolding of `HomogeneousGroup.minWeight`. -/
theorem minWeight_def :
    minWeight G =
      Finset.univ.inf' ⟨⟨0, dim_pos (G := G)⟩, Finset.mem_univ _⟩ (weights (G := G)) := rfl

variable (G) in
/-- Maximum dilation weight $d_{\max} = \max_i d_i$ of a nontrivial homogeneous group. -/
def maxWeight : ℝ :=
  Finset.univ.sup' ⟨⟨0, dim_pos (G := G)⟩, Finset.mem_univ _⟩ (weights (G := G))

/-- Definitional unfolding of `HomogeneousGroup.maxWeight`. -/
theorem maxWeight_def :
    maxWeight G =
      Finset.univ.sup' ⟨⟨0, dim_pos (G := G)⟩, Finset.mem_univ _⟩ (weights (G := G)) := rfl

/-- The minimum dilation weight is strictly positive. -/
theorem minWeight_pos : 0 < minWeight G :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ weights_pos (G := G) i

/-- Every dilation weight is bounded below by `minWeight G`. -/
theorem minWeight_le_weights (i : Fin (dim G)) : minWeight G ≤ weights (G := G) i :=
  Finset.inf'_le (weights (G := G)) (Finset.mem_univ i)

/-- Every dilation weight is bounded above by `maxWeight G`. -/
theorem weights_le_maxWeight (i : Fin (dim G)) : weights (G := G) i ≤ maxWeight G :=
  Finset.le_sup' (weights (G := G)) (Finset.mem_univ i)

/-- The minimum dilation weight is at most the maximum dilation weight. -/
theorem minWeight_le_maxWeight : minWeight G ≤ maxWeight G :=
  (minWeight_le_weights ⟨0, dim_pos (G := G)⟩).trans (weights_le_maxWeight ⟨0, dim_pos (G := G)⟩)

/-- The maximum dilation weight is strictly positive. -/
theorem maxWeight_pos : 0 < maxWeight G :=
  (minWeight_pos (G := G)).trans_le (minWeight_le_maxWeight (G := G))

variable (G) in
/-- The canonical **Hölder exponent** $\alpha = d_{\min} / d_{\max} \in (0, 1]$ of a nontrivial
homogeneous group. -/
noncomputable def holderExp : ℝ := minWeight G / maxWeight G

/-- Definitional unfolding of `HomogeneousGroup.holderExp`. -/
theorem holderExp_def : holderExp G = minWeight G / maxWeight G := rfl

/-- The Hölder exponent is strictly positive. -/
theorem holderExp_pos : 0 < holderExp G :=
  div_pos (minWeight_pos (G := G)) (maxWeight_pos (G := G))

/-- The Hölder exponent is at most $1$. -/
theorem holderExp_le_one : holderExp G ≤ 1 :=
  (div_le_one (maxWeight_pos (G := G))).mpr (minWeight_le_maxWeight (G := G))

/-- On the closed unit quasi-ball $|x| \le 1$, the coordinate supremum norm satisfies
$\|\mathrm{coords}(x)\| \le 2^{d_{\max}} |x|^{d_{\min}}$. -/
theorem norm_coords_le_of_homNorm_le_one {x : G} (hx : homNorm x ≤ 1) :
    ‖coords x‖ ≤ (2 : ℝ) ^ maxWeight G * (homNorm x) ^ minWeight G := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg (homNorm_nonneg x) _))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  have h1 : |coords x i| ≤ (2 : ℝ) ^ weights (G := G) i * (homNorm x) ^ weights (G := G) i := by
    rw [← Real.mul_rpow zero_le_two (homNorm_nonneg x)]; exact abs_coords_le_rpow_homNorm x i
  have h3 : (homNorm x) ^ weights (G := G) i ≤ (homNorm x) ^ minWeight G := by
    rcases (homNorm_nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (weights_pos (G := G) i).ne',
        Real.zero_rpow (minWeight_pos (G := G)).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hpos hx (minWeight_le_weights i)
  exact h1.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (weights_le_maxWeight i))
    h3 (Real.rpow_nonneg (homNorm_nonneg x) _) (by positivity))

/-- Upper bound on `rawHomNorm x` in terms of `‖coords x‖` on any coordinate ball of radius
$B \ge 1$. -/
theorem rawHomNorm_le_of_norm_coords_le {x : G} {B : ℝ} (hB : 1 ≤ B) (hx : ‖coords x‖ ≤ B) :
    rawHomNorm x ≤
      (dim G : ℝ) * B ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) *
        ‖coords x‖ ^ (maxWeight G)⁻¹ := by
  have hB_pos : 0 < B := zero_lt_one.trans_le hB
  rw [rawHomNorm_def]
  have hterm : ∀ i : Fin (dim G), |coords x i| ^ (weights (G := G) i)⁻¹ ≤
      B ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) * ‖coords x‖ ^ (maxWeight G)⁻¹ := fun i ↦ by
    have hw_pos : 0 < weights (G := G) i := weights_pos i
    have hinv_le : (weights (G := G) i)⁻¹ ≤ (minWeight G)⁻¹ :=
      inv_anti₀ (minWeight_pos (G := G)) (minWeight_le_weights i)
    have hq_pow : (‖coords x‖ / B) ^ (weights (G := G) i)⁻¹ ≤
        (‖coords x‖ / B) ^ (maxWeight G)⁻¹ := by
      rcases (div_nonneg (norm_nonneg (coords x)) hB_pos.le).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (inv_pos.mpr hw_pos).ne',
          Real.zero_rpow (inv_pos.mpr (maxWeight_pos (G := G))).ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos ((div_le_one hB_pos).mpr hx)
          (inv_anti₀ hw_pos (weights_le_maxWeight i))
    calc |coords x i| ^ (weights (G := G) i)⁻¹
      _ ≤ ‖coords x‖ ^ (weights (G := G) i)⁻¹ := Real.rpow_le_rpow (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (coords x) i) (inv_pos.mpr hw_pos).le
      _ = B ^ (weights (G := G) i)⁻¹ * (‖coords x‖ / B) ^ (weights (G := G) i)⁻¹ := by
          rw [← Real.mul_rpow hB_pos.le (div_nonneg (norm_nonneg _) hB_pos.le),
            mul_div_cancel₀ _ hB_pos.ne']
      _ ≤ B ^ (minWeight G)⁻¹ * (‖coords x‖ / B) ^ (maxWeight G)⁻¹ :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB hinv_le) hq_pow
            (by positivity) (by positivity)
      _ = B ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) * ‖coords x‖ ^ (maxWeight G)⁻¹ := by
          rw [Real.div_rpow (norm_nonneg _) hB_pos.le, Real.rpow_sub hB_pos,
            div_eq_mul_inv, div_eq_mul_inv]; ring
  calc ∑ i : Fin (dim G), |coords x i| ^ (weights (G := G) i)⁻¹
    _ ≤ ∑ _ : Fin (dim G),
          B ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) * ‖coords x‖ ^ (maxWeight G)⁻¹ :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (dim G : ℝ) * B ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) *
          ‖coords x‖ ^ (maxWeight G)⁻¹ := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end WeightBounds

/-! ### Coordinate Operations, Invariant Differential Operators, and Differential Growth -/

section DiffOps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]

/-- Group multiplication written in global coordinates `coords`. -/
noncomputable def mulCoords (u v : Fin (dim G) → ℝ) : Fin (dim G) → ℝ :=
  coords ((coords (G := G)).symm u * (coords (G := G)).symm v)

/-- Definitional unfolding of `HomogeneousGroup.mulCoords`. -/
theorem mulCoords_def (u v : Fin (dim G) → ℝ) :
    mulCoords (G := G) u v = coords ((coords (G := G)).symm u * (coords (G := G)).symm v) := rfl

/-- Group inversion written in global coordinates `coords`. -/
noncomputable def invCoords (u : Fin (dim G) → ℝ) : Fin (dim G) → ℝ :=
  coords ((coords (G := G)).symm u)⁻¹

/-- Definitional unfolding of `HomogeneousGroup.invCoords`. -/
theorem invCoords_def (u : Fin (dim G) → ℝ) :
    invCoords (G := G) u = coords ((coords (G := G)).symm u)⁻¹ := rfl

@[simp, grind =]
theorem mulCoords_zero_left (u : Fin (dim G) → ℝ) : mulCoords (G := G) 0 u = u := by
  simp [mulCoords_def]

@[simp, grind =]
theorem mulCoords_zero_right (u : Fin (dim G) → ℝ) : mulCoords (G := G) u 0 = u := by
  simp [mulCoords_def]

@[simp, grind =]
theorem invCoords_zero : invCoords (G := G) 0 = 0 := by simp [invCoords_def]

@[simp, grind =]
theorem mulCoords_coords (x y : G) : mulCoords (coords x) (coords y) = coords (x * y) := by
  simp [mulCoords_def]

@[simp, grind =]
theorem invCoords_coords (x : G) : invCoords (coords x) = coords x⁻¹ := by
  simp [invCoords_def]

/-- Smoothness of `mulCoords` on the product coordinate space. -/
theorem contDiff_mulCoords :
    ContDiff ℝ ⊤ (fun p : (Fin (dim G) → ℝ) × (Fin (dim G) → ℝ) ↦ mulCoords (G := G) p.1 p.2) :=
  SmoothHomogeneousGroup.contDiff_mul_coords

/-- Smoothness of `invCoords` on the coordinate space. -/
theorem contDiff_invCoords : ContDiff ℝ ⊤ (invCoords (G := G)) :=
  SmoothHomogeneousGroup.contDiff_inv_coords

/-- Coordinate-space anisotropic dilation linear map $u \mapsto (r^{\nu_i} u_i)_i$. -/
noncomputable def dilationCLM (r : ℝ) : (Fin (dim G) → ℝ) →L[ℝ] (Fin (dim G) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ r ^ weights (G := G) i * u i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp [mul_left_comm] }

/-- Coordinate evaluation of `dilationCLM`. -/
@[simp, grind =]
theorem dilationCLM_apply (r : ℝ) (u : Fin (dim G) → ℝ) (i : Fin (dim G)) :
    dilationCLM (G := G) r u i = r ^ weights (G := G) i * u i := rfl

/-- Compatibility of `dilationCLM` with `coords` and group `dilation`. -/
theorem dilationCLM_coords (r : ℝ) (x : G) :
    dilationCLM (G := G) r (coords x) = coords (dilation r x) := by
  ext i; simp [dilationCLM_apply]

/-- Compatibility of `coords.symm` with `dilationCLM` and group `dilation`. -/
theorem coords_symm_dilationCLM (r : ℝ) (u : Fin (dim G) → ℝ) :
    (coords (G := G)).symm (dilationCLM (G := G) r u) = dilation r ((coords (G := G)).symm u) := by
  apply coords.injective; ext i; simp [dilationCLM_apply]

private theorem mulCoords_dilationCLM {r : ℝ} (hr : 0 < r) (u v : Fin (dim G) → ℝ) :
    mulCoords (G := G) (dilationCLM (G := G) r u) (dilationCLM (G := G) r v) =
      dilationCLM (G := G) r (mulCoords (G := G) u v) := by
  rw [mulCoords_def, mulCoords_def, coords_symm_dilationCLM, coords_symm_dilationCLM,
    ← dilation_mul hr, dilationCLM_coords]

private theorem norm_dilationCLM_le_of_one_le [Nontrivial G] {r : ℝ} (hr : 1 ≤ r) :
    ‖dilationCLM (G := G) r‖ ≤ r ^ maxWeight G := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [dilationCLM_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr (weights_le_maxWeight i))
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i) (abs_nonneg _) (by positivity)

private theorem norm_dilationCLM_le_of_le_one [Nontrivial G] {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖dilationCLM (G := G) r‖ ≤ r ^ minWeight G := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [dilationCLM_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (minWeight_le_weights i))
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm u i) (abs_nonneg _) (by positivity)

/-- Upper bound on the symmetric homogeneous quasi-norm `homNorm x` in terms of `‖coords x‖` on
any coordinate ball `‖coords x‖ ≤ R`. -/
theorem homNorm_le_of_norm_coords_le [Nontrivial G] (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖coords x‖ ≤ R → homNorm x ≤ C * ‖coords x‖ ^ (maxWeight G)⁻¹ := by
  let R' : ℝ := max 1 R
  let B : Set (Fin (dim G) → ℝ) := Metric.closedBall 0 R'
  have hinv_cd : ContDiff ℝ ⊤ (invCoords (G := G)) := contDiff_invCoords
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Fin (dim G) → ℝ) R').bddAbove_image
    ((hinv_cd.continuous_fderiv (by simp)).norm).continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hinv_lip : ∀ u ∈ B, ‖invCoords (G := G) u‖ ≤ M * ‖u‖ := fun u hu ↦ by
    have hmv := (convex_closedBall (0 : Fin (dim G) → ℝ) R').norm_image_sub_le_of_norm_fderiv_le
      (f := invCoords (G := G)) (C := M) (fun w _ ↦ hinv_cd.differentiable (by simp) w)
      (fun w hw ↦ (hM₀ ⟨w, hw, rfl⟩).trans (le_max_right 0 M₀))
      (Metric.mem_closedBall_self (by positivity)) hu
    simpa [invCoords_zero] using hmv
  let B_inv : ℝ := max 1 (M * R')
  let c₁ : ℝ := (dim G : ℝ) * R' ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹)
  let c₂ : ℝ := (dim G : ℝ) * B_inv ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) * M ^ (maxWeight G)⁻¹
  refine ⟨(c₁ + c₂) / 2, by positivity, fun x hx ↦ ?_⟩
  have hxR' : ‖coords x‖ ≤ R' := hx.trans (le_max_right 1 R)
  have hinv_le : ‖coords x⁻¹‖ ≤ M * ‖coords x‖ := by
    rw [← invCoords_coords]
    exact hinv_lip (coords x) (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxR')
  have hraw1 : rawHomNorm x ≤ c₁ * ‖coords x‖ ^ (maxWeight G)⁻¹ :=
    rawHomNorm_le_of_norm_coords_le (le_max_left 1 R) hxR'
  have hraw2 : rawHomNorm x⁻¹ ≤ c₂ * ‖coords x‖ ^ (maxWeight G)⁻¹ := by
    have hinv_B : ‖coords x⁻¹‖ ≤ B_inv :=
      (hinv_le.trans (mul_le_mul_of_nonneg_left hxR' hM_nn)).trans (le_max_right 1 (M * R'))
    have hrpow_inv := Real.rpow_le_rpow (norm_nonneg _) hinv_le
      (inv_pos.mpr (maxWeight_pos (G := G))).le
    calc rawHomNorm x⁻¹
      _ ≤ (dim G : ℝ) * B_inv ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) *
            ‖coords x⁻¹‖ ^ (maxWeight G)⁻¹ :=
          rawHomNorm_le_of_norm_coords_le (le_max_left 1 (M * R')) hinv_B
      _ ≤ (dim G : ℝ) * B_inv ^ ((minWeight G)⁻¹ - (maxWeight G)⁻¹) *
            (M * ‖coords x‖) ^ (maxWeight G)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow_inv (by positivity)
      _ = c₂ * ‖coords x‖ ^ (maxWeight G)⁻¹ := by
          rw [Real.mul_rpow hM_nn (norm_nonneg _)]; dsimp [c₂]; ring
  rw [homNorm_def]; linarith

/-- Unit coordinate-ball specialization of `homNorm_le_of_norm_coords_le`. -/
theorem homNorm_le_of_norm_coords_le_one [Nontrivial G] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖coords x‖ ≤ 1 → homNorm x ≤ C * ‖coords x‖ ^ (maxWeight G)⁻¹ :=
  homNorm_le_of_norm_coords_le (G := G) 1

/-- The $i$-th **left-invariant directional derivative**
$(X_i f)(x) = \left.\frac{d}{dt}\right|_{t=0} f(x \cdot \mathrm{coords}^{-1}(t e_i))$ on $G$. -/
noncomputable def leftDiffOp (i : Fin (dim G)) (f : G → ℂ) (x : G) : ℂ :=
  fderiv ℝ (fun h : Fin (dim G) → ℝ ↦ f (x * (coords (G := G)).symm h)) 0 (Pi.single i 1)

/-- Definitional unfolding of `HomogeneousGroup.leftDiffOp`. -/
theorem leftDiffOp_def (i : Fin (dim G)) (f : G → ℂ) (x : G) :
    leftDiffOp i f x =
      fderiv ℝ (fun h : Fin (dim G) → ℝ ↦ f (x * (coords (G := G)).symm h)) 0 (Pi.single i 1) :=
  rfl

/-- The $i$-th **right-invariant directional derivative**
$(\tilde{X}_i f)(x) = \left.\frac{d}{dt}\right|_{t=0} f(\mathrm{coords}^{-1}(t e_i) \cdot x)$
on $G$. -/
noncomputable def rightDiffOp (i : Fin (dim G)) (f : G → ℂ) (x : G) : ℂ :=
  fderiv ℝ (fun h : Fin (dim G) → ℝ ↦ f ((coords (G := G)).symm h * x)) 0 (Pi.single i 1)

/-- Definitional unfolding of `HomogeneousGroup.rightDiffOp`. -/
theorem rightDiffOp_def (i : Fin (dim G)) (f : G → ℂ) (x : G) :
    rightDiffOp i f x =
      fderiv ℝ (fun h : Fin (dim G) → ℝ ↦ f ((coords (G := G)).symm h * x)) 0 (Pi.single i 1) :=
  rfl

/-- Left-invariance of `leftDiffOp`: $X_i (L_g f) = L_g (X_i f)$. -/
theorem leftDiffOp_translate_left (i : Fin (dim G)) (f : G → ℂ) (g x : G) :
    leftDiffOp i (fun y ↦ f (g * y)) x = leftDiffOp i f (g * x) := by
  simp only [leftDiffOp_def, mul_assoc]

/-- Right-invariance of `rightDiffOp`: $\tilde{X}_i (R_g f) = R_g (\tilde{X}_i f)$. -/
theorem rightDiffOp_translate_right (i : Fin (dim G)) (f : G → ℂ) (g x : G) :
    rightDiffOp i (fun y ↦ f (y * g)) x = rightDiffOp i f (x * g) := by
  simp only [rightDiffOp_def, mul_assoc]

private theorem dilationCLM_single (r : ℝ) (i : Fin (dim G)) :
    dilationCLM (G := G) r (Pi.single i 1) = (r ^ weights (G := G) i) • Pi.single i 1 := by
  ext j; by_cases hji : j = i
  · subst hji; simp [dilationCLM_apply]
  · simp [dilationCLM_apply, Pi.single_eq_of_ne hji]

/-- Homogeneity of `leftDiffOp` under positive dilations:
$X_i(f \circ \delta_r)(x) = r^{d_i} (X_i f)(\delta_r x)$. -/
theorem leftDiffOp_comp_dilation (i : Fin (dim G)) {f : G → ℂ} {r : ℝ} (hr : 0 < r) {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (coords (G := G)).symm) (coords (dilation r x))) :
    leftDiffOp i (fun y ↦ f (dilation r y)) x =
      ((r ^ weights (G := G) i : ℝ) : ℂ) * leftDiffOp i f (dilation r x) := by
  let g : (Fin (dim G) → ℝ) → ℂ := fun h ↦ f (dilation r x * (coords (G := G)).symm h)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hmul : DifferentiableAt ℝ (fun h ↦ mulCoords (coords (dilation r x)) h) 0 :=
      (contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
    have hf' : DifferentiableAt ℝ (f ∘ (coords (G := G)).symm)
        (mulCoords (coords (dilation r x)) 0) := by simpa using hf
    simpa [g, Function.comp_def, mulCoords_def] using hf'.comp 0 hmul
  have hcomp : (fun h ↦ f (dilation r (x * (coords (G := G)).symm h))) =
      g ∘ dilationCLM (G := G) r := by
    ext h; simp only [g, Function.comp_apply, dilation_mul hr, coords_symm_dilationCLM]
  rw [leftDiffOp_def, leftDiffOp_def, hcomp,
    fderiv_comp 0 (by simpa using hg_diff) (dilationCLM (G := G) r).differentiableAt,
    (dilationCLM (G := G) r).fderiv, ContinuousLinearMap.comp_apply, map_zero, dilationCLM_single,
    map_smul, Complex.real_smul]

/-- Homogeneity of `rightDiffOp` under positive dilations:
$\tilde{X}_i(f \circ \delta_r)(x) = r^{d_i} (\tilde{X}_i f)(\delta_r x)$. -/
theorem rightDiffOp_comp_dilation (i : Fin (dim G)) {f : G → ℂ} {r : ℝ} (hr : 0 < r) {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (coords (G := G)).symm) (coords (dilation r x))) :
    rightDiffOp i (fun y ↦ f (dilation r y)) x =
      ((r ^ weights (G := G) i : ℝ) : ℂ) * rightDiffOp i f (dilation r x) := by
  let g : (Fin (dim G) → ℝ) → ℂ := fun h ↦ f ((coords (G := G)).symm h * dilation r x)
  have hg_diff : DifferentiableAt ℝ g 0 := by
    have hmul : DifferentiableAt ℝ (fun h ↦ mulCoords h (coords (dilation r x))) 0 :=
      (contDiff_mulCoords.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
    have hf' : DifferentiableAt ℝ (f ∘ (coords (G := G)).symm)
        (mulCoords 0 (coords (dilation r x))) := by simpa using hf
    simpa [g, Function.comp_def, mulCoords_def] using hf'.comp 0 hmul
  have hcomp : (fun h ↦ f (dilation r ((coords (G := G)).symm h * x))) =
      g ∘ dilationCLM (G := G) r := by
    ext h; simp only [g, Function.comp_apply, dilation_mul hr, coords_symm_dilationCLM]
  rw [rightDiffOp_def, rightDiffOp_def, hcomp,
    fderiv_comp 0 (by simpa using hg_diff) (dilationCLM (G := G) r).differentiableAt,
    (dilationCLM (G := G) r).fderiv, ContinuousLinearMap.comp_apply, map_zero, dilationCLM_single,
    map_smul, Complex.real_smul]

/-- Chain-rule formula expressing `leftDiffOp` via the coordinate Fréchet derivative. -/
theorem leftDiffOp_eq_fderiv_coords (i : Fin (dim G)) {f : G → ℂ} {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (coords (G := G)).symm) (coords x)) :
    leftDiffOp i f x =
      fderiv ℝ (f ∘ (coords (G := G)).symm) (coords x)
        (fderiv ℝ (fun v ↦ mulCoords (coords x) v) 0 (Pi.single i 1)) := by
  have hcomp : (fun h ↦ f (x * (coords (G := G)).symm h)) =
      (f ∘ (coords (G := G)).symm) ∘ (fun v ↦ mulCoords (coords x) v) := by
    ext h; simp [mulCoords_def]
  have hmul : DifferentiableAt ℝ (fun v ↦ mulCoords (coords x) v) 0 :=
    (contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
  rw [leftDiffOp_def, hcomp, fderiv_comp 0 (by simpa using hf) hmul,
    ContinuousLinearMap.comp_apply, mulCoords_zero_right]

/-- Chain-rule formula expressing `rightDiffOp` via the coordinate Fréchet derivative. -/
theorem rightDiffOp_eq_fderiv_coords (i : Fin (dim G)) {f : G → ℂ} {x : G}
    (hf : DifferentiableAt ℝ (f ∘ (coords (G := G)).symm) (coords x)) :
    rightDiffOp i f x =
      fderiv ℝ (f ∘ (coords (G := G)).symm) (coords x)
        (fderiv ℝ (fun v ↦ mulCoords v (coords x)) 0 (Pi.single i 1)) := by
  have hcomp : (fun h ↦ f ((coords (G := G)).symm h * x)) =
      (f ∘ (coords (G := G)).symm) ∘ (fun v ↦ mulCoords v (coords x)) := by
    ext h; simp [mulCoords_def]
  have hmul : DifferentiableAt ℝ (fun v ↦ mulCoords v (coords x)) 0 :=
    (contDiff_mulCoords.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  rw [rightDiffOp_def, hcomp, fderiv_comp 0 (by simpa using hf) hmul,
    ContinuousLinearMap.comp_apply, mulCoords_zero_left]

private theorem exists_norm_iteratedFDeriv_homog_snd_le [Nontrivial G] (j : ℕ)
    (F : (Fin (dim G) → ℝ) × (Fin (dim G) → ℝ) → (Fin (dim G) → ℝ))
    (hF_cd : ContDiff ℝ ⊤ F)
    (hF_hom : ∀ {r : ℝ}, 0 < r → ∀ u v,
      F (dilationCLM (G := G) r u, dilationCLM (G := G) r v) = dilationCLM (G := G) r (F (u, v))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : G),
      ‖iteratedFDeriv ℝ j (fun v ↦ F (coords x, v)) (coords y)‖ ≤
        M * (1 + homNorm x + homNorm y) ^ maxWeight G := by
  let E := Fin (dim G) → ℝ
  let inr : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have hcont_comp : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E × E) E ↦
      m.compContinuousLinearMap (fun _ ↦ inr)) := by
    refine continuous_iff_continuousAt.mpr fun m ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let C : ℝ := ∏ _ : Fin j, ‖inr‖
    refine ⟨ε / (C + 1), by positivity, fun m' hm' ↦ ?_⟩
    rw [dist_eq_norm] at hm' ⊢
    have hsub : m'.compContinuousLinearMap (fun _ ↦ inr) - m.compContinuousLinearMap (fun _ ↦ inr) =
        (m' - m).compContinuousLinearMap (fun _ ↦ inr) := by ext v; simp
    rw [hsub]
    have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖(m' - m).compContinuousLinearMap (fun _ ↦ inr)‖
      _ ≤ ‖m' - m‖ * C := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ < (ε / (C + 1)) * (C + 1) := by nlinarith [norm_nonneg (m' - m)]
      _ = ε := div_mul_cancel₀ ε (by positivity)
  let K : Set (E × E) :=
    (coords '' {z : G | homNorm z ≤ 1}) ×ˢ (coords '' {z : G | homNorm z ≤ 1})
  have hK : IsCompact K := ((isCompact_closedHomBall 1).image coords.continuous).prod
    ((isCompact_closedHomBall 1).image coords.continuous)
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image
    ((hcont_comp.comp (hF_cd.continuous_iteratedFDeriv (by simp))).norm).continuousOn
  refine ⟨max 0 M₀, le_max_left 0 M₀, fun x y ↦ ?_⟩
  let r : ℝ := 1 + homNorm x + homNorm y
  have hr1 : 1 ≤ r := by linarith [homNorm_nonneg x, homNorm_nonneg y]
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let A : E →L[ℝ] E := dilationCLM (G := G) r
  let B : E →L[ℝ] E := dilationCLM (G := G) r⁻¹
  let a' : E := B (coords x)
  let Φ : E → E := fun v' ↦ F (a', v')
  have hΦ_cd : ContDiff ℝ ⊤ Φ := hF_cd.comp (contDiff_const.prodMk contDiff_id)
  have hfun : (fun v ↦ F (coords x, v)) = A ∘ (Φ ∘ B) := by
    ext v
    have hAB : ∀ w : E, A (B w) = w := fun w ↦ by
      ext i; change r ^ weights (G := G) i * ((r⁻¹) ^ weights (G := G) i * w i) = w i
      rw [← mul_assoc, ← Real.mul_rpow hr.le (inv_pos.mpr hr).le, mul_inv_cancel₀ hr.ne',
        Real.one_rpow, one_mul]
    simp only [Function.comp_apply, Φ, a', A, B]; rw [← hF_hom hr, hAB, hAB]
  have hnorm1 : ‖iteratedFDeriv ℝ j (A ∘ (Φ ∘ B)) (coords y)‖ ≤
      ‖A‖ * ‖iteratedFDeriv ℝ j (Φ ∘ B) (coords y)‖ :=
    A.norm_iteratedFDeriv_comp_left ((hΦ_cd.comp B.contDiff).contDiffAt) (by simp)
  have hnorm2 : ‖iteratedFDeriv ℝ j (Φ ∘ B) (coords y)‖ ≤
      ‖iteratedFDeriv ℝ j Φ (B (coords y))‖ * ‖B‖ ^ j := by
    rw [B.iteratedFDeriv_comp_right hΦ_cd (coords y) (by simp)]
    simpa [Finset.prod_const, Finset.card_univ] using
      (iteratedFDeriv ℝ j Φ (B (coords y))).norm_compContinuousLinearMap_le (fun _ ↦ B)
  have hΦ_eq : iteratedFDeriv ℝ j Φ (B (coords y)) =
      (iteratedFDeriv ℝ j F (a', B (coords y))).compContinuousLinearMap (fun _ ↦ inr) := by
    let g_add : E × E → E := fun p ↦ F ((a', (0 : E)) + p)
    have hg_cd : ContDiff ℝ ⊤ g_add := hF_cd.comp (contDiff_const.add contDiff_id)
    have hΦ' : Φ = g_add ∘ inr := by ext v'; simp [Φ, g_add, inr]
    rw [hΦ', inr.iteratedFDeriv_comp_right hg_cd (B (coords y)) (by simp)]
    congr 1
    simpa [g_add, inr] using
      iteratedFDeriv_comp_add_left (f := F) j (a', (0 : E)) (inr (B (coords y)))
  have hmem : (a', B (coords y)) ∈ K := by
    refine ⟨⟨dilation r⁻¹ x, ?_, (dilationCLM_coords r⁻¹ x).symm⟩,
      ⟨dilation r⁻¹ y, ?_, (dilationCLM_coords r⁻¹ y).symm⟩⟩
    · change homNorm (dilation r⁻¹ x) ≤ 1
      rw [homNorm_dilation (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
      linarith [homNorm_nonneg y]
    · change homNorm (dilation r⁻¹ y) ≤ 1
      rw [homNorm_dilation (inv_pos.mpr hr).le, inv_mul_le_iff₀ hr, mul_one]
      linarith [homNorm_nonneg x]
  have hM_bound : ‖iteratedFDeriv ℝ j Φ (B (coords y))‖ ≤ max 0 M₀ := by
    rw [hΦ_eq]; exact (hM₀ ⟨(a', B (coords y)), hmem, rfl⟩).trans (le_max_right 0 M₀)
  have hB : ‖B‖ ≤ 1 := (norm_dilationCLM_le_of_le_one (inv_pos.mpr hr)
    (inv_le_one_of_one_le₀ hr1)).trans
    (Real.rpow_le_one (inv_pos.mpr hr).le (inv_le_one_of_one_le₀ hr1) (minWeight_pos (G := G)).le)
  rw [hfun]
  calc ‖iteratedFDeriv ℝ j (A ∘ (Φ ∘ B)) (coords y)‖
    _ ≤ ‖A‖ * (‖iteratedFDeriv ℝ j Φ (B (coords y))‖ * ‖B‖ ^ j) :=
        hnorm1.trans (mul_le_mul_of_nonneg_left hnorm2 (norm_nonneg A))
    _ ≤ r ^ maxWeight G * (max 0 M₀ * 1) :=
        mul_le_mul (norm_dilationCLM_le_of_one_le hr1)
          (mul_le_mul hM_bound (pow_le_one₀ (norm_nonneg B) hB) (by positivity) (le_max_left 0 M₀))
          (by positivity) (by positivity)
    _ = max 0 M₀ * (1 + homNorm x + homNorm y) ^ maxWeight G := by ring

private theorem exists_norm_iteratedFDeriv_mulCoords_right_le [Nontrivial G] (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : G),
      ‖iteratedFDeriv ℝ j (fun v ↦ mulCoords (coords x) v) (coords y)‖ ≤
        M * (1 + homNorm x + homNorm y) ^ maxWeight G :=
  exists_norm_iteratedFDeriv_homog_snd_le j
    (fun p : (Fin (dim G) → ℝ) × (Fin (dim G) → ℝ) ↦ mulCoords (G := G) p.1 p.2)
    contDiff_mulCoords fun hr u v ↦ mulCoords_dilationCLM hr u v

private theorem exists_norm_iteratedFDeriv_mulCoords_left_le [Nontrivial G] (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : G),
      ‖iteratedFDeriv ℝ j (fun v ↦ mulCoords v (coords x)) (coords y)‖ ≤
        M * (1 + homNorm x + homNorm y) ^ maxWeight G :=
  exists_norm_iteratedFDeriv_homog_snd_le j
    (fun p : (Fin (dim G) → ℝ) × (Fin (dim G) → ℝ) ↦ mulCoords (G := G) p.2 p.1)
    (contDiff_mulCoords.comp (contDiff_snd.prodMk contDiff_fst))
    fun hr u v ↦ mulCoords_dilationCLM hr v u

private theorem rpow_one_add_sum_le [Nontrivial G] {R : ℝ} (x y : G) (hy : homNorm y ≤ R) :
    (1 + homNorm x + homNorm y) ^ maxWeight G ≤
      (1 + max 0 R) ^ maxWeight G * (1 + homNorm x) ^ maxWeight G := by
  have hs : 0 ≤ 1 + max 0 R := by linarith [le_max_left 0 R]
  have hx : 0 ≤ 1 + homNorm x := by linarith [homNorm_nonneg x]
  have hsum : 1 + homNorm x + homNorm y ≤ (1 + max 0 R) * (1 + homNorm x) := by
    have : homNorm y ≤ max 0 R := hy.trans (le_max_right 0 R)
    nlinarith [homNorm_nonneg x, le_max_left 0 R]
  rw [← Real.mul_rpow hs hx]
  exact Real.rpow_le_rpow (by linarith [homNorm_nonneg x, homNorm_nonneg y])
    hsum (maxWeight_pos (G := G)).le

/-- Polynomial growth of the coordinate left-multiplication differential
`‖fderiv ℝ (fun v ↦ mulCoords u v) 0‖` in `1 + homNorm (coords.symm u)`. -/
theorem exists_norm_fderiv_mulCoords_right_zero_le [Nontrivial G] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Fin (dim G) → ℝ,
      ‖fderiv ℝ (fun v ↦ mulCoords (G := G) u v) 0‖ ≤
        M * (1 + homNorm ((coords (G := G)).symm u)) ^ maxWeight G := by
  obtain ⟨M, hM, hb⟩ := exists_norm_iteratedFDeriv_mulCoords_right_le (G := G) 1
  refine ⟨M, hM, fun u ↦ ?_⟩
  simpa [norm_iteratedFDeriv_one, coords_one] using hb ((coords (G := G)).symm u) 1

/-- Polynomial growth of the coordinate right-multiplication differential
`‖fderiv ℝ (fun v ↦ mulCoords v u) 0‖` in `1 + homNorm (coords.symm u)`. -/
theorem exists_norm_fderiv_mulCoords_left_zero_le [Nontrivial G] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Fin (dim G) → ℝ,
      ‖fderiv ℝ (fun v ↦ mulCoords (G := G) v u) 0‖ ≤
        M * (1 + homNorm ((coords (G := G)).symm u)) ^ maxWeight G := by
  obtain ⟨M, hM, hb⟩ := exists_norm_iteratedFDeriv_mulCoords_left_le (G := G) 1
  refine ⟨M, hM, fun u ↦ ?_⟩
  simpa [norm_iteratedFDeriv_one, coords_one] using hb ((coords (G := G)).symm u) 1

/-- Uniform polynomial growth of `‖fderiv ℝ (fun v ↦ mulCoords (coords x) v) (coords y)‖` for
`|y| ≤ R`. -/
theorem exists_norm_fderiv_mulCoords_right_le [Nontrivial G] (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : G), homNorm y ≤ R →
      ‖fderiv ℝ (fun v ↦ mulCoords (coords x) v) (coords y)‖ ≤
        M * (1 + homNorm x) ^ maxWeight G := by
  obtain ⟨M₀, hM₀, hb⟩ := exists_norm_iteratedFDeriv_mulCoords_right_le (G := G) 1
  refine ⟨M₀ * (1 + max 0 R) ^ maxWeight G,
    mul_nonneg hM₀ (Real.rpow_nonneg (by linarith [le_max_left 0 R]) _), fun x y hy ↦ ?_⟩
  have h1 : ‖fderiv ℝ (fun v ↦ mulCoords (coords x) v) (coords y)‖ ≤
      M₀ * (1 + homNorm x + homNorm y) ^ maxWeight G := by
    simpa [norm_iteratedFDeriv_one] using hb x y
  exact h1.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_sum_le x y hy) hM₀).trans_eq (by ring))

/-- Uniform polynomial growth of `‖fderiv ℝ (fun v ↦ mulCoords v (coords x)) (coords y)‖` for
`|y| ≤ R`. -/
theorem exists_norm_fderiv_mulCoords_left_le [Nontrivial G] (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : G), homNorm y ≤ R →
      ‖fderiv ℝ (fun v ↦ mulCoords v (coords x)) (coords y)‖ ≤
        M * (1 + homNorm x) ^ maxWeight G := by
  obtain ⟨M₀, hM₀, hb⟩ := exists_norm_iteratedFDeriv_mulCoords_left_le (G := G) 1
  refine ⟨M₀ * (1 + max 0 R) ^ maxWeight G,
    mul_nonneg hM₀ (Real.rpow_nonneg (by linarith [le_max_left 0 R]) _), fun x y hy ↦ ?_⟩
  have h1 : ‖fderiv ℝ (fun v ↦ mulCoords v (coords x)) (coords y)‖ ≤
      M₀ * (1 + homNorm x + homNorm y) ^ maxWeight G := by
    simpa [norm_iteratedFDeriv_one] using hb x y
  exact h1.trans ((mul_le_mul_of_nonneg_left (rpow_one_add_sum_le x y hy) hM₀).trans_eq (by ring))

end DiffOps

/-! ### Smooth Rapid-Decay Functions (`IsSmoothRapidDecay`) -/

section SmoothRapidDecay

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]

/-- A function $f : G \to \mathbb{C}$ on a smooth homogeneous group has **smooth rapid decay**
($f \in \mathcal{S}(G)$) if $f \circ \mathrm{coords}^{-1}$ is $C^\infty$ and every iterated
Fréchet derivative decays faster than every negative power of $1 + |x|$. -/
def IsSmoothRapidDecay (f : G → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (f ∘ (coords (G := G)).symm) ∧
    ∀ (k : ℕ) (L : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : G, ‖iteratedFDeriv ℝ k (f ∘ (coords (G := G)).symm) (coords x)‖ ≤
        C * (1 + homNorm x) ^ (-L)

/-- Definitional unfolding of `HomogeneousGroup.IsSmoothRapidDecay`. -/
theorem isSmoothRapidDecay_def {f : G → ℂ} :
    IsSmoothRapidDecay f =
      (ContDiff ℝ (⊤ : ℕ∞) (f ∘ (coords (G := G)).symm) ∧
        ∀ (k : ℕ) (L : ℝ), ∃ C : ℝ, 0 ≤ C ∧
          ∀ x : G, ‖iteratedFDeriv ℝ k (f ∘ (coords (G := G)).symm) (coords x)‖ ≤
            C * (1 + homNorm x) ^ (-L)) := rfl

/-- Characterization of `HomogeneousGroup.IsSmoothRapidDecay`. -/
theorem isSmoothRapidDecay_iff {f : G → ℂ} :
    IsSmoothRapidDecay f ↔
      ContDiff ℝ (⊤ : ℕ∞) (f ∘ (coords (G := G)).symm) ∧
        ∀ (k : ℕ) (L : ℝ), ∃ C : ℝ, 0 ≤ C ∧
          ∀ x : G, ‖iteratedFDeriv ℝ k (f ∘ (coords (G := G)).symm) (coords x)‖ ≤
            C * (1 + homNorm x) ^ (-L) := Iff.rfl

/-- Every smooth rapid-decay function is continuous on $G$. -/
theorem IsSmoothRapidDecay.continuous {f : G → ℂ} (hf : IsSmoothRapidDecay f) : Continuous f := by
  have hcomp : f = (f ∘ (coords (G := G)).symm) ∘ coords := by ext x; simp
  rw [hcomp]; exact hf.1.continuous.comp coords.continuous

/-- Pointwise rapid decay of a smooth rapid-decay function for every exponent $L \in \mathbb{R}$. -/
theorem IsSmoothRapidDecay.bound_rpow {f : G → ℂ} (hf : IsSmoothRapidDecay f) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖f x‖ ≤ C * (1 + homNorm x) ^ (-L) := by
  obtain ⟨C, hC, hb⟩ := hf.2 0 L
  exact ⟨C, hC, fun x ↦ by simpa [norm_iteratedFDeriv_zero] using hb x⟩

/-- Coordinate first-derivative rapid decay for every exponent $L \in \mathbb{R}$. -/
theorem IsSmoothRapidDecay.bound_fderiv_coords {f : G → ℂ} (hf : IsSmoothRapidDecay f) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G,
      ‖fderiv ℝ (f ∘ (coords (G := G)).symm) (coords x)‖ ≤ C * (1 + homNorm x) ^ (-L) := by
  obtain ⟨C, hC, hb⟩ := hf.2 1 L
  exact ⟨C, hC, fun x ↦ by simpa [norm_iteratedFDeriv_one] using hb x⟩

/-- Every smooth rapid-decay function belongs to $L^p(G, \mu)$ for all $p \in (0, \infty]$. -/
theorem IsSmoothRapidDecay.memLp {f : G → ℂ} (hf : IsSmoothRapidDecay f) (p : ℝ≥0∞)
    (hp : p ≠ 0 := by first | positivity | simp) :
    MemLp f p (haarMeasure G) := by
  have hmeas : AEStronglyMeasurable f (haarMeasure G) := hf.continuous.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero hp]
  by_cases hptop : p = ⊤
  · rw [hptop, eLpNorm_exponent_top hmeas]
    obtain ⟨C, _, hb⟩ := hf.bound_rpow 0
    exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := C)
      (Filter.Eventually.of_forall fun x ↦ by simpa using hb x)) ENNReal.ofReal_lt_top
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hptop hmeas]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hptop
    let L : ℝ := (homDim G + 1) / p.toReal
    obtain ⟨C, hC, hb⟩ := hf.bound_rpow L
    have hpt : ∀ x : G, ‖f x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (C ^ p.toReal) *
          ENNReal.ofReal ((1 + homNorm x) ^ (-(homDim G + 1))) := fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
      calc ‖f x‖ ^ p.toReal
        _ ≤ (C * (1 + homNorm x) ^ (-L)) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (hb x) hp_pos.le
        _ = C ^ p.toReal * ((1 + homNorm x) ^ (-L)) ^ p.toReal :=
            Real.mul_rpow hC (Real.rpow_nonneg h1.le _)
        _ = C ^ p.toReal * (1 + homNorm x) ^ (-(homDim G + 1)) := by
            rw [← Real.rpow_mul h1.le, show -L * p.toReal = -(homDim G + 1) by
              dsimp [L]; field_simp [hp_pos.ne']]
    have hlint : ∫⁻ x : G, ‖f x‖ₑ ^ p.toReal ∂haarMeasure G < ⊤ := by
      have hm : Measurable (fun x : G ↦
          ENNReal.ofReal ((1 + homNorm x) ^ (-(homDim G + 1)))) :=
        (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_homNorm).rpow_const
          fun x ↦ Or.inl (by change 1 + homNorm x ≠ 0; linarith [homNorm_nonneg x]))).measurable
      calc ∫⁻ x : G, ‖f x‖ₑ ^ p.toReal ∂haarMeasure G
        _ ≤ ∫⁻ x : G, ENNReal.ofReal (C ^ p.toReal) *
              ENNReal.ofReal ((1 + homNorm x) ^ (-(homDim G + 1))) ∂haarMeasure G :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (C ^ p.toReal) *
              ∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-(homDim G + 1))) ∂haarMeasure G :=
            lintegral_const_mul _ hm
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lintegral_one_add_homNorm_rpow_lt_top (G := G) (by linarith))
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint.ne

/-- Every smooth rapid-decay function is Haar-integrable on $G$. -/
theorem IsSmoothRapidDecay.integrable {f : G → ℂ} (hf : IsSmoothRapidDecay f) :
    Integrable f (haarMeasure G) :=
  memLp_one_iff_integrable.mp (hf.memLp 1)

/-- Closure of `IsSmoothRapidDecay` under pointwise addition. -/
theorem IsSmoothRapidDecay.add {f g : G → ℂ}
    (hf : IsSmoothRapidDecay f) (hg : IsSmoothRapidDecay g) :
    IsSmoothRapidDecay (fun x ↦ f x + g x) := by
  have hcomp : (fun x ↦ f x + g x) ∘ (coords (G := G)).symm =
      (f ∘ (coords (G := G)).symm) + (g ∘ (coords (G := G)).symm) := rfl
  refine ⟨by rw [hcomp]; exact hf.1.add hg.1, fun k L ↦ ?_⟩
  obtain ⟨Cf, hCf, hbf⟩ := hf.2 k L
  obtain ⟨Cg, hCg, hbg⟩ := hg.2 k L
  refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x ↦ ?_⟩
  rw [hcomp, iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (by simp))
    (hg.1.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (by linarith [hbf x, hbg x])

/-- Closure of `IsSmoothRapidDecay` under complex scalar multiplication. -/
theorem IsSmoothRapidDecay.smul {f : G → ℂ} (c : ℂ) (hf : IsSmoothRapidDecay f) :
    IsSmoothRapidDecay (fun x ↦ c * f x) := by
  let M : ℂ →L[ℝ] ℂ := (LinearMap.mulLeft ℝ c).toContinuousLinearMap
  have hM_norm : ‖M‖ ≤ ‖c‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ by
    change ‖c * z‖ ≤ ‖c‖ * ‖z‖; rw [norm_mul]
  have hcomp : (fun x ↦ c * f x) ∘ (coords (G := G)).symm = M ∘ (f ∘ (coords (G := G)).symm) := rfl
  refine ⟨by rw [hcomp]; exact (M.contDiff.of_le le_top).comp hf.1, fun k L ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 k L
  refine ⟨‖c‖ * C, by positivity, fun x ↦ ?_⟩
  rw [hcomp]
  exact (M.norm_iteratedFDeriv_comp_left hf.1.contDiffAt (by simp)).trans
    ((mul_le_mul hM_norm (hb x) (norm_nonneg _) (norm_nonneg c)).trans_eq (by ring))

/-- Closure of `IsSmoothRapidDecay` under complex conjugation. -/
theorem IsSmoothRapidDecay.conj {f : G → ℂ} (hf : IsSmoothRapidDecay f) :
    IsSmoothRapidDecay (fun x ↦ starRingEnd ℂ (f x)) := by
  have hcomp : (fun x ↦ starRingEnd ℂ (f x)) ∘ (coords (G := G)).symm =
      Complex.conjLIE ∘ (f ∘ (coords (G := G)).symm) := rfl
  refine ⟨by rw [hcomp]
             exact (Complex.conjLIE.toContinuousLinearEquiv.contDiff.of_le le_top).comp hf.1,
    fun k L ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 k L
  exact ⟨C, hC, fun x ↦ by rw [hcomp, Complex.conjLIE.norm_iteratedFDeriv_comp_left]; exact hb x⟩

/-- Closure of `IsSmoothRapidDecay` under positive dilations $x \mapsto f(\delta_r x)$. -/
theorem IsSmoothRapidDecay.comp_dilation {f : G → ℂ} (hf : IsSmoothRapidDecay f)
    {r : ℝ} (hr : 0 < r) : IsSmoothRapidDecay (fun x ↦ f (dilation r x)) := by
  have hcomp : (fun x ↦ f (dilation r x)) ∘ (coords (G := G)).symm =
      (f ∘ (coords (G := G)).symm) ∘ dilationCLM (G := G) r := by
    ext u; simp only [Function.comp_apply, coords_symm_dilationCLM]
  refine ⟨by rw [hcomp]; exact hf.1.comp ((dilationCLM (G := G) r).contDiff.of_le le_top),
    fun k L ↦ ?_⟩
  let L' : ℝ := max 0 L
  obtain ⟨C, hC, hb⟩ := hf.2 k L'
  let m : ℝ := min 1 r
  have hm_pos : 0 < m := lt_min zero_lt_one hr
  refine ⟨C * m ^ (-L') * ‖dilationCLM (G := G) r‖ ^ k, by positivity, fun x ↦ ?_⟩
  rw [hcomp, (dilationCLM (G := G) r).iteratedFDeriv_comp_right hf.1 (coords x) (by simp),
    dilationCLM_coords]
  have hnorm :
      ‖(iteratedFDeriv ℝ k (f ∘ coords.symm) (coords (dilation r x))).compContinuousLinearMap
        (fun _ ↦ dilationCLM (G := G) r)‖ ≤
      ‖iteratedFDeriv ℝ k (f ∘ coords.symm) (coords (dilation r x))‖ *
        ‖dilationCLM (G := G) r‖ ^ k := by
    simpa [Finset.prod_const, Finset.card_univ] using
      (iteratedFDeriv ℝ k (f ∘ coords.symm) (coords (dilation r x))).norm_compContinuousLinearMap_le
        (fun _ ↦ dilationCLM (G := G) r)
  have h1x : 1 ≤ 1 + homNorm x := by linarith [homNorm_nonneg x]
  have hdil_ge : m * (1 + homNorm x) ≤ 1 + homNorm (dilation r x) := by
    rw [homNorm_dilation hr.le]; nlinarith [min_le_left 1 r, min_le_right 1 r, homNorm_nonneg x]
  have hrpow_dil : (1 + homNorm (dilation r x)) ^ (-L') ≤ m ^ (-L') * (1 + homNorm x) ^ (-L) := by
    calc (1 + homNorm (dilation r x)) ^ (-L')
      _ ≤ (m * (1 + homNorm x)) ^ (-L') :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hdil_ge (neg_nonpos.mpr (le_max_left 0 L))
      _ = m ^ (-L') * (1 + homNorm x) ^ (-L') := Real.mul_rpow hm_pos.le (by positivity)
      _ ≤ m ^ (-L') * (1 + homNorm x) ^ (-L) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le h1x (neg_le_neg (le_max_right 0 L))) (by positivity)
  exact hnorm.trans ((mul_le_mul_of_nonneg_right
    ((hb (dilation r x)).trans (mul_le_mul_of_nonneg_left hrpow_dil hC)) (by positivity)).trans_eq
    (by ring))

private theorem rpow_neg_le_of_mul_le {a b A M : ℝ} (ha : 0 < a) (hA : 0 < A) (hM : 0 ≤ M)
    (hle : a ≤ A * b) : b ^ (-M) ≤ A ^ M * a ^ (-M) := by
  have hdiv : a * A⁻¹ ≤ b := by rw [mul_inv_le_iff₀ hA]; linarith
  have hAinv : (A⁻¹) ^ (-M) = A ^ M := by rw [Real.inv_rpow hA.le, Real.rpow_neg hA.le, inv_inv]
  calc b ^ (-M)
    _ ≤ (a * A⁻¹) ^ (-M) := Real.rpow_le_rpow_of_nonpos (by positivity) hdiv (neg_nonpos.mpr hM)
    _ = a ^ (-M) * (A⁻¹) ^ (-M) := Real.mul_rpow ha.le (inv_nonneg.mpr hA.le)
    _ = A ^ M * a ^ (-M) := by rw [hAinv, mul_comm]

private theorem isSmoothRapidDecay_comp_poly_diffeo [Nontrivial G] {f : G → ℂ}
    (hf : IsSmoothRapidDecay f) {φ : G → G}
    (hφ_cd : ContDiff ℝ ⊤ (coords ∘ φ ∘ (coords (G := G)).symm))
    {A : ℝ} (hA : 1 ≤ A) (hnorm : ∀ x : G, 1 + homNorm x ≤ A * (1 + homNorm (φ x)))
    (hderiv : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : G,
      ‖iteratedFDeriv ℝ i (coords ∘ φ ∘ (coords (G := G)).symm) (coords x)‖ ≤
        M * (1 + homNorm x) ^ maxWeight G) :
    IsSmoothRapidDecay (fun x ↦ f (φ x)) := by
  let ψ : (Fin (dim G) → ℝ) → (Fin (dim G) → ℝ) := coords ∘ φ ∘ (coords (G := G)).symm
  have hcomp : (fun x ↦ f (φ x)) ∘ (coords (G := G)).symm =
      (f ∘ (coords (G := G)).symm) ∘ ψ := by ext u; simp [ψ]
  refine ⟨by rw [hcomp]; exact hf.1.comp (hφ_cd.of_le le_top), fun k L ↦ ?_⟩
  let L' : ℝ := max 0 L
  let M_exp : ℝ := L' + (k : ℝ) * maxWeight G
  have hM_exp_nn : 0 ≤ M_exp := add_nonneg (le_max_left 0 L)
    (mul_nonneg (Nat.cast_nonneg k) (maxWeight_pos (G := G)).le)
  choose M_d hM_d_nn hM_d using hderiv
  choose C_f hC_f_nn hC_f using fun i : ℕ ↦ hf.2 i M_exp
  let M : ℝ := max 1 (∑ i ∈ Finset.Iic k, M_d i)
  have hM1 : 1 ≤ M := le_max_left 1 _
  let C₀ : ℝ := (∑ i ∈ Finset.Iic k, C_f i) * A ^ M_exp
  have hC₀_nn : 0 ≤ C₀ :=
    mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC_f_nn i) (Real.rpow_nonneg (by linarith) _)
  have hconst_nn : 0 ≤ (k.factorial : ℝ) * C₀ * M ^ k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀_nn) (pow_nonneg (by linarith) _)
  refine ⟨(k.factorial : ℝ) * C₀ * M ^ k, hconst_nn, fun x ↦ ?_⟩
  have h1x : 1 ≤ 1 + homNorm x := by linarith [homNorm_nonneg x]
  have h1x_pos : 0 < 1 + homNorm x := zero_lt_one.trans_le h1x
  let C_x : ℝ := C₀ * (1 + homNorm x) ^ (-M_exp)
  let D_x : ℝ := M * (1 + homNorm x) ^ maxWeight G
  have hD_ge1 : 1 ≤ D_x := by
    have := Real.one_le_rpow h1x (maxWeight_pos (G := G)).le; nlinarith
  have hC_bound : ∀ i, i ≤ k →
      ‖iteratedFDeriv ℝ i (f ∘ (coords (G := G)).symm) (ψ (coords x))‖ ≤ C_x := fun i hi ↦ by
    have hψx : ψ (coords x) = coords (φ x) := by simp [ψ]
    rw [hψx]
    have hCi : C_f i ≤ ∑ j ∈ Finset.Iic k, C_f j :=
      Finset.single_le_sum (fun j _ ↦ hC_f_nn j) (Finset.mem_Iic.mpr hi)
    have hrpow := rpow_neg_le_of_mul_le h1x_pos (zero_lt_one.trans_le hA) hM_exp_nn (hnorm x)
    exact (hC_f i (φ x)).trans ((mul_le_mul hCi hrpow
      (Real.rpow_nonneg (by linarith [homNorm_nonneg (φ x)]) _)
      (Finset.sum_nonneg fun j _ ↦ hC_f_nn j)).trans_eq (by dsimp [C_x, C₀]; ring))
  have hD_bound : ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDeriv ℝ i ψ (coords x)‖ ≤ D_x ^ i := fun i hi1 hik ↦ by
    have hMi : M_d i ≤ M :=
      (Finset.single_le_sum (fun j _ ↦ hM_d_nn j) (Finset.mem_Iic.mpr hik)).trans (le_max_right 1 _)
    calc ‖iteratedFDeriv ℝ i ψ (coords x)‖
      _ ≤ M_d i * (1 + homNorm x) ^ maxWeight G := hM_d i x
      _ ≤ D_x := mul_le_mul_of_nonneg_right hMi (Real.rpow_nonneg h1x_pos.le _)
      _ = D_x ^ 1 := (pow_one D_x).symm
      _ ≤ D_x ^ i := pow_le_pow_right₀ hD_ge1 hi1
  rw [hcomp]
  have hDk : D_x ^ k = M ^ k * (1 + homNorm x) ^ ((k : ℝ) * maxWeight G) := by
    dsimp [D_x]
    rw [mul_pow, ← Real.rpow_natCast ((1 + homNorm x) ^ maxWeight G) k,
      ← Real.rpow_mul h1x_pos.le, mul_comm (maxWeight G) (k : ℝ)]
  have hexp : (1 + homNorm x) ^ (-M_exp) * (1 + homNorm x) ^ ((k : ℝ) * maxWeight G) ≤
      (1 + homNorm x) ^ (-L) := by
    rw [← Real.rpow_add h1x_pos, show -M_exp + (k : ℝ) * maxWeight G = -L' by dsimp [M_exp]; ring]
    exact Real.rpow_le_rpow_of_exponent_le h1x (neg_le_neg (le_max_right 0 L))
  calc ‖iteratedFDeriv ℝ k ((f ∘ coords.symm) ∘ ψ) (coords x)‖
    _ ≤ (k.factorial : ℝ) * C_x * D_x ^ k :=
        norm_iteratedFDeriv_comp_le hf.1 (hφ_cd.of_le le_top) (by simp) (coords x)
          hC_bound hD_bound
    _ = ((k.factorial : ℝ) * C₀ * M ^ k) *
          ((1 + homNorm x) ^ (-M_exp) * (1 + homNorm x) ^ ((k : ℝ) * maxWeight G)) := by
        rw [hDk]; dsimp [C_x]; ring
    _ ≤ ((k.factorial : ℝ) * C₀ * M ^ k) * (1 + homNorm x) ^ (-L) :=
        mul_le_mul_of_nonneg_left hexp hconst_nn

/-- Closure of `IsSmoothRapidDecay` under left translation $x \mapsto f(g x)$. -/
theorem IsSmoothRapidDecay.translate_left {f : G → ℂ} (hf : IsSmoothRapidDecay f) (g : G) :
    IsSmoothRapidDecay (fun x ↦ f (g * x)) := by
  by_cases hdim : 0 < dim G
  · have : Nontrivial G := dim_pos_iff_nontrivial.mp hdim
    have hψ : (coords (G := G) ∘ (fun x ↦ g * x) ∘ (coords (G := G)).symm) =
        fun u ↦ mulCoords (coords g) u := by ext u; simp [mulCoords_def]
    refine isSmoothRapidDecay_comp_poly_diffeo hf
      (by rw [hψ]; exact contDiff_mulCoords.comp (contDiff_const.prodMk contDiff_id))
      (A := quasiTriangleConst G * (1 + homNorm g))
      (by nlinarith [one_le_quasiTriangleConst (G := G), homNorm_nonneg g])
      (fun x ↦ one_add_homNorm_le_mul_left g x) (fun i ↦ ?_)
    obtain ⟨M₀, hM₀, hb⟩ := exists_norm_iteratedFDeriv_mulCoords_right_le (G := G) i
    refine ⟨M₀ * (1 + max 0 (homNorm g)) ^ maxWeight G,
      mul_nonneg hM₀ (Real.rpow_nonneg (by linarith [le_max_left 0 (homNorm g)]) _), fun x ↦ ?_⟩
    rw [hψ]
    have h1 := rpow_one_add_sum_le (G := G) x g (le_refl (homNorm g))
    rw [show 1 + homNorm x + homNorm g = 1 + homNorm g + homNorm x by ring] at h1
    exact (hb g x).trans ((mul_le_mul_of_nonneg_left h1 hM₀).trans_eq (by ring))
  · have heq : (fun x : G ↦ f (g * x)) = f := by
      ext x; rw [show g = 1 from coords.injective (by ext i; exact absurd i.isLt (by omega)),
        one_mul]
    rwa [heq]

/-- Closure of `IsSmoothRapidDecay` under right translation $x \mapsto f(x g)$. -/
theorem IsSmoothRapidDecay.translate_right {f : G → ℂ} (hf : IsSmoothRapidDecay f) (g : G) :
    IsSmoothRapidDecay (fun x ↦ f (x * g)) := by
  by_cases hdim : 0 < dim G
  · have : Nontrivial G := dim_pos_iff_nontrivial.mp hdim
    have hψ : (coords (G := G) ∘ (fun x ↦ x * g) ∘ (coords (G := G)).symm) =
        fun u ↦ mulCoords u (coords g) := by ext u; simp [mulCoords_def]
    refine isSmoothRapidDecay_comp_poly_diffeo hf
      (by rw [hψ]; exact contDiff_mulCoords.comp (contDiff_id.prodMk contDiff_const))
      (A := quasiTriangleConst G * (1 + homNorm g))
      (by nlinarith [one_le_quasiTriangleConst (G := G), homNorm_nonneg g])
      (fun x ↦ one_add_homNorm_le_mul_right x g) (fun i ↦ ?_)
    obtain ⟨M₀, hM₀, hb⟩ := exists_norm_iteratedFDeriv_mulCoords_left_le (G := G) i
    refine ⟨M₀ * (1 + max 0 (homNorm g)) ^ maxWeight G,
      mul_nonneg hM₀ (Real.rpow_nonneg (by linarith [le_max_left 0 (homNorm g)]) _), fun x ↦ ?_⟩
    rw [hψ]
    have h1 := rpow_one_add_sum_le (G := G) x g (le_refl (homNorm g))
    rw [show 1 + homNorm x + homNorm g = 1 + homNorm g + homNorm x by ring] at h1
    exact (hb g x).trans ((mul_le_mul_of_nonneg_left h1 hM₀).trans_eq (by ring))
  · have heq : (fun x : G ↦ f (x * g)) = f := by
      ext x; rw [show g = 1 from coords.injective (by ext i; exact absurd i.isLt (by omega)),
        mul_one]
    rwa [heq]

private theorem bound_diffOp_of_fderiv [Nontrivial G] {f : G → ℂ} (hf : IsSmoothRapidDecay f)
    (i : Fin (dim G)) {D : G → ℂ} {L M : ℝ} (hM : 0 ≤ M)
    {A : G → (Fin (dim G) → ℝ) →L[ℝ] (Fin (dim G) → ℝ)}
    (hD : ∀ x : G, D x = fderiv ℝ (f ∘ (coords (G := G)).symm) (coords x) (A x (Pi.single i 1)))
    (hA : ∀ x : G, ‖A x‖ ≤ M * (1 + homNorm x) ^ maxWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖D x‖ ≤ C * (1 + homNorm x) ^ (-L) := by
  obtain ⟨Cf, hCf, hbf⟩ := hf.bound_fderiv_coords (L + maxWeight G)
  refine ⟨Cf * M, mul_nonneg hCf hM, fun x ↦ ?_⟩
  have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
  have hsingle : ‖(Pi.single i (1 : ℝ) : Fin (dim G) → ℝ)‖ ≤ 1 := by rw [Pi.norm_single]; simp
  have hAx : ‖A x (Pi.single i 1)‖ ≤ M * (1 + homNorm x) ^ maxWeight G := by
    have h1 := ContinuousLinearMap.le_opNorm (A x) (Pi.single i 1)
    have h2 := mul_le_mul (hA x) hsingle (norm_nonneg _)
      (mul_nonneg hM (Real.rpow_nonneg h1x_pos.le _))
    simpa using h1.trans h2
  rw [hD x]
  calc ‖fderiv ℝ (f ∘ coords.symm) (coords x) (A x (Pi.single i 1))‖
    _ ≤ ‖fderiv ℝ (f ∘ coords.symm) (coords x)‖ * ‖A x (Pi.single i 1)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Cf * (1 + homNorm x) ^ (-(L + maxWeight G))) * (M * (1 + homNorm x) ^ maxWeight G) :=
        mul_le_mul (hbf x) hAx (norm_nonneg _) (mul_nonneg hCf (Real.rpow_nonneg h1x_pos.le _))
    _ = (Cf * M) * ((1 + homNorm x) ^ (-(L + maxWeight G)) * (1 + homNorm x) ^ maxWeight G) := by
        ring
    _ = (Cf * M) * (1 + homNorm x) ^ (-L) := by rw [← Real.rpow_add h1x_pos]; congr 2; ring

/-- Rapid decay of every left-invariant directional derivative `leftDiffOp i f` of a smooth
rapid-decay function. -/
theorem IsSmoothRapidDecay.bound_leftDiffOp {f : G → ℂ} (hf : IsSmoothRapidDecay f)
    (i : Fin (dim G)) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖leftDiffOp i f x‖ ≤ C * (1 + homNorm x) ^ (-L) := by
  have : Nontrivial G := dim_pos_iff_nontrivial.mp (Nat.zero_le i.val |>.trans_lt i.isLt)
  obtain ⟨M, hM, hmul⟩ := exists_norm_fderiv_mulCoords_right_zero_le (G := G)
  exact bound_diffOp_of_fderiv hf i hM
    (fun x ↦ leftDiffOp_eq_fderiv_coords i (hf.1.differentiable (by simp) (coords x)))
    (fun x ↦ by simpa using hmul (coords x))

/-- Rapid decay of every right-invariant directional derivative `rightDiffOp i f` of a smooth
rapid-decay function. -/
theorem IsSmoothRapidDecay.bound_rightDiffOp {f : G → ℂ} (hf : IsSmoothRapidDecay f)
    (i : Fin (dim G)) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : G, ‖rightDiffOp i f x‖ ≤ C * (1 + homNorm x) ^ (-L) := by
  have : Nontrivial G := dim_pos_iff_nontrivial.mp (Nat.zero_le i.val |>.trans_lt i.isLt)
  obtain ⟨M, hM, hmul⟩ := exists_norm_fderiv_mulCoords_left_zero_le (G := G)
  exact bound_diffOp_of_fderiv hf i hM
    (fun x ↦ rightDiffOp_eq_fderiv_coords i (hf.1.differentiable (by simp) (coords x)))
    (fun x ↦ by simpa using hmul (coords x))

end SmoothRapidDecay

/-! ### Global Conjugation Hölder Bound -/

section ConjugationHolder

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]

/-- Existence of a uniform conjugation Hölder constant $C > 0$ on a nontrivial smooth homogeneous
group: $|u^{-1} v u| \le C (1 + |u|)^{1 - \alpha} |v|^\alpha$ whenever $|v| \le 1 + |u|$. -/
theorem exists_conjHolderConst [Nontrivial G] :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : G, homNorm v ≤ 1 + homNorm u →
      homNorm (u⁻¹ * v * u) ≤
        C * (1 + homNorm u) ^ (1 - holderExp G) * (homNorm v) ^ holderExp G := by
  let E := Fin (dim G) → ℝ
  let conjCoords : E × E → E := fun p ↦ mulCoords (mulCoords (invCoords p.1) p.2) p.1
  have hconj_cd : ContDiff ℝ ⊤ conjCoords :=
    contDiff_mulCoords.comp
      ((contDiff_mulCoords.comp ((contDiff_invCoords.comp contDiff_fst).prodMk contDiff_snd)).prodMk
        contDiff_fst)
  have hconj_eq : ∀ x y : G, conjCoords (coords x, coords y) = coords (x⁻¹ * y * x) := fun x y ↦ by
    simp [conjCoords]
  have hconj_zero : ∀ u : E, conjCoords (u, 0) = 0 := fun u ↦ by
    simpa [coords_one] using hconj_eq ((coords (G := G)).symm u) 1
  let R₀ : ℝ := (2 : ℝ) ^ maxWeight G
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos zero_lt_two _
  let B : Set E := Metric.closedBall 0 R₀
  let inr : E →L[ℝ] E × E := ContinuousLinearMap.inr ℝ E E
  have hfderiv_cont : Continuous (fun p : E × E ↦ ‖(fderiv ℝ conjCoords p).comp inr‖) :=
    (((ContinuousLinearMap.compL ℝ E (E × E) E).flip inr).continuous.comp
      (hconj_cd.continuous_fderiv (by simp))).norm
  obtain ⟨M₀, hM₀⟩ :=
    ((isCompact_closedBall (0 : E) R₀).prod (isCompact_closedBall (0 : E) R₀)).bddAbove_image
      hfderiv_cont.continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left 0 M₀
  have hlip : ∀ u ∈ B, ∀ v ∈ B, ‖conjCoords (u, v)‖ ≤ M * ‖v‖ := fun u hu v hv ↦ by
    have hslice : ∀ w : E,
        fderiv ℝ (fun z : E ↦ conjCoords (u, z)) w = (fderiv ℝ conjCoords (u, w)).comp inr := by
      intro w
      have haff : HasFDerivAt (fun z : E ↦ (u, (0 : E)) + inr z) inr w := by
        have h := (hasFDerivAt_const (u, (0 : E)) w).add inr.hasFDerivAt
        rwa [zero_add] at h
      have h1 : HasFDerivAt conjCoords (fderiv ℝ conjCoords (u, w)) ((u, (0 : E)) + inr w) := by
        simpa [inr] using (hconj_cd.differentiable (by simp) (u, w)).hasFDerivAt
      have hcomp : (fun z : E ↦ conjCoords (u, z)) =
          conjCoords ∘ (fun z : E ↦ (u, (0 : E)) + inr z) := by ext z; simp [inr]
      rw [hcomp]; exact (h1.comp w haff).fderiv
    have hmv := (convex_closedBall (0 : E) R₀).norm_image_sub_le_of_norm_fderiv_le
      (f := fun z : E ↦ conjCoords (u, z)) (C := M)
      (fun w _ ↦ (hconj_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w)
      (fun w hw ↦ by rw [hslice w]; exact (hM₀ ⟨(u, w), ⟨hu, hw⟩, rfl⟩).trans (le_max_right 0 M₀))
      (Metric.mem_closedBall_self hR₀_pos.le) hv
    simpa [hconj_zero u] using hmv
  obtain ⟨C₁, hC₁_nn, hnorm_coords⟩ := homNorm_le_of_norm_coords_le (G := G) (M * R₀)
  let C₂ : ℝ := C₁ * (M * R₀) ^ (maxWeight G)⁻¹
  let C : ℝ := max 1 C₂
  have hunit : ∀ x y : G, homNorm x ≤ 1 → homNorm y ≤ 1 →
      homNorm (x⁻¹ * y * x) ≤ C * (homNorm y) ^ holderExp G := fun x y hx hy ↦ by
    have hmemB : ∀ z : G, homNorm z ≤ 1 → coords z ∈ B := fun z hz ↦ by
      have h1 := norm_coords_le_of_homNorm_le_one hz
      have h2 := Real.rpow_le_one (homNorm_nonneg z) hz (minWeight_pos (G := G)).le
      have h3 : ‖coords z‖ ≤ R₀ := by dsimp [R₀]; nlinarith
      simpa [B, Metric.mem_closedBall, dist_zero_right] using h3
    have hcy : ‖coords (x⁻¹ * y * x)‖ ≤ M * R₀ * (homNorm y) ^ minWeight G := by
      rw [← hconj_eq x y]
      exact (hlip (coords x) (hmemB x hx) (coords y) (hmemB y hy)).trans
        ((mul_le_mul_of_nonneg_left (norm_coords_le_of_homNorm_le_one hy) hM_nn).trans_eq (by ring))
    have hcy_MR : ‖coords (x⁻¹ * y * x)‖ ≤ M * R₀ := by
      have := Real.rpow_le_one (homNorm_nonneg y) hy (minWeight_pos (G := G)).le
      nlinarith [mul_nonneg hM_nn hR₀_pos.le]
    have hrpow_cy := Real.rpow_le_rpow (norm_nonneg _) hcy (inv_pos.mpr (maxWeight_pos (G := G))).le
    calc homNorm (x⁻¹ * y * x)
      _ ≤ C₁ * ‖coords (x⁻¹ * y * x)‖ ^ (maxWeight G)⁻¹ := hnorm_coords (x⁻¹ * y * x) hcy_MR
      _ ≤ C₁ * (M * R₀ * (homNorm y) ^ minWeight G) ^ (maxWeight G)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow_cy hC₁_nn
      _ = C₂ * (homNorm y) ^ holderExp G := by
          rw [Real.mul_rpow (mul_nonneg hM_nn hR₀_pos.le) (Real.rpow_nonneg (homNorm_nonneg y) _),
            ← Real.rpow_mul (homNorm_nonneg y), ← div_eq_mul_inv, ← holderExp_def]; dsimp [C₂]; ring
      _ ≤ C * (homNorm y) ^ holderExp G :=
          mul_le_mul_of_nonneg_right (le_max_right 1 C₂) (Real.rpow_nonneg (homNorm_nonneg y) _)
  refine ⟨C, zero_lt_one.trans_le (le_max_left 1 C₂), fun u v hv ↦ ?_⟩
  let s : ℝ := 1 + homNorm u
  have hs_pos : 0 < s := by linarith [homNorm_nonneg u]
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hu1 : homNorm (dilation s⁻¹ u) ≤ 1 := by
    rw [homNorm_dilation hs_inv.le, inv_mul_le_iff₀ hs_pos, mul_one]; linarith
  have hv1 : homNorm (dilation s⁻¹ v) ≤ 1 := by
    rw [homNorm_dilation hs_inv.le, inv_mul_le_iff₀ hs_pos, mul_one]; exact hv
  have hconj_scale : u⁻¹ * v * u =
      dilation s ((dilation s⁻¹ u)⁻¹ * dilation s⁻¹ v * dilation s⁻¹ u) := by
    rw [← dilation_inv hs_inv, ← dilation_mul hs_inv, ← dilation_mul hs_inv,
      dilation_dilation_inv hs_pos]
  have hs_exp : s * (s⁻¹) ^ holderExp G = s ^ (1 - holderExp G) := by
    rw [Real.inv_rpow hs_pos.le, ← Real.rpow_neg hs_pos.le,
      show s * s ^ (-holderExp G) = s ^ (1 : ℝ) * s ^ (-holderExp G) by rw [Real.rpow_one],
      ← Real.rpow_add hs_pos, ← sub_eq_add_neg]
  rw [hconj_scale, homNorm_dilation hs_pos.le]
  calc s * homNorm ((dilation s⁻¹ u)⁻¹ * dilation s⁻¹ v * dilation s⁻¹ u)
    _ ≤ s * (C * (homNorm (dilation s⁻¹ v)) ^ holderExp G) :=
        mul_le_mul_of_nonneg_left (hunit (dilation s⁻¹ u) (dilation s⁻¹ v) hu1 hv1) hs_pos.le
    _ = C * (s * (s⁻¹) ^ holderExp G) * (homNorm v) ^ holderExp G := by
        rw [homNorm_dilation hs_inv.le, Real.mul_rpow hs_inv.le (homNorm_nonneg v)]; ring
    _ = C * s ^ (1 - holderExp G) * (homNorm v) ^ holderExp G := by rw [hs_exp]

variable (G) in
/-- Chosen uniform conjugation Hölder constant $C > 0$ on a nontrivial smooth homogeneous group. -/
noncomputable def conjHolderConst [Nontrivial G] : ℝ :=
  (exists_conjHolderConst (G := G)).choose

/-- Positivity of `conjHolderConst G`. -/
theorem conjHolderConst_pos [Nontrivial G] : 0 < conjHolderConst G :=
  (exists_conjHolderConst (G := G)).choose_spec.1

/-- **Global conjugation Hölder bound**: on any nontrivial smooth homogeneous group,
$|u^{-1} v u| \le C (1 + |u|)^{1 - \alpha} |v|^\alpha$ whenever $|v| \le 1 + |u|$. -/
theorem homNorm_conj_le [Nontrivial G] {u v : G} (hv : homNorm v ≤ 1 + homNorm u) :
    homNorm (u⁻¹ * v * u) ≤
      conjHolderConst G * (1 + homNorm u) ^ (1 - holderExp G) * (homNorm v) ^ holderExp G :=
  (exists_conjHolderConst (G := G)).choose_spec.2 u v hv

end ConjugationHolder

/-- **Abelian sharpening**: on any commutative homogeneous group, conjugation preserves `homNorm`
exactly. -/
theorem homNorm_conj_eq_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (u v : G) :
    homNorm (u⁻¹ * v * u) = homNorm v := by
  rw [mul_comm u⁻¹ v, mul_assoc, inv_mul_cancel, mul_one]

/-! ### Global $L^1$ Left- and Right-Translation Moduli of Continuity -/

section L1Modulus

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G] [Nontrivial G]

private theorem exists_lintegral_sub_homog_mul_le {f : G → ℂ} (hf : IsSmoothRapidDecay f)
    {T : G → G → G} (hT_one : ∀ w, T 1 w = w)
    (hT_inv : ∀ γ : G, ∫⁻ w : G, ‖f (T γ w)‖ₑ ∂haarMeasure G = ∫⁻ w : G, ‖f w‖ₑ ∂haarMeasure G)
    (hT_cd : ContDiff ℝ ⊤ (fun p : (Fin (dim G) → ℝ) × (Fin (dim G) → ℝ) ↦
      coords (T ((coords (G := G)).symm p.1) ((coords (G := G)).symm p.2))))
    (hT_tri : ∀ γ w : G,
      1 + homNorm w ≤ quasiTriangleConst G * (1 + homNorm γ) * (1 + homNorm (T γ w)))
    (hT_fderiv : ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : G, homNorm y ≤ R →
      ‖fderiv ℝ (fun u ↦ coords (T ((coords (G := G)).symm u) x)) (coords y)‖ ≤
        M * (1 + homNorm x) ^ maxWeight G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : G,
      ∫⁻ w : G, ‖f (T γ w) - f w‖ₑ ∂haarMeasure G ≤
        ENNReal.ofReal (C * min 1 ((homNorm γ) ^ minWeight G)) := by
  let R₀ : ℝ := (2 : ℝ) ^ maxWeight G
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos zero_lt_two _
  obtain ⟨R₁₀, hR₁₀⟩ := (isCompact_closedBall (0 : Fin (dim G) → ℝ) R₀).bddAbove_image
    (continuous_homNorm.comp coords.symm.continuous).continuousOn
  let R₁ : ℝ := max 1 R₁₀
  have hR₁_ge1 : 1 ≤ R₁ := le_max_left 1 R₁₀
  let L : ℝ := homDim G + maxWeight G + 1
  have hL_pos : 0 < L := by linarith [homDim_nonneg (G := G), maxWeight_pos (G := G)]
  obtain ⟨C_f, hC_f, hbf⟩ := hf.bound_fderiv_coords L
  obtain ⟨C_mul, hC_mul, hbmul⟩ := hT_fderiv R₁
  let K : ℝ := quasiTriangleConst G
  have hK : 1 ≤ K := one_le_quasiTriangleConst (G := G)
  let C₁ : ℝ := C_f * (K * (1 + R₁)) ^ L * C_mul * R₀
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hpt : ∀ γ : G, homNorm γ ≤ 1 → ∀ w : G,
      ‖f (T γ w) - f w‖ ≤ C₁ * (homNorm γ) ^ minWeight G * (1 + homNorm w) ^ (-(homDim G + 1)) := by
    intro γ hγ w
    let M_w : (Fin (dim G) → ℝ) → (Fin (dim G) → ℝ) :=
      fun u ↦ coords (T ((coords (G := G)).symm u) w)
    have hMw_cd : ContDiff ℝ ⊤ M_w := by
      have h := hT_cd.comp (contDiff_id.prodMk (contDiff_const (c := coords w)))
      simpa only [Function.comp_def, id_eq, Homeomorph.symm_apply_apply] using h
    let g : ℝ → ℂ := fun t ↦ (f ∘ (coords (G := G)).symm) (M_w (t • coords γ))
    have hg0 : g 0 = f w := by simp [g, M_w, hT_one]
    have hg1 : g 1 = f (T γ w) := by simp [g, M_w]
    have hγ_norm : ‖coords γ‖ ≤ R₀ * (homNorm γ) ^ minWeight G :=
      norm_coords_le_of_homNorm_le_one hγ
    have hγ_R₀ : ‖coords γ‖ ≤ R₀ := by
      have := Real.rpow_le_one (homNorm_nonneg γ) hγ (minWeight_pos (G := G)).le; nlinarith
    have hg_fderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ g t‖ ≤ C₁ * (homNorm γ) ^ minWeight G * (1 + homNorm w) ^ (-(homDim G + 1)) := by
      intro t ht
      let γ_t : G := (coords (G := G)).symm (t • coords γ)
      have hγt_R₁ : homNorm γ_t ≤ R₁ := by
        have htn : ‖t • coords γ‖ ≤ R₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hγ_R₀)
        exact (hR₁₀ ⟨t • coords γ, by simpa [Metric.mem_closedBall, dist_zero_right] using htn,
          rfl⟩).trans (le_max_right 1 R₁₀)
      have hcomp_fd : fderiv ℝ g t =
          ((fderiv ℝ (f ∘ (coords (G := G)).symm) (coords (T γ_t w))).comp
            (fderiv ℝ M_w (t • coords γ))).comp
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (coords γ)) := by
        have hline := (hasFDerivAt_id (𝕜 := ℝ) t).smul_const (coords γ)
        have hmul := (hMw_cd.differentiable (by simp) (t • coords γ)).hasFDerivAt
        have hf_at : HasFDerivAt (f ∘ (coords (G := G)).symm)
            (fderiv ℝ (f ∘ (coords (G := G)).symm) (coords (T γ_t w))) (M_w (t • coords γ)) := by
          simpa [M_w, γ_t] using (hf.1.differentiable (by simp) (coords (T γ_t w))).hasFDerivAt
        exact (hf_at.comp t (hmul.comp t hline)).fderiv
      have hsmul_norm : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight (coords γ)‖ ≤ ‖coords γ‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun s ↦ by
          simp [norm_smul, mul_comm]
      have h1w_pos : 0 < 1 + homNorm w := by linarith [homNorm_nonneg w]
      have h1w_le : 1 + homNorm w ≤ (K * (1 + R₁)) * (1 + homNorm (T γ_t w)) :=
        (hT_tri γ_t w).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          (by linarith [homNorm_nonneg (T γ_t w)]))
      have hfac1 : ‖fderiv ℝ (f ∘ (coords (G := G)).symm) (coords (T γ_t w))‖ ≤
          C_f * (K * (1 + R₁)) ^ L * (1 + homNorm w) ^ (-L) :=
        (hbf (T γ_t w)).trans ((mul_le_mul_of_nonneg_left
          (rpow_neg_le_of_mul_le h1w_pos (by positivity) hL_pos.le h1w_le) hC_f).trans_eq (by ring))
      have hfac2 : ‖fderiv ℝ M_w (t • coords γ)‖ ≤ C_mul * (1 + homNorm w) ^ maxWeight G := by
        simpa [M_w, γ_t] using hbmul w γ_t hγt_R₁
      rw [hcomp_fd]
      calc ‖((fderiv ℝ (f ∘ coords.symm) (coords (T γ_t w))).comp
              (fderiv ℝ M_w (t • coords γ))).comp
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (coords γ))‖
        _ ≤ (‖fderiv ℝ (f ∘ coords.symm) (coords (T γ_t w))‖ *
              ‖fderiv ℝ M_w (t • coords γ)‖) * ‖coords γ‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hsmul_norm (norm_nonneg _)
                (by positivity))
        _ ≤ ((C_f * (K * (1 + R₁)) ^ L * (1 + homNorm w) ^ (-L)) *
              (C_mul * (1 + homNorm w) ^ maxWeight G)) * (R₀ * (homNorm γ) ^ minWeight G) :=
            mul_le_mul (mul_le_mul hfac1 hfac2 (norm_nonneg _) (by positivity)) hγ_norm
              (norm_nonneg _) (by positivity)
        _ = C₁ * (homNorm γ) ^ minWeight G *
              ((1 + homNorm w) ^ (-L) * (1 + homNorm w) ^ maxWeight G) := by dsimp [C₁]; ring
        _ = C₁ * (homNorm γ) ^ minWeight G * (1 + homNorm w) ^ (-(homDim G + 1)) := by
            rw [← Real.rpow_add h1w_pos]; congr 2; dsimp [L]; ring
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      hf.1.comp ((hMw_cd.comp (contDiff_id.smul contDiff_const)).of_le le_top)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (f := g)
      (fun t _ ↦ hg_cd.differentiable (by simp) t) hg_fderiv (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    rw [hg1, hg0] at hmv; simpa using hmv
  let I : ℝ≥0∞ := ∫⁻ w : G, ENNReal.ofReal ((1 + homNorm w) ^ (-(homDim G + 1))) ∂haarMeasure G
  have hI_lt : I < ⊤ := lintegral_one_add_homNorm_rpow_lt_top (G := G) (by linarith)
  let J : ℝ≥0∞ := ∫⁻ w : G, ‖f w‖ₑ ∂haarMeasure G
  have hJ_lt : J < ⊤ := hf.integrable.2
  let C : ℝ := max (C₁ * I.toReal) (2 * J.toReal)
  refine ⟨C, le_trans (mul_nonneg hC₁_nn ENNReal.toReal_nonneg) (le_max_left _ _), fun γ ↦ ?_⟩
  by_cases hγ : homNorm γ ≤ 1
  · have hpow_nn : 0 ≤ (homNorm γ) ^ minWeight G := Real.rpow_nonneg (homNorm_nonneg γ) _
    rw [min_eq_right (Real.rpow_le_one (homNorm_nonneg γ) hγ (minWeight_pos (G := G)).le)]
    have hmeas : Measurable (fun w : G ↦ ENNReal.ofReal ((1 + homNorm w) ^ (-(homDim G + 1)))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_const.add continuous_homNorm).rpow_const
        fun w ↦ Or.inl (by change 1 + homNorm w ≠ 0; linarith [homNorm_nonneg w]))).measurable
    calc ∫⁻ w : G, ‖f (T γ w) - f w‖ₑ ∂haarMeasure G
      _ ≤ ∫⁻ w : G, ENNReal.ofReal (C₁ * (homNorm γ) ^ minWeight G) *
            ENNReal.ofReal ((1 + homNorm w) ^ (-(homDim G + 1))) ∂haarMeasure G :=
          lintegral_mono fun w ↦ by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hC₁_nn hpow_nn)]
            exact ENNReal.ofReal_le_ofReal (hpt γ hγ w)
      _ = ENNReal.ofReal (C₁ * (homNorm γ) ^ minWeight G) * I := lintegral_const_mul _ hmeas
      _ = ENNReal.ofReal (C₁ * I.toReal * (homNorm γ) ^ minWeight G) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hI_lt.ne]
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₁_nn hpow_nn)]; congr 1; ring
      _ ≤ ENNReal.ofReal (C * (homNorm γ) ^ minWeight G) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn)
  · push Not at hγ
    rw [min_eq_left (Real.one_le_rpow hγ.le (minWeight_pos (G := G)).le), mul_one]
    calc ∫⁻ w : G, ‖f (T γ w) - f w‖ₑ ∂haarMeasure G
      _ ≤ ∫⁻ w : G, (‖f (T γ w)‖ₑ + ‖f w‖ₑ) ∂haarMeasure G := lintegral_mono fun w ↦ by
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      _ = (∫⁻ w : G, ‖f (T γ w)‖ₑ ∂haarMeasure G) + J :=
          lintegral_add_right _ hf.continuous.eNorm.measurable
      _ = J + J := by rw [hT_inv γ]
      _ = ENNReal.ofReal (2 * J.toReal) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hJ_lt.ne]
          rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, two_mul]
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Global $L^1$ left-translation modulus of continuity** for smooth rapid-decay functions:
$\int_G |f(\gamma w) - f(w)|\,d\mu(w) \le C \min(1, |\gamma|^{d_{\min}})$ for all $\gamma \in G$. -/
theorem exists_lintegral_sub_left_mul_le {f : G → ℂ} (hf : IsSmoothRapidDecay f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : G,
      ∫⁻ w : G, ‖f (γ * w) - f w‖ₑ ∂haarMeasure G ≤
        ENNReal.ofReal (C * min 1 ((homNorm γ) ^ minWeight G)) :=
  exists_lintegral_sub_homog_mul_le hf (fun w ↦ one_mul w)
    (fun γ ↦ lintegral_mul_left_eq_self (fun w ↦ ‖f w‖ₑ) γ) contDiff_mulCoords
    (fun γ w ↦ one_add_homNorm_le_mul_left γ w)
    (fun R ↦ by
      obtain ⟨M, hM, hb⟩ := exists_norm_fderiv_mulCoords_left_le (G := G) R
      exact ⟨M, hM, fun x y hy ↦ by simpa [mulCoords_def] using hb x y hy⟩)

/-- **Global $L^1$ right-translation modulus of continuity** for smooth rapid-decay functions:
$\int_G |f(w \gamma) - f(w)|\,d\mu(w) \le C \min(1, |\gamma|^{d_{\min}})$ for all $\gamma \in G$. -/
theorem exists_lintegral_sub_right_mul_le {f : G → ℂ} (hf : IsSmoothRapidDecay f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : G,
      ∫⁻ w : G, ‖f (w * γ) - f w‖ₑ ∂haarMeasure G ≤
        ENNReal.ofReal (C * min 1 ((homNorm γ) ^ minWeight G)) :=
  exists_lintegral_sub_homog_mul_le hf (fun w ↦ mul_one w)
    (fun γ ↦ lintegral_mul_right_eq_self (fun w ↦ ‖f w‖ₑ) γ)
    (contDiff_mulCoords.comp (contDiff_snd.prodMk contDiff_fst))
    (fun γ w ↦ one_add_homNorm_le_mul_right w γ)
    (fun R ↦ by
      obtain ⟨M, hM, hb⟩ := exists_norm_fderiv_mulCoords_right_le (G := G) R
      exact ⟨M, hM, fun x y hy ↦ by simpa [mulCoords_def] using hb x y hy⟩)

end L1Modulus

/-! ### Compactly Supported Inclusion and Concrete `[Nontrivial]` Witnesses -/

section Witnesses

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G]

/-- Every compactly supported smooth function $f \in C_c^\infty(G)$ has smooth rapid decay. -/
theorem isSmoothRapidDecay_of_contDiff_hasCompactSupport {f : G → ℂ}
    (hcd : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (coords (G := G)).symm))
    (hsupp : HasCompactSupport (f ∘ (coords (G := G)).symm)) :
    IsSmoothRapidDecay f := by
  refine ⟨hcd, fun k L ↦ ?_⟩
  let F : (Fin (dim G) → ℝ) → ℂ := f ∘ (coords (G := G)).symm
  let K : Set (Fin (dim G) → ℝ) := tsupport F
  have hcont : Continuous (fun u : Fin (dim G) → ℝ ↦
      ‖iteratedFDeriv ℝ k F u‖ * (1 + homNorm ((coords (G := G)).symm u)) ^ L) :=
    ((hcd.continuous_iteratedFDeriv (by simp)).norm).mul
      ((continuous_const.add (continuous_homNorm.comp coords.symm.continuous)).rpow_const
        fun u ↦ Or.inl (by change 1 + homNorm ((coords (G := G)).symm u) ≠ 0
                           linarith [homNorm_nonneg ((coords (G := G)).symm u)]))
  obtain ⟨M₀, hM₀⟩ := hsupp.bddAbove_image hcont.continuousOn
  refine ⟨max 0 M₀, le_max_left 0 M₀, fun x ↦ ?_⟩
  have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
  by_cases hx : coords x ∈ K
  · have hbound : ‖iteratedFDeriv ℝ k F (coords x)‖ * (1 + homNorm x) ^ L ≤ max 0 M₀ := by
      have h := hM₀ ⟨coords x, hx, rfl⟩; simp only [Homeomorph.symm_apply_apply] at h
      exact h.trans (le_max_right 0 M₀)
    calc ‖iteratedFDeriv ℝ k F (coords x)‖
      _ = (‖iteratedFDeriv ℝ k F (coords x)‖ * (1 + homNorm x) ^ L) * (1 + homNorm x) ^ (-L) := by
          rw [mul_assoc, ← Real.rpow_add h1x_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ max 0 M₀ * (1 + homNorm x) ^ (-L) :=
          mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg h1x_pos.le _)
  · have hnhds : Kᶜ ∈ 𝓝 (coords x) := (isClosed_tsupport F).isOpen_compl.mem_nhds hx
    have hev : F =ᶠ[𝓝 (coords x)] (0 : (Fin (dim G) → ℝ) → ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Kᶜ, hnhds,
        fun u hu ↦ image_eq_zero_of_notMem_tsupport hu⟩
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (le_max_left 0 M₀) (Real.rpow_nonneg h1x_pos.le _)

/-- Every smooth homogeneous group admits a nonzero smooth rapid-decay bump function taking the
value $1$ at the identity. -/
theorem exists_isSmoothRapidDecay_ne_zero :
    ∃ f : G → ℂ, IsSmoothRapidDecay f ∧ f 1 ≠ 0 := by
  let φ : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := one_lt_two }
  let g : (Fin (dim G) → ℝ) → ℝ := fun u ↦ ∏ i : Fin (dim G), φ (u i)
  let f : G → ℂ := fun x ↦ ((g (coords x) : ℝ) : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hprod : ∀ s : Finset (Fin (dim G)),
        ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (dim G) → ℝ ↦ ∏ i ∈ s, φ (u i)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (φ.contDiff.comp ((contDiff_apply ℝ (fun _ : Fin (dim G) ↦ ℝ) a).of_le le_top)).mul
            ih
    exact hprod Finset.univ
  have hf_comp : f ∘ (coords (G := G)).symm = fun u ↦ ((g u : ℝ) : ℂ) := by ext u; simp [f]
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (coords (G := G)).symm) := by
    rw [hf_comp]; exact (Complex.ofRealCLM.contDiff.of_le le_top).comp hg_cd
  have hsupp_g : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ : Fin (dim G) ↦ isCompact_closedBall (0 : ℝ) 2) fun u hu i _ ↦ ?_
    have hne : φ (u i) ≠ 0 := fun h0 ↦ hu (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hmem : u i ∈ Metric.ball (0 : ℝ) 2 := by rw [← φ.support_eq]; exact hne
    exact Metric.ball_subset_closedBall hmem
  have hf_supp : HasCompactSupport (f ∘ (coords (G := G)).symm) := by
    rw [hf_comp]; exact hsupp_g.comp_left Complex.ofReal_zero
  refine ⟨f, isSmoothRapidDecay_of_contDiff_hasCompactSupport hf_cd hf_supp, ?_⟩
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  simp [f, g, hφ0]

/-- Non-tautology negative witness: on every nontrivial smooth homogeneous group, the constant
function $1$ does not have smooth rapid decay. -/
theorem not_isSmoothRapidDecay_const_one [Nontrivial G] :
    ¬ IsSmoothRapidDecay (fun _ : G ↦ (1 : ℂ)) := by
  intro hf
  obtain ⟨C, hC, hb⟩ := hf.bound_rpow 1
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : G)
  have hx₀_pos : 0 < homNorm x₀ :=
    lt_of_le_of_ne (homNorm_nonneg x₀) (Ne.symm (mt homNorm_eq_zero_iff.mp hx₀))
  let r : ℝ := (C + 1) / homNorm x₀
  have hr_pos : 0 < r := div_pos (by linarith) hx₀_pos
  have h1 := hb (dilation r x₀)
  have hnorm_dil : homNorm (dilation r x₀) = C + 1 := by
    rw [homNorm_dilation hr_pos.le]; exact div_mul_cancel₀ (C + 1) hx₀_pos.ne'
  rw [hnorm_dil, norm_one, Real.rpow_neg_one] at h1
  have h2 := (le_mul_inv_iff₀ (by linarith : 0 < 1 + (C + 1))).mp h1
  linarith

/-- Concrete positive and negative `IsSmoothRapidDecay` witnesses on the nontrivial Euclidean
homogeneous group `Multiplicative (Fin d → ℝ)` ($d > 0$). -/
theorem exists_isSmoothRapidDecay_multiplicative_pi {d : ℕ} (hd : 0 < d) :
    (∃ f : Multiplicative (Fin d → ℝ) → ℂ, IsSmoothRapidDecay f ∧ f 1 ≠ 0) ∧
      ¬ IsSmoothRapidDecay (fun _ : Multiplicative (Fin d → ℝ) ↦ (1 : ℂ)) := by
  have : Nontrivial (Multiplicative (Fin d → ℝ)) := nontrivial_multiplicative_pi hd
  exact ⟨exists_isSmoothRapidDecay_ne_zero, not_isSmoothRapidDecay_const_one⟩

/-- Concrete positive and negative `IsSmoothRapidDecay` witnesses on the non-abelian
`TauCeti.HeisenbergGroup ℝ`. -/
theorem exists_isSmoothRapidDecay_heisenberg :
    (∃ f : TauCeti.HeisenbergGroup ℝ → ℂ, IsSmoothRapidDecay f ∧ f 1 ≠ 0) ∧
      ¬ IsSmoothRapidDecay (fun _ : TauCeti.HeisenbergGroup ℝ ↦ (1 : ℂ)) := by
  have : Nontrivial (TauCeti.HeisenbergGroup ℝ) := nontrivial_heisenberg
  exact ⟨exists_isSmoothRapidDecay_ne_zero, not_isSmoothRapidDecay_const_one⟩

end Witnesses

end HomogeneousGroup
