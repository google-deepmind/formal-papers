module

public import PaperLib.Geometry.Euclidean.PowerDiagram
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Localized Gibbs Partition Functions, Consensus Centroids, and the Laplace Principle

Measure-theoretic and functional-analytic foundations of Consensus-Based Optimization (CBO) and
localized Laplace-weighted centroids in the `Optimization` namespace:

1. **Gibbs weights and localized partition functions**: `Optimization.gibbsWeight`
   ($w_\alpha(\mathcal{E}; x) = \exp(-\alpha \mathcal{E}(x))$) and `Optimization.gibbsPartition`
   ($Z_\alpha(\mu, S, \mathcal{E}) = \int_S \exp(-\alpha \mathcal{E}(x))\,d\mu(x)$), with strict
   positivity, objective shift scaling, zero-concentration evaluation, and Radon--Nikodym density
   specialization (`Optimization.gibbsPartition_withDensity_eq`).
2. **Localized consensus centroids and geometric cell invariance**: `Optimization.consensusPoint`
   ($\hat{c}_\alpha(\mu, S, \mathcal{E}) = Z_\alpha(\mu, S, \mathcal{E})^{-1}
   \int_S w_\alpha(\mathcal{E}; x)\,x\,d\mu(x)$), objective shift invariance
   (`Optimization.consensusPoint_add_const`), centered identity
   (`Optimization.consensusPoint_sub_eq`), ball norm bound
   (`Optimization.norm_consensusPoint_le`), closed and open affine half-space invariance
   (`Optimization.apply_consensusPoint_le_of_forall_le`,
   `Optimization.apply_consensusPoint_lt_of_forall_lt`), and preservation of lexicographic
   Laguerre/Voronoi cells (`Optimization.consensusPoint_mem_lexLaguerreCell`).
3. **Localized logarithmic Laplace principle**: measure-theoretic convergence
   $-\alpha^{-1} \log Z_\alpha(\mu, S, \mathcal{E}) \to \underline{\mathcal{E}}_S$
   (`Optimization.tendsto_neg_inv_mul_log_gibbsPartition`), continuous-minimizer specialization
   (`Optimization.tendsto_neg_inv_mul_log_gibbsPartition_of_isMinOn`), and collapse to zero when
   $\log$ is omitted (`Optimization.tendsto_neg_inv_mul_gibbsPartition_zero_of_pos_min`,
   `Optimization.not_tendsto_neg_inv_mul_gibbsPartition_of_pos_min`).
4. **Quantitative concentration and minimizer convergence**: Carrillo--Choi--Totzeck--Tse
   exponential concentration bound (`Optimization.norm_consensusPoint_sub_le_of_gap`), asymptotic
   convergence to a unique minimizer on $\overline{S}$
   (`Optimization.tendsto_consensusPoint_atTop_of_unique_min`), symmetric bimodal stagnation
   counterexample (`Optimization.consensusPoint_symmetric_bimodal_eq_zero`), and Voronoi-localized
   well recovery (`Optimization.tendsto_consensusPoint_symmetric_bimodal_Icc_neg`,
   `Optimization.tendsto_consensusPoint_symmetric_bimodal_Ioc_pos`).

## Main declarations

- `Optimization.gibbsWeight`, `Optimization.gibbsPartition`, `Optimization.consensusPoint`.
- `Optimization.gibbsWeight_pos`, `Optimization.gibbsWeight_add_const`,
  `Optimization.gibbsWeight_le_of_le`, `Optimization.gibbsWeight_lt_of_lt`.
- `Optimization.gibbsPartition_pos_of_measure_pos`, `Optimization.gibbsPartition_add_const`,
  `Optimization.gibbsPartition_zero_alpha`, `Optimization.gibbsPartition_withDensity_eq`.
- `Optimization.consensusPoint_add_const`, `Optimization.consensusPoint_sub_eq`,
  `Optimization.consensusPoint_zero_alpha`, `Optimization.consensusPoint_withDensity_eq`,
  `Optimization.norm_consensusPoint_le`.
- `Optimization.apply_consensusPoint_le_of_forall_le`,
  `Optimization.apply_consensusPoint_lt_of_forall_lt`,
  `Optimization.consensusPoint_mem_lexLaguerreCell`.
- `Optimization.tendsto_neg_inv_mul_log_gibbsPartition`,
  `Optimization.tendsto_neg_inv_mul_log_gibbsPartition_of_isMinOn`,
  `Optimization.tendsto_neg_inv_mul_gibbsPartition_zero_of_pos_min`,
  `Optimization.not_tendsto_neg_inv_mul_gibbsPartition_of_pos_min`.
- `Optimization.norm_consensusPoint_sub_le_of_gap`,
  `Optimization.tendsto_consensusPoint_atTop_of_unique_min`,
  `Optimization.consensusPoint_symmetric_bimodal_eq_zero`,
  `Optimization.tendsto_consensusPoint_symmetric_bimodal_Icc_neg`,
  `Optimization.tendsto_consensusPoint_symmetric_bimodal_Ioc_pos`.

## References

* Federica Ferrarese, Claudia Totzeck, *Localized KBO with genetic dynamics for multi-modal
  optimization*, arXiv:2411.04840 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Optimization

/-! ### Gibbs Weights -/

section GibbsWeight

variable {X : Type*}

/-- The Gibbs (Boltzmann) weight $w_\alpha(\mathcal{E}; x) = \exp(-\alpha \mathcal{E}(x))$ of an
objective functional `E_obj : X → ℝ` at concentration parameter `α : ℝ` and point `x : X`. -/
noncomputable def gibbsWeight (α : ℝ) (E_obj : X → ℝ) (x : X) : ℝ :=
  Real.exp (-α * E_obj x)

/-- Definitional unfolding of `Optimization.gibbsWeight`. -/
lemma gibbsWeight_def (α : ℝ) (E_obj : X → ℝ) (x : X) :
    gibbsWeight α E_obj x = Real.exp (-α * E_obj x) := rfl

/-- At zero concentration `α = 0`, every Gibbs weight equals `1`. -/
@[simp, grind =]
theorem gibbsWeight_zero_alpha (E_obj : X → ℝ) (x : X) :
    gibbsWeight 0 E_obj x = 1 := by
  simp [gibbsWeight_def]

/-- Every Gibbs weight is strictly positive. -/
theorem gibbsWeight_pos (α : ℝ) (E_obj : X → ℝ) (x : X) :
    0 < gibbsWeight α E_obj x :=
  Real.exp_pos _

/-- Every Gibbs weight is nonnegative. -/
theorem gibbsWeight_nonneg (α : ℝ) (E_obj : X → ℝ) (x : X) :
    0 ≤ gibbsWeight α E_obj x :=
  (gibbsWeight_pos α E_obj x).le

/-- Adding an additive constant `c` to the objective multiplies the Gibbs weight by
`Real.exp (-α * c)`. -/
theorem gibbsWeight_add_const (α : ℝ) (E_obj : X → ℝ) (c : ℝ) (x : X) :
    gibbsWeight α (fun y ↦ E_obj y + c) x = Real.exp (-α * c) * gibbsWeight α E_obj x := by
  rw [gibbsWeight_def, gibbsWeight_def, ← Real.exp_add]
  congr 1
  ring

/-- For nonnegative concentration `0 ≤ α`, `gibbsWeight α E_obj` is antitone in `E_obj`. -/
theorem gibbsWeight_le_of_le {α : ℝ} (hα : 0 ≤ α) {E_obj : X → ℝ} {x y : X}
    (h : E_obj x ≤ E_obj y) :
    gibbsWeight α E_obj y ≤ gibbsWeight α E_obj x := by
  rw [gibbsWeight_def, gibbsWeight_def]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- For strictly positive concentration `0 < α`, `gibbsWeight α E_obj` is strictly antitone in
`E_obj`. -/
theorem gibbsWeight_lt_of_lt {α : ℝ} (hα : 0 < α) {E_obj : X → ℝ} {x y : X}
    (h : E_obj x < E_obj y) :
    gibbsWeight α E_obj y < gibbsWeight α E_obj x := by
  rw [gibbsWeight_def, gibbsWeight_def]
  exact Real.exp_lt_exp.mpr (by nlinarith)

end GibbsWeight

/-! ### Localized Gibbs Partition Function -/

section GibbsPartition

variable {X : Type*} [MeasurableSpace X]

/-- The localized Gibbs partition function
$Z_\alpha(\mu, S, \mathcal{E}) = \int_S \exp(-\alpha \mathcal{E}(x))\,d\mu(x)$ over a region
`S : Set X` with respect to a measure `μ : Measure X`. -/
noncomputable def gibbsPartition (μ : Measure X) (S : Set X) (α : ℝ) (E_obj : X → ℝ) : ℝ :=
  ∫ x in S, gibbsWeight α E_obj x ∂μ

/-- Definitional unfolding of `Optimization.gibbsPartition`. -/
lemma gibbsPartition_def (μ : Measure X) (S : Set X) (α : ℝ) (E_obj : X → ℝ) :
    gibbsPartition μ S α E_obj = ∫ x in S, gibbsWeight α E_obj x ∂μ := rfl

/-- Over the empty set, the localized Gibbs partition function vanishes. -/
@[simp, grind =]
theorem gibbsPartition_empty (μ : Measure X) (α : ℝ) (E_obj : X → ℝ) :
    gibbsPartition μ ∅ α E_obj = 0 := by
  simp [gibbsPartition_def]

/-- The localized Gibbs partition function is always nonnegative. -/
theorem gibbsPartition_nonneg (μ : Measure X) (S : Set X) (α : ℝ) (E_obj : X → ℝ) :
    0 ≤ gibbsPartition μ S α E_obj :=
  integral_nonneg fun x ↦ gibbsWeight_nonneg α E_obj x

/-- On a measurable set `S` of strictly positive `μ`-measure on which `gibbsWeight α E_obj` is
integrable, the localized Gibbs partition function is strictly positive. -/
theorem gibbsPartition_pos_of_measure_pos {μ : Measure X} {S : Set X} {α : ℝ} {E_obj : X → ℝ}
    (hS : MeasurableSet S) (hint : IntegrableOn (gibbsWeight α E_obj) S μ) (hμS : 0 < μ S) :
    0 < gibbsPartition μ S α E_obj := by
  rw [gibbsPartition_def, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun x _ ↦ gibbsWeight_nonneg α E_obj x)) hint]
  have hsupp : Function.support (gibbsWeight α E_obj) ∩ S = S :=
    inter_eq_self_of_subset_right fun x _ ↦ (gibbsWeight_pos α E_obj x).ne'
  rwa [hsupp]

/-- Shifting the objective by a constant `c` scales the localized Gibbs partition function by
`Real.exp (-α * c)`. -/
theorem gibbsPartition_add_const (μ : Measure X) (S : Set X) (α : ℝ) (E_obj : X → ℝ) (c : ℝ) :
    gibbsPartition μ S α (fun x ↦ E_obj x + c) =
      Real.exp (-α * c) * gibbsPartition μ S α E_obj := by
  simp_rw [gibbsPartition_def, gibbsWeight_add_const, integral_const_mul]

/-- At zero concentration `α = 0`, the localized Gibbs partition function equals `μ.real S`. -/
@[simp, grind =]
theorem gibbsPartition_zero_alpha (μ : Measure X) (S : Set X) (E_obj : X → ℝ) :
    gibbsPartition μ S 0 E_obj = μ.real S := by
  simp [gibbsPartition_def]

/-- For a measure weighted by a nonnegative `μ.restrict S`-almost everywhere measurable density
`g : X → ℝ` on a measurable set `S`, the localized Gibbs partition function equals
`∫ x in S, gibbsWeight α E_obj x * g x ∂μ`. -/
theorem gibbsPartition_withDensity_eq {μ : Measure X} {S : Set X} {g : X → ℝ}
    (hS : MeasurableSet S) (hg_meas : AEMeasurable g (μ.restrict S))
    (hg_nonneg : ∀ x ∈ S, 0 ≤ g x) (α : ℝ) (E_obj : X → ℝ) :
    gibbsPartition (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) S α E_obj =
      ∫ x in S, gibbsWeight α E_obj x * g x ∂μ := by
  rw [gibbsPartition_def, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    hg_meas.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hS]
  refine setIntegral_congr_fun hS fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hg_nonneg x hx), smul_eq_mul, mul_comm]

end GibbsPartition

/-! ### Localized Consensus Centroid and Norm Bounds -/

section ConsensusPointBasic

/-- Monotonicity of real set integrals from a pointwise inequality on `S` without requiring
`MeasurableSet S`, proved via strongly measurable `μ.restrict S`-representatives. -/
private lemma setIntegral_mono_of_forall_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {f g : X → ℝ} (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (hfg : ∀ x ∈ S, f x ≤ g x) :
    ∫ x in S, f x ∂μ ≤ ∫ x in S, g x ∂μ := by
  refine setIntegral_mono_ae_restrict hf hg ?_
  have hA : ∀ᵐ x ∂μ, x ∈ S → hf.1.mk f x ≤ hg.1.mk g x := by
    filter_upwards [hf.1.ae_mem_imp_eq_mk, hg.1.ae_mem_imp_eq_mk] with x hfx hgx hxS
    rw [← hfx hxS, ← hgx hxS]
    exact hfg x hxS
  have hB : MeasurableSet {x | hf.1.mk f x ≤ hg.1.mk g x} :=
    measurableSet_le hf.1.stronglyMeasurable_mk.measurable hg.1.stronglyMeasurable_mk.measurable
  filter_upwards [hf.1.ae_eq_mk, hg.1.ae_eq_mk, (ae_restrict_iff hB).mpr hA] with x hfx hgx hle
  rwa [hfx, hgx]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]

/-- The localized consensus centroid (Laplace-weighted Bochner average)
$\hat{c}_\alpha(\mu, S, \mathcal{E}) = Z_\alpha(\mu, S, \mathcal{E})^{-1}
\int_S w_\alpha(\mathcal{E}; x)\,x\,d\mu(x)$ over a subset `S : Set V`. -/
noncomputable def consensusPoint (μ : Measure V) (S : Set V) (α : ℝ) (E_obj : V → ℝ) : V :=
  (gibbsPartition μ S α E_obj)⁻¹ • ∫ x in S, gibbsWeight α E_obj x • x ∂μ

/-- Definitional unfolding of `Optimization.consensusPoint`. -/
lemma consensusPoint_def (μ : Measure V) (S : Set V) (α : ℝ) (E_obj : V → ℝ) :
    consensusPoint μ S α E_obj =
      (gibbsPartition μ S α E_obj)⁻¹ • ∫ x in S, gibbsWeight α E_obj x • x ∂μ := rfl

/-- Over the empty set, the localized consensus centroid vanishes. -/
@[simp, grind =]
theorem consensusPoint_empty (μ : Measure V) (α : ℝ) (E_obj : V → ℝ) :
    consensusPoint μ (∅ : Set V) α E_obj = 0 := by
  simp [consensusPoint_def]

/-- Objective shift invariance: adding any constant `c : ℝ` to `E_obj` leaves the localized
consensus centroid unchanged (justifying log-sum-exp numerical stabilization). -/
theorem consensusPoint_add_const (μ : Measure V) (S : Set V) (α : ℝ) (E_obj : V → ℝ) (c : ℝ) :
    consensusPoint μ S α (fun x ↦ E_obj x + c) = consensusPoint μ S α E_obj := by
  rw [consensusPoint_def, consensusPoint_def, gibbsPartition_add_const]
  have hint : (fun x : V ↦ gibbsWeight α (fun y ↦ E_obj y + c) x • x) =
      fun x : V ↦ Real.exp (-α * c) • (gibbsWeight α E_obj x • x) := by
    ext x
    rw [gibbsWeight_add_const, mul_smul]
  rw [hint, integral_smul, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- At zero concentration `α = 0`, the localized consensus centroid reduces to the unweighted
normalized Bochner integral `(μ.real S)⁻¹ • ∫ x in S, x ∂μ`. -/
theorem consensusPoint_zero_alpha (μ : Measure V) (S : Set V) (E_obj : V → ℝ) :
    consensusPoint μ S 0 E_obj = (μ.real S)⁻¹ • ∫ x in S, x ∂μ := by
  simp [consensusPoint_def]

/-- For a measure weighted by a nonnegative `μ.restrict S`-almost everywhere measurable density
`g : V → ℝ` on a measurable set `S`, the localized consensus centroid equals the ratio of
`g`-weighted integrals with respect to `μ`. -/
theorem consensusPoint_withDensity_eq {μ : Measure V} {S : Set V} {g : V → ℝ}
    (hS : MeasurableSet S) (hg_meas : AEMeasurable g (μ.restrict S))
    (hg_nonneg : ∀ x ∈ S, 0 ≤ g x) (α : ℝ) (E_obj : V → ℝ) :
    consensusPoint (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) S α E_obj =
      (∫ x in S, gibbsWeight α E_obj x * g x ∂μ)⁻¹ •
        ∫ x in S, (gibbsWeight α E_obj x * g x) • x ∂μ := by
  rw [consensusPoint_def, gibbsPartition_withDensity_eq hS hg_meas hg_nonneg,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hg_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ hS]
  congr 1
  refine setIntegral_congr_fun hS fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (hg_nonneg x hx), smul_smul, mul_comm]

/-- Closed-ball norm bound: if `0 ≤ R` and every `x ∈ S` satisfies `‖x‖ ≤ R`, then
`‖consensusPoint μ S α E_obj‖ ≤ R`. -/
theorem norm_consensusPoint_le {μ : Measure V} {S : Set V} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R) (α : ℝ) (E_obj : V → ℝ) :
    ‖consensusPoint μ S α E_obj‖ ≤ R := by
  rw [consensusPoint_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (gibbsPartition_nonneg μ S α E_obj)]
  rcases (gibbsPartition_nonneg μ S α E_obj).eq_or_lt with hZ0 | hZpos
  · rw [← hZ0, inv_zero, zero_mul]
    exact hR
  by_cases hx : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) S μ; swap
  · rw [integral_undef hx, norm_zero, mul_zero]
    exact hR
  have hw : IntegrableOn (gibbsWeight α E_obj) S μ :=
    Integrable.of_integral_ne_zero hZpos.ne'
  have hnorm_le : ‖∫ x in S, gibbsWeight α E_obj x • x ∂μ‖ ≤
      ∫ x in S, gibbsWeight α E_obj x * R ∂μ := by
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_of_forall_mem hx.norm (hw.mul_const R) fun x hxS ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (gibbsWeight_nonneg α E_obj x)]
    exact mul_le_mul_of_nonneg_left (hS x hxS) (gibbsWeight_nonneg α E_obj x)
  rw [integral_mul_const, ← gibbsPartition_def] at hnorm_le
  exact (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hZpos.le)).trans_eq
    (inv_mul_cancel_left₀ hZpos.ne' R)

end ConsensusPointBasic

/-! ### Centered Identity, Affine Half-Space Invariance, and Lexicographic Laguerre Cells -/

section HalfSpaceInvariance

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V]

/-- Centered representation of `Optimization.consensusPoint`: when `gibbsPartition μ S α E_obj ≠ 0`
and both `gibbsWeight α E_obj` and `fun x ↦ gibbsWeight α E_obj x • x` are integrable on `S`,
`consensusPoint μ S α E_obj - v = (gibbsPartition μ S α E_obj)⁻¹ •
∫ x in S, gibbsWeight α E_obj x • (x - v) ∂μ`. -/
theorem consensusPoint_sub_eq {μ : Measure V} {S : Set V} {α : ℝ} {E_obj : V → ℝ}
    (hZ : gibbsPartition μ S α E_obj ≠ 0) (hw : IntegrableOn (gibbsWeight α E_obj) S μ)
    (hx : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) S μ) (v : V) :
    consensusPoint μ S α E_obj - v =
      (gibbsPartition μ S α E_obj)⁻¹ • ∫ x in S, gibbsWeight α E_obj x • (x - v) ∂μ := by
  have hsub : (fun x : V ↦ gibbsWeight α E_obj x • (x - v)) =
      fun x : V ↦ gibbsWeight α E_obj x • x - gibbsWeight α E_obj x • v := by
    ext x
    exact smul_sub (gibbsWeight α E_obj x) x v
  rw [hsub, integral_sub hx (hw.smul_const v), integral_smul_const, ← gibbsPartition_def,
    smul_sub, smul_smul, inv_mul_cancel₀ hZ, one_smul, ← consensusPoint_def]

/-- Closed affine half-space invariance: for any continuous linear functional `L : V →L[ℝ] ℝ`, if
`0 < gibbsPartition μ S α E_obj`, both `gibbsWeight α E_obj` and
`fun x ↦ gibbsWeight α E_obj x • x` are integrable on `S`, and `∀ x ∈ S, L x ≤ b`, then
`L (consensusPoint μ S α E_obj) ≤ b`. -/
theorem apply_consensusPoint_le_of_forall_le {μ : Measure V} {S : Set V} {α : ℝ} {E_obj : V → ℝ}
    (L : V →L[ℝ] ℝ) {b : ℝ} (hZ : 0 < gibbsPartition μ S α E_obj)
    (hw : IntegrableOn (gibbsWeight α E_obj) S μ)
    (hx : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) S μ) (hL : ∀ x ∈ S, L x ≤ b) :
    L (consensusPoint μ S α E_obj) ≤ b := by
  rw [consensusPoint_def, L.map_smul, smul_eq_mul, ← L.integral_comp_comm hx]
  have hcomp_int : IntegrableOn (fun x ↦ gibbsWeight α E_obj x * L x) S μ := by
    change Integrable (fun x ↦ gibbsWeight α E_obj x * L x) (μ.restrict S)
    simpa only [Function.comp_def, L.map_smul, smul_eq_mul] using L.integrable_comp hx
  have hmono : ∫ x in S, L (gibbsWeight α E_obj x • x) ∂μ ≤
      ∫ x in S, gibbsWeight α E_obj x * b ∂μ := by
    simpa only [L.map_smul, smul_eq_mul] using
      setIntegral_mono_of_forall_mem hcomp_int (hw.mul_const b) fun x hxS ↦
        mul_le_mul_of_nonneg_left (hL x hxS) (gibbsWeight_nonneg α E_obj x)
  rw [integral_mul_const, ← gibbsPartition_def] at hmono
  exact (mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZ.le)).trans_eq
    (inv_mul_cancel_left₀ hZ.ne' b)

/-- Open affine half-space invariance: for any continuous linear functional `L : V →L[ℝ] ℝ` on a
measurable set `S`, if `0 < gibbsPartition μ S α E_obj`, both `gibbsWeight α E_obj` and
`fun x ↦ gibbsWeight α E_obj x • x` are integrable on `S`, and `∀ x ∈ S, L x < b`, then
`L (consensusPoint μ S α E_obj) < b`. -/
theorem apply_consensusPoint_lt_of_forall_lt {μ : Measure V} {S : Set V} {α : ℝ} {E_obj : V → ℝ}
    (L : V →L[ℝ] ℝ) {b : ℝ} (hS : MeasurableSet S) (hZ : 0 < gibbsPartition μ S α E_obj)
    (hw : IntegrableOn (gibbsWeight α E_obj) S μ)
    (hx : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) S μ) (hL : ∀ x ∈ S, L x < b) :
    L (consensusPoint μ S α E_obj) < b := by
  have hμS : 0 < μ S := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ hZ.ne' ?_
    rw [gibbsPartition_def, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  have hcomp_int : IntegrableOn (fun x ↦ gibbsWeight α E_obj x * L x) S μ := by
    change Integrable (fun x ↦ gibbsWeight α E_obj x * L x) (μ.restrict S)
    simpa only [Function.comp_def, L.map_smul, smul_eq_mul] using L.integrable_comp hx
  have hdiff_int : IntegrableOn (fun x ↦ gibbsWeight α E_obj x * (b - L x)) S μ := by
    have heq : (fun x ↦ gibbsWeight α E_obj x * (b - L x)) =
        fun x ↦ gibbsWeight α E_obj x * b - gibbsWeight α E_obj x * L x := by
      ext x
      ring
    exact heq ▸ (hw.mul_const b).sub hcomp_int
  have hdiff_pos : 0 < ∫ x in S, gibbsWeight α E_obj x * (b - L x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun x hxS ↦
        mul_nonneg (gibbsWeight_nonneg α E_obj x) (sub_nonneg.mpr (hL x hxS).le))) hdiff_int]
    have hsupp : Function.support (fun x ↦ gibbsWeight α E_obj x * (b - L x)) ∩ S = S :=
      inter_eq_self_of_subset_right fun x hxS ↦
        mul_ne_zero (gibbsWeight_pos α E_obj x).ne' (sub_pos.mpr (hL x hxS)).ne'
    rwa [hsupp]
  have hcalc : b - L (consensusPoint μ S α E_obj) =
      (gibbsPartition μ S α E_obj)⁻¹ * ∫ x in S, gibbsWeight α E_obj x * (b - L x) ∂μ := by
    rw [consensusPoint_def, L.map_smul, smul_eq_mul, ← L.integral_comp_comm hx]
    have heq : (fun x ↦ gibbsWeight α E_obj x * (b - L x)) =
        fun x ↦ gibbsWeight α E_obj x * b - L (gibbsWeight α E_obj x • x) := by
      ext x
      rw [L.map_smul, smul_eq_mul]
      ring
    rw [heq, integral_sub (hw.mul_const b) (L.integrable_comp hx), integral_mul_const,
      ← gibbsPartition_def, mul_sub, inv_mul_cancel_left₀ hZ.ne' b]
  exact sub_pos.mp (hcalc ▸ mul_pos (inv_pos.mpr hZ) hdiff_pos)

end HalfSpaceInvariance

section LexLaguerreInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [OpensMeasurableSpace V]

/-- Lexicographic Laguerre (and Voronoi) cell preservation: on a complete real inner product space
with measurable open sets, if the localized Gibbs partition function over
`Metric.lexLaguerreCell s w i` is strictly positive and both `gibbsWeight α E_obj` and
`fun x ↦ gibbsWeight α E_obj x • x` are integrable on `Metric.lexLaguerreCell s w i`, then the
localized consensus centroid lies in `Metric.lexLaguerreCell s w i`. -/
theorem consensusPoint_mem_lexLaguerreCell {μ : Measure V} {k : ℕ} (s : Fin k → V) (w : Fin k → ℝ)
    (i : Fin k) {α : ℝ} {E_obj : V → ℝ}
    (hZ : 0 < gibbsPartition μ (Metric.lexLaguerreCell s w i) α E_obj)
    (hw : IntegrableOn (gibbsWeight α E_obj) (Metric.lexLaguerreCell s w i) μ)
    (hx : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) (Metric.lexLaguerreCell s w i) μ) :
    consensusPoint μ (Metric.lexLaguerreCell s w i) α E_obj ∈ Metric.lexLaguerreCell s w i := by
  set C := Metric.lexLaguerreCell s w i
  rw [Metric.mem_lexLaguerreCell_iff]
  refine ⟨Metric.mem_powerCell_iff.mpr fun j ↦ ?_, fun j hj hmem_j ↦ ?_⟩
  · rw [Metric.laguerrePower_le_iff_mem_powerHalfSpace, Metric.mem_powerHalfSpace_iff]
    let L : V →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (s j - s i)
    have hL_le : L (consensusPoint μ C α E_obj) ≤ ‖s j‖ ^ 2 - ‖s i‖ ^ 2 + w i - w j := by
      refine apply_consensusPoint_le_of_forall_le L hZ hw hx fun x hxC ↦ ?_
      have hpow : Metric.laguerrePower (s i) (w i) x ≤ Metric.laguerrePower (s j) (w j) x :=
        Metric.mem_powerCell_iff.mp (Metric.lexLaguerreCell_subset_powerCell s w i hxC) j
      dsimp only [L]
      rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
      exact Metric.mem_powerHalfSpace_iff.mp
        (Metric.laguerrePower_le_iff_mem_powerHalfSpace.mp hpow)
    dsimp only [L] at hL_le
    rwa [smul_apply, innerSL_apply_apply, smul_eq_mul] at hL_le
  · have hlt_c : Metric.laguerrePower (s i) (w i) (consensusPoint μ C α E_obj) <
        Metric.laguerrePower (s j) (w j) (consensusPoint μ C α E_obj) := by
      rw [Metric.laguerrePower_lt_iff_mem_openPowerHalfSpace, Metric.mem_openPowerHalfSpace_iff]
      let L : V →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ (s j - s i)
      have hL_lt : L (consensusPoint μ C α E_obj) < ‖s j‖ ^ 2 - ‖s i‖ ^ 2 + w i - w j := by
        refine apply_consensusPoint_lt_of_forall_lt L (Metric.measurableSet_lexLaguerreCell s w i)
          hZ hw hx fun x hxC ↦ ?_
        obtain ⟨hxi, hxj_not⟩ := Metric.mem_lexLaguerreCell_iff.mp hxC
        have hle : Metric.laguerrePower (s i) (w i) x ≤ Metric.laguerrePower (s j) (w j) x :=
          Metric.mem_powerCell_iff.mp hxi j
        have hlt : Metric.laguerrePower (s i) (w i) x < Metric.laguerrePower (s j) (w j) x :=
          hle.lt_of_ne fun heq ↦ hxj_not j hj <| Metric.mem_powerCell_iff.mpr fun ℓ ↦
            heq.symm.le.trans (Metric.mem_powerCell_iff.mp hxi ℓ)
        dsimp only [L]
        rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
        exact Metric.mem_openPowerHalfSpace_iff.mp
          (Metric.laguerrePower_lt_iff_mem_openPowerHalfSpace.mp hlt)
      dsimp only [L] at hL_lt
      rwa [smul_apply, innerSL_apply_apply, smul_eq_mul] at hL_lt
    exact (hlt_c.trans_le (Metric.mem_powerCell_iff.mp hmem_j i)).false

end LexLaguerreInvariance

/-! ### Localized Logarithmic Laplace Principle -/

section LaplacePrinciple

variable {X : Type*} [MeasurableSpace X]

/-- Integrability of `gibbsWeight α E_obj` on a finite-measure measurable set `S` when `0 < α`,
`E_obj` is `μ.restrict S`-almost everywhere measurable, and bounded below on `S`. -/
private lemma integrableOn_gibbsWeight_of_bddBelow {μ : Measure X} {S : Set X} {E_obj : X → ℝ}
    {m α : ℝ} (hα : 0 < α) (hS : MeasurableSet S) (hμS : μ S ≠ ⊤)
    (hE_meas : AEMeasurable E_obj (μ.restrict S)) (hm : ∀ x ∈ S, m ≤ E_obj x) :
    IntegrableOn (gibbsWeight α E_obj) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS
  have hae_meas : AEStronglyMeasurable (gibbsWeight α E_obj) (μ.restrict S) :=
    ((hE_meas.const_mul (-α)).exp).aestronglyMeasurable
  refine Integrable.mono' (integrable_const (Real.exp (-α * m))) hae_meas ?_
  refine ae_restrict_of_forall_mem hS fun x hxS ↦ ?_
  rw [Real.norm_of_nonneg (gibbsWeight_nonneg α E_obj x), gibbsWeight_def]
  exact Real.exp_le_exp.mpr (by nlinarith [hm x hxS])

/-- **Localized logarithmic Laplace principle**: if `S` is measurable with `μ S ≠ ⊤`, `E_obj` is
`μ.restrict S`-almost everywhere measurable, `m ≤ E_obj x` for all `x ∈ S`, and every sublevel
slice `{x ∈ S | E_obj x < m + ε}` (`ε > 0`) has positive `μ`-measure, then
`-α⁻¹ * Real.log (gibbsPartition μ S α E_obj) → m` as `α → ∞`. -/
theorem tendsto_neg_inv_mul_log_gibbsPartition {μ : Measure X} {S : Set X} {E_obj : X → ℝ} {m : ℝ}
    (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hE_meas : AEMeasurable E_obj (μ.restrict S))
    (hm : ∀ x ∈ S, m ≤ E_obj x) (hpos : ∀ ε > 0, 0 < μ {x ∈ S | E_obj x < m + ε}) :
    Tendsto (fun α : ℝ ↦ -α⁻¹ * Real.log (gibbsPartition μ S α E_obj)) atTop (nhds m) := by
  have hμS_pos : 0 < μ S :=
    (hpos 1 one_pos).trans_le (measure_mono fun _ hx ↦ hx.1)
  have hμS_real_pos : 0 < μ.real S := ENNReal.toReal_pos hμS_pos.ne' hμS
  let E_mk : X → ℝ := hE_meas.mk E_obj
  have hE_mk_meas : Measurable E_mk := hE_meas.measurable_mk
  have hnull : μ ({x | E_obj x ≠ E_mk x} ∩ S) = 0 := by
    rw [← Measure.restrict_apply' hS]
    exact hE_meas.ae_eq_mk
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim : Tendsto (fun α : ℝ ↦ m - α⁻¹ * Real.log (μ.real S)) atTop (nhds m) := by
      simpa using (tendsto_const_nhds (x := m)).sub
        (tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := Real.log (μ.real S))))
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).1 b hb] with α hα hαb
    refine hαb.trans_le ?_
    have hw : IntegrableOn (gibbsWeight α E_obj) S μ :=
      integrableOn_gibbsWeight_of_bddBelow hα hS hμS hE_meas hm
    have hZ_pos : 0 < gibbsPartition μ S α E_obj :=
      gibbsPartition_pos_of_measure_pos hS hw hμS_pos
    have hZ_upper : gibbsPartition μ S α E_obj ≤ μ.real S * Real.exp (-α * m) := by
      rw [gibbsPartition_def]
      refine (setIntegral_mono_on hw (integrableOn_const (C := Real.exp (-α * m)) hμS) hS
        fun x hxS ↦ ?_).trans_eq ?_
      · rw [gibbsWeight_def]
        exact Real.exp_le_exp.mpr (by nlinarith [hm x hxS])
      · rw [setIntegral_const, smul_eq_mul]
    have hlog := Real.log_le_log hZ_pos hZ_upper
    rw [Real.log_mul hμS_real_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hα.le))
    have hsimpl : -α⁻¹ * (Real.log (μ.real S) + -α * m) = m - α⁻¹ * Real.log (μ.real S) := by
      field_simp [hα.ne']
      ring
    rwa [hsimpl] at hmul
  · set δ : ℝ := (b - m) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    let T : Set X := {x ∈ S | E_mk x < m + δ}
    have hT_meas : MeasurableSet T :=
      hS.inter (hE_mk_meas measurableSet_Iio)
    have hT_sub : T ⊆ S := fun _ hx ↦ hx.1
    have hμT_pos : 0 < μ T := by
      have hcov : {x ∈ S | E_obj x < m + δ} ⊆ T ∪ ({x | E_obj x ≠ E_mk x} ∩ S) := by
        intro x ⟨hxS, hxlt⟩
        by_cases heq : E_obj x = E_mk x
        · exact Or.inl ⟨hxS, heq ▸ hxlt⟩
        · exact Or.inr ⟨heq, hxS⟩
      have hle : μ {x ∈ S | E_obj x < m + δ} ≤ μ T + μ ({x | E_obj x ≠ E_mk x} ∩ S) :=
        (measure_mono hcov).trans (measure_union_le T _)
      rw [hnull, add_zero] at hle
      exact (hpos δ hδ).trans_le hle
    have hμT_ne_top : μ T ≠ ⊤ := ((measure_mono hT_sub).trans_lt hμS.lt_top).ne
    have hμT_real_pos : 0 < μ.real T := ENNReal.toReal_pos hμT_pos.ne' hμT_ne_top
    have hlim : Tendsto (fun α : ℝ ↦ m + δ - α⁻¹ * Real.log (μ.real T)) atTop (nhds (m + δ)) := by
      simpa using (tendsto_const_nhds (x := m + δ)).sub
        (tendsto_inv_atTop_zero.mul (tendsto_const_nhds (x := Real.log (μ.real T))))
    have hmδ_lt : m + δ < b := by linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.mp hlim).2 b hmδ_lt] with α hα hαb
    refine lt_of_le_of_lt ?_ hαb
    have hw : IntegrableOn (gibbsWeight α E_obj) S μ :=
      integrableOn_gibbsWeight_of_bddBelow hα hS hμS hE_meas hm
    have hae_T : ∀ᵐ x ∂μ.restrict T, Real.exp (-α * (m + δ)) ≤ gibbsWeight α E_obj x := by
      have hae_eq_T : E_obj =ᵐ[μ.restrict T] E_mk :=
        ae_restrict_of_ae_restrict_of_subset hT_sub hE_meas.ae_eq_mk
      filter_upwards [hae_eq_T, ae_restrict_mem hT_meas] with x hxeq hxT
      rw [gibbsWeight_def, hxeq]
      exact Real.exp_le_exp.mpr (by nlinarith [hxT.2])
    have hZ_lower : μ.real T * Real.exp (-α * (m + δ)) ≤ gibbsPartition μ S α E_obj := by
      calc
        μ.real T * Real.exp (-α * (m + δ))
            = ∫ _ in T, Real.exp (-α * (m + δ)) ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in T, gibbsWeight α E_obj x ∂μ :=
            setIntegral_mono_ae_restrict (integrableOn_const (C := Real.exp (-α * (m + δ)))
              hμT_ne_top) (hw.mono_set hT_sub) hae_T
        _ ≤ gibbsPartition μ S α E_obj := by
            rw [gibbsPartition_def]
            exact setIntegral_mono_set hw
              (Eventually.of_forall fun x ↦ gibbsWeight_nonneg α E_obj x)
              (Eventually.of_forall hT_sub)
    have hlow_pos : 0 < μ.real T * Real.exp (-α * (m + δ)) :=
      mul_pos hμT_real_pos (Real.exp_pos _)
    have hlog := Real.log_le_log hlow_pos hZ_lower
    rw [Real.log_mul hμT_real_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hα.le))
    have hsimpl : -α⁻¹ * (Real.log (μ.real T) + -α * (m + δ)) =
        m + δ - α⁻¹ * Real.log (μ.real T) := by
      field_simp [hα.ne']
      ring
    rwa [hsimpl] at hmul

/-- Continuous-minimizer corollary of the localized logarithmic Laplace principle: if `E_obj` is
continuous on a measurable finite-measure set `S`, `xStar ∈ S` minimizes `E_obj` on `S`, and every
neighborhood of `xStar` meets `S` in positive `μ`-measure, then
`-α⁻¹ * Real.log (gibbsPartition μ S α E_obj) → E_obj xStar` as `α → ∞`. -/
theorem tendsto_neg_inv_mul_log_gibbsPartition_of_isMinOn [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {S : Set X} {E_obj : X → ℝ} {xStar : X}
    (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hcont : ContinuousOn E_obj S) (hxStar : xStar ∈ S)
    (hmin : IsMinOn E_obj S xStar) (hnhds : ∀ U ∈ nhds xStar, 0 < μ (U ∩ S)) :
    Tendsto (fun α : ℝ ↦ -α⁻¹ * Real.log (gibbsPartition μ S α E_obj)) atTop
      (nhds (E_obj xStar)) := by
  refine tendsto_neg_inv_mul_log_gibbsPartition hS hμS (hcont.aemeasurable hS)
    (fun x hx ↦ hmin hx) fun ε hε ↦ ?_
  have hmem : E_obj ⁻¹' Iio (E_obj xStar + ε) ∈ nhdsWithin xStar S :=
    (hcont xStar hxStar) (Iio_mem_nhds (by linarith))
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  exact (hnhds U hU_nhds).trans_le (measure_mono fun x hx ↦ ⟨hx.2, hU_sub hx⟩)

/-- Necessity of `Real.log` in the Laplace principle: whenever `μ S ≠ ⊤`, `0 < m`, and
`m ≤ E_obj x` for all `x ∈ S`, the unlogged expression `-α⁻¹ * gibbsPartition μ S α E_obj`
converges to `0` as `α → ∞`. -/
theorem tendsto_neg_inv_mul_gibbsPartition_zero_of_pos_min {μ : Measure X} {S : Set X}
    {E_obj : X → ℝ} {m : ℝ} (hμS : μ S ≠ ⊤) (hm_pos : 0 < m) (hm : ∀ x ∈ S, m ≤ E_obj x) :
    Tendsto (fun α : ℝ ↦ -α⁻¹ * gibbsPartition μ S α E_obj) atTop (nhds 0) := by
  have hlim_exp : Tendsto (fun α : ℝ ↦ Real.exp (-α * m)) atTop (nhds 0) := by
    have hatBot : Tendsto (fun α : ℝ ↦ -α * m) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul_eq_neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hm_pos)
    exact Real.tendsto_exp_atBot.comp hatBot
  have hlim_bound : Tendsto (fun α : ℝ ↦ α⁻¹ * (Real.exp (-α * m) * μ.real S)) atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.mul (hlim_exp.mul (tendsto_const_nhds (x := μ.real S)))
  refine squeeze_zero_norm' ?_ hlim_bound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hZ_le : ‖gibbsPartition μ S α E_obj‖ ≤ Real.exp (-α * m) * μ.real S := by
    rw [gibbsPartition_def]
    refine norm_setIntegral_le_of_norm_le_const hμS.lt_top fun x hxS ↦ ?_
    rw [Real.norm_of_nonneg (gibbsWeight_nonneg α E_obj x), gibbsWeight_def]
    exact Real.exp_le_exp.mpr (by nlinarith [hm x hxS])
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
  exact mul_le_mul_of_nonneg_left hZ_le (inv_nonneg.mpr hα.le)

/-- Corollary of `Optimization.tendsto_neg_inv_mul_gibbsPartition_zero_of_pos_min`: for `0 < m` and
`m ≤ E_obj x` on `S` (`μ S ≠ ⊤`), omitting `Real.log` fails to recover `m`. -/
theorem not_tendsto_neg_inv_mul_gibbsPartition_of_pos_min {μ : Measure X} {S : Set X}
    {E_obj : X → ℝ} {m : ℝ} (hμS : μ S ≠ ⊤) (hm_pos : 0 < m) (hm : ∀ x ∈ S, m ≤ E_obj x) :
    ¬ Tendsto (fun α : ℝ ↦ -α⁻¹ * gibbsPartition μ S α E_obj) atTop (nhds m) := fun h ↦
  hm_pos.ne (tendsto_nhds_unique (tendsto_neg_inv_mul_gibbsPartition_zero_of_pos_min hμS hm_pos hm)
    h)

end LaplacePrinciple

/-! ### Quantitative Consensus Concentration and Minimizer Convergence -/

section ConsensusConcentration

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V]

/-- **Quantitative Carrillo--Choi--Totzeck--Tse exponential concentration estimate**: if `0 < α`,
`0 ≤ r`, `0 ≤ R`, `S` is measurable with `μ S ≠ ⊤`, `E_obj` is `μ.restrict S`-almost everywhere
measurable, `fun x ↦ gibbsWeight α E_obj x • x` is integrable on `S`, `m ≤ E_obj x` and
`‖x - xStar‖ ≤ R` on `S`, `m + η ≤ E_obj x` whenever `x ∈ S` satisfies `r < ‖x - xStar‖`, and
`0 < μ {x ∈ S | E_obj x ≤ m + q}`, then
`‖consensusPoint μ S α E_obj - xStar‖ ≤
r + R * (μ.real S / μ.real {x ∈ S | E_obj x ≤ m + q}) * Real.exp (-α * (η - q))`. -/
theorem norm_consensusPoint_sub_le_of_gap {μ : Measure V} {S : Set V} {E_obj : V → ℝ}
    {xStar : V} {α r R m q η : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) (hE_meas : AEMeasurable E_obj (μ.restrict S))
    (hx_int : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) S μ)
    (hm : ∀ x ∈ S, m ≤ E_obj x) (hR_bound : ∀ x ∈ S, ‖x - xStar‖ ≤ R)
    (hgap : ∀ x ∈ S, r < ‖x - xStar‖ → m + η ≤ E_obj x)
    (hμq : 0 < μ {x ∈ S | E_obj x ≤ m + q}) :
    ‖consensusPoint μ S α E_obj - xStar‖ ≤
      r + R * (μ.real S / μ.real {x ∈ S | E_obj x ≤ m + q}) * Real.exp (-α * (η - q)) := by
  let S_q : Set V := {x ∈ S | E_obj x ≤ m + q}
  let E_mk : V → ℝ := hE_meas.mk E_obj
  let T_q : Set V := {x ∈ S | E_mk x ≤ m + q}
  have hTq_meas : MeasurableSet T_q :=
    hS.inter (hE_meas.measurable_mk measurableSet_Iic)
  have hTq_sub : T_q ⊆ S := fun _ hx ↦ hx.1
  have hnull : μ ({x | E_obj x ≠ E_mk x} ∩ S) = 0 := by
    rw [← Measure.restrict_apply' hS]
    exact hE_meas.ae_eq_mk
  have hμ_eq : μ T_q = μ S_q := by
    refine le_antisymm ?_ ?_
    · have hcov : T_q ⊆ S_q ∪ ({x | E_obj x ≠ E_mk x} ∩ S) := fun x ⟨hxS, hxle⟩ ↦
        if heq : E_obj x = E_mk x then Or.inl ⟨hxS, heq.symm ▸ hxle⟩ else Or.inr ⟨heq, hxS⟩
      have hle : μ T_q ≤ μ S_q + μ ({x | E_obj x ≠ E_mk x} ∩ S) :=
        (measure_mono hcov).trans (measure_union_le S_q _)
      rwa [hnull, add_zero] at hle
    · have hcov : S_q ⊆ T_q ∪ ({x | E_obj x ≠ E_mk x} ∩ S) := fun x ⟨hxS, hxle⟩ ↦
        if heq : E_obj x = E_mk x then Or.inl ⟨hxS, heq ▸ hxle⟩ else Or.inr ⟨heq, hxS⟩
      have hle : μ S_q ≤ μ T_q + μ ({x | E_obj x ≠ E_mk x} ∩ S) :=
        (measure_mono hcov).trans (measure_union_le T_q _)
      rwa [hnull, add_zero] at hle
  have hSq_sub : S_q ⊆ S := fun _ hx ↦ hx.1
  have hμSq_ne_top : μ S_q ≠ ⊤ := ((measure_mono hSq_sub).trans_lt hμS.lt_top).ne
  have hμTq_ne_top : μ T_q ≠ ⊤ := hμ_eq ▸ hμSq_ne_top
  have hμSq_real_pos : 0 < μ.real S_q := ENNReal.toReal_pos hμq.ne' hμSq_ne_top
  have hμ_real_eq : μ.real T_q = μ.real S_q := by simp [Measure.real, hμ_eq]
  have hw : IntegrableOn (gibbsWeight α E_obj) S μ :=
    integrableOn_gibbsWeight_of_bddBelow hα hS hμS hE_meas hm
  have hae_Tq : ∀ᵐ x ∂μ.restrict T_q, Real.exp (-α * (m + q)) ≤ gibbsWeight α E_obj x := by
    have hae_eq_T : E_obj =ᵐ[μ.restrict T_q] E_mk :=
      ae_restrict_of_ae_restrict_of_subset hTq_sub hE_meas.ae_eq_mk
    filter_upwards [hae_eq_T, ae_restrict_mem hTq_meas] with x hxeq hxT
    rw [gibbsWeight_def, hxeq]
    exact Real.exp_le_exp.mpr (by nlinarith [hxT.2])
  have hZ_lower : μ.real S_q * Real.exp (-α * (m + q)) ≤ gibbsPartition μ S α E_obj := by
    rw [← hμ_real_eq]
    calc
      μ.real T_q * Real.exp (-α * (m + q))
          = ∫ _ in T_q, Real.exp (-α * (m + q)) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in T_q, gibbsWeight α E_obj x ∂μ :=
          setIntegral_mono_ae_restrict (integrableOn_const (C := Real.exp (-α * (m + q)))
            hμTq_ne_top) (hw.mono_set hTq_sub) hae_Tq
      _ ≤ gibbsPartition μ S α E_obj := by
          rw [gibbsPartition_def]
          exact setIntegral_mono_set hw
            (Eventually.of_forall fun x ↦ gibbsWeight_nonneg α E_obj x)
            (Eventually.of_forall hTq_sub)
  have hZ_low_pos : 0 < μ.real S_q * Real.exp (-α * (m + q)) :=
    mul_pos hμSq_real_pos (Real.exp_pos _)
  have hZ_pos : 0 < gibbsPartition μ S α E_obj := hZ_low_pos.trans_le hZ_lower
  rw [consensusPoint_sub_eq hZ_pos.ne' hw hx_int xStar, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hZ_pos]
  have hsub_int : IntegrableOn (fun x ↦ gibbsWeight α E_obj x • (x - xStar)) S μ := by
    have heq : (fun x : V ↦ gibbsWeight α E_obj x • (x - xStar)) =
        fun x : V ↦ gibbsWeight α E_obj x • x - gibbsWeight α E_obj x • xStar := by
      ext x
      exact smul_sub (gibbsWeight α E_obj x) x xStar
    exact heq ▸ hx_int.sub (hw.smul_const xStar)
  have hnum_le : ‖∫ x in S, gibbsWeight α E_obj x • (x - xStar) ∂μ‖ ≤
      r * gibbsPartition μ S α E_obj + μ.real S * (R * Real.exp (-α * (m + η))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hrhs_int : IntegrableOn
        (fun x ↦ r * gibbsWeight α E_obj x + R * Real.exp (-α * (m + η))) S μ :=
      (hw.const_mul r).add (integrableOn_const (C := R * Real.exp (-α * (m + η))) hμS)
    refine (setIntegral_mono_on hsub_int.norm hrhs_int hS fun x hxS ↦ ?_).trans_eq ?_
    · rw [norm_smul, Real.norm_of_nonneg (gibbsWeight_nonneg α E_obj x)]
      rcases le_or_gt ‖x - xStar‖ r with hle_r | hgt_r
      · calc
          gibbsWeight α E_obj x * ‖x - xStar‖
              ≤ r * gibbsWeight α E_obj x := by
                nlinarith [gibbsWeight_nonneg α E_obj x]
          _ ≤ r * gibbsWeight α E_obj x + R * Real.exp (-α * (m + η)) :=
              le_add_of_nonneg_right (mul_nonneg hR (Real.exp_pos _).le)
      · have hw_eta : gibbsWeight α E_obj x ≤ Real.exp (-α * (m + η)) := by
          rw [gibbsWeight_def]
          exact Real.exp_le_exp.mpr (by nlinarith [hgap x hxS hgt_r])
        calc
          gibbsWeight α E_obj x * ‖x - xStar‖
              ≤ Real.exp (-α * (m + η)) * R :=
                mul_le_mul hw_eta (hR_bound x hxS) (norm_nonneg _) (Real.exp_pos _).le
          _ = R * Real.exp (-α * (m + η)) := mul_comm _ _
          _ ≤ r * gibbsWeight α E_obj x + R * Real.exp (-α * (m + η)) :=
              le_add_of_nonneg_left (mul_nonneg hr (gibbsWeight_nonneg α E_obj x))
    · rw [integral_add (hw.const_mul r)
        (integrableOn_const (C := R * Real.exp (-α * (m + η))) hμS),
        integral_const_mul, setIntegral_const, smul_eq_mul, ← gibbsPartition_def]
  calc
    (gibbsPartition μ S α E_obj)⁻¹ * ‖∫ x in S, gibbsWeight α E_obj x • (x - xStar) ∂μ‖
        ≤ (gibbsPartition μ S α E_obj)⁻¹ *
            (r * gibbsPartition μ S α E_obj + μ.real S * (R * Real.exp (-α * (m + η)))) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hZ_pos.le)
    _ = r + (μ.real S * R * Real.exp (-α * (m + η))) / gibbsPartition μ S α E_obj := by
          field_simp [hZ_pos.ne']
    _ ≤ r + (μ.real S * R * Real.exp (-α * (m + η))) /
            (μ.real S_q * Real.exp (-α * (m + q))) := by
          refine add_le_add_right (div_le_div_of_nonneg_left ?_ hZ_low_pos hZ_lower) r
          exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hR) (Real.exp_pos _).le
    _ = r + R * (μ.real S / μ.real S_q) * Real.exp (-α * (η - q)) := by
          have hexp : Real.exp (-α * (m + η)) =
              Real.exp (-α * (m + q)) * Real.exp (-α * (η - q)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp]
          have hexp_ne : Real.exp (-α * (m + q)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hμSq_real_pos.ne', hexp_ne]

/-- **Asymptotic convergence of the localized consensus centroid to a unique minimizer**: on a
second-countable complete real normed space with measurable open sets, if `S` is measurable with
compact closure and `μ S ≠ ⊤`, `E_obj` is continuous on `closure S`, `xStar ∈ S` is the unique
global minimizer of `E_obj` on `closure S`, and every open ball around `xStar` meets `S` in
positive `μ`-measure, then `consensusPoint μ S α E_obj → xStar` as `α → ∞`. -/
theorem tendsto_consensusPoint_atTop_of_unique_min [SecondCountableTopology V]
    [OpensMeasurableSpace V] {μ : Measure V} {S : Set V} {E_obj : V → ℝ} {xStar : V}
    (hS : MeasurableSet S) (hK : IsCompact (closure S)) (hμS : μ S ≠ ⊤)
    (hcont : ContinuousOn E_obj (closure S)) (hxStar : xStar ∈ S)
    (huniq : ∀ x ∈ closure S, x ≠ xStar → E_obj xStar < E_obj x)
    (hball : ∀ δ > 0, 0 < μ (Metric.ball xStar δ ∩ S)) :
    Tendsto (fun α : ℝ ↦ consensusPoint μ S α E_obj) atTop (nhds xStar) := by
  set m : ℝ := E_obj xStar
  have hm_cl : ∀ x ∈ closure S, m ≤ E_obj x := fun x hx ↦
    (eq_or_ne x xStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (huniq x hx h).le
  have hm : ∀ x ∈ S, m ≤ E_obj x := fun x hx ↦ hm_cl x (subset_closure hx)
  have hcl_ne : (closure S).Nonempty := ⟨xStar, subset_closure hxStar⟩
  obtain ⟨xM, _, hxM_max⟩ := hK.exists_isMaxOn hcl_ne continuous_norm.continuousOn
  obtain ⟨xR, _, hxR_max⟩ :=
    hK.exists_isMaxOn hcl_ne (continuous_id.sub continuous_const).norm.continuousOn
  set M : ℝ := ‖xM‖
  set R : ℝ := ‖xR - xStar‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  have hR_bound : ∀ x ∈ S, ‖x - xStar‖ ≤ R := fun x hx ↦ hxR_max (subset_closure hx)
  have hE_meas : AEMeasurable E_obj (μ.restrict S) :=
    (hcont.mono subset_closure).aemeasurable hS
  have hx_int : ∀ α : ℝ, 0 < α → IntegrableOn (fun x ↦ gibbsWeight α E_obj x • x) S μ := by
    intro α hα
    have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμS
    have hae_meas : AEStronglyMeasurable (fun x : V ↦ gibbsWeight α E_obj x • x)
        (μ.restrict S) :=
      (((hE_meas.const_mul (-α)).exp).aestronglyMeasurable).smul continuous_id.aestronglyMeasurable
    refine Integrable.mono' (integrable_const (Real.exp (-α * m) * M)) hae_meas ?_
    refine ae_restrict_of_forall_mem hS fun x hxS ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (gibbsWeight_nonneg α E_obj x)]
    have hw_le : gibbsWeight α E_obj x ≤ Real.exp (-α * m) := by
      rw [gibbsWeight_def]
      exact Real.exp_le_exp.mpr (by nlinarith [hm x hxS])
    exact mul_le_mul hw_le (hxM_max (subset_closure hxS)) (norm_nonneg _) (Real.exp_pos _).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  set r : ℝ := ε / 2 with hr_def
  have hr_pos : 0 < r := half_pos hε
  let K_r : Set V := closure S ∩ {x : V | r ≤ ‖x - xStar‖}
  have hKr_compact : IsCompact K_r :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hgap_exists : ∃ η > 0, ∀ x ∈ S, r < ‖x - xStar‖ → m + η ≤ E_obj x := by
    rcases K_r.eq_empty_or_nonempty with hKr_empty | hKr_ne
    · refine ⟨1, one_pos, fun x hxS hgt ↦ False.elim ?_⟩
      have hxKr : x ∈ K_r := ⟨subset_closure hxS, hgt.le⟩
      rwa [hKr_empty] at hxKr
    · obtain ⟨y, hyKr, hy_min⟩ :=
        hKr_compact.exists_isMinOn hKr_ne (hcont.mono inter_subset_left)
      have hy_ne : y ≠ xStar := by
        intro heq
        have : r ≤ 0 := by simpa [heq] using hyKr.2
        linarith
      refine ⟨E_obj y - m, sub_pos.mpr (huniq y hyKr.1 hy_ne), fun x hxS hgt ↦ ?_⟩
      have hle : E_obj y ≤ E_obj x := hy_min ⟨subset_closure hxS, hgt.le⟩
      linarith
  obtain ⟨η, hη_pos, hgap⟩ := hgap_exists
  set q : ℝ := η / 2 with hq_def
  have hq_pos : 0 < q := half_pos hη_pos
  have hηq_pos : 0 < η - q := by linarith
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.continuousWithinAt_iff.mp ((hcont.mono subset_closure) xStar hxStar) q hq_pos
  have hμq : 0 < μ {x ∈ S | E_obj x ≤ m + q} := by
    refine (hball δ hδ_pos).trans_le (measure_mono fun x ⟨hx_ball, hxS⟩ ↦ ⟨hxS, ?_⟩)
    have hdist : dist (E_obj x) m < q := hδ_sub hxS (Metric.mem_ball.mp hx_ball)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hlim_err : Tendsto (fun α : ℝ ↦
      R * (μ.real S / μ.real {x ∈ S | E_obj x ≤ m + q}) * Real.exp (-α * (η - q)))
      atTop (nhds 0) := by
    have hatBot : Tendsto (fun α : ℝ ↦ -α * (η - q)) atTop atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul_eq_neg_mul] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hηq_pos)
    simpa using (tendsto_const_nhds
      (x := R * (μ.real S / μ.real {x ∈ S | E_obj x ≤ m + q}))).mul
        (Real.tendsto_exp_atBot.comp hatBot)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_order.mp hlim_err).2 (ε / 2) (half_pos hε)] with α hα herr
  rw [dist_eq_norm]
  have hbound := norm_consensusPoint_sub_le_of_gap hα hr_pos.le hR_nonneg hS hμS hE_meas
    (hx_int α hα) hm hR_bound hgap hμq
  linarith

end ConsensusConcentration

/-! ### Symmetric Bimodal Counterexample and Localized Well Recovery -/

section SymmetricBimodal

/-- Sharpness of minimizer uniqueness in `Optimization.tendsto_consensusPoint_atTop_of_unique_min`:
for the smooth symmetric double-well objective `E_obj x = (x ^ 2 - 1) ^ 2` on `Set.Icc (-2 : ℝ) 2`
under Lebesgue measure `volume` (whose global minimizers on `[-2, 2]` are `-1` and `1`), the
consensus centroid equals `0` for every `α : ℝ`. -/
theorem consensusPoint_symmetric_bimodal_eq_zero (α : ℝ) :
    consensusPoint volume (Icc (-2 : ℝ) 2) α (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) = 0 := by
  rw [consensusPoint_def]
  set f : ℝ → ℝ := fun x ↦ gibbsWeight α (fun y : ℝ ↦ (y ^ 2 - 1) ^ 2) x • x
  have hodd : ∀ x : ℝ, f (-x) = -f x := fun x ↦ by
    simp only [f, gibbsWeight_def, neg_sq, smul_eq_mul, mul_neg]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Icc (-2 : ℝ) 2 = Icc (-2 : ℝ) 2 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : ∫ x in Icc (-2 : ℝ) 2, f (-x) = ∫ x in Icc (-2 : ℝ) 2, f x := by
    simpa only [hpre] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding f (Icc (-2 : ℝ) 2)
  have hneg : ∫ x in Icc (-2 : ℝ) 2, f (-x) = -∫ x in Icc (-2 : ℝ) 2, f x := by
    simp_rw [hodd, integral_neg]
  have hint_zero : ∫ x in Icc (-2 : ℝ) 2, f x = 0 := by linarith
  rw [hint_zero, smul_zero]

/-- Restricting the symmetric bimodal objective `x ↦ (x ^ 2 - 1) ^ 2` to the left Voronoi cell
`Set.Icc (-2 : ℝ) 0` recovers the left global minimizer `-1` as `α → ∞`. -/
theorem tendsto_consensusPoint_symmetric_bimodal_Icc_neg :
    Tendsto (fun α : ℝ ↦
      consensusPoint volume (Icc (-2 : ℝ) 0) α (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2))
      atTop (nhds (-1 : ℝ)) := by
  refine tendsto_consensusPoint_atTop_of_unique_min measurableSet_Icc
    (by simpa [closure_Icc] using isCompact_Icc) measure_Icc_lt_top.ne
    (((continuous_id.pow 2).sub continuous_const).pow 2).continuousOn (by norm_num) ?_ ?_
  · intro x hx hne
    rw [closure_Icc] at hx
    have hne_one : x ≠ 1 := by linarith [hx.2]
    have hsq_ne : x ^ 2 - 1 ≠ 0 := fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl
      · exact hne_one rfl
      · exact hne rfl
    simpa using sq_pos_of_ne_zero hsq_ne
  · intro δ hδ
    set r : ℝ := min δ 1
    have hr : 0 < r := lt_min hδ one_pos
    have hsub : Ioo (-1 - r) (-1) ⊆ Metric.ball (-1 : ℝ) δ ∩ Icc (-2 : ℝ) 0 := by
      intro x ⟨hx1, hx2⟩
      refine ⟨Metric.mem_ball.mpr ?_, ?_, ?_⟩
      · rw [Real.dist_eq, abs_lt]
        have : r ≤ δ := min_le_left δ 1
        constructor <;> linarith
      · have : r ≤ 1 := min_le_right δ 1
        linarith
      · linarith
    have hpos_Ioo : (0 : ℝ≥0∞) < volume (Ioo (-1 - r) (-1)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos_Ioo.trans_le (measure_mono hsub)

/-- Restricting the symmetric bimodal objective `x ↦ (x ^ 2 - 1) ^ 2` to the right lexicographic
Voronoi cell `Set.Ioc (0 : ℝ) 2` recovers the right global minimizer `1` as `α → ∞`. -/
theorem tendsto_consensusPoint_symmetric_bimodal_Ioc_pos :
    Tendsto (fun α : ℝ ↦
      consensusPoint volume (Ioc (0 : ℝ) 2) α (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2))
      atTop (nhds (1 : ℝ)) := by
  have hcl : closure (Ioc (0 : ℝ) 2) = Icc 0 2 := closure_Ioc (by norm_num)
  refine tendsto_consensusPoint_atTop_of_unique_min measurableSet_Ioc
    (hcl ▸ isCompact_Icc) measure_Ioc_lt_top.ne
    (((continuous_id.pow 2).sub continuous_const).pow 2).continuousOn (by norm_num) ?_ ?_
  · intro x hx hne
    rw [hcl] at hx
    have hne_neg_one : x ≠ -1 := by linarith [hx.1]
    have hsq_ne : x ^ 2 - 1 ≠ 0 := fun h ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl
      · exact hne rfl
      · exact hne_neg_one rfl
    simpa using sq_pos_of_ne_zero hsq_ne
  · intro δ hδ
    set r : ℝ := min δ 1
    have hr : 0 < r := lt_min hδ one_pos
    have hsub : Ioo (1 : ℝ) (1 + r) ⊆ Metric.ball (1 : ℝ) δ ∩ Ioc (0 : ℝ) 2 := by
      intro x ⟨hx1, hx2⟩
      refine ⟨Metric.mem_ball.mpr ?_, ?_, ?_⟩
      · rw [Real.dist_eq, abs_lt]
        have : r ≤ δ := min_le_left δ 1
        constructor <;> linarith
      · linarith
      · have : r ≤ 1 := min_le_right δ 1
        linarith
    have hpos_Ioo : (0 : ℝ≥0∞) < volume (Ioo (1 : ℝ) (1 + r)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hpos_Ioo.trans_le (measure_mono hsub)

end SymmetricBimodal

end Optimization
