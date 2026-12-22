module

public import PaperLib.Analysis.StokesOseenExterior.DyadicMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.StokesOseenExterior.ProductLittlewoodPaley
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Coordinate Splitting and Slice-Wise Fourier Multipliers on $\mathbb{R}^d$

This module lifts the one-dimensional Hilbert-space-valued Fourier multiplier estimates from
`PaperLib.Analysis.StokesOseenExterior.DyadicMultiplier` to arbitrary coordinates
$j \in \mathrm{Fin}\,d$ of $\mathbb{R}^d$:

1. **Measure-preserving coordinate splitting**: for $j \in \mathrm{Fin}(n + 1)$,
   `TauCeti.PDE.coordSplitEquiv` identifies $\mathbb{R}^{n+1}$ with $\mathbb{R} \times \mathbb{R}^n$
   by extracting the $j$-th coordinate and the remaining coordinates via `Fin.succAbove j`,
   preserving both the Euclidean inner product structure and Lebesgue measure.
2. **Coordinate-wise multiplier slicing**: lifting any one-dimensional bounded symbol
   $m \in L^\infty(\mathbb{R}; \mathbb{C})$ to $\xi \mapsto m(\xi_j)$ produces an $L^2(\mathbb{R}^d;
   F)$ Fourier multiplier that acts slice-by-slice along the $j$-th coordinate for almost every
   transverse coordinate $y \in \mathbb{R}^{d-1}$, proved first on Schwartz functions by partial
   Fourier inversion and Fubini's theorem, then extended to all of $L^2$ by geometric density.
3. **Coordinate-wise $L^p$ estimates**: Tonelli's theorem transports both the vector-valued
   one-dimensional half-line projection inequality and the one-dimensional sharp dyadic
   Littlewood–Paley forward inequality to every coordinate $j \in \mathrm{Fin}\,d$ of
   $\mathbb{R}^d$.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace SchwartzMap
  RealInnerProductSpace

namespace TauCeti.PDE

/-! ### Measure-Preserving Coordinate Splitting -/

section CoordSplitting

/-- Continuous linear equivalence splitting off coordinate $j \in \mathrm{Fin}(n + 1)$ of
$\mathbb{R}^{n + 1}$ into $\mathbb{R} \times \mathbb{R}^n$. -/
def coordSplitEquiv {n : ℕ} (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ (x j, WithLp.toLp 2 (fun k : Fin n ↦ x (j.succAbove k)))
      invFun := fun p ↦ WithLp.toLp 2 (j.insertNth p.1 (WithLp.ofLp p.2))
      map_add' := fun x y ↦ by
        refine Prod.ext rfl ?_
        ext k
        rfl
      map_smul' := fun c x ↦ by
        refine Prod.ext rfl ?_
        ext k
        rfl
      left_inv := fun x ↦ by
        ext i
        exact congrFun (Fin.insertNth_self_removeNth j (WithLp.ofLp x)) i
      right_inv := fun ⟨t, y⟩ ↦ by
        refine Prod.ext ?_ ?_
        · exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) j t (WithLp.ofLp y)
        · ext k
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j t (WithLp.ofLp y) k }

@[simp]
lemma coordSplitEquiv_apply_fst {n : ℕ} (j : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (coordSplitEquiv j x).1 = x j := by
  simp [coordSplitEquiv]

@[simp]
lemma coordSplitEquiv_apply_snd {n : ℕ} (j : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin n) :
    (coordSplitEquiv j x).2 k = x (j.succAbove k) := by
  simp [coordSplitEquiv]

@[simp]
lemma coordSplitEquiv_symm_apply_same {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (coordSplitEquiv j).symm (t, y) j = t := by
  simp [coordSplitEquiv]

@[simp]
lemma coordSplitEquiv_symm_apply_succAbove {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (coordSplitEquiv j).symm (t, y) (j.succAbove k) = y k := by
  simp [coordSplitEquiv]

/-- The coordinate splitting preserves the decomposition of the Euclidean inner product. -/
theorem inner_coordSplitEquiv_symm {n : ℕ} (j : Fin (n + 1)) (t₁ t₂ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((coordSplitEquiv j).symm (t₁, y₁)) ((coordSplitEquiv j).symm (t₂, y₂)) =
      t₁ * t₂ + inner ℝ y₁ y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_succAbove _ j, PiLp.inner_apply]
  simp [mul_comm]

private lemma abs_le_norm_coordSplitEquiv_symm {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    |t| ≤ ‖(coordSplitEquiv j).symm (t, y)‖ := by
  have h := PiLp.norm_apply_le ((coordSplitEquiv j).symm (t, y)) j
  simpa [Real.norm_eq_abs] using h

private lemma norm_snd_le_norm_coordSplitEquiv_symm {n : ℕ} (j : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ≤ ‖(coordSplitEquiv j).symm (t, y)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_succAbove _ j]
  simp only [coordSplitEquiv_symm_apply_same, coordSplitEquiv_symm_apply_succAbove]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Splitting off coordinate $j$ preserves Lebesgue measure. -/
theorem measurePreserving_coordSplitEquiv {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (coordSplitEquiv j) (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)
      volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
      (volume : Measure (Fin (n + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    simpa [volume_pi] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) j
  have h3 : MeasurePreserving (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, WithLp.toLp 2 p.2))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))
  have hcomp := (h3.comp h2).comp h1
  convert hcomp using 1
  ext x
  · rfl
  · rfl

/-- The inverse coordinate splitting preserves Lebesgue measure. -/
theorem measurePreserving_coordSplitEquiv_symm {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (coordSplitEquiv j).symm
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (measurePreserving_coordSplitEquiv j).symm (coordSplitEquiv j).toHomeomorph.toMeasurableEquiv

/-- Evaluating the $j$-th coordinate on $\mathbb{R}^{n + 1}$ is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_eval_coord {n : ℕ} (j : Fin (n + 1)) :
    QuasiMeasurePreserving (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ξ j)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (volume : Measure ℝ) := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin n))))).comp
    (measurePreserving_coordSplitEquiv j).quasiMeasurePreserving
  convert h using 1
  ext ξ
  exact (coordSplitEquiv_apply_fst j ξ).symm

private lemma memLp_liftCoordSymbol {n : ℕ} (j : Fin (n + 1)) (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ m (ξ j)) ∞ volume := by
  have hmeas : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ m (ξ j)) volume :=
    (Lp.aestronglyMeasurable m).comp_quasiMeasurePreserving (quasiMeasurePreserving_eval_coord j)
  have hbd : ∀ᵐ t ∂(volume : Measure ℝ), ‖m t‖ ≤ (eLpNorm m ∞ volume).toReal :=
    (ae_le_eLpNormEssSup (f := (m : ℝ → ℂ)) (μ := volume)).mono fun t ht ↦ by
      have hfin : eLpNorm m ∞ volume ≠ ∞ := (Lp.memLp m).eLpNorm_ne_top
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable m)] at ht
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ofReal_norm,
        ENNReal.ofReal_toReal hfin]
      exact ht
  exact memLp_top_of_bound hmeas (eLpNorm m ∞ volume).toReal
    ((quasiMeasurePreserving_eval_coord j).ae hbd)

/-- Lift a one-dimensional symbol $m \in L^\infty(\mathbb{R}; \mathbb{C})$ to the $j$-th
coordinate of $\mathbb{R}^{n + 1}$. -/
def liftCoordSymbolLp {n : ℕ} (j : Fin (n + 1)) (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (memLp_liftCoordSymbol j m).toLp (fun ξ ↦ m (ξ j))

theorem coeFn_liftCoordSymbolLp {n : ℕ} (j : Fin (n + 1)) (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    (liftCoordSymbolLp j m : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume]
      fun ξ ↦ m (ξ j) :=
  (memLp_liftCoordSymbol j m).coeFn_toLp

theorem liftCoordSymbolLp_indicator {n : ℕ} (j : Fin (n + 1)) {S : Set ℝ}
    (hS : MeasurableSet S) :
    liftCoordSymbolLp j (indicatorSymbolLp S hS) =
      indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin (n + 1)) | ξ j ∈ S}
        (hS.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).measurable) := by
  apply Lp.ext
  filter_upwards [coeFn_liftCoordSymbolLp j (indicatorSymbolLp S hS),
    (quasiMeasurePreserving_eval_coord j).ae_eq_comp (coeFn_indicatorSymbolLp S hS),
    coeFn_indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin (n + 1)) | ξ j ∈ S}
      (hS.preimage (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) j).measurable)]
    with ξ h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  by_cases h : ξ j ∈ S
  · simp [h]
  · simp [h]

end CoordSplitting

/-! ### Slice-Wise Action of Lifted Coordinate Multipliers -/

section CoordSlicing

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma schwartz_norm_le_one_add_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : 𝓢(E, F)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖φ x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ)) := by
  let C : ℝ := (2 : ℝ) ^ k * ((Finset.Iic (k, 0)).sup (schwartzSeminormFamily ℝ E F)) φ
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have hpow_pos : (0 : ℝ) < (1 + ‖x‖) ^ k := pow_pos hpos k
  have hbd := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) (k := k) (n := 0)
    le_rfl le_rfl φ x
  rw [norm_iteratedFDeriv_zero] at hbd
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]
  exact hbd

omit [CompleteSpace F] in
private lemma schwartz_slice_integrable {n : ℕ} (j : Fin (n + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F)) (y : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun t : ℝ ↦ φ ((coordSplitEquiv j).symm (t, y))) volume := by
  obtain ⟨C, hC, hbd⟩ := schwartz_norm_le_one_add_norm_rpow φ 2
  have hint : Integrable (fun t : ℝ ↦ C * (1 + ‖t‖) ^ (-(2 : ℝ))) volume :=
    (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul C
  refine hint.mono' ?_ (.of_forall fun t ↦ ?_)
  · exact (φ.continuous.comp ((coordSplitEquiv j).symm.continuous.comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  · refine (hbd _).trans ?_
    have hle : 1 + ‖t‖ ≤ 1 + ‖(coordSplitEquiv j).symm (t, y)‖ := by
      rw [Real.norm_eq_abs]
      linarith [abs_le_norm_coordSplitEquiv_symm j t y]
    have hpos : (0 : ℝ) < 1 + ‖t‖ := by positivity
    have hrpow : (1 + ‖(coordSplitEquiv j).symm (t, y)‖) ^ (-(2 : ℝ)) ≤
        (1 + ‖t‖) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num)
    exact mul_le_mul_of_nonneg_left hrpow hC

omit [CompleteSpace F] in
private lemma schwartz_slice_memLp_two {n : ℕ} (j : Fin (n + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F)) (y : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun t : ℝ ↦ φ ((coordSplitEquiv j).symm (t, y))) 2 volume := by
  obtain ⟨C, hC, hbd⟩ := schwartz_norm_le_one_add_norm_rpow φ 0
  have hCbd : ∀ t : ℝ, ‖φ ((coordSplitEquiv j).symm (t, y))‖ ≤ C := fun t ↦ by
    simpa using hbd ((coordSplitEquiv j).symm (t, y))
  have hint := schwartz_slice_integrable j φ y
  rw [memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable]
  refine (hint.norm.const_mul C).mono' ?_ (.of_forall fun t ↦ ?_)
  · exact (hint.aestronglyMeasurable.norm.pow 2)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hCbd t) (norm_nonneg _)

private lemma partial_fourier_inversion_coord {n : ℕ} (j : Fin (n + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F)) (τ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun t : ℝ ↦ φ ((coordSplitEquiv j).symm (t, y))) τ =
      ∫ η : EuclideanSpace ℝ (Fin n),
        𝐞 (inner ℝ η y) • 𝓕 φ ((coordSplitEquiv j).symm (τ, η)) := by
  let h : EuclideanSpace ℝ (Fin n) → F :=
    fun y' ↦ 𝓕 (fun t : ℝ ↦ φ ((coordSplitEquiv j).symm (t, y'))) τ
  obtain ⟨C, hC, hbd⟩ := schwartz_norm_le_one_add_norm_rpow φ 2
  have hcont : Continuous h := by
    simp only [h, Real.fourier_eq]
    refine continuous_of_dominated
      (bound := fun t : ℝ ↦ C * (1 + ‖t‖) ^ (-(2 : ℝ))) ?_ ?_ ?_ ?_
    · intro y'
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
        (φ.continuous.comp ((coordSplitEquiv j).symm.continuous.comp
          (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro y'
      refine .of_forall fun t ↦ ?_
      rw [Circle.norm_smul]
      refine (hbd _).trans ?_
      have hle : 1 + ‖t‖ ≤ 1 + ‖(coordSplitEquiv j).symm (t, y')‖ := by
        rw [Real.norm_eq_abs]
        linarith [abs_le_norm_coordSplitEquiv_symm j t y']
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)) hC
    · exact (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul C
    · refine .of_forall fun t ↦ ?_
      exact continuous_const.smul (φ.continuous.comp ((coordSplitEquiv j).symm.continuous.comp
        (continuous_const.prodMk continuous_id)))
  have hprod_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ ((coordSplitEquiv j).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (measurePreserving_coordSplitEquiv_symm j).integrable_comp_of_integrable
      (φ.integrable (μ := volume))
  have hint : Integrable h volume := by
    have hnorm_int : Integrable
        (fun y' : EuclideanSpace ℝ (Fin n) ↦
          ∫ t : ℝ, ‖φ ((coordSplitEquiv j).symm (t, y'))‖) volume :=
      hprod_int.norm.integral_prod_right
    refine hnorm_int.mono' hcont.aestronglyMeasurable (.of_forall fun y' ↦ ?_)
    simp only [h, Real.fourier_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun t ↦ Circle.norm_smul _ _))
  have hF_eq : ∀ η : EuclideanSpace ℝ (Fin n),
      𝓕 h η = 𝓕 φ ((coordSplitEquiv j).symm (τ, η)) := fun η ↦ by
    have hprod_char : Integrable
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          𝐞 (-inner ℝ ((coordSplitEquiv j).symm p) ((coordSplitEquiv j).symm (τ, η))) •
            φ ((coordSplitEquiv j).symm p))
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
      refine hprod_int.norm.mono' ?_ (.of_forall fun p ↦ ?_)
      · exact ((Real.continuous_fourierChar.comp
          (((coordSplitEquiv j).symm.continuous.inner continuous_const).neg)).smul
          (φ.continuous.comp (coordSplitEquiv j).symm.continuous)).aestronglyMeasurable
      · rw [Circle.norm_smul]
    rw [Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq,
      ← (measurePreserving_coordSplitEquiv_symm j).integral_comp
        (coordSplitEquiv j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ 𝐞 (-inner ℝ x ((coordSplitEquiv j).symm (τ, η))) • φ x),
      integral_prod_symm _ hprod_char]
    simp only [h, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun y' ↦ ?_)
    dsimp only
    rw [Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [inner_coordSplitEquiv_symm, neg_add]
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_smul, RCLike.inner_apply,
      conj_trivial, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hF_int : Integrable (𝓕 h) volume := by
    have heq : 𝓕 h = fun η ↦ 𝓕 φ ((coordSplitEquiv j).symm (τ, η)) := funext hF_eq
    rw [heq]
    obtain ⟨C', hC', hbd'⟩ := schwartz_norm_le_one_add_norm_rpow (𝓕 φ) (n + 1)
    have hdom : Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦
        C' * (1 + ‖η‖) ^ (-((n + 1 : ℕ) : ℝ))) volume :=
      (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (r := (n + 1 : ℕ)) (by
        rw [finrank_euclideanSpace_fin]
        exact_mod_cast Nat.lt_succ_self n)).const_mul C'
    refine hdom.mono' ?_ (.of_forall fun η ↦ ?_)
    · exact ((𝓕 φ).continuous.comp ((coordSplitEquiv j).symm.continuous.comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine (hbd' _).trans ?_
      have hle : 1 + ‖η‖ ≤ 1 + ‖(coordSplitEquiv j).symm (τ, η)‖ := by
        linarith [norm_snd_le_norm_coordSplitEquiv_symm j τ η]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.2 (Nat.cast_nonneg _))) hC'
  have hinv := congrFun (hcont.fourierInv_fourier_eq hint hF_int) y
  change h y = _
  rw [← hinv, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [hF_eq η]

private lemma ae_slice_fourierMultiplierCLM_liftCoord_schwartz {n : ℕ} (j : Fin (n + 1))
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      (fun t : ℝ ↦ Lp.fourierMultiplierCLM F (liftCoordSymbolLp j m) (φ.toLp 2 volume)
          ((coordSplitEquiv j).symm (t, y))) =ᵐ[volume]
        (Lp.fourierMultiplierCLM F m
          ((schwartz_slice_memLp_two j φ y).toLp _) : ℝ → F) := by
  let M : ℝ := (eLpNorm m ∞ volume).toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hm_bd : ∀ᵐ τ ∂(volume : Measure ℝ), ‖m τ‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := (m : ℝ → ℂ)) (μ := volume)] with τ hτ
    have hfin : eLpNorm m ∞ volume ≠ ∞ := (Lp.memLp m).eLpNorm_ne_top
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable m)] at hτ
    rw [← ENNReal.ofReal_le_ofReal_iff hM_nonneg, ofReal_norm, ENNReal.ofReal_toReal hfin]
    exact hτ
  have hmul_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ m (ξ j) • 𝓕 φ ξ) volume := by
    refine (((𝓕 φ).integrable (μ := volume)).norm.const_mul M).mono' ?_ ?_
    · exact ((Lp.aestronglyMeasurable m).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_eval_coord j)).smul (𝓕 φ).continuous.aestronglyMeasurable
    · filter_upwards [(quasiMeasurePreserving_eval_coord j).ae hm_bd] with ξ hξ
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  have hmul_ae := coeFn_fourierMultiplierCLM_schwartz (coeFn_liftCoordSymbolLp j m) φ hmul_int
  have hprod_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ᵐ t : ℝ ∂volume,
      Lp.fourierMultiplierCLM F (liftCoordSymbolLp j m) (φ.toLp 2 volume)
          ((coordSplitEquiv j).symm (t, y)) =
        𝓕⁻ (fun ξ ↦ m (ξ j) • 𝓕 φ ξ) ((coordSplitEquiv j).symm (t, y)) := by
    have h1 := (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving.ae_eq_comp hmul_ae
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp h1
    exact Measure.ae_ae_of_ae_prod h2
  filter_upwards [hprod_ae] with y hy
  let φ_y : ℝ → F := fun t ↦ φ ((coordSplitEquiv j).symm (t, y))
  have hφ_y_int : Integrable φ_y volume := schwartz_slice_integrable j φ y
  have hφ_y_mem : MemLp φ_y 2 volume := schwartz_slice_memLp_two j φ y
  have hFφ_prod_int : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ 𝓕 φ ((coordSplitEquiv j).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (measurePreserving_coordSplitEquiv_symm j).integrable_comp_of_integrable
      ((𝓕 φ).integrable (μ := volume))
  have hFφ_y_int : Integrable (fun τ : ℝ ↦ 𝓕 φ_y τ) volume := by
    have hdom : Integrable (fun τ : ℝ ↦ ∫ η : EuclideanSpace ℝ (Fin n),
        ‖𝓕 φ ((coordSplitEquiv j).symm (τ, η))‖) volume :=
      hFφ_prod_int.norm.integral_prod_left
    have hcont : Continuous (𝓕 φ_y) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hφ_y_int
    refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun τ ↦ ?_)
    rw [partial_fourier_inversion_coord j φ τ y]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun η ↦ Circle.norm_smul _ _))
  have hmF_int : Integrable (fun τ : ℝ ↦ m τ • 𝓕 φ_y τ) volume := by
    refine (hFφ_y_int.norm.const_mul M).mono'
      ((Lp.aestronglyMeasurable m).smul hFφ_y_int.aestronglyMeasurable) ?_
    filter_upwards [hm_bd] with τ hτ
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
  have hmF_mem : MemLp (fun τ : ℝ ↦ m τ • 𝓕 φ_y τ) 2 volume := by
    have hEq : (m • 𝓕 (hφ_y_mem.toLp φ_y) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun τ ↦ m τ • 𝓕 φ_y τ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 (hφ_y_mem.toLp φ_y)),
        hφ_y_int.coeFn_fourier_toLp hφ_y_mem] with τ h1 h2
      rw [h1, Pi.smul_apply', h2]
    exact (Lp.memLp _).ae_eq hEq
  have hlp_eq : (m • 𝓕 (hφ_y_mem.toLp φ_y) : Lp F 2 (volume : Measure ℝ)) =
      hmF_mem.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 (hφ_y_mem.toLp φ_y)),
      hφ_y_int.coeFn_fourier_toLp hφ_y_mem, hmF_mem.coeFn_toLp] with τ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3]
  have h1D_ae : ⇑(Lp.fourierMultiplierCLM F m (hφ_y_mem.toLp φ_y)) =ᵐ[volume]
      𝓕⁻ (fun τ ↦ m τ • 𝓕 φ_y τ) := by
    rw [Lp.fourierMultiplierCLM_apply, hlp_eq]
    exact coeFn_fourierInv_toLp hmF_int hmF_mem
  filter_upwards [hy, h1D_ae] with t ht1 ht2
  rw [ht1, ht2, Real.fourierInv_eq, Real.fourierInv_eq,
    ← (measurePreserving_coordSplitEquiv_symm j).integral_comp
      (coordSplitEquiv j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun ξ ↦ 𝐞 (inner ℝ ξ ((coordSplitEquiv j).symm (t, y))) • (m (ξ j) • 𝓕 φ ξ))]
  have hprod_inv : Integrable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        𝐞 (inner ℝ ((coordSplitEquiv j).symm p) ((coordSplitEquiv j).symm (t, y))) •
          (m (((coordSplitEquiv j).symm p) j) • 𝓕 φ ((coordSplitEquiv j).symm p)))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    have hcomp := (measurePreserving_coordSplitEquiv_symm j).integrable_comp_of_integrable hmul_int
    refine hcomp.norm.mono' ?_ (.of_forall fun p ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp
        ((coordSplitEquiv j).symm.continuous.inner continuous_const)).aestronglyMeasurable).smul
        hcomp.aestronglyMeasurable
    · rw [Circle.norm_smul]
      rfl
  rw [integral_prod _ hprod_inv]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only [φ_y]
  rw [partial_fourier_inversion_coord j φ τ y, ← integral_smul, Circle.smul_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [inner_coordSplitEquiv_symm, coordSplitEquiv_symm_apply_same]
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_smul, RCLike.inner_apply, conj_trivial]
  congr 1
  rw [mul_comm _ (m τ), mul_left_comm _ (m τ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private lemma ae_memLp_two_slice_coord {n : ℕ} (j : Fin (n + 1))
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      MemLp (fun t : ℝ ↦ f ((coordSplitEquiv j).symm (t, y))) 2 volume := by
  have hcomp_meas : AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f ((coordSplitEquiv j).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving
  have hmeas_slice : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      AEStronglyMeasurable (fun t : ℝ ↦ f ((coordSplitEquiv j).symm (t, y))) volume :=
    hcomp_meas.prodMk_right
  have hlint : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ t : ℝ, ‖f ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ) ∂volume ∂volume ≠ ∞ := by
    rw [← lintegral_prod_symm (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        ‖f ((coordSplitEquiv j).symm p)‖ₑ ^ (2 : ℝ)) (hcomp_meas.eNorm.pow_const 2),
      (measurePreserving_coordSplitEquiv_symm j).lintegral_comp_emb
        (coordSplitEquiv j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ))]
    have hlt := (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)] at hlt
    simp only [ENNReal.toReal_ofNat, one_div] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).1 hlt |>.ne
  filter_upwards [hmeas_slice, ae_lt_top'
    ((hcomp_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_left') hlint] with y hmy hlt
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmy]
  simpa only [ENNReal.toReal_ofNat] using hlt

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private lemma lintegral_sq_slice_eq_eLpNorm_sq {n : ℕ} (j : Fin (n + 1))
    (h : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ t : ℝ, ‖h ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ) ∂volume ∂volume =
      eLpNorm h 2 volume ^ (2 : ℝ) := by
  have hcomp_meas : AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ h ((coordSplitEquiv j).symm p))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
      (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving
  rw [← lintegral_prod_symm (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ‖h ((coordSplitEquiv j).symm p)‖ₑ ^ (2 : ℝ)) (hcomp_meas.eNorm.pow_const 2),
    (measurePreserving_coordSplitEquiv_symm j).lintegral_comp_emb
      (coordSplitEquiv j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x ↦ ‖h x‖ₑ ^ (2 : ℝ)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable h)]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (two_ne_zero (α := ℝ)), ENNReal.rpow_one]

/-- **Coordinate slicing theorem**: lifting a one-dimensional symbol $m \in L^\infty(\mathbb{R})$
to coordinate $j$ of $\mathbb{R}^{n + 1}$ acts slice-by-slice along the $j$-th coordinate for
almost every transverse coordinate $y \in \mathbb{R}^n$. -/
theorem ae_slice_fourierMultiplierCLM_liftCoord {n : ℕ} (j : Fin (n + 1))
    (m : Lp ℂ ∞ (volume : Measure ℝ))
    (f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      ∃ (hf : MemLp (fun t : ℝ ↦ f ((coordSplitEquiv j).symm (t, y))) 2 volume),
        (fun t : ℝ ↦ Lp.fourierMultiplierCLM F (liftCoordSymbolLp j m) f
            ((coordSplitEquiv j).symm (t, y))) =ᵐ[volume]
          (Lp.fourierMultiplierCLM F m (hf.toLp _) : ℝ → F) := by
  let Td := Lp.fourierMultiplierCLM F (liftCoordSymbolLp j m)
  let T1 := Lp.fourierMultiplierCLM F m
  have hdense := SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin (n + 1))) (F := F)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  have hex : ∀ k : ℕ, ∃ φ : 𝓢(EuclideanSpace ℝ (Fin (n + 1)), F),
      ‖φ.toLp 2 volume - f‖ < (2⁻¹ : ℝ) ^ k := fun k ↦ by
    obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.1 (hdense f) ((2⁻¹ : ℝ) ^ k) (by positivity)
    exact ⟨φ, by simpa [dist_eq_norm, norm_sub_rev] using hφ⟩
  choose φ hφ using hex
  have hmeas_in (k : ℕ) : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ t : ℝ, ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ) ∂volume)
      volume :=
    (((Lp.aestronglyMeasurable ((φ k).toLp 2 volume - f)).comp_quasiMeasurePreserving
      (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving).eNorm.pow_const
      (2 : ℝ)).lintegral_prod_left'
  have hmeas_out (k : ℕ) : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∫⁻ t : ℝ, ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
        ∂volume) volume :=
    (((Lp.aestronglyMeasurable (Td ((φ k).toLp 2 volume) - Td f)).comp_quasiMeasurePreserving
      (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving).eNorm.pow_const
      (2 : ℝ)).lintegral_prod_left'
  have hsum_in : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∑' k : ℕ, ∫⁻ t : ℝ,
        ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume ∂volume ≠ ∞ := by
    rw [lintegral_tsum hmeas_in]
    have hle : ∑' k : ℕ, ∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ t : ℝ,
        ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume ∂volume ≤
        ∑' k : ℕ, ENNReal.ofReal ((4⁻¹ : ℝ) ^ k) := by
      refine tsum_le_tsum fun k ↦ ?_
      rw [lintegral_sq_slice_eq_eLpNorm_sq j ((φ k).toLp 2 volume - f)]
      have hnorm : eLpNorm ((φ k).toLp 2 volume - f : Lp F 2 volume) 2 volume =
          ENNReal.ofReal ‖(φ k).toLp 2 volume - f‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      have hsq : ‖(φ k).toLp 2 volume - f‖ ^ 2 ≤ ((2⁻¹ : ℝ) ^ k) ^ 2 := by
        gcongr; exact (hφ k).le
      refine hsq.trans_eq ?_
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have hsum_out : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∑' k : ℕ, ∫⁻ t : ℝ,
        ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume ∂volume ≠ ∞ := by
    rw [lintegral_tsum hmeas_out]
    have hle : ∑' k : ℕ, ∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ t : ℝ,
        ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume ∂volume ≤
        ∑' k : ℕ, ENNReal.ofReal (‖Td‖ ^ 2 * (4⁻¹ : ℝ) ^ k) := by
      refine tsum_le_tsum fun k ↦ ?_
      rw [lintegral_sq_slice_eq_eLpNorm_sq j (Td ((φ k).toLp 2 volume) - Td f)]
      have hnorm : eLpNorm (Td ((φ k).toLp 2 volume) - Td f : Lp F 2 volume) 2 volume =
          ENNReal.ofReal ‖Td ((φ k).toLp 2 volume) - Td f‖ := by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_ne_top]
      rw [hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, ← map_sub]
      have hop : ‖Td ((φ k).toLp 2 volume - f)‖ ≤ ‖Td‖ * (2⁻¹ : ℝ) ^ k :=
        (Td.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hφ k).le (norm_nonneg _))
      have hsq : ‖Td ((φ k).toLp 2 volume - f)‖ ^ 2 ≤ (‖Td‖ * (2⁻¹ : ℝ) ^ k) ^ 2 := by gcongr
      refine hsq.trans_eq ?_
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
    exact ENNReal.ofReal_ne_top
  have hae_sub_in : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ k : ℕ, ∀ᵐ t : ℝ ∂volume,
      ((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y)) =
        φ k ((coordSplitEquiv j).symm (t, y)) - f ((coordSplitEquiv j).symm (t, y)) := by
    rw [ae_all_iff]
    intro k
    have h1 : (((φ k).toLp 2 volume - f : Lp F 2 volume) :
        EuclideanSpace ℝ (Fin (n + 1)) → F) =ᵐ[volume] fun x ↦ φ k x - f x := by
      filter_upwards [Lp.coeFn_sub ((φ k).toLp 2 volume) f,
        (φ k).coeFn_toLp (p := 2) two_ne_zero volume] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have h2 := (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving.ae_eq_comp h1
    have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp h2
    exact Measure.ae_ae_of_ae_prod h3
  have hae_sub_out : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ k : ℕ, ∀ᵐ t : ℝ ∂volume,
      (Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y)) =
        Td ((φ k).toLp 2 volume) ((coordSplitEquiv j).symm (t, y)) -
          Td f ((coordSplitEquiv j).symm (t, y)) := by
    rw [ae_all_iff]
    intro k
    have h1 : ((Td ((φ k).toLp 2 volume) - Td f : Lp F 2 volume) :
        EuclideanSpace ℝ (Fin (n + 1)) → F) =ᵐ[volume]
        fun x ↦ Td ((φ k).toLp 2 volume) x - Td f x := Lp.coeFn_sub _ _
    have h2 := (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving.ae_eq_comp h1
    have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae_eq_comp h2
    exact Measure.ae_ae_of_ae_prod h3
  have hmeas_sum_in : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑' k : ℕ, ∫⁻ t : ℝ,
        ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ) ∂volume)
      volume :=
    AEMeasurable.tsum hmeas_in
  have hmeas_sum_out : AEMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑' k : ℕ, ∫⁻ t : ℝ,
        ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ) ∂volume)
      volume :=
    AEMeasurable.tsum hmeas_out
  have hsch_all : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ k : ℕ,
      (fun t : ℝ ↦ Td ((φ k).toLp 2 volume) ((coordSplitEquiv j).symm (t, y))) =ᵐ[volume]
        (T1 ((schwartz_slice_memLp_two j (φ k) y).toLp _) : ℝ → F) :=
    ae_all_iff.2 fun k ↦ ae_slice_fourierMultiplierCLM_liftCoord_schwartz j m (φ k)
  filter_upwards [ae_memLp_two_slice_coord j f, ae_memLp_two_slice_coord j (Td f),
    ae_lt_top' hmeas_sum_in hsum_in, ae_lt_top' hmeas_sum_out hsum_out,
    hae_sub_in, hae_sub_out, hsch_all]
    with y hf_y hTf_y hfin_in hfin_out hsub_in hsub_out hsch
  refine ⟨hf_y, ?_⟩
  let u : ℕ → Lp F 2 (volume : Measure ℝ) :=
    fun k ↦ (schwartz_slice_memLp_two j (φ k) y).toLp _
  let f0 : Lp F 2 (volume : Measure ℝ) := hf_y.toLp _
  let g0 : Lp F 2 (volume : Measure ℝ) := hTf_y.toLp _
  have hu_tend : Tendsto u atTop (𝓝 f0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_zero : Tendsto (fun k : ℕ ↦
        ∫⁻ t : ℝ, ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume)
        atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin_in.ne
    have hnorm_eq : ∀ k : ℕ, ‖u k - f0‖ =
        ((∫⁻ t : ℝ, ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
            ∂volume) ^ (2⁻¹ : ℝ)).toReal := fun k ↦ by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat, one_div]
      congr 2
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u k) f0, (schwartz_slice_memLp_two j (φ k) y).coeFn_toLp,
        hf_y.coeFn_toLp, hsub_in k] with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    simp_rw [hnorm_eq]
    have hrpow : Tendsto (fun k : ℕ ↦
        (∫⁻ t : ℝ, ‖((φ k).toLp 2 volume - f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume) ^ (2⁻¹ : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
        (ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).continuousAt.tendsto.comp ht_zero
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrpow
  have hTu_tend1 : Tendsto (fun k ↦ T1 (u k)) atTop (𝓝 (T1 f0)) :=
    T1.continuous.continuousAt.tendsto.comp hu_tend
  have hTu_tend2 : Tendsto (fun k ↦ T1 (u k)) atTop (𝓝 g0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_zero : Tendsto (fun k : ℕ ↦
        ∫⁻ t : ℝ, ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin_out.ne
    have hnorm_eq : ∀ k : ℕ, ‖T1 (u k) - g0‖ =
        ((∫⁻ t : ℝ, ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume) ^ (2⁻¹ : ℝ)).toReal := fun k ↦ by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat, one_div]
      congr 2
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (T1 (u k)) g0, hsch k, hTf_y.coeFn_toLp, hsub_out k]
        with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, ← h2, h3, h4]
    simp_rw [hnorm_eq]
    have hrpow : Tendsto (fun k : ℕ ↦
        (∫⁻ t : ℝ, ‖(Td ((φ k).toLp 2 volume) - Td f) ((coordSplitEquiv j).symm (t, y))‖ₑ ^ (2 : ℝ)
          ∂volume) ^ (2⁻¹ : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] using
        (ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).continuousAt.tendsto.comp ht_zero
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrpow
  have huniq : g0 = T1 f0 := tendsto_nhds_unique hTu_tend2 hTu_tend1
  filter_upwards [hTf_y.coeFn_toLp] with t ht
  rw [← ht]
  exact congrFun (congrArg (fun x : Lp F 2 (volume : Measure ℝ) ↦ (x : ℝ → F)) huniq) t

end CoordSlicing

/-! ### Tonelli Lifting and Coordinate-Wise Multiplier Inequalities -/

section CoordBounds

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Tonelli lifting of $L^p$ inequalities from one-dimensional slices along coordinate $j$ to
$\mathbb{R}^{n + 1}$, for $0 < p < \infty$. -/
theorem eLpNorm_le_of_ae_slice_coordSplitEquiv {n : ℕ} (j : Fin (n + 1)) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    {A B : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞}
    (hA : AEMeasurable A volume) (hB : AEMeasurable B volume)
    (hslice : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      eLpNorm (fun t : ℝ ↦ A ((coordSplitEquiv j).symm (t, y))) p volume ≤
        C * eLpNorm (fun t : ℝ ↦ B ((coordSplitEquiv j).symm (t, y))) p volume) :
    eLpNorm A p volume ≤ C * eLpNorm B p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hA_comp : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      A ((coordSplitEquiv j).symm p)) ((volume : Measure ℝ).prod volume) :=
    hA.comp_quasiMeasurePreserving (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving
  have hB_comp : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      B ((coordSplitEquiv j).symm p)) ((volume : Measure ℝ).prod volume) :=
    hB.comp_quasiMeasurePreserving (measurePreserving_coordSplitEquiv_symm j).quasiMeasurePreserving
  have hA_slice : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      AEStronglyMeasurable (fun t : ℝ ↦ A ((coordSplitEquiv j).symm (t, y))) volume :=
    hA_comp.aestronglyMeasurable.prodMk_right
  have hB_slice : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      AEStronglyMeasurable (fun t : ℝ ↦ B ((coordSplitEquiv j).symm (t, y))) volume :=
    hB_comp.aestronglyMeasurable.prodMk_right
  have hpow : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
      ∫⁻ t : ℝ, A ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ≤
        C ^ p.toReal * ∫⁻ t : ℝ, B ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume := by
    filter_upwards [hslice, hA_slice, hB_slice] with y hy hAy hBy
    have h1 := ENNReal.rpow_le_rpow hy hp_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hAy,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hBy,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h1
    simpa only [eNorm_eq_self] using h1
  have hint : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ t : ℝ, A ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume ≤
      C ^ p.toReal * ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ∫⁻ t : ℝ, B ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume := by
    calc ∫⁻ y, ∫⁻ t, A ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume
        ≤ ∫⁻ y, C ^ p.toReal *
            ∫⁻ t, B ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume :=
          lintegral_mono_ae hpow
      _ = C ^ p.toReal * ∫⁻ y,
            ∫⁻ t, B ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume :=
          lintegral_const_mul'' _ ((hB_comp.pow_const p.toReal).lintegral_prod_left')
  have hrewA : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ t : ℝ, A ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume =
      ∫⁻ x : EuclideanSpace ℝ (Fin (n + 1)), A x ^ p.toReal ∂volume := by
    rw [← lintegral_prod_symm (f := fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
        A ((coordSplitEquiv j).symm z) ^ p.toReal) (hA_comp.pow_const p.toReal),
      (measurePreserving_coordSplitEquiv_symm j).lintegral_comp_emb
        (coordSplitEquiv j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ A x ^ p.toReal)]
  have hrewB : ∫⁻ y : EuclideanSpace ℝ (Fin n),
      ∫⁻ t : ℝ, B ((coordSplitEquiv j).symm (t, y)) ^ p.toReal ∂volume ∂volume =
      ∫⁻ x : EuclideanSpace ℝ (Fin (n + 1)), B x ^ p.toReal ∂volume := by
    rw [← lintegral_prod_symm (f := fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦
        B ((coordSplitEquiv j).symm z) ^ p.toReal) (hB_comp.pow_const p.toReal),
      (measurePreserving_coordSplitEquiv_symm j).lintegral_comp_emb
        (coordSplitEquiv j).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ B x ^ p.toReal)]
  rw [hrewA, hrewB] at hint
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hA.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hB.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, A x ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (C ^ p.toReal * ∫⁻ x, B x ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hint (one_div_pos.2 hp_pos).le
    _ = C * (∫⁻ x, B x ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hp_pos).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

variable (F) in
/-- Coordinate-$j$ half-line frequency projection onto $\{\xi \in \mathbb{R}^d \mid a < \xi_j\}$. -/
def halfLineProjCoord {d : ℕ} (j : Fin d) (a : ℝ) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM F
    (indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | a < ξ j}
      (measurableSet_lt measurable_const
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable))

lemma halfLineProjCoord_def {d : ℕ} (j : Fin d) (a : ℝ) :
    halfLineProjCoord F j a =
      Lp.fourierMultiplierCLM F
        (indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | a < ξ j}
          (measurableSet_lt measurable_const
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable)) := by
  simp [halfLineProjCoord]

variable (F) in
/-- Coordinate-$j$ sharp dyadic frequency projection onto
$\{\xi \in \mathbb{R}^d \mid \xi_j \in I_\iota\}$. -/
def sharpDyadicCoord {d : ℕ} (j : Fin d) (ι : ℤ × Bool) :
    Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.fourierMultiplierCLM F
    (indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | ξ j ∈ dyadicInterval1D ι}
      ((measurableSet_dyadicInterval1D ι).preimage
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable))

lemma sharpDyadicCoord_def {d : ℕ} (j : Fin d) (ι : ℤ × Bool) :
    sharpDyadicCoord F j ι =
      Lp.fourierMultiplierCLM F
        (indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | ξ j ∈ dyadicInterval1D ι}
          ((measurableSet_dyadicInterval1D ι).preimage
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable)) := by
  simp [sharpDyadicCoord]

private lemma indicatorSymbolLp_coordGt_eq_coordHalfLineLp {d : ℕ} (j : Fin d) (a : ℝ) :
    indicatorSymbolLp {ξ : EuclideanSpace ℝ (Fin d) | a < ξ j}
        (measurableSet_lt measurable_const
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable) =
      coordHalfLineLp d j a := by
  apply Lp.ext
  filter_upwards [coeFn_indicatorSymbolLp _ _, coeFn_coordHalfLineLp d j a] with ξ h1 h2
  rw [h1, h2, halfLineIndicator_apply, Set.indicator_apply]
  simp

/-- Vector-valued coordinate-$j$ half-line projection bound on $\mathbb{R}^d$ for any complex
Hilbert space $F$ and $1 < p < \infty$. -/
theorem exists_eLpNorm_vector_halfLineProjCoord_le {d : ℕ} (j : Fin d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (a : Fin m → ℝ)
      (g : Fin m → Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (fun x ↦ (∑ i : Fin m, ‖halfLineProjCoord F j (a i) (g i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤
        C * eLpNorm (fun x ↦ (∑ i : Fin m, ‖g i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_coordHalfLine_family_le d j (F := F) hp hp_top
  refine ⟨C, fun m a g ↦ ?_⟩
  simpa only [halfLineProjCoord, indicatorSymbolLp_coordGt_eq_coordHalfLineLp] using
    hC (Finset.univ : Finset (Fin m)) a g

/-- Coordinate-$j$ sharp dyadic Littlewood–Paley forward inequality on $\mathbb{R}^d$ for any
complex Hilbert space $F$ and $1 < p < \infty$. -/
theorem exists_eLpNorm_sharpDyadicCoord_le {d : ℕ} (j : Fin d) {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      eLpNorm (fun x ↦ (∑' ι : ℤ × Bool, ‖sharpDyadicCoord F j ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p
        volume ≤ C * eLpNorm f p volume := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_sharpDyadic1D_le (F := F) hp hp_top
    refine ⟨C, fun f ↦ ?_⟩
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hA_meas : AEMeasurable
        (fun x ↦ (∑' ι : ℤ × Bool, ‖sharpDyadicCoord F j ι f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
      (AEMeasurable.tsum fun ι ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    have hB_meas : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume := (Lp.aestronglyMeasurable f).eNorm
    rw [← eLpNorm_eNorm (f : EuclideanSpace ℝ (Fin (n + 1)) → F) (Lp.aestronglyMeasurable f)]
    refine eLpNorm_le_of_ae_slice_coordSplitEquiv j hp0 hp_top hA_meas hB_meas ?_
    have hslice_all : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ ι : ℤ × Bool,
        ∃ (hf : MemLp (fun t : ℝ ↦ f ((coordSplitEquiv j).symm (t, y))) 2 volume),
          (fun t : ℝ ↦ sharpDyadicCoord F j ι f ((coordSplitEquiv j).symm (t, y))) =ᵐ[volume]
            (sharpDyadic1D F ι (hf.toLp _) : ℝ → F) := by
      rw [ae_all_iff]
      intro ι
      have hsym : sharpDyadicCoord F j ι =
          Lp.fourierMultiplierCLM F
            (liftCoordSymbolLp j (indicatorSymbolLp (dyadicInterval1D ι)
              (measurableSet_dyadicInterval1D ι))) := by
        rw [sharpDyadicCoord_def, liftCoordSymbolLp_indicator j (measurableSet_dyadicInterval1D ι)]
      rw [hsym]
      simpa only [sharpDyadic1D_def] using ae_slice_fourierMultiplierCLM_liftCoord j
        (indicatorSymbolLp (dyadicInterval1D ι) (measurableSet_dyadicInterval1D ι)) f
    filter_upwards [ae_memLp_two_slice_coord j f, hslice_all] with y hf_y hsy
    have hsy' : ∀ ι : ℤ × Bool,
        (fun t : ℝ ↦ sharpDyadicCoord F j ι f ((coordSplitEquiv j).symm (t, y))) =ᵐ[volume]
          (sharpDyadic1D F ι (hf_y.toLp _) : ℝ → F) := fun ι ↦ by
      obtain ⟨hf', h'⟩ := hsy ι
      have hlp : hf'.toLp (fun t : ℝ ↦ f ((coordSplitEquiv j).symm (t, y))) =
          hf_y.toLp (fun t : ℝ ↦ f ((coordSplitEquiv j).symm (t, y))) := rfl
      rwa [hlp] at h'
    have hLHS : eLpNorm (fun t : ℝ ↦
          (∑' ι : ℤ × Bool, ‖sharpDyadicCoord F j ι f ((coordSplitEquiv j).symm (t, y))‖ₑ ^ 2) ^
            (2⁻¹ : ℝ)) p volume =
        eLpNorm (fun t : ℝ ↦
          (∑' ι : ℤ × Bool, ‖sharpDyadic1D F ι (hf_y.toLp _) t‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_all_iff.2 hsy'] with t ht
      congr 1
      exact tsum_congr fun ι ↦ by rw [ht ι]
    have hRHS : eLpNorm (fun t : ℝ ↦ ‖f ((coordSplitEquiv j).symm (t, y))‖ₑ) p volume =
        eLpNorm (hf_y.toLp _) p volume := by
      rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hf_y.coeFn_toLp] with t ht
      rw [ht]
    rw [hLHS, hRHS]
    exact hC (hf_y.toLp _)

end CoordBounds

end TauCeti.PDE
