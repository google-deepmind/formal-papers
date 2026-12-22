module

public import PaperLib.Analysis.FockSpace.ProductFock
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal Bergman Projection, Minimal-L² Extension, and Model Kernels on Fock Spaces

For `α > 0` and `m ≤ n`, develops subspace restriction, the vanishing and orthogonal Bergman
subspaces, minimal-`L²` holomorphic extension, and explicit model Schwartz kernels on
`Complex.MultiBargmannFockSpace α n`.

## Main declarations

- `Complex.fockSubspaceIncl`, `Complex.fockTangentialProj`, `Complex.fockNormalProj`,
  `Complex.fockRestrictCLM`
- `Complex.vanishingFockSubmodule`, `Complex.orthogonalFockSubmodule`,
  `Complex.orthogonalFockProjection`, `Complex.fockExtensionLI`
- `Complex.adjoint_fockRestrictCLM`, `Complex.norm_fockExtensionLI_le`,
  `Complex.norm_fockExtensionLI_eq_iff`,
  `Complex.integral_norm_sq_fockExtensionLI_semiclassical`,
  `Complex.sSup_norm_fockExtensionLI_weight_eq`
- `Complex.multiFockKernel`, `Complex.modelBergmanKernel`,
  `Complex.modelOrthogonalBergmanKernel`, `Complex.modelExtensionKernel`

## References

* Siarhei Finski, *Semiclassical Ohsawa-Takegoshi extension theorem and asymptotics of the
  orthogonal Bergman kernel*, arXiv:2109.06851 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace
open scoped Real ENNReal ComplexConjugate

namespace Complex

/-! ### 1. Subspace Embedding, Coordinate Projections, and Restriction -/

/-- Zero-extension embedding of `Fin m → ℂ` into the first `m` coordinates of `Fin n → ℂ`. -/
@[expose] def fockSubspaceIncl (m n : ℕ) (zY : Fin m → ℂ) : Fin n → ℂ :=
  fun i ↦ if h : i.val < m then zY ⟨i.val, h⟩ else 0

theorem fockSubspaceIncl_def (m n : ℕ) (zY : Fin m → ℂ) :
    fockSubspaceIncl m n zY = fun i : Fin n ↦ if h : i.val < m then zY ⟨i.val, h⟩ else 0 := rfl

@[simp, grind =] theorem fockSubspaceIncl_apply (m n : ℕ) (zY : Fin m → ℂ) (i : Fin n) :
    fockSubspaceIncl m n zY i = if h : i.val < m then zY ⟨i.val, h⟩ else 0 := rfl

/-- On tangential indices `i.1 < m`, `fockSubspaceIncl m n zY i = zY ⟨i.1, hi⟩`. -/
theorem fockSubspaceIncl_apply_lt (m n : ℕ) (zY : Fin m → ℂ) {i : Fin n} (hi : i.val < m) :
    fockSubspaceIncl m n zY i = zY ⟨i.val, hi⟩ := dite_eq_left hi

/-- On normal indices `m ≤ i.1`, `fockSubspaceIncl m n zY i = 0`. -/
theorem fockSubspaceIncl_apply_ge (m n : ℕ) (zY : Fin m → ℂ) {i : Fin n} (hi : m ≤ i.val) :
    fockSubspaceIncl m n zY i = 0 := dite_eq_right (not_lt.mpr hi)

/-- `fockSubspaceIncl m n` is holomorphic on `Fin m → ℂ`. -/
@[fun_prop] theorem differentiable_fockSubspaceIncl (m n : ℕ) :
    Differentiable ℂ (fockSubspaceIncl m n) :=
  differentiable_pi.mpr fun i ↦ by
    by_cases hi : i.val < m
    · rw [show (fun zY ↦ fockSubspaceIncl m n zY i) = fun zY ↦ zY ⟨i.val, hi⟩ from
        funext fun _ ↦ dite_eq_left hi]; exact differentiable_apply (⟨i.val, hi⟩ : Fin m)
    · rw [show (fun zY ↦ fockSubspaceIncl m n zY i) = fun _ ↦ 0 from
        funext fun _ ↦ dite_eq_right hi]; exact differentiable_const 0

/-- Tangential coordinate projection `Fin n → ℂ` to `Fin m → ℂ` for `m ≤ n`. -/
@[expose] def fockTangentialProj {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) : Fin m → ℂ :=
  fun i ↦ z (Fin.castLE hm i)

theorem fockTangentialProj_def {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) :
    fockTangentialProj hm z = fun i : Fin m ↦ z (Fin.castLE hm i) := rfl

@[simp, grind =] theorem fockTangentialProj_apply {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ)
    (i : Fin m) : fockTangentialProj hm z i = z (Fin.castLE hm i) := rfl

/-- `fockTangentialProj hm` is holomorphic on `Fin n → ℂ`. -/
@[fun_prop] theorem differentiable_fockTangentialProj {m n : ℕ} (hm : m ≤ n) :
    Differentiable ℂ (fockTangentialProj hm) :=
  differentiable_pi.mpr fun i ↦ differentiable_apply (Fin.castLE hm i)

/-- Normal coordinate projection `Fin n → ℂ` to `Fin (n - m) → ℂ` for `m ≤ n`. -/
@[expose] def fockNormalProj {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) : Fin (n - m) → ℂ :=
  fun j ↦ z ⟨m + j.val, by omega⟩

theorem fockNormalProj_def {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) :
    fockNormalProj hm z = fun j : Fin (n - m) ↦ z ⟨m + j.val, by omega⟩ := rfl

@[simp, grind =] theorem fockNormalProj_apply {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ)
    (j : Fin (n - m)) : fockNormalProj hm z j = z ⟨m + j.val, by omega⟩ := rfl

/-- `fockNormalProj hm` is holomorphic on `Fin n → ℂ`. -/
@[fun_prop] theorem differentiable_fockNormalProj {m n : ℕ} (hm : m ≤ n) :
    Differentiable ℂ (fockNormalProj hm) :=
  differentiable_pi.mpr fun j ↦ differentiable_apply (⟨m + j.val, by omega⟩ : Fin n)

@[simp, grind =] theorem fockTangentialProj_fockSubspaceIncl {m n : ℕ} (hm : m ≤ n)
    (zY : Fin m → ℂ) : fockTangentialProj hm (fockSubspaceIncl m n zY) = zY :=
  funext fun i ↦ dite_eq_left i.isLt

@[simp, grind =] theorem fockNormalProj_fockSubspaceIncl {m n : ℕ} (hm : m ≤ n)
    (zY : Fin m → ℂ) : fockNormalProj hm (fockSubspaceIncl m n zY) = 0 :=
  funext fun j ↦ dite_eq_right (not_lt.mpr (Nat.le_add_right m j.val))

private def finSplitEquiv {m n : ℕ} (hm : m ≤ n) : Fin n ≃ Fin m ⊕ Fin (n - m) where
  toFun i := if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
  invFun := Sum.elim (Fin.castLE hm) (fun j ↦ ⟨m + j.val, by omega⟩)
  left_inv i := by
    dsimp only; split_ifs with h
    · rfl
    · ext; dsimp only [Sum.elim_inr]; omega
  right_inv
    | Sum.inl i => by
      dsimp only [Sum.elim_inl]; exact dite_eq_left (show (Fin.castLE hm i).val < m from i.isLt)
    | Sum.inr j => by
      dsimp only [Sum.elim_inr]
      rw [dite_eq_right (not_lt.mpr (Nat.le_add_right m j.val))]; congr 1; ext; simp

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : m ≤ n) (f : Fin n → M) :
    (∑ i : Fin n, f i) =
      (∑ i : Fin m, f (Fin.castLE hm i)) + ∑ j : Fin (n - m), f ⟨m + j.val, by omega⟩ := by
  rw [← (finSplitEquiv hm).symm.sum_comp, Fintype.sum_sum_type]; rfl

private lemma prod_fin_split {M : Type*} [CommMonoid M] {m n : ℕ} (hm : m ≤ n) (f : Fin n → M) :
    (∏ i : Fin n, f i) =
      (∏ i : Fin m, f (Fin.castLE hm i)) * ∏ j : Fin (n - m), f ⟨m + j.val, by omega⟩ := by
  rw [← (finSplitEquiv hm).symm.prod_comp, Fintype.prod_sum_type]; rfl

/-- Orthogonal splitting of the Euclidean squared norm into tangential and normal parts. -/
theorem sum_norm_sq_eq_tangential_add_normal {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) :
    (∑ i : Fin n, ‖z i‖ ^ 2) = (∑ i : Fin m, ‖fockTangentialProj hm z i‖ ^ 2) +
      ∑ j : Fin (n - m), ‖fockNormalProj hm z j‖ ^ 2 := sum_fin_split hm (fun i ↦ ‖z i‖ ^ 2)

private def splitCoordEquiv {m n : ℕ} (hm : m ≤ n) :
    (Fin n → ℂ) ≃ᵐ (Fin m → ℂ) × (Fin (n - m) → ℂ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finSplitEquiv hm)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℂ))

private lemma splitCoordEquiv_fst {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) :
    (splitCoordEquiv hm z).1 = fockTangentialProj hm z := by
  ext i; have h : finSplitEquiv hm (Fin.castLE hm i) = Sum.inl i :=
    dite_eq_left (show (Fin.castLE hm i).val < m from i.isLt)
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finSplitEquiv hm) z) (Sum.inl i) = _
  rw [← h, MeasurableEquiv.piCongrLeft_apply_apply]; rfl

private lemma splitCoordEquiv_symm_apply {m n : ℕ} (hm : m ≤ n) (zY : Fin m → ℂ)
    (u : Fin (n - m) → ℂ) (i : Fin n) : (splitCoordEquiv hm).symm (zY, u) i =
      if h : i.val < m then zY ⟨i.val, h⟩ else u ⟨i.val - m, by omega⟩ := by
  change Sum.elim zY u (finSplitEquiv hm i) = _; dsimp only [finSplitEquiv, Equiv.coe_fn_mk]
  split_ifs <;> rfl

private lemma splitCoordEquiv_symm_zero {m n : ℕ} (hm : m ≤ n) (zY : Fin m → ℂ) :
    (splitCoordEquiv hm).symm (zY, 0) = fockSubspaceIncl m n zY := by
  ext i; rw [splitCoordEquiv_symm_apply, fockSubspaceIncl_apply]; split_ifs <;> rfl

private lemma diff_splitCoordEquiv_symm_right {m n : ℕ} (hm : m ≤ n) (zY : Fin m → ℂ) :
    Differentiable ℂ (fun u : Fin (n - m) → ℂ ↦ (splitCoordEquiv hm).symm (zY, u)) :=
  differentiable_pi.mpr fun i ↦ by
    rw [show (fun u ↦ (splitCoordEquiv hm).symm (zY, u) i) =
      if h : i.val < m then fun _ ↦ zY ⟨i.val, h⟩ else fun u ↦ u ⟨i.val - m, by omega⟩ from
      funext fun u ↦ by rw [splitCoordEquiv_symm_apply]; split_ifs <;> rfl]
    split_ifs
    · exact differentiable_const _
    · exact differentiable_apply _

private lemma mp_splitCoordEquiv {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    MeasurePreserving (splitCoordEquiv hm) (gaussianPiMeasure α n)
      ((gaussianPiMeasure α m).prod (gaussianPiMeasure α (n - m))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finSplitEquiv hm))
      (Measure.pi fun _ : Fin n ↦ gaussianPlanarMeasure α)
      (Measure.pi fun _ : Fin m ⊕ Fin (n - m) ↦ gaussianPlanarMeasure α) := by
    simpa using measurePreserving_piCongrLeft
      (μ := fun _ : Fin m ⊕ Fin (n - m) ↦ gaussianPlanarMeasure α) (finSplitEquiv hm)
  simpa only [gaussianPiMeasure_def, splitCoordEquiv, MeasurableEquiv.coe_trans] using
    (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin (n - m) ↦ gaussianPlanarMeasure α)).comp h1

private lemma restrict_memLp_and_norm_sq_le {α : ℝ} [hα : Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (f : MultiBargmannFockSpace α n) :
    MemLp (fun zY : Fin m → ℂ ↦ f (fockSubspaceIncl m n zY)) 2 (gaussianPiMeasure α m) ∧
      (∫ zY : Fin m → ℂ, ‖f (fockSubspaceIncl m n zY)‖ ^ 2 ∂gaussianPiMeasure α m) ≤ ‖f‖ ^ 2 := by
  have hmp := (mp_splitCoordEquiv (α := α) hm).symm
  have hprod : Integrable (fun p : (Fin m → ℂ) × (Fin (n - m) → ℂ) ↦
      ‖f ((splitCoordEquiv hm).symm p)‖ ^ 2)
      ((gaussianPiMeasure α m).prod (gaussianPiMeasure α (n - m))) :=
    (hmp.integrable_comp_emb (splitCoordEquiv hm).symm.measurableEmbedding).mpr f.integrable_norm_sq
  have hae : ∀ᵐ zY ∂gaussianPiMeasure α m, ‖f (fockSubspaceIncl m n zY)‖ ^ 2 ≤
      ∫ u : Fin (n - m) → ℂ, ‖f ((splitCoordEquiv hm).symm (zY, u))‖ ^ 2
        ∂gaussianPiMeasure α (n - m) := by
    filter_upwards [hprod.prod_right_ae] with zY hzY
    have hdiff := f.differentiable.comp (diff_splitCoordEquiv_symm_right hm zY)
    let fs : MultiBargmannFockSpace α (n - m) := MultiBargmannFockSpace.ofEntire hdiff
      ((memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable).mpr hzY)
    have hsq : ‖fs 0‖ ^ 2 ≤ ‖fs‖ ^ 2 := by
      simpa [holomorphicTaylorCoeff_zero] using
        le_hasSum fs.hasSum_holomorphicTaylorCoeff_norm_sq 0 fun β _ ↦ by have := hα.out; positivity
    rw [fs.norm_sq_eq_integral] at hsq; simpa [fs, splitCoordEquiv_symm_zero] using hsq
  have hcont : Continuous (fun zY : Fin m → ℂ ↦ f (fockSubspaceIncl m n zY)) :=
    f.continuous.comp (differentiable_fockSubspaceIncl m n).continuous
  have hint : Integrable (fun zY : Fin m → ℂ ↦ ‖f (fockSubspaceIncl m n zY)‖ ^ 2)
      (gaussianPiMeasure α m) :=
    hprod.integral_prod_left.mono' (hcont.norm.aestronglyMeasurable.pow 2) <| by
      filter_upwards [hae] with zY hzY; rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint, ?_⟩
  rw [f.norm_sq_eq_integral, ← hmp.integral_comp (splitCoordEquiv hm).symm.measurableEmbedding
    (fun z ↦ ‖f z‖ ^ 2), integral_prod _ hprod]
  exact integral_mono_ae hint hprod.integral_prod_left hae

/-- Contractive holomorphic restriction operator
`fockRestrictCLM α hm : MultiBargmannFockSpace α n →L[ℂ] MultiBargmannFockSpace α m`. -/
def fockRestrictCLM (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    MultiBargmannFockSpace α n →L[ℂ] MultiBargmannFockSpace α m :=
  LinearMap.mkContinuous
    { toFun f := MultiBargmannFockSpace.ofEntire
        (f.differentiable.comp (differentiable_fockSubspaceIncl m n))
        (restrict_memLp_and_norm_sq_le hm f).1
      map_add' _ _ := by ext zY; simp
      map_smul' _ _ := by ext zY; simp }
    1 fun f ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg f)
      rw [MultiBargmannFockSpace.norm_sq_eq_integral]
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, MultiBargmannFockSpace.ofEntire_apply,
        Function.comp_def] using (restrict_memLp_and_norm_sq_le hm f).2

@[simp, grind =] theorem fockRestrictCLM_apply {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (f : MultiBargmannFockSpace α n) (zY : Fin m → ℂ) :
    fockRestrictCLM α hm f zY = f (fockSubspaceIncl m n zY) := by
  rw [fockRestrictCLM]; exact MultiBargmannFockSpace.ofEntire_apply
    (f.differentiable.comp (differentiable_fockSubspaceIncl m n))
    (restrict_memLp_and_norm_sq_le hm f).1 zY

/-- `fockRestrictCLM α hm` is contractive: `‖fockRestrictCLM α hm f‖ ≤ ‖f‖`. -/
theorem norm_fockRestrictCLM_apply_le {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (f : MultiBargmannFockSpace α n) : ‖fockRestrictCLM α hm f‖ ≤ ‖f‖ :=
  ((fockRestrictCLM α hm).le_opNorm f).trans <| by
    rw [fockRestrictCLM]; simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg f)

/-! ### 2. Vanishing Subspace, Orthogonal Bergman Subspace, Extension, and Projection -/

/-- The closed vanishing subspace `H^{0, 0}` of functions vanishing along `ℂ^m × {0}`. -/
@[expose] def vanishingFockSubmodule (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    Submodule ℂ (MultiBargmannFockSpace α n) := LinearMap.ker (fockRestrictCLM α hm).toLinearMap

theorem vanishingFockSubmodule_def {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    vanishingFockSubmodule α hm = LinearMap.ker (fockRestrictCLM α hm).toLinearMap := rfl

@[simp, grind =] theorem mem_vanishingFockSubmodule_iff {α : ℝ} [Fact (0 < α)] {m n : ℕ}
    {hm : m ≤ n} {f : MultiBargmannFockSpace α n} :
    f ∈ vanishingFockSubmodule α hm ↔ ∀ zY : Fin m → ℂ, f (fockSubspaceIncl m n zY) = 0 := by
  rw [vanishingFockSubmodule_def, LinearMap.mem_ker]
  exact ⟨fun h zY ↦ by simpa [fockRestrictCLM_apply] using congrArg (fun g ↦ g zY) h,
    fun h ↦ by ext zY; simp [h zY]⟩

/-- `vanishingFockSubmodule α hm` is closed in `MultiBargmannFockSpace α n`. -/
theorem isClosed_vanishingFockSubmodule {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    IsClosed (vanishingFockSubmodule α hm : Set (MultiBargmannFockSpace α n)) :=
  (fockRestrictCLM α hm).isClosed_ker

/-- Orthogonal projection instance for `vanishingFockSubmodule α hm`. -/
instance instHasOrthogonalProjectionVanishingFockSubmodule (α : ℝ) [Fact (0 < α)] {m n : ℕ}
    (hm : m ≤ n) : (vanishingFockSubmodule α hm).HasOrthogonalProjection := by
  have : CompleteSpace (vanishingFockSubmodule α hm) :=
    (isClosed_vanishingFockSubmodule (α := α) hm).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal Bergman subspace `H^{0, ⊥} = (vanishingFockSubmodule α hm)ᗮ`. -/
@[expose] def orthogonalFockSubmodule (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    Submodule ℂ (MultiBargmannFockSpace α n) := (vanishingFockSubmodule α hm)ᗮ

theorem orthogonalFockSubmodule_def {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    orthogonalFockSubmodule α hm = (vanishingFockSubmodule α hm)ᗮ := rfl

/-- `orthogonalFockSubmodule α hm` is closed in `MultiBargmannFockSpace α n`. -/
theorem isClosed_orthogonalFockSubmodule {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    IsClosed (orthogonalFockSubmodule α hm : Set (MultiBargmannFockSpace α n)) :=
  Submodule.isClosed_orthogonal (vanishingFockSubmodule α hm)

/-- Orthogonal projection instance for `orthogonalFockSubmodule α hm`. -/
instance instHasOrthogonalProjectionOrthogonalFockSubmodule (α : ℝ) [Fact (0 < α)] {m n : ℕ}
    (hm : m ≤ n) : (orthogonalFockSubmodule α hm).HasOrthogonalProjection := by
  have : CompleteSpace (orthogonalFockSubmodule α hm) :=
    (isClosed_orthogonalFockSubmodule (α := α) hm).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

private lemma memLp_comp_tang {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) :
    MemLp (fun z : Fin n → ℂ ↦ g (fockTangentialProj hm z)) 2 (gaussianPiMeasure α n) := by
  have hcont : Continuous (fun z : Fin n → ℂ ↦ g (fockTangentialProj hm z)) :=
    g.continuous.comp (differentiable_fockTangentialProj hm).continuous
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  exact (((mp_splitCoordEquiv (α := α) hm).integrable_comp_emb
    (splitCoordEquiv hm).measurableEmbedding).mpr
    (g.integrable_norm_sq.comp_fst (gaussianPiMeasure α (n - m)))).congr
    (ae_of_all _ fun z ↦ by dsimp only [Function.comp_def]; rw [splitCoordEquiv_fst])

/-- The cylindrical minimal-`L²` holomorphic extension linear isometry
`fockExtensionLI α hm : MultiBargmannFockSpace α m →ₗᵢ[ℂ] MultiBargmannFockSpace α n`. -/
def fockExtensionLI (α : ℝ) [hα : Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    MultiBargmannFockSpace α m →ₗᵢ[ℂ] MultiBargmannFockSpace α n where
  toFun g := MultiBargmannFockSpace.ofEntire
    (g.differentiable.comp (differentiable_fockTangentialProj hm)) (memLp_comp_tang hm g)
  map_add' _ _ := by ext z; simp
  map_smul' _ _ := by ext z; simp
  norm_map' g := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, MultiBargmannFockSpace.ofEntire_apply,
      Function.comp_def]
    rw [← (mp_splitCoordEquiv (α := α) hm).symm.integral_comp
      (splitCoordEquiv hm).symm.measurableEmbedding (fun z ↦ ‖g (fockTangentialProj hm z)‖ ^ 2),
      show (fun p : (Fin m → ℂ) × (Fin (n - m) → ℂ) ↦
          ‖g (fockTangentialProj hm ((splitCoordEquiv hm).symm p))‖ ^ 2) = fun p ↦ ‖g p.1‖ ^ 2 from
        funext fun p ↦ by rw [← splitCoordEquiv_fst hm, (splitCoordEquiv hm).apply_symm_apply],
      integral_prod _ (g.integrable_norm_sq.comp_fst (gaussianPiMeasure α (n - m)))]
    simp [Measure.real, gaussianPiMeasure_univ hα.out]

@[simp, grind =] theorem fockExtensionLI_apply {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) (z : Fin n → ℂ) :
    fockExtensionLI α hm g z = g (fockTangentialProj hm z) := by
  rw [fockExtensionLI]; exact MultiBargmannFockSpace.ofEntire_apply
    (g.differentiable.comp (differentiable_fockTangentialProj hm)) (memLp_comp_tang hm g) z

@[simp] theorem fockRestrictCLM_fockExtensionLI {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) :
    fockRestrictCLM α hm (fockExtensionLI α hm g) = g := by ext zY; simp

private lemma inner_eq_zero_of_fockExtensionLI {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) {v : MultiBargmannFockSpace α n}
    (hv : v ∈ vanishingFockSubmodule α hm) : ⟪v, fockExtensionLI α hm g⟫_ℂ = 0 := by
  rw [← inner_conj_symm, MultiBargmannFockSpace.inner_eq_integral]
  have hmp := (mp_splitCoordEquiv (α := α) hm).symm
  have hme := (splitCoordEquiv hm).symm.measurableEmbedding
  have hint := (hmp.integrable_comp_emb hme).mpr ((fockExtensionLI α hm g).integrable_conj_mul v)
  have hv_prod := (hmp.integrable_comp_emb hme).mpr v.integrable_norm_sq
  dsimp only [Function.comp_def] at hint hv_prod
  rw [← hmp.integral_comp hme (fun z ↦ conj (fockExtensionLI α hm g z) * v z),
    integral_prod _ hint, integral_eq_zero_of_ae ?_, map_zero]
  filter_upwards [hv_prod.prod_right_ae] with zY hzY
  have hc : ∀ u, fockExtensionLI α hm g ((splitCoordEquiv hm).symm (zY, u)) = g zY := fun u ↦ by
    rw [fockExtensionLI_apply, ← splitCoordEquiv_fst hm, (splitCoordEquiv hm).apply_symm_apply]
  simp_rw [hc, integral_const_mul]
  have hdiff := v.differentiable.comp (diff_splitCoordEquiv_symm_right hm zY)
  let vy : MultiBargmannFockSpace α (n - m) := MultiBargmannFockSpace.ofEntire hdiff
    ((memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable).mpr hzY)
  have hmean : (∫ u, v ((splitCoordEquiv hm).symm (zY, u)) ∂gaussianPiMeasure α (n - m)) =
      v (fockSubspaceIncl m n zY) := by
    simpa [vy, holomorphicTaylorCoeff_zero, splitCoordEquiv_symm_zero] using
      integral_conj_monomial_mul_fock_eq (α := α) 0 vy
  rw [hmean, mem_vanishingFockSubmodule_iff.mp hv zY, mul_zero]; rfl

/-- Every cylindrical extension `fockExtensionLI α hm g` lies in `orthogonalFockSubmodule α hm`. -/
theorem fockExtensionLI_mem_orthogonalFockSubmodule {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) : fockExtensionLI α hm g ∈ orthogonalFockSubmodule α hm :=
  (Submodule.mem_orthogonal _ _).mpr fun _ hv ↦ inner_eq_zero_of_fockExtensionLI hm g hv

/-- Characterization of `orthogonalFockSubmodule α hm`: `f ∈ H^{0, ⊥}` iff `f` depends only on
the tangential coordinates `fockTangentialProj hm z`. -/
theorem mem_orthogonalFockSubmodule_iff {α : ℝ} [Fact (0 < α)] {m n : ℕ} {hm : m ≤ n}
    {f : MultiBargmannFockSpace α n} :
    f ∈ orthogonalFockSubmodule α hm ↔
      ∃ g : MultiBargmannFockSpace α m, ∀ z : Fin n → ℂ, f z = g (fockTangentialProj hm z) := by
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · let g := fockRestrictCLM α hm f
    have hfp : f = fockExtensionLI α hm g := sub_eq_zero.mp <| inner_self_eq_zero.mp <|
      (Submodule.mem_orthogonal _ _).mp ((orthogonalFockSubmodule α hm).sub_mem hf
        (fockExtensionLI_mem_orthogonalFockSubmodule hm g)) _
        (mem_vanishingFockSubmodule_iff.mpr fun zY ↦ by simp [g])
    exact ⟨g, fun z ↦ by rw [hfp, fockExtensionLI_apply]⟩
  · rw [show f = fockExtensionLI α hm g from by ext z; rw [hg z, fockExtensionLI_apply]]
    exact fockExtensionLI_mem_orthogonalFockSubmodule hm g

/-- Monomial-coefficient characterization of `vanishingFockSubmodule α hm`. -/
theorem mem_vanishingFockSubmodule_iff_inner_monomial {α : ℝ} [hα : Fact (0 < α)] {m n : ℕ}
    {hm : m ≤ n} {f : MultiBargmannFockSpace α n} :
    f ∈ vanishingFockSubmodule α hm ↔
      ∀ β : Fin n → ℕ, (∀ i : Fin n, m ≤ i.val → β i = 0) → ⟪multiFockMonomial α n β, f⟫_ℂ = 0 := by
  refine ⟨fun hf β hβ ↦ ?_, fun horth ↦ mem_vanishingFockSubmodule_iff.mpr fun zY ↦ ?_⟩
  · have hβ0 : ∀ j : Fin (n - m), β ⟨m + j.val, by omega⟩ = 0 :=
      fun j ↦ hβ _ (Nat.le_add_right m j.val)
    have hmon : multiFockMonomial α n β ∈ orthogonalFockSubmodule α hm :=
      mem_orthogonalFockSubmodule_iff.mpr ⟨multiFockMonomial α m (fun i ↦ β (Fin.castLE hm i)),
        fun z ↦ by
          simp only [multiFockMonomial_apply, sum_fin_split hm, prod_fin_split hm, hβ0,
            Finset.sum_const_zero, add_zero, Nat.factorial_zero, Nat.cast_one,
            Finset.prod_const_one, mul_one, pow_zero]; rfl⟩
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ _).mp hmon f hf, map_zero]
  · have htaylor := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
      isCompleteReinhardt_univ f.differentiable.differentiableOn
      (mem_univ (fockSubspaceIncl m n zY))
    have hzero : ∀ β : Fin n → ℕ, (∏ j : Fin n, fockSubspaceIncl m n zY j ^ β j) •
        holomorphicTaylorCoeff (f : (Fin n → ℂ) → ℂ) 0 β = 0 := fun β ↦ by
      by_cases hβ : ∀ i : Fin n, m ≤ i.val → β i = 0
      · have hi := horth β hβ; rw [f.inner_multiFockMonomial_left β, div_eq_zero_iff] at hi
        have hpos := hα.out
        have hfacR : (0 : ℝ) < ∏ j : Fin n, ((β j).factorial : ℝ) :=
          Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hfacC : (∏ j : Fin n, ((β j).factorial : ℂ)) ≠ 0 := by exact_mod_cast hfacR.ne'
        rw [(mul_eq_zero.mp (hi.resolve_right (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_pos.mpr (by positivity)).ne'))).resolve_left hfacC, smul_zero]
      · push Not at hβ; obtain ⟨i, hi_ge, hi_ne⟩ := hβ
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [fockSubspaceIncl_apply_ge m n zY hi_ge, zero_pow hi_ne]), zero_smul]
    simp only [hzero] at htaylor; exact htaylor.unique hasSum_zero

private def orthogonalFockLpSubmodule (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    Submodule ℂ (Lp ℂ 2 (gaussianPiMeasure α n)) :=
  (orthogonalFockSubmodule α hm).map (multiBargmannFockSubmodule α n).subtype

private instance instHasOrthProjOrthFockLp (α : ℝ) [hα : Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    (orthogonalFockLpSubmodule α hm).HasOrthogonalProjection := by
  have : CompleteSpace (orthogonalFockLpSubmodule α hm) :=
    (((isClosed_multiBargmannFockSubmodule hα.out n).isClosedEmbedding_subtypeVal).isClosedMap _
      (isClosed_orthogonalFockSubmodule (α := α) hm)).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Orthogonal Bergman projection onto `H^{0, ⊥}` in `Lp ℂ 2 (gaussianPiMeasure α n)`. -/
def orthogonalFockProjection (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    Lp ℂ 2 (gaussianPiMeasure α n) →L[ℂ] Lp ℂ 2 (gaussianPiMeasure α n) :=
  (orthogonalFockLpSubmodule α hm).starProjection

/-- `orthogonalFockProjection α hm` is self-adjoint on `Lp ℂ 2 (gaussianPiMeasure α n)`. -/
theorem isSelfAdjoint_orthogonalFockProjection {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    IsSelfAdjoint (orthogonalFockProjection α hm) :=
  isSelfAdjoint_starProjection (orthogonalFockLpSubmodule α hm)

/-- Idempotence of `orthogonalFockProjection α hm` as a continuous linear operator. -/
theorem orthogonalFockProjection_comp_self {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    (orthogonalFockProjection α hm).comp (orthogonalFockProjection α hm) =
      orthogonalFockProjection α hm :=
  Submodule.starProjection_comp_starProjection_of_le (le_refl _)

@[simp] theorem orthogonalFockProjection_idem {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (u : Lp ℂ 2 (gaussianPiMeasure α n)) :
    orthogonalFockProjection α hm (orthogonalFockProjection α hm u) =
      orthogonalFockProjection α hm u :=
  congrArg (fun T ↦ T u) (orthogonalFockProjection_comp_self (α := α) hm)

/-- Factorization of `orthogonalFockProjection α hm` via `multiBargmannFockProjection`,
`fockRestrictCLM`, and `fockExtensionLI`. -/
theorem orthogonalFockProjection_apply_eq {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (u : Lp ℂ 2 (gaussianPiMeasure α n)) :
    orthogonalFockProjection α hm u =
      (fockExtensionLI α hm (fockRestrictCLM α hm (multiBargmannFockProjection α n u))).toLp := by
  let p := fockExtensionLI α hm (fockRestrictCLM α hm (multiBargmannFockProjection α n u))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨p, fockExtensionLI_mem_orthogonalFockSubmodule hm _, rfl⟩ fun w ⟨f, hf, hw⟩ ↦ ?_
  subst hw; let f' : MultiBargmannFockSpace α n := f
  have hf' : f' ∈ orthogonalFockSubmodule α hm := hf
  change ⟪u - p.toLp, f'.toLp⟫_ℂ = 0
  rw [← inner_conj_symm, inner_sub_right, ← inner_multiBargmannFockProjection_right,
    MultiBargmannFockSpace.inner_toLp, ← inner_sub_right, ← inner_conj_symm,
    (Submodule.mem_orthogonal _ _).mp hf' _ (mem_vanishingFockSubmodule_iff.mpr fun zY ↦ by
      simp [p]), map_zero, map_zero]

/-- Kernel characterization: `orthogonalFockProjection α hm u = 0` iff
`multiBargmannFockProjection α n u` vanishes along `ℂ^m × {0}`. -/
theorem orthogonalFockProjection_eq_zero_iff {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (u : Lp ℂ 2 (gaussianPiMeasure α n)) :
    orthogonalFockProjection α hm u = 0 ↔
      multiBargmannFockProjection α n u ∈ vanishingFockSubmodule α hm := by
  rw [orthogonalFockProjection_apply_eq,
    show (0 : Lp ℂ 2 (gaussianPiMeasure α n)) = (0 : MultiBargmannFockSpace α n).toLp from rfl,
    MultiBargmannFockSpace.toLp_injective.eq_iff,
    show fockExtensionLI α hm (fockRestrictCLM α hm (multiBargmannFockProjection α n u)) = 0 ↔
      fockRestrictCLM α hm (multiBargmannFockProjection α n u) = 0 from
      ⟨fun h ↦ by simpa using congrArg (fockRestrictCLM α hm) h, fun h ↦ by rw [h, map_zero]⟩]; rfl

/-- At `m = n`, `orthogonalFockProjection α le_rfl` coincides with `multiBargmannFockProjection`. -/
theorem orthogonalFockProjection_self (α : ℝ) [Fact (0 < α)] (n : ℕ) :
    orthogonalFockProjection α (le_refl n) =
      (multiBargmannFockSubmodule α n).subtypeL.comp (multiBargmannFockProjection α n) := by
  ext1 u; rw [orthogonalFockProjection_apply_eq]; congr 1; ext z
  simp only [fockExtensionLI_apply, fockRestrictCLM_apply]
  congr 1; ext i; exact fockSubspaceIncl_apply_lt n n _ i.isLt

/-! ### 3. Minimal-`L²` Optimality, Adjoint Identity, and Semiclassical / `L∞` Scaling -/

private lemma norm_sq_pyth_extension {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) {f : MultiBargmannFockSpace α n}
    (hf : fockRestrictCLM α hm f = g) :
    ‖f‖ ^ 2 = ‖fockExtensionLI α hm g‖ ^ 2 + ‖f - fockExtensionLI α hm g‖ ^ 2 := by
  have horth : ⟪fockExtensionLI α hm g, f - fockExtensionLI α hm g⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_eq_zero_of_fockExtensionLI hm g (mem_vanishingFockSubmodule_iff.mpr
      fun zY ↦ by
        have h := congrArg (fun k ↦ k zY) hf; simp only [fockRestrictCLM_apply] at h; simp [h]),
      map_zero]
  simpa only [sq, add_sub_cancel] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- Minimal-`L²` optimality: every holomorphic extension `f` of `g` satisfies
`‖fockExtensionLI α hm g‖ ≤ ‖f‖`. -/
theorem norm_fockExtensionLI_le {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) {f : MultiBargmannFockSpace α n}
    (hf : fockRestrictCLM α hm f = g) : ‖fockExtensionLI α hm g‖ ≤ ‖f‖ :=
  le_of_sq_le_sq (by
    have := norm_sq_pyth_extension hm g hf; have := sq_nonneg ‖f - fockExtensionLI α hm g‖
    linarith) (norm_nonneg f)

/-- Sharp uniqueness: a holomorphic extension `f` of `g` achieves minimal norm iff
`f = fockExtensionLI α hm g`. -/
theorem norm_fockExtensionLI_eq_iff {α : ℝ} [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) {f : MultiBargmannFockSpace α n}
    (hf : fockRestrictCLM α hm f = g) :
    ‖fockExtensionLI α hm g‖ = ‖f‖ ↔ f = fockExtensionLI α hm g := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have hpyth := norm_sq_pyth_extension hm g hf; rw [heq] at hpyth
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- The Hilbert-space adjoint of `fockRestrictCLM α hm` is
`(fockExtensionLI α hm).toContinuousLinearMap`. -/
theorem adjoint_fockRestrictCLM (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    (fockRestrictCLM α hm).adjoint = (fockExtensionLI α hm).toContinuousLinearMap := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro g f
  have horth :
      ⟪fockExtensionLI α hm g, f - fockExtensionLI α hm (fockRestrictCLM α hm f)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_eq_zero_of_fockExtensionLI hm g
      (mem_vanishingFockSubmodule_iff.mpr fun zY ↦ by simp), map_zero]
  rw [LinearIsometry.coe_toContinuousLinearMap]
  conv_lhs => rw [show f = fockExtensionLI α hm (fockRestrictCLM α hm f) +
    (f - fockExtensionLI α hm (fockRestrictCLM α hm f)) from (add_sub_cancel _ _).symm]
  rw [inner_add_right, horth, add_zero, (fockExtensionLI α hm).inner_map_map]

/-- Composition of `fockRestrictCLM α hm` with its adjoint is the identity operator. -/
theorem fockRestrictCLM_comp_adjoint (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    (fockRestrictCLM α hm).comp (fockRestrictCLM α hm).adjoint =
      ContinuousLinearMap.id ℂ (MultiBargmannFockSpace α m) := by
  ext1 g; rw [adjoint_fockRestrictCLM]; simp

/-- The operator norm of `fockRestrictCLM α hm` equals `1` for every `α > 0` and `m ≤ n`. -/
theorem opNorm_fockRestrictCLM (α : ℝ) [Fact (0 < α)] {m n : ℕ} (hm : m ≤ n) :
    ‖fockRestrictCLM α hm‖ = 1 := by
  rw [← ContinuousLinearMap.adjoint.norm_map, adjoint_fockRestrictCLM]
  exact (fockExtensionLI α hm).norm_toContinuousLinearMap

/-- Radon–Nikodym density of `gaussianPiMeasure α d` wrt Lebesgue `volume` for `0 < α`. -/
theorem gaussianPiMeasure_eq_withDensity {α : ℝ} (hα : 0 < α) (d : ℕ) :
    gaussianPiMeasure α d = (volume : Measure (Fin d → ℂ)).withDensity
      (fun z ↦ ENNReal.ofReal ((α / Real.pi) ^ d * Real.exp (-α * ∑ i : Fin d, ‖z i‖ ^ 2))) := by
  have : Fact (0 < α) := ⟨hα⟩
  have h1d : Integrable (fun w : ℂ ↦ (α / Real.pi) * Real.exp (-α * ‖w‖ ^ 2)) volume := by
    simpa using (integrable_gaussianPlanarMeasure_iff hα.le).mp
      (integrable_const (1 : ℝ) (μ := gaussianPlanarMeasure α))
  rw [gaussianPiMeasure_def]; refine Measure.pi_eq fun s hs ↦ ?_
  let f : Fin d → ℂ → ℝ := fun i ↦ (s i).indicator fun w ↦ (α / Real.pi) * Real.exp (-α * ‖w‖ ^ 2)
  have hnn : ∀ i w, 0 ≤ f i w := fun i w ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) w
  have hint : ∀ i, Integrable (f i) volume := fun i ↦ h1d.indicator (hs i)
  have hprod : ∀ z : Fin d → ℂ, (Set.univ.pi s).indicator
      (fun z ↦ ENNReal.ofReal ((α / Real.pi) ^ d * Real.exp (-α * ∑ i : Fin d, ‖z i‖ ^ 2))) z =
      ENNReal.ofReal (∏ i : Fin d, f i (z i)) := fun z ↦ by
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      have hfi : ∀ i, f i (z i) = (α / Real.pi) * Real.exp (-α * ‖z i‖ ^ 2) :=
        fun i ↦ Set.indicator_of_mem (hz i (Set.mem_univ i)) _
      simp_rw [hfi, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.mul_sum]
    · obtain ⟨i, hi⟩ := not_forall.mp (by simpa using hz)
      rw [Set.indicator_of_notMem hz,
        Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _), ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs),
    show ∫⁻ z, (Set.univ.pi s).indicator _ z = ∫⁻ z, ENNReal.ofReal (∏ i, f i (z i)) from
      lintegral_congr hprod,
    show (volume : Measure (Fin d → ℂ)) = Measure.pi (fun _ : Fin d ↦ (volume : Measure ℂ)) from
      volume_pi, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)
      (ae_of_all _ fun z ↦ Finset.prod_nonneg fun i _ ↦ hnn i (z i)),
    integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hnn i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ (hnn i)),
    gaussianPlanarMeasure_def, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact lintegral_congr fun w ↦ by
    by_cases hw : w ∈ s i <;> simp [f, hw, gaussianPlanarDensity_apply]

/-- Bochner integral against `gaussianPiMeasure α d` written via Lebesgue `volume` for `0 < α`. -/
theorem integral_gaussianPiMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) {d : ℕ} (F : (Fin d → ℂ) → E) :
    (∫ w : Fin d → ℂ, F w ∂gaussianPiMeasure α d) =
      (α / Real.pi) ^ d • ∫ w : Fin d → ℂ, Real.exp (-α * ∑ i : Fin d, ‖w i‖ ^ 2) • F w := by
  rw [gaussianPiMeasure_eq_withDensity hα d, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (by positivity), mul_smul])

/-- Integrability against `gaussianPiMeasure α d` in terms of Lebesgue `volume` for `0 < α`. -/
theorem integrable_gaussianPiMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) {d : ℕ} {F : (Fin d → ℂ) → E} :
    Integrable F (gaussianPiMeasure α d) ↔
      Integrable (fun w : Fin d → ℂ ↦ Real.exp (-α * ∑ i : Fin d, ‖w i‖ ^ 2) • F w) volume := by
  rw [gaussianPiMeasure_eq_withDensity hα d, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun w : Fin d → ℂ ↦ (ENNReal.ofReal ((α / Real.pi) ^ d *
        Real.exp (-α * ∑ i : Fin d, ‖w i‖ ^ 2))).toReal • F w) =
      fun w ↦ (α / Real.pi) ^ d • (Real.exp (-α * ∑ i : Fin d, ‖w i‖ ^ 2) • F w) from
      funext fun w ↦ by rw [ENNReal.toReal_ofReal (by positivity), mul_smul]]
  exact integrable_smul_iff (pow_ne_zero d (div_ne_zero hα.ne' Real.pi_pos.ne')) _

/-- Lebesgue-weighted `L²` norm scaling ratio for `fockExtensionLI α hm` at any `α > 0`. -/
theorem integral_norm_sq_fockExtensionLI_weight {α : ℝ} [hα : Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) :
    (∫ z : Fin n → ℂ, ‖fockExtensionLI α hm g z‖ ^ 2 * Real.exp (-α * ∑ i : Fin n, ‖z i‖ ^ 2)) =
      (Real.pi / α) ^ (n - m) *
        ∫ zY : Fin m → ℂ, ‖g zY‖ ^ 2 * Real.exp (-α * ∑ i : Fin m, ‖zY i‖ ^ 2) := by
  have hpos := hα.out
  have hnorm : ‖fockExtensionLI α hm g‖ ^ 2 = ‖g‖ ^ 2 := by rw [(fockExtensionLI α hm).norm_map]
  rw [MultiBargmannFockSpace.norm_sq_eq_integral, MultiBargmannFockSpace.norm_sq_eq_integral,
    integral_gaussianPiMeasure hpos, integral_gaussianPiMeasure hpos] at hnorm
  simp only [smul_eq_mul, mul_comm (Real.exp _)] at hnorm
  rw [show (Real.pi / α) ^ (n - m) = (α / Real.pi) ^ m / (α / Real.pi) ^ n by
      rw [show (α / Real.pi) ^ n = (α / Real.pi) ^ m * (α / Real.pi) ^ (n - m) by
        rw [← pow_add, Nat.add_sub_of_le hm], div_mul_eq_div_div,
        div_self (pow_ne_zero m (by positivity)), one_div, ← inv_pow, inv_div],
    ← mul_div_right_comm, ← hnorm,
    mul_div_cancel_left₀ _ (pow_ne_zero n (div_ne_zero hpos.ne' Real.pi_pos.ne'))]

/-- Semiclassical Lebesgue-scaled `L²` norm ratio at `α = p * π` (`p > 0`). -/
theorem integral_norm_sq_fockExtensionLI_semiclassical {p : ℝ} [hp : Fact (0 < p * Real.pi)]
    {m n : ℕ} (hm : m ≤ n) (g : MultiBargmannFockSpace (p * Real.pi) m) :
    (∫ z : Fin n → ℂ, ‖fockExtensionLI (p * Real.pi) hm g z‖ ^ 2 *
        Real.exp (-p * Real.pi * ∑ i : Fin n, ‖z i‖ ^ 2)) =
      p ^ (-((n - m : ℕ) : ℝ)) *
        ∫ zY : Fin m → ℂ, ‖g zY‖ ^ 2 * Real.exp (-p * Real.pi * ∑ i : Fin m, ‖zY i‖ ^ 2) := by
  have hpow : (Real.pi / (p * Real.pi)) ^ (n - m) = p ^ (-((n - m : ℕ) : ℝ)) := by
    rw [mul_comm p Real.pi, div_mul_eq_div_div, div_self Real.pi_pos.ne', one_div, inv_pow,
      ← Real.rpow_natCast, Real.rpow_neg (pos_of_mul_pos_left hp.out Real.pi_pos.le).le]
  simpa only [show -(p * Real.pi) = -p * Real.pi by ring, hpow] using
    integral_norm_sq_fockExtensionLI_weight (α := p * Real.pi) hm g

/-- `L∞` norm preservation under Gaussian normal damping for any `α ≥ 0`. -/
theorem sSup_norm_mul_exp_normal_eq {α : ℝ} (hα : 0 ≤ α) {m n : ℕ} (hm : m ≤ n)
    (g : (Fin m → ℂ) → ℂ) :
    sSup (Set.range fun z : Fin n → ℂ ↦ ‖g (fockTangentialProj hm z)‖ *
        Real.exp (-(α / 2) * ∑ j : Fin (n - m), ‖fockNormalProj hm z j‖ ^ 2)) =
      sSup (Set.range fun zY : Fin m → ℂ ↦ ‖g zY‖) := by
  have hle : ∀ z, ‖g (fockTangentialProj hm z)‖ *
      Real.exp (-(α / 2) * ∑ j : Fin (n - m), ‖fockNormalProj hm z j‖ ^ 2) ≤
      ‖g (fockTangentialProj hm z)‖ := fun z ↦ by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (norm_nonneg _)
  have hiff : BddAbove (Set.range fun z : Fin n → ℂ ↦ ‖g (fockTangentialProj hm z)‖ *
        Real.exp (-(α / 2) * ∑ j : Fin (n - m), ‖fockNormalProj hm z j‖ ^ 2)) ↔
      BddAbove (Set.range fun zY : Fin m → ℂ ↦ ‖g zY‖) :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, by rintro _ ⟨zY, rfl⟩; simpa using hM ⟨fockSubspaceIncl m n zY, rfl⟩⟩,
     fun ⟨M, hM⟩ ↦ ⟨M, by rintro _ ⟨z, rfl⟩; exact (hle z).trans (hM ⟨_, rfl⟩)⟩⟩
  by_cases hbdd : BddAbove (Set.range fun zY : Fin m → ℂ ↦ ‖g zY‖)
  · refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (csSup_le (Set.range_nonempty _) ?_)
    · rintro _ ⟨z, rfl⟩; exact (hle z).trans (le_csSup hbdd ⟨_, rfl⟩)
    · rintro _ ⟨zY, rfl⟩; exact le_csSup (hiff.mpr hbdd) ⟨fockSubspaceIncl m n zY, by simp⟩
  · rw [Real.sSup_of_not_bddAbove (mt hiff.mp hbdd), Real.sSup_of_not_bddAbove hbdd]

/-- Weighted `L∞` norm preservation for `fockExtensionLI α hm` in the unitary trivialization. -/
theorem sSup_norm_fockExtensionLI_weight_eq {α : ℝ} [hα : Fact (0 < α)] {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace α m) :
    sSup (Set.range fun z : Fin n → ℂ ↦
        ‖fockExtensionLI α hm g z‖ * Real.exp (-(α / 2) * ∑ i : Fin n, ‖z i‖ ^ 2)) =
      sSup (Set.range fun zY : Fin m → ℂ ↦
        ‖g zY‖ * Real.exp (-(α / 2) * ∑ i : Fin m, ‖zY i‖ ^ 2)) := by
  let h : (Fin m → ℂ) → ℂ := fun zY ↦
    g zY * ((Real.exp (-(α / 2) * ∑ i : Fin m, ‖zY i‖ ^ 2) : ℝ) : ℂ)
  have hnorm : ∀ zY, ‖h zY‖ = ‖g zY‖ * Real.exp (-(α / 2) * ∑ i : Fin m, ‖zY i‖ ^ 2) := fun zY ↦ by
    dsimp only [h]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp_rw [fockExtensionLI_apply, sum_norm_sq_eq_tangential_add_normal hm, mul_add, Real.exp_add,
    ← mul_assoc, ← hnorm]
  exact sSup_norm_mul_exp_normal_eq hα.out.le hm h

/-! ### 4. Reproducing Kernel and Explicit Model Schwartz Kernels -/

private lemma memLp_exp_sum_conj_mul {α : ℝ} (hα : 0 < α) {d : ℕ} (z : Fin d → ℂ) :
    MemLp (fun w : Fin d → ℂ ↦ Complex.exp ((α : ℂ) * ∑ i : Fin d, conj (z i) * w i)) 2
      (gaussianPiMeasure α d) := by
  have : Fact (0 < α) := ⟨hα⟩
  have hcont : Continuous (fun w : Fin d → ℂ ↦
      Complex.exp ((α : ℂ) * ∑ i : Fin d, conj (z i) * w i)) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable,
    show (fun w : Fin d → ℂ ↦ ‖Complex.exp ((α : ℂ) * ∑ i : Fin d, conj (z i) * w i)‖ ^ 2) =
      fun w ↦ ∏ i : Fin d, ‖Complex.exp ((α : ℂ) * conj (z i) * w i)‖ ^ 2 from funext fun w ↦ by
        rw [Finset.mul_sum, Complex.exp_sum, norm_prod, ← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_assoc], gaussianPiMeasure_def]
  exact Integrable.fintype_prod (f := fun i (w : ℂ) ↦ ‖Complex.exp ((α : ℂ) * conj (z i) * w)‖ ^ 2)
    fun i ↦ (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp (memLp_exp_mul_conj_mul hα (z i))

/-- The multivariate Bargmann–Fock reproducing kernel `K_z(w) = exp (α ∑_i conj(z_i) w_i)`. -/
def multiFockKernel (α : ℝ) [hα : Fact (0 < α)] {d : ℕ} (z : Fin d → ℂ) :
    MultiBargmannFockSpace α d :=
  MultiBargmannFockSpace.ofEntire
    (f := fun w : Fin d → ℂ ↦ Complex.exp ((α : ℂ) * ∑ i : Fin d, conj (z i) * w i))
    (by fun_prop) (memLp_exp_sum_conj_mul hα.out z)

@[simp, grind =] theorem multiFockKernel_apply {α : ℝ} [hα : Fact (0 < α)] {d : ℕ}
    (z w : Fin d → ℂ) :
    multiFockKernel α z w = Complex.exp ((α : ℂ) * ∑ i : Fin d, conj (z i) * w i) := by
  rw [multiFockKernel]
  exact MultiBargmannFockSpace.ofEntire_apply (by fun_prop) (memLp_exp_sum_conj_mul hα.out z) w

private lemma inner_multiFockKernel_monomial {α : ℝ} [hα : Fact (0 < α)] {d : ℕ}
    (z : Fin d → ℂ) (β : Fin d → ℕ) :
    ⟪multiFockKernel α z, multiFockMonomial α d β⟫_ℂ = multiFockMonomial α d β z := by
  rw [MultiBargmannFockSpace.inner_eq_integral]
  set c : ℂ := ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, (β j).factorial : ℝ)) : ℝ) : ℂ)
  rw [show (fun w : Fin d → ℂ ↦ conj (multiFockKernel α z w) * multiFockMonomial α d β w) =
      fun w ↦ c * ∏ i : Fin d, (conj (fockKernel α (z i) (w i)) * w i ^ β i) from funext fun w ↦ by
        rw [multiFockKernel_apply, multiFockMonomial_apply, Finset.mul_sum, Complex.exp_sum,
          map_prod, Finset.prod_mul_distrib,
          show (∏ i : Fin d, conj (Complex.exp ((α : ℂ) * (conj (z i) * w i)))) =
            ∏ i : Fin d, conj (fockKernel α (z i) (w i)) from
            Finset.prod_congr rfl fun i _ ↦ by rw [fockKernel_apply, mul_assoc]]; ring,
    integral_const_mul, gaussianPiMeasure_def,
    integral_fintype_prod_eq_prod (f := fun i (w : ℂ) ↦ conj (fockKernel α (z i) w) * w ^ β i)]
  have hfac : ∀ i : Fin d, (∫ w : ℂ, conj (fockKernel α (z i) w) * w ^ β i
      ∂gaussianPlanarMeasure α) = z i ^ β i := fun i ↦ by
    have h1 := inner_fockKernel_left (α := α) (z i)
      (BargmannFockSpace.ofEntire (f := fun w : ℂ ↦ w ^ β i) (by fun_prop)
        (memLp_pow_gaussianPlanarMeasure hα.out (β i)))
    rw [BargmannFockSpace.inner_eq_integral, BargmannFockSpace.coe_ofEntire] at h1
    exact h1
  simp_rw [hfac]; rw [multiFockMonomial_apply]

/-- Reproducing property of `Complex.multiFockKernel`: `⟪multiFockKernel α z, f⟫_ℂ = f z`. -/
@[simp, grind =] theorem inner_multiFockKernel_left {α : ℝ} [hα : Fact (0 < α)] {d : ℕ}
    (z : Fin d → ℂ) (f : MultiBargmannFockSpace α d) : ⟪multiFockKernel α z, f⟫_ℂ = f z := by
  have hpos := hα.out
  have hinner :=
    (innerSL ℂ (multiFockKernel α z)).hasSum ((multiFockMonomialBasis α d).hasSum_repr f)
  have hterm : (fun β : Fin d → ℕ ↦ (innerSL ℂ (multiFockKernel α z))
      (((multiFockMonomialBasis α d).repr f β) • (multiFockMonomialBasis α d β))) = fun β ↦
      (∏ j : Fin d, z j ^ β j) • holomorphicTaylorCoeff (f : (Fin d → ℂ) → ℂ) 0 β := by
    ext β
    simp only [innerSL_apply_apply, HilbertBasis.repr_apply_apply, coe_multiFockMonomialBasis,
      inner_smul_right, inner_multiFockKernel_monomial, f.inner_multiFockMonomial_left β,
      multiFockMonomial_apply, smul_eq_mul]
    have hfacR : (0 : ℝ) < ∏ j : Fin d, ((β j).factorial : ℝ) :=
      Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hratio : ((∏ j, ((β j).factorial : ℂ)) /
        ((Real.sqrt (α ^ (∑ j, β j) * (∏ j, ((β j).factorial : ℝ))) : ℝ) : ℂ)) *
        ((Real.sqrt (α ^ (∑ j, β j) / (∏ j, ((β j).factorial : ℝ))) : ℝ) : ℂ) = 1 := by
      exact_mod_cast (show (∏ j, ((β j).factorial : ℝ)) /
          Real.sqrt (α ^ (∑ j, β j) * (∏ j, ((β j).factorial : ℝ))) *
          Real.sqrt (α ^ (∑ j, β j) / (∏ j, ((β j).factorial : ℝ))) = 1 by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
        field_simp [(Real.sqrt_pos.mpr (by positivity)).ne', (Real.sqrt_pos.mpr hfacR).ne']
        linarith [Real.mul_self_sqrt hfacR.le])
    linear_combination
      ((∏ j, z j ^ β j) * holomorphicTaylorCoeff (f : (Fin d → ℂ) → ℂ) 0 β) * hratio
  rw [hterm] at hinner
  exact hinner.unique (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ
    isCompleteReinhardt_univ f.differentiable.differentiableOn (mem_univ z))

/-- Integral reproducing formula for `MultiBargmannFockSpace α d` (`α > 0`). -/
theorem MultiBargmannFockSpace.reproducing_integral {α : ℝ} [Fact (0 < α)] {d : ℕ}
    (f : MultiBargmannFockSpace α d) (z : Fin d → ℂ) :
    f z = ∫ w : Fin d → ℂ,
      Complex.exp ((α : ℂ) * ∑ i : Fin d, z i * conj (w i)) * f w ∂gaussianPiMeasure α d := by
  rw [← inner_multiFockKernel_left z f, MultiBargmannFockSpace.inner_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun w ↦ by
    dsimp only; rw [multiFockKernel_apply, ← Complex.exp_conj]
    simp only [map_mul, map_sum, Complex.conj_ofReal, RCLike.conj_conj])

/-- Explicit Gaussian-weighted model Bergman kernel `\mathscr{P}_n` on `Fin n → ℂ`. -/
@[expose] def modelBergmanKernel (n : ℕ) (z w : Fin n → ℂ) : ℂ :=
  Complex.exp (-(Real.pi / 2 : ℂ) *
    ∑ i : Fin n, ((‖z i‖ ^ 2 : ℂ) + (‖w i‖ ^ 2 : ℂ) - 2 * z i * conj (w i)))

theorem modelBergmanKernel_def (n : ℕ) (z w : Fin n → ℂ) :
    modelBergmanKernel n z w = Complex.exp (-(Real.pi / 2 : ℂ) *
      ∑ i : Fin n, ((‖z i‖ ^ 2 : ℂ) + (‖w i‖ ^ 2 : ℂ) - 2 * z i * conj (w i))) := rfl

/-- Exact pointwise Gaussian modulus of `Complex.modelBergmanKernel`. -/
theorem norm_modelBergmanKernel (n : ℕ) (z w : Fin n → ℂ) :
    ‖modelBergmanKernel n z w‖ = Real.exp (-(Real.pi / 2) * ∑ i : Fin n, ‖z i - w i‖ ^ 2) := by
  rw [modelBergmanKernel_def, Complex.norm_exp]; congr 1
  rw [show (-(Real.pi / 2 : ℂ)) = ((-(Real.pi / 2) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hre : ∀ u : ℂ, ((‖u‖ ^ 2 : ℂ)).re = ‖u‖ ^ 2 := fun _ ↦ by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.sub_re, Complex.add_re, hre, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_im]; ring

/-- Hermitian symmetry of `Complex.modelBergmanKernel`. -/
theorem conj_modelBergmanKernel (n : ℕ) (z w : Fin n → ℂ) :
    conj (modelBergmanKernel n z w) = modelBergmanKernel n w z := by
  rw [modelBergmanKernel_def, modelBergmanKernel_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, map_div₀, map_sum, map_sub, map_add, map_pow,
    Complex.conj_ofReal, map_ofNat, RCLike.conj_conj]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem modelBergmanKernel_self (n : ℕ) (z : Fin n → ℂ) : modelBergmanKernel n z z = 1 := by
  rw [modelBergmanKernel_def, Finset.sum_eq_zero fun i _ ↦ by
    rw [mul_assoc, show z i * conj (z i) = (‖z i‖ ^ 2 : ℂ) by rw [mul_comm, Complex.conj_mul']];
    ring, mul_zero, Complex.exp_zero]

/-- Explicit Gaussian-weighted model orthogonal Bergman kernel `\mathscr{P}_{n, m}^\perp`. -/
@[expose] def modelOrthogonalBergmanKernel {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) : ℂ :=
  Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, ((‖z i‖ ^ 2 : ℂ) + (‖w i‖ ^ 2 : ℂ)) +
    (Real.pi : ℂ) * ∑ i : Fin m, fockTangentialProj hm z i * conj (fockTangentialProj hm w i))

theorem modelOrthogonalBergmanKernel_def {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) :
    modelOrthogonalBergmanKernel hm z w = Complex.exp (-(Real.pi / 2 : ℂ) *
      ∑ i : Fin n, ((‖z i‖ ^ 2 : ℂ) + (‖w i‖ ^ 2 : ℂ)) + (Real.pi : ℂ) *
        ∑ i : Fin m, fockTangentialProj hm z i * conj (fockTangentialProj hm w i)) := rfl

private lemma modelOrthBergmanKernel_split {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) :
    modelOrthogonalBergmanKernel hm z w =
      modelBergmanKernel m (fockTangentialProj hm z) (fockTangentialProj hm w) *
        Complex.exp (-(Real.pi / 2 : ℂ) * ∑ j : Fin (n - m),
          ((‖fockNormalProj hm z j‖ ^ 2 : ℂ) + (‖fockNormalProj hm w j‖ ^ 2 : ℂ))) := by
  rw [modelOrthogonalBergmanKernel_def, modelBergmanKernel_def, ← Complex.exp_add]; congr 1
  rw [sum_fin_split hm (fun i : Fin n ↦ (‖z i‖ ^ 2 : ℂ) + (‖w i‖ ^ 2 : ℂ))]
  simp only [fockTangentialProj_apply, fockNormalProj_apply, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]; ring

/-- Exact pointwise Gaussian modulus of `Complex.modelOrthogonalBergmanKernel`. -/
theorem norm_modelOrthogonalBergmanKernel {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) :
    ‖modelOrthogonalBergmanKernel hm z w‖ = Real.exp (-(Real.pi / 2) *
      ((∑ i : Fin m, ‖fockTangentialProj hm z i - fockTangentialProj hm w i‖ ^ 2) +
        ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 + ‖fockNormalProj hm w j‖ ^ 2))) := by
  rw [modelOrthBergmanKernel_split, norm_mul, norm_modelBergmanKernel, Complex.norm_exp,
    ← Real.exp_add]; congr 1
  rw [show (-(Real.pi / 2 : ℂ) * ∑ j : Fin (n - m),
        ((‖fockNormalProj hm z j‖ ^ 2 : ℂ) + (‖fockNormalProj hm w j‖ ^ 2 : ℂ))) =
      ((-(Real.pi / 2) * ∑ j : Fin (n - m),
        (‖fockNormalProj hm z j‖ ^ 2 + ‖fockNormalProj hm w j‖ ^ 2) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, mul_add]

/-- Hermitian symmetry of `Complex.modelOrthogonalBergmanKernel`. -/
theorem conj_modelOrthogonalBergmanKernel {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) :
    conj (modelOrthogonalBergmanKernel hm z w) = modelOrthogonalBergmanKernel hm w z := by
  rw [modelOrthogonalBergmanKernel_def, modelOrthogonalBergmanKernel_def, ← Complex.exp_conj]
  congr 1; simp only [map_add, map_mul, map_neg, map_div₀, map_sum, map_pow, Complex.conj_ofReal,
    map_ofNat, RCLike.conj_conj]
  exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ add_comm _ _))
    (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))

@[simp] theorem modelOrthogonalBergmanKernel_self_dim {n : ℕ} (z w : Fin n → ℂ) :
    modelOrthogonalBergmanKernel (le_refl n) z w = modelBergmanKernel n z w := by
  rw [modelOrthogonalBergmanKernel_def, modelBergmanKernel_def]; congr 1
  simp only [fockTangentialProj_apply, Fin.castLE_refl, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum]; ring

/-- Right subspace coincidence: `\mathscr{P}_{n, m}^\perp(Z, Z'_Y) = \mathscr{P}_n(Z, Z'_Y)`. -/
theorem modelOrthogonalBergmanKernel_subspaceIncl_right {m n : ℕ} (hm : m ≤ n)
    (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    modelOrthogonalBergmanKernel hm z (fockSubspaceIncl m n wY) =
      modelBergmanKernel n z (fockSubspaceIncl m n wY) := by
  rw [modelOrthBergmanKernel_split, modelBergmanKernel_def, modelBergmanKernel_def,
    ← Complex.exp_add]; congr 1
  rw [sum_fin_split hm (fun i : Fin n ↦ (‖z i‖ ^ 2 : ℂ) + (‖fockSubspaceIncl m n wY i‖ ^ 2 : ℂ) -
    2 * z i * conj (fockSubspaceIncl m n wY i))]
  simp; ring

/-- Left subspace coincidence: `\mathscr{P}_{n, m}^\perp(Z_Y, Z') = \mathscr{P}_n(Z_Y, Z')`. -/
theorem modelOrthogonalBergmanKernel_subspaceIncl_left {m n : ℕ} (hm : m ≤ n)
    (zY : Fin m → ℂ) (w : Fin n → ℂ) :
    modelOrthogonalBergmanKernel hm (fockSubspaceIncl m n zY) w =
      modelBergmanKernel n (fockSubspaceIncl m n zY) w := by
  have h := congrArg conj (modelOrthogonalBergmanKernel_subspaceIncl_right hm w zY)
  rwa [conj_modelOrthogonalBergmanKernel, conj_modelBergmanKernel] at h

/-- Right normal factorization of `Complex.modelOrthogonalBergmanKernel`. -/
theorem modelOrthogonalBergmanKernel_eq_right_mul {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) :
    modelOrthogonalBergmanKernel hm z w =
      modelOrthogonalBergmanKernel hm z (fockSubspaceIncl m n (fockTangentialProj hm w)) *
        Complex.exp (-(Real.pi / 2 : ℂ) *
          ∑ j : Fin (n - m), (‖fockNormalProj hm w j‖ ^ 2 : ℂ)) := by
  rw [modelOrthBergmanKernel_split, modelOrthBergmanKernel_split, mul_assoc, ← Complex.exp_add]
  simp only [fockTangentialProj_fockSubspaceIncl, fockNormalProj_fockSubspaceIncl, Pi.zero_apply,
    norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, add_zero]
  congr 2; rw [Finset.sum_add_distrib]; ring

/-- Left normal factorization of `Complex.modelOrthogonalBergmanKernel`. -/
theorem modelOrthogonalBergmanKernel_eq_left_mul {m n : ℕ} (hm : m ≤ n) (z w : Fin n → ℂ) :
    modelOrthogonalBergmanKernel hm z w =
      modelBergmanKernel n (fockSubspaceIncl m n (fockTangentialProj hm z)) w *
        Complex.exp (-(Real.pi / 2 : ℂ) *
          ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ)) := by
  have h := congrArg conj (modelOrthogonalBergmanKernel_eq_right_mul hm w z)
  rw [conj_modelOrthogonalBergmanKernel, map_mul, conj_modelOrthogonalBergmanKernel,
    modelOrthogonalBergmanKernel_subspaceIncl_left, ← Complex.exp_conj] at h
  convert h using 3
  simp only [map_mul, map_neg, map_div₀, map_sum, map_pow, Complex.conj_ofReal, map_ofNat]

/-- Explicit Gaussian-weighted model extension kernel `\mathscr{E}_{n, m}`. -/
@[expose] def modelExtensionKernel {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) (wY : Fin m → ℂ) : ℂ :=
  Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m, ((‖fockTangentialProj hm z i‖ ^ 2 : ℂ) +
    (‖wY i‖ ^ 2 : ℂ) - 2 * fockTangentialProj hm z i * conj (wY i)) -
    (Real.pi / 2 : ℂ) * ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ))

theorem modelExtensionKernel_def {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    modelExtensionKernel hm z wY = Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m,
      ((‖fockTangentialProj hm z i‖ ^ 2 : ℂ) + (‖wY i‖ ^ 2 : ℂ) -
        2 * fockTangentialProj hm z i * conj (wY i)) -
      (Real.pi / 2 : ℂ) * ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ)) := rfl

/-- Factorization `\mathscr{E}_{n, m}(Z, Z'_Y) = exp(-(π/2) |Z_N|²) * \mathscr{P}_m(Z_Y, Z'_Y)`. -/
theorem modelExtensionKernel_eq_mul_modelBergmanKernel {m n : ℕ} (hm : m ≤ n)
    (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    modelExtensionKernel hm z wY =
      Complex.exp (-(Real.pi / 2 : ℂ) * ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ)) *
        modelBergmanKernel m (fockTangentialProj hm z) wY := by
  rw [modelExtensionKernel_def, modelBergmanKernel_def, ← Complex.exp_add]; congr 1; ring

/-- `modelExtensionKernel hm z wY = modelOrthogonalBergmanKernel hm z (fockSubspaceIncl m n wY)`. -/
theorem modelExtensionKernel_eq_modelOrthogonalBergmanKernel {m n : ℕ} (hm : m ≤ n)
    (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    modelExtensionKernel hm z wY = modelOrthogonalBergmanKernel hm z (fockSubspaceIncl m n wY) := by
  rw [modelExtensionKernel_eq_mul_modelBergmanKernel, modelOrthBergmanKernel_split, mul_comm]
  simp only [fockTangentialProj_fockSubspaceIncl, fockNormalProj_fockSubspaceIncl, Pi.zero_apply,
    norm_zero, zero_pow two_ne_zero, Complex.ofReal_zero, add_zero]

/-- Exact pointwise Gaussian modulus of `Complex.modelExtensionKernel`. -/
theorem norm_modelExtensionKernel {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) (wY : Fin m → ℂ) :
    ‖modelExtensionKernel hm z wY‖ = Real.exp (-(Real.pi / 2) *
      ((∑ i : Fin m, ‖fockTangentialProj hm z i - wY i‖ ^ 2) +
        ∑ j : Fin (n - m), ‖fockNormalProj hm z j‖ ^ 2)) := by
  rw [modelExtensionKernel_eq_modelOrthogonalBergmanKernel, norm_modelOrthogonalBergmanKernel]; simp

private lemma exp_norm_sq_split {m n : ℕ} (hm : m ≤ n) (z : Fin n → ℂ) :
    Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)) =
      Complex.exp (-(Real.pi / 2 : ℂ) * ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ)) *
        Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m, (‖fockTangentialProj hm z i‖ ^ 2 : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; rw [sum_fin_split hm (fun i : Fin n ↦ (‖z i‖ ^ 2 : ℂ))]
  simp only [fockTangentialProj_apply, fockNormalProj_apply]; ring

private lemma modelBergmanKernel_integrand_eq {n : ℕ} (f : MultiBargmannFockSpace Real.pi n)
    (z w : Fin n → ℂ) :
    Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)) *
        (Real.exp (-Real.pi * ∑ i : Fin n, ‖w i‖ ^ 2) •
          (Complex.exp ((Real.pi : ℂ) * ∑ i : Fin n, z i * conj (w i)) * f w)) =
      modelBergmanKernel n z w *
        (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ))) := by
  have hexp :
      Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ)) *
        Complex.exp ((Real.pi : ℂ) * ∑ i : Fin n, z i * conj (w i)) =
      modelBergmanKernel n z w *
        Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ)) := by
    rw [modelBergmanKernel_def, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  rw [Complex.real_smul, Complex.ofReal_exp]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow]
  linear_combination f w * hexp

/-- Integrability and unitary reproducing integral formula for `Complex.modelBergmanKernel`. -/
theorem MultiBargmannFockSpace.reproducing_modelBergmanKernel {n : ℕ}
    (f : MultiBargmannFockSpace Real.pi n) (z : Fin n → ℂ) :
    Integrable (fun w : Fin n → ℂ ↦ modelBergmanKernel n z w *
        (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ)))) volume ∧
      f z * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)) =
        ∫ w : Fin n → ℂ, modelBergmanKernel n z w *
          (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ))) := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  refine ⟨(((integrable_gaussianPiMeasure_iff Real.pi_pos).mp
      ((multiFockKernel Real.pi z).integrable_conj_mul f)).const_mul
      (Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)))).congr
      (ae_of_all _ fun w ↦ by
        dsimp only; rw [← modelBergmanKernel_integrand_eq f z w, multiFockKernel_apply,
          ← Complex.exp_conj]
        simp only [map_mul, map_sum, Complex.conj_ofReal, RCLike.conj_conj]), ?_⟩
  have hrepro := f.reproducing_integral z
  rw [integral_gaussianPiMeasure Real.pi_pos, div_self Real.pi_pos.ne', one_pow, one_smul] at hrepro
  rw [hrepro, mul_comm, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w ↦ modelBergmanKernel_integrand_eq f z w)

/-- Integrability and unitary integral representation of the orthogonal Bergman projection. -/
theorem orthogonalFockProjection_integral_modelOrthogonalBergmanKernel {m n : ℕ} (hm : m ≤ n)
    (f : MultiBargmannFockSpace Real.pi n) (z : Fin n → ℂ) :
    Integrable (fun w : Fin n → ℂ ↦ modelOrthogonalBergmanKernel hm z w *
        (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ)))) volume ∧
      f (fockSubspaceIncl m n (fockTangentialProj hm z)) *
          Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)) =
        ∫ w : Fin n → ℂ, modelOrthogonalBergmanKernel hm z w *
          (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ))) := by
  have ⟨hint, hrep⟩ :=
    f.reproducing_modelBergmanKernel (fockSubspaceIncl m n (fockTangentialProj hm z))
  have hcongr : ∀ w, Complex.exp (-(Real.pi / 2 : ℂ) *
      ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ)) *
      (modelBergmanKernel n (fockSubspaceIncl m n (fockTangentialProj hm z)) w *
        (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ)))) =
      modelOrthogonalBergmanKernel hm z w *
        (f w * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖w i‖ ^ 2 : ℂ))) := fun w ↦ by
    rw [modelOrthogonalBergmanKernel_eq_left_mul hm z w]; ring
  refine ⟨(hint.const_mul _).congr (ae_of_all _ hcongr), ?_⟩
  have hincl : (∑ i : Fin n, (‖fockSubspaceIncl m n (fockTangentialProj hm z) i‖ ^ 2 : ℂ)) =
      ∑ i : Fin m, (‖fockTangentialProj hm z i‖ ^ 2 : ℂ) := by rw [sum_fin_split hm]; simp
  rw [exp_norm_sq_split hm z, ← hincl, mul_left_comm, hrep, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hcongr)

/-- Integrability and unitary integral representation of the minimal-`L²` extension. -/
theorem fockExtensionLI_integral_modelExtensionKernel {m n : ℕ} (hm : m ≤ n)
    (g : MultiBargmannFockSpace Real.pi m) (z : Fin n → ℂ) :
    Integrable (fun wY : Fin m → ℂ ↦ modelExtensionKernel hm z wY *
        (g wY * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m, (‖wY i‖ ^ 2 : ℂ)))) volume ∧
      g (fockTangentialProj hm z) *
          Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin n, (‖z i‖ ^ 2 : ℂ)) =
        ∫ wY : Fin m → ℂ, modelExtensionKernel hm z wY *
          (g wY * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m, (‖wY i‖ ^ 2 : ℂ))) := by
  have ⟨hint, hrep⟩ := g.reproducing_modelBergmanKernel (fockTangentialProj hm z)
  have hcongr : ∀ wY, Complex.exp (-(Real.pi / 2 : ℂ) *
      ∑ j : Fin (n - m), (‖fockNormalProj hm z j‖ ^ 2 : ℂ)) *
      (modelBergmanKernel m (fockTangentialProj hm z) wY *
        (g wY * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m, (‖wY i‖ ^ 2 : ℂ)))) =
      modelExtensionKernel hm z wY *
        (g wY * Complex.exp (-(Real.pi / 2 : ℂ) * ∑ i : Fin m, (‖wY i‖ ^ 2 : ℂ))) := fun wY ↦ by
    rw [modelExtensionKernel_eq_mul_modelBergmanKernel hm z wY]; ring
  refine ⟨(hint.const_mul _).congr (ae_of_all _ hcongr), ?_⟩
  rw [exp_norm_sq_split hm z, mul_left_comm, hrep, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hcongr)

/-! ### 5. Concrete `[Nontrivial]` Witnesses for `m = 1, n = 2` -/

private def coordFock (α : ℝ) [hα : Fact (0 < α)] {d : ℕ} (k : Fin d) :
    MultiBargmannFockSpace α d :=
  MultiBargmannFockSpace.ofEntire (f := fun z : Fin d → ℂ ↦ z k) (differentiable_apply k) <|
    (memLp_monomial_gaussianPiMeasure hα.out (Pi.single k 1 : Fin d → ℕ)).ae_eq <|
      ae_of_all _ fun z ↦ by
        rw [Finset.prod_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; simp

private lemma coordFock_apply {α : ℝ} [Fact (0 < α)] {d : ℕ} (k : Fin d) (z : Fin d → ℂ) :
    coordFock α k z = z k := MultiBargmannFockSpace.ofEntire_apply _ _ z

/-- Nontriviality witnesses for `vanishingFockSubmodule α (1 ≤ 2)`: neither `⊥` nor `⊤`. -/
theorem vanishingFockSubmodule_two_one_nontrivial (α : ℝ) [Fact (0 < α)] :
    vanishingFockSubmodule α (by omega : 1 ≤ 2) ≠ ⊥ ∧
      vanishingFockSubmodule α (by omega : 1 ≤ 2) ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have h := (Submodule.mem_bot ℂ).mp (hbot ▸ mem_vanishingFockSubmodule_iff.mpr fun zY ↦ by
      rw [coordFock_apply, fockSubspaceIncl_apply_ge 1 2 zY (by simp)] :
      coordFock α (1 : Fin 2) ∈ ⊥)
    simpa [coordFock_apply] using congrArg (fun f : MultiBargmannFockSpace α 2 ↦ f (fun _ ↦ 1)) h
  · have h0 := (mem_vanishingFockSubmodule_iff.mp (htop.symm ▸ Submodule.mem_top :
      coordFock α (0 : Fin 2) ∈ vanishingFockSubmodule α (by omega : 1 ≤ 2))) (fun _ ↦ 1)
    rw [coordFock_apply, fockSubspaceIncl_apply_lt 1 2 _ (by simp)] at h0; exact one_ne_zero h0

/-- Nontriviality witnesses for `orthogonalFockSubmodule α (1 ≤ 2)`: neither `⊥` nor `⊤`. -/
theorem orthogonalFockSubmodule_two_one_nontrivial (α : ℝ) [Fact (0 < α)] :
    orthogonalFockSubmodule α (by omega : 1 ≤ 2) ≠ ⊥ ∧
      orthogonalFockSubmodule α (by omega : 1 ≤ 2) ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have h := (Submodule.mem_bot ℂ).mp (hbot ▸ mem_orthogonalFockSubmodule_iff.mpr
      ⟨coordFock α (0 : Fin 1), fun _ ↦ by simp [coordFock_apply]⟩ :
      coordFock α (0 : Fin 2) ∈ ⊥)
    simpa [coordFock_apply] using congrArg (fun f : MultiBargmannFockSpace α 2 ↦ f (fun _ ↦ 1)) h
  · obtain ⟨g, hg⟩ := mem_orthogonalFockSubmodule_iff.mp (htop.symm ▸ Submodule.mem_top :
      coordFock α (1 : Fin 2) ∈ orthogonalFockSubmodule α (by omega : 1 ≤ 2))
    have h0 := hg 0; have h1 := hg (Pi.single 1 1)
    have hproj : fockTangentialProj (by omega : 1 ≤ 2) (Pi.single (1 : Fin 2) (1 : ℂ)) =
        fockTangentialProj (by omega : 1 ≤ 2) 0 := by ext i; fin_cases i; simp
    rw [coordFock_apply] at h0 h1; rw [hproj, ← h0] at h1; simp at h1

/-- Strict `L²`-norm suboptimality witness for `m = 1, n = 2`. -/
theorem exists_strict_norm_fockExtensionLI_two_one (α : ℝ) [Fact (0 < α)] :
    ∃ (g : MultiBargmannFockSpace α 1) (f : MultiBargmannFockSpace α 2),
      fockRestrictCLM α (by omega : 1 ≤ 2) f = g ∧
        ‖fockExtensionLI α (by omega : 1 ≤ 2) g‖ < ‖f‖ := by
  have hrest : fockRestrictCLM α (by omega : 1 ≤ 2)
      (coordFock α (0 : Fin 2) + coordFock α (1 : Fin 2)) = coordFock α (0 : Fin 1) := by
    ext zY; simp [coordFock_apply]
  refine ⟨coordFock α (0 : Fin 1), coordFock α (0 : Fin 2) + coordFock α (1 : Fin 2), hrest,
    lt_of_le_of_ne (norm_fockExtensionLI_le _ _ hrest) fun heq ↦ ?_⟩
  simpa [coordFock_apply] using congrArg (fun h : MultiBargmannFockSpace α 2 ↦ h (fun _ ↦ 1))
    ((norm_fockExtensionLI_eq_iff _ _ hrest).mp heq)

end Complex
