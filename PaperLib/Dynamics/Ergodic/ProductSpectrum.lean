module

public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.Ergodic.SkewShiftMixing
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.MeasureTheory.Function.Lp.Product

import PaperLib.Dynamics.Ergodic.MixingCriterion
import PaperLib.Dynamics.Ergodic.ProductErgodicity
import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Spectral Product Ergodicity, Total Ergodicity, and Generic Rotation Extensions

Spectral theory of Cartesian products of ergodic systems, total ergodicity, positive-power orbit
density on `Circle`, and generic rotation extensions on `UnitAddCircle`.

## Main declarations
- `MeasureTheory.hilbertSchmidtProdOp`, `MeasureTheory.hilbertSchmidtProdOp_def`,
  `MeasureTheory.hilbertSchmidtProdOp_eq_iff`, `MeasureTheory.inner_hilbertSchmidtProdOp`,
  `MeasureTheory.norm_hilbertSchmidtProdOp_le`,
  `MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtProdOp`,
  `MeasureTheory.isCompactOperator_hilbertSchmidtProdOp`,
  `MeasureTheory.hilbertSchmidtProdOp_eq_zero_iff`,
  `MeasureTheory.hilbertSchmidtProdOp_comp_compMeasurePreserving`,
  `MeasureTheory.adjoint_hilbertSchmidtProdOp_comp_compMeasurePreserving`,
  `MeasureTheory.Ergodic.ergodic_prod_iff_koopmanPointSpectrum_inter_eq_singleton`.
- `MeasureTheory.IsTotallyErgodic`, `MeasureTheory.isTotallyErgodic_def`,
  `MeasureTheory.isTotallyErgodic_iff`, `MeasureTheory.IsTotallyErgodic.ergodic`,
  `MeasureTheory.IsTotallyErgodic.iterate`, `MeasureTheory.IsTotallyErgodic.measurePreserving`,
  `MeasureTheory.MeasurePreserving.isTotallyErgodic_iff_koopmanPointSpectrum`,
  `MeasureTheory.IsWeaklyMixing.isTotallyErgodic`,
  `MeasureTheory.IsStronglyMixing.isTotallyErgodic`, `MeasureTheory.IsWeaklyMixing.iterate`,
  `MeasureTheory.IsTotallyErgodic.prod_of_isWeaklyMixing`,
  `MeasureTheory.IsTotallyErgodic.prod_of_isStronglyMixing`,
  `MeasureTheory.isTotallyErgodic_coordShift_add_infinitePi`,
  `MeasureTheory.IsTotallyErgodic.of_ae_comm`.
- `Circle.dense_pow_pos_of_forall_pow_ne_one`, `Circle.exists_pow_pos_mem_of_forall_pow_ne_one`,
  `MeasureTheory.IsTotallyErgodic.exists_pow_mem_open_diff_one_of_mem_koopmanPointSpectrum`,
  `MeasureTheory.MeasurePreserving.countable_koopmanPointSpectrum`,
  `MeasureTheory.IsTotallyErgodic.countable_not_isTotallyErgodic_prod_addLeft`,
  `MeasureTheory.isTotallyErgodic_add_left_sqrt_two_unitAddCircle`,
  `MeasureTheory.isTotallyErgodic_coordShift_unit_int_bool`,
  `MeasureTheory.not_isTotallyErgodic_not_uniformBoolMeasure`,
  `MeasureTheory.exists_nontrivial_isTotallyErgodic_and_ergodic_not_isTotallyErgodic`.
-/

public section
open Filter Finset Function Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace MeasureTheory
/-! ### 1. Heterogeneous Hilbert–Schmidt integral kernel operators -/
section HilbertSchmidtProd
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y}
private lemma inner_star_star_lp (u v : Lp ℂ 2 μ) : ⟪star u, star v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with _ hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply]; simp [RCLike.inner_apply, map_mul]

private noncomputable def hilbertBasisStar {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) :
    HilbertBasis ι ℂ (Lp ℂ 2 ν) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ star (b i))
    (by classical
        have hb := orthonormal_iff_ite.mp b.orthonormal
        refine orthonormal_iff_ite (v := fun i ↦ star (b i)).mpr fun i j ↦ ?_
        rw [inner_star_star_lp, hb i j]; split_ifs <;> simp)
    (by refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_; rw [Submodule.mem_orthogonal] at hv
        have hsv : star v ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
          rw [Submodule.mem_orthogonal]; intro u hu
          refine Submodule.span_induction (p := fun u _ ↦ ⟪u, star v⟫_ℂ = 0) ?_ (by simp)
            (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
            (fun _ _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
          rintro _ ⟨i, rfl⟩; have h0 := hv (star (b i)) (Submodule.subset_span ⟨i, rfl⟩)
          have h1 : ⟪star (b i), v⟫_ℂ = conj ⟪b i, star v⟫_ℂ := by
            simpa [star_star] using inner_star_star_lp (b i) (star v)
          exact (map_eq_zero (starRingEnd ℂ)).mp (h1 ▸ h0)
        rw [← Submodule.orthogonal_closure, b.dense_span, Submodule.top_orthogonal_eq_bot,
          Submodule.mem_bot] at hsv; simpa using congrArg star hsv)

private noncomputable def hilbertSchmidtProdForm (K : Lp ℂ 2 (μ.prod ν)) :
    Lp ℂ 2 μ →L⋆[ℂ] Lp ℂ 2 ν →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun u :=
        { toFun v := ⟪Lp.prodMul u (star v), K⟫_ℂ
          map_add' _ _ := by rw [star_add, Lp.prodMul_add_right, inner_add_left]
          map_smul' _ _ := by rw [star_smul, Lp.prodMul_smul_right, inner_smul_left]; simp }
      map_add' _ _ := by ext; simp [Lp.prodMul_add_left, inner_add_left]
      map_smul' _ _ := by ext; simp [Lp.prodMul_smul_left, inner_smul_left] }
    ‖K‖ fun u v ↦ (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right (Lp.norm_prodMul_le u (star v)) (norm_nonneg K)).trans_eq
        (by rw [norm_star]; ring)

/-- **Heterogeneous Hilbert–Schmidt integral kernel operator** `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν`
characterized by `⟪hilbertSchmidtProdOp K u, v⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ`. -/
noncomputable def hilbertSchmidtProdOp (K : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (hilbertSchmidtProdForm K)

/-- Defining inner-product identity for `MeasureTheory.hilbertSchmidtProdOp`. -/
@[simp, grind =] theorem inner_hilbertSchmidtProdOp (K : Lp ℂ 2 (μ.prod ν)) (u : Lp ℂ 2 μ)
    (v : Lp ℂ 2 ν) : ⟪hilbertSchmidtProdOp K u, v⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ := by
  simp [hilbertSchmidtProdOp, hilbertSchmidtProdForm]

/-- Riesz-representation unfolding of `MeasureTheory.hilbertSchmidtProdOp`. -/
lemma hilbertSchmidtProdOp_def (K : Lp ℂ 2 (μ.prod ν)) (u : Lp ℂ 2 μ) :
    hilbertSchmidtProdOp K u = (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm
      ((LinearMap.mkContinuous
        { toFun v := ⟪Lp.prodMul u (star v), K⟫_ℂ
          map_add' _ _ := by rw [star_add, Lp.prodMul_add_right, inner_add_left]
          map_smul' _ _ := by rw [star_smul, Lp.prodMul_smul_right, inner_smul_left]; simp }
        (‖K‖ * ‖u‖) fun v ↦ (norm_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_right (Lp.norm_prodMul_le u (star v)) (norm_nonneg K)).trans_eq
            (by rw [norm_star]; ring)) : Lp ℂ 2 ν →L[ℂ] ℂ) := ext_inner_right ℂ fun _ ↦ by simp

/-- Logical characterization of `MeasureTheory.hilbertSchmidtProdOp` by inner products. -/
theorem hilbertSchmidtProdOp_eq_iff (K : Lp ℂ 2 (μ.prod ν)) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    hilbertSchmidtProdOp K = A ↔ ∀ u v, ⟪A u, v⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ :=
  ⟨fun h u v ↦ h ▸ inner_hilbertSchmidtProdOp K u v, fun h ↦
    ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ by rw [inner_hilbertSchmidtProdOp, h]⟩

/-- Operator-norm bound `‖hilbertSchmidtProdOp K‖ ≤ ‖K‖`. -/
theorem norm_hilbertSchmidtProdOp_le (K : Lp ℂ 2 (μ.prod ν)) : ‖hilbertSchmidtProdOp K‖ ≤ ‖K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun u ↦ ?_
  have hn : ‖hilbertSchmidtProdOp K u‖ = ‖hilbertSchmidtProdForm K u‖ := by
    simp [hilbertSchmidtProdOp]
  exact hn ▸ (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous₂_norm_le _ (norm_nonneg K) _)
      (norm_nonneg u))

/-- **Exact Hilbert–Schmidt energy identity:** `(hilbertSchmidtProdOp K).hilbertSchmidtEnergy b =
‖K‖ₑ ^ 2` for any Hilbert basis `b` of `Lp ℂ 2 μ` on `[SigmaFinite μ] [SigmaFinite ν]`. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtProdOp [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp ℂ 2 (μ.prod ν)) {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    (hilbertSchmidtProdOp K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  obtain ⟨_, c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  rw [(hilbertSchmidtProdOp K).hilbertSchmidtEnergy_eq_tsum_tsum b c,
    ← (HilbertBasis.prod b (hilbertBasisStar c)).tsum_eNorm_inner_sq K, tsum_prod']
  refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [HilbertBasis.prod_apply, hilbertBasisStar, HilbertBasis.coe_mkOfOrthogonalEqBot,
    ← inner_hilbertSchmidtProdOp K (b i) (c j), ← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- **Compactness:** `hilbertSchmidtProdOp K` is compact on `[SigmaFinite μ] [SigmaFinite ν]`. -/
theorem isCompactOperator_hilbertSchmidtProdOp [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp ℂ 2 (μ.prod ν)) : IsCompactOperator (hilbertSchmidtProdOp K) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := b) ?_
  rw [hilbertSchmidtEnergy_hilbertSchmidtProdOp K b]
  exact ENNReal.pow_ne_top (eNorm_ne_top (x := K))

/-- Injectivity at zero: `hilbertSchmidtProdOp K = 0 ↔ K = 0` on
`[SigmaFinite μ] [SigmaFinite ν]`. -/
@[simp, grind =] theorem hilbertSchmidtProdOp_eq_zero_iff [SigmaFinite μ] [SigmaFinite ν]
    (K : Lp ℂ 2 (μ.prod ν)) : hilbertSchmidtProdOp K = 0 ↔ K = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
    have he := hilbertSchmidtEnergy_hilbertSchmidtProdOp K b
    rw [h, ContinuousLinearMap.hilbertSchmidtEnergy_zero, sq] at he
    exact eNorm_eq_zero.mp ((mul_eq_zero.mp he.symm).elim id id)
  · subst h; exact ContinuousLinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ by simp

private lemma compMeasurePreserving_prod_prodMul [SigmaFinite μ] [SigmaFinite ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving (Prod.map T S) (hT.prod hS) (Lp.prodMul u v) =
      Lp.prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving S hS v) := by
  refine Lp.ext ?_; filter_upwards [(Lp.coeFn_compMeasurePreserving (Lp.prodMul u v)
      (hT.prod hS)).trans ((hT.prod hS).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul u v)),
    Lp.coeFn_prodMul (Lp.compMeasurePreserving T hT u) (Lp.compMeasurePreserving S hS v),
    Measure.quasiMeasurePreserving_fst.tendsto_ae (Lp.coeFn_compMeasurePreserving u hT),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (Lp.coeFn_compMeasurePreserving v hS)] with
    _ h1 h2 hu hv; rw [h1, h2, hu, hv]; rfl

private lemma compMeasurePreserving_star (hT : MeasurePreserving T μ μ) (v : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving T hT (star v) = star (Lp.compMeasurePreserving T hT v) := by
  refine Lp.ext ?_; filter_upwards [(Lp.coeFn_compMeasurePreserving (star v) hT).trans
      (hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v)),
    (Lp.coeFn_star (Lp.compMeasurePreserving T hT v)).trans
      ((Lp.coeFn_compMeasurePreserving v hT).mono fun _ hx ↦ congrArg star hx)] with _ h1 h2
  rw [h1, h2]; rfl

private lemma comp_adjoint_eq_self_of_mem_range_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →ₗᵢ[ℂ] E) {y : E}
    (hy : ∀ w : E, U.toContinuousLinearMap.adjoint w = 0 → ⟪w, y⟫_ℂ = 0) :
    U.toContinuousLinearMap (U.toContinuousLinearMap.adjoint y) = y := by
  let R : Submodule ℂ E := LinearMap.range U.toLinearMap
  have : CompleteSpace (⊤ : Submodule ℂ E) := IsClosed.completeSpace_coe (hs := isClosed_univ)
  have : CompleteSpace R := by
    rw [show R = Submodule.map U.toLinearMap ⊤ from LinearMap.range_eq_map U.toLinearMap]
    exact U.completeSpace_map ⊤
  have hmem : y ∈ Rᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw; exact hy w (ext_inner_right ℂ fun x ↦ by
      rw [inner_zero_left, U.toContinuousLinearMap.adjoint_inner_left, ← inner_eq_zero_symm]
      exact hw (U x) ⟨x, rfl⟩)
  rw [Submodule.orthogonal_orthogonal] at hmem; rcases hmem with ⟨z, rfl⟩
  change U (U.toContinuousLinearMap.adjoint (U z)) = U z
  rw [show U.toContinuousLinearMap.adjoint (U z) = z from ext_inner_right ℂ fun x ↦ by
    rw [U.toContinuousLinearMap.adjoint_inner_left]; exact U.inner_map_map z x]

private lemma inner_prodMul_eq_zero_of_inv_kernel [SigmaFinite μ] [SigmaFinite ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) {K : Lp ℂ 2 (μ.prod ν)}
    (hK : Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T S) (hT.prod hS) K = K)
    (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (h0 : (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap.adjoint u = 0 ∨
      (Lp.compMeasurePreservingₗᵢ ℂ S hS).toContinuousLinearMap.adjoint v = 0) :
    ⟪Lp.prodMul u (star v), K⟫_ℂ = 0 := by
  set Uᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  set Vᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ S hS
  set Wᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (Prod.map T S) (hT.prod hS)
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  obtain ⟨_, c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 ν)
  let bProd := HilbertBasis.prod b (hilbertBasisStar c)
  rw [← hK]; refine ((Wᵢ.toContinuousLinearMap.hasSum (bProd.hasSum_repr K)).mapL
    (innerSL ℂ (Lp.prodMul u (star v)))).unique ?_; convert hasSum_zero using 1; ext ij
  simp only [innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul, bProd,
    HilbertBasis.prod_apply, hilbertBasisStar, HilbertBasis.coe_mkOfOrthogonalEqBot, Wᵢ,
    Lp.compMeasurePreservingₗᵢ_apply, compMeasurePreserving_prod_prodMul hT hS,
    compMeasurePreserving_star hS, Lp.inner_prodMul, inner_star_star_lp]
  rcases h0 with hu | hv
  · have h : ⟪u, Uᵢ.toContinuousLinearMap (b ij.1)⟫_ℂ = 0 := by
      rw [← Uᵢ.toContinuousLinearMap.adjoint_inner_left, hu, inner_zero_left]
    simp only [Uᵢ, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] at h
    simp [h]
  · have h : ⟪v, Vᵢ.toContinuousLinearMap (c ij.2)⟫_ℂ = 0 := by
      rw [← Vᵢ.toContinuousLinearMap.adjoint_inner_left, hv, inner_zero_left]
    simp only [Vᵢ, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] at h
    simp [h]

/-- **Koopman intertwining without invertibility:** if `K : Lp ℂ 2 (μ.prod ν)` is
`(Prod.map T S)`-invariant, then `A_K ∘L U_T = U_S ∘L A_K`. -/
theorem hilbertSchmidtProdOp_comp_compMeasurePreserving [SigmaFinite μ] [SigmaFinite ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) {K : Lp ℂ 2 (μ.prod ν)}
    (hK : Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T S) (hT.prod hS) K = K) :
    hilbertSchmidtProdOp K ∘L (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap =
      (Lp.compMeasurePreservingₗᵢ ℂ S hS).toContinuousLinearMap ∘L hilbertSchmidtProdOp K := by
  set Uᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  set Vᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ S hS
  set Wᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (Prod.map T S) (hT.prod hS)
  set AK := hilbertSchmidtProdOp K
  have hadj (u : Lp ℂ 2 μ) : Vᵢ.toContinuousLinearMap.adjoint (AK (Uᵢ u)) = AK u :=
    ext_inner_right ℂ fun v ↦ by
      rw [Vᵢ.toContinuousLinearMap.adjoint_inner_left, inner_hilbertSchmidtProdOp,
        inner_hilbertSchmidtProdOp]
      have hprod : Lp.prodMul (Uᵢ u) (star (Vᵢ v)) = Wᵢ (Lp.prodMul u (star v)) := by
        simp only [Uᵢ, Vᵢ, Wᵢ, Lp.compMeasurePreservingₗᵢ_apply]
        rw [← compMeasurePreserving_star hS v, ← compMeasurePreserving_prod_prodMul hT hS]
      change ⟪Lp.prodMul (Uᵢ u) (star (Vᵢ v)), K⟫_ℂ = ⟪Lp.prodMul u (star v), K⟫_ℂ
      rw [hprod]; conv_lhs => rw [← hK]
      exact Wᵢ.inner_map_map _ _
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [← hadj u]; refine (comp_adjoint_eq_self_of_mem_range_orth Vᵢ fun w hw ↦ ?_).symm
  rw [← inner_eq_zero_symm, inner_hilbertSchmidtProdOp]
  exact inner_prodMul_eq_zero_of_inv_kernel hT hS hK _ w (Or.inr hw)

/-- **Adjoint Koopman intertwining without invertibility:** if `K : Lp ℂ 2 (μ.prod ν)` is
`(Prod.map T S)`-invariant, then `(hilbertSchmidtProdOp K).adjoint ∘L U_S = U_T ∘L
(hilbertSchmidtProdOp K).adjoint`. -/
theorem adjoint_hilbertSchmidtProdOp_comp_compMeasurePreserving [SigmaFinite μ] [SigmaFinite ν]
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) {K : Lp ℂ 2 (μ.prod ν)}
    (hK : Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T S) (hT.prod hS) K = K) :
    (hilbertSchmidtProdOp K).adjoint ∘L
        (Lp.compMeasurePreservingₗᵢ ℂ S hS).toContinuousLinearMap =
      (Lp.compMeasurePreservingₗᵢ ℂ T hT).toContinuousLinearMap ∘L
        (hilbertSchmidtProdOp K).adjoint := by
  set Uᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  set Vᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ S hS; set AK := hilbertSchmidtProdOp K
  have hcomm := hilbertSchmidtProdOp_comp_compMeasurePreserving hT hS hK
  have hadj (v : Lp ℂ 2 ν) :
      Uᵢ.toContinuousLinearMap.adjoint (AK.adjoint (Vᵢ v)) = AK.adjoint v :=
    ext_inner_right ℂ fun u ↦ by
      rw [Uᵢ.toContinuousLinearMap.adjoint_inner_left, AK.adjoint_inner_left, AK.adjoint_inner_left]
      have hcu : AK (Uᵢ u) = Vᵢ (AK u) := DFunLike.congr_fun hcomm u
      change ⟪Vᵢ v, AK (Uᵢ u)⟫_ℂ = ⟪v, AK u⟫_ℂ; rw [hcu]; exact Vᵢ.inner_map_map v (AK u)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]; rw [← hadj v]
  refine (comp_adjoint_eq_self_of_mem_range_orth Uᵢ fun w hw ↦ ?_).symm
  rw [AK.adjoint_inner_right, inner_hilbertSchmidtProdOp]
  exact inner_prodMul_eq_zero_of_inv_kernel hT hS hK w _ (Or.inl hw)
end HilbertSchmidtProd
/-! ### 2. Spectral criterion for product ergodicity (Quas) -/
section ProductSpectrum
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
private lemma one_lp_eq_const [IsFiniteMeasure μ] :
    (⇑(indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)) : X → ℂ) =ᵐ[μ]
      fun _ ↦ (1 : ℂ) :=
  (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.univ) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ Set.univ) (c := (1 : ℂ))).trans (Eventually.of_forall fun _ ↦ by simp)

private lemma compMeasurePreserving_indicatorConstLp_of_preimage_eq {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ρ : Measure Z} [IsFiniteMeasure ρ] (hR : MeasurePreserving R ρ ρ)
    {E : Set Z} (hEm : MeasurableSet E) (hEinv : R ⁻¹' E = E) :
    Lp.compMeasurePreservingₗᵢ ℂ R hR (indicatorConstLp 2 hEm (measure_ne_top ρ E) (1 : ℂ)) =
      indicatorConstLp 2 hEm (measure_ne_top ρ E) (1 : ℂ) := by
  refine Lp.ext ?_; rw [Lp.compMeasurePreservingₗᵢ_apply]
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (indicatorConstLp 2 hEm (measure_ne_top ρ E) (1 : ℂ)) hR,
    hR.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := E) (hs := hEm) (hμs := measure_ne_top ρ E)
        (c := (1 : ℂ))),
    indicatorConstLp_coeFn (p := 2) (μ := ρ) (s := E) (hs := hEm) (hμs := measure_ne_top ρ E)
      (c := (1 : ℂ))] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3]; dsimp [Function.comp_apply]
  have hmem : R z ∈ E ↔ z ∈ E := by change z ∈ R ⁻¹' E ↔ z ∈ E; rw [hEinv]
  by_cases hzE : z ∈ E <;> simp [hzE, hmem.mpr, mt hmem.mp]

private lemma exists_invariant_nontrivial_of_not_ergodic {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ρ : Measure Z} (hR : MeasurePreserving R ρ ρ) (hnot : ¬ Ergodic R ρ) :
    ∃ E : Set Z, MeasurableSet E ∧ R ⁻¹' E = E ∧ ρ E ≠ 0 ∧ ρ Eᶜ ≠ 0 := by
  by_contra hall; push Not at hall; refine hnot (Ergodic.of_preimage_eq hR fun E hEm hEinv ↦ ?_)
  by_cases h0 : ρ E = 0
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr (hall E hEm hEinv h0)))

private lemma not_ae_const_indicator_of_measure_ne_zero {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} {E : Set Z} (hE0 : ρ E ≠ 0) (hEc0 : ρ Eᶜ ≠ 0) (a : ℂ)
    (hconst : (E.indicator fun _ : Z ↦ (1 : ℂ)) =ᵐ[ρ] fun _ ↦ a) : False := by
  have hE1 : ∃ z ∈ E, (1 : ℂ) = a := by
    by_contra hnone; push Not at hnone; have hae : ∀ᵐ z ∂ρ, z ∉ E := hconst.mono fun z hz hzE ↦
      hnone z hzE (by rwa [indicator_of_mem hzE] at hz)
    have h0 := ae_iff.mp hae; simp only [Classical.not_not, Set.ofPred_mem_eq] at h0; exact hE0 h0
  have hEc0' : ∃ z ∈ Eᶜ, (0 : ℂ) = a := by
    by_contra hnone; push Not at hnone; refine hEc0 (ae_iff.mp (hconst.mono fun z hx ↦ ?_))
    by_contra hzE; exact hnone z hzE (by rwa [indicator_of_notMem hzE] at hx)
  exact one_ne_zero (hE1.choose_spec.2.trans hEc0'.choose_spec.2.symm)

private lemma eq_smul_one_lp_of_fixed [IsFiniteMeasure μ] (hT : Ergodic T μ) {u : Lp ℂ 2 μ}
    (hu : Lp.compMeasurePreservingₗᵢ ℂ T hT.toMeasurePreserving u = u) :
    ∃ a : ℂ, u = a • indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ) := by
  have hinv : (⇑u : X → ℂ) ∘ T =ᵐ[μ] ⇑u := by
    have hcomp := (Lp.coeFn_compMeasurePreserving u hT.toMeasurePreserving).symm
    rw [← Lp.compMeasurePreservingₗᵢ_apply ℂ hT.toMeasurePreserving u] at hcomp
    exact hcomp.trans (by rw [hu])
  obtain ⟨a, ha⟩ := hT.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable u) hinv
  refine ⟨a, Lp.ext ?_⟩; filter_upwards [ha,
    Lp.coeFn_smul a (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)),
    one_lp_eq_const (μ := μ)] with _ hx hsm h1
  rw [hx, hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]; rfl

/-- **Spectral criterion for product ergodicity (Quas).** Let `T` and `S` be ergodic
transformations on nonzero finite measure spaces `(X, μ)` and `(Y, ν)`. Then `Prod.map T S` is
ergodic with respect to `μ.prod ν` if and only if `koopmanPointSpectrum T μ ∩
koopmanPointSpectrum S ν = {1}`. -/
theorem Ergodic.ergodic_prod_iff_koopmanPointSpectrum_inter_eq_singleton
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NeZero μ] [NeZero ν]
    (hT : Ergodic T μ) (hS : Ergodic S ν) :
    Ergodic (Prod.map T S) (μ.prod ν) ↔
      koopmanPointSpectrum T μ ∩ koopmanPointSpectrum S ν = {1} := by
  have hν_pos : 0 < ν.real Set.univ := measureReal_univ_pos
  have hprod_pos : 0 < (μ.prod ν).real Set.univ := by
    rw [← Set.univ_prod_univ, measureReal_prod_prod]; exact mul_pos measureReal_univ_pos hν_pos
  constructor
  · intro hprod
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨one_mem_koopmanPointSpectrum T (NeZero.ne μ), one_mem_koopmanPointSpectrum S (NeZero.ne ν)⟩)
    intro c ⟨hcT, hcS⟩; rw [mem_koopmanPointSpectrum_iff] at hcT hcS
    rcases hcT with ⟨f, hf⟩; rcases hcS with ⟨g, hg⟩; rw [mem_singleton_iff]; by_contra hc1
    have hc_norm : ‖c‖ = 1 := hT.toMeasurePreserving.norm_eq_one_of_isKoopmanEigenfunction hf
    have hc_conj : c * conj c = 1 := by rw [Complex.mul_conj', hc_norm, Complex.ofReal_one, one_pow]
    have hf2 := Ergodic.memLp_two_of_isKoopmanEigenfunction hT hf
    have hg_conj : Integrable (fun y ↦ conj (g y)) ν := by
      simpa only [Pi.star_def, RCLike.star_def] using
        (Ergodic.memLp_two_of_isKoopmanEigenfunction hS hg).star.integrable one_le_two
    let F : X × Y → ℂ := fun p ↦ f p.1 * conj (g p.2)
    have hF_inv : F ∘ Prod.map T S =ᵐ[μ.prod ν] F := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.comp_ae_eq,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.comp_ae_eq] with p hp₁ hp₂
      dsimp [F, Function.comp_apply] at hp₁ hp₂ ⊢; rw [hp₁, hp₂, map_mul,
        show c * f p.1 * (conj c * conj (g p.2)) = (c * conj c) * F p by ring, hc_conj, one_mul]
    obtain ⟨a, ha⟩ := hprod.ae_eq_const_of_ae_eq_comp_ae
      ((hf2.integrable one_le_two).mul_prod hg_conj).aestronglyMeasurable hF_inv
    have ha_ne : a ≠ 0 := by
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hT hc_norm hf
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Ergodic.ae_norm_eq_const_of_isKoopmanEigenfunction hS hc_norm hg
      have : NeZero (μ.prod ν) := ⟨fun h0 ↦ by have := hprod_pos.ne'; simp [h0] at this⟩
      obtain ⟨_, hna⟩ := (ha.and <| (Measure.quasiMeasurePreserving_fst.ae_eq_comp hr₁).and
        (Measure.quasiMeasurePreserving_snd.ae_eq_comp hr₂)).exists
      exact norm_ne_zero_iff.mp <| (by
        dsimp [F, Function.const] at hna
        rw [← hna.1, norm_mul, RCLike.norm_conj, hna.2.1, hna.2.2] : ‖a‖ = r₁ * r₂) ▸
        (mul_pos hr₁_pos hr₂_pos).ne'
    have hint_f0 : ∫ x, f x ∂μ = 0 := by
      have hmap := integral_map hT.toMeasurePreserving.measurable.aemeasurable
        (hT.toMeasurePreserving.map_eq.symm ▸ (hf2.integrable one_le_two).aestronglyMeasurable)
      rw [hT.toMeasurePreserving.map_eq] at hmap; have hmul : ∫ x, f x ∂μ = c * ∫ x, f x ∂μ :=
        hmap.trans ((integral_congr_ae hf.comp_ae_eq).trans (integral_const_mul c f))
      exact (mul_eq_zero.mp (by linear_combination hmul : (1 - c) * ∫ x, f x ∂μ = 0)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hc1))
    have hint_eq : ((μ.prod ν).real Set.univ : ℂ) * a = 0 := by
      calc ((μ.prod ν).real Set.univ : ℂ) * a = ∫ p, F p ∂(μ.prod ν) := by
            rw [integral_congr_ae ha]; simp [Function.const, Complex.real_smul]
        _ = (∫ x, f x ∂μ) * ∫ y, conj (g y) ∂ν := integral_prod_mul f (fun y ↦ conj (g y))
        _ = 0 := by rw [hint_f0, zero_mul]
    exact (mul_eq_zero.mp hint_eq).elim (fun h ↦ hprod_pos.ne' (Complex.ofReal_eq_zero.mp h)) ha_ne
  · intro hinter; by_contra hnot_erg
    have hTS := hT.toMeasurePreserving.prod hS.toMeasurePreserving
    obtain ⟨E, hEm, hEinv, hE0, hEc0⟩ := exists_invariant_nontrivial_of_not_ergodic hTS hnot_erg
    set oneX := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)
    set oneY := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top ν Set.univ) (1 : ℂ)
    set oneXY := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (μ.prod ν) Set.univ) (1 : ℂ)
    set indE := indicatorConstLp 2 hEm (measure_ne_top (μ.prod ν) E) (1 : ℂ)
    let mE : ℂ := (((μ.prod ν).real E / (μ.prod ν).real Set.univ : ℝ) : ℂ)
    let K : Lp ℂ 2 (μ.prod ν) := indE - mE • oneXY
    have hK_ne : K ≠ 0 := fun hK0 ↦ not_ae_const_indicator_of_measure_ne_zero hE0 hEc0 mE <| by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ.prod ν) (s := E) (hs := hEm)
          (hμs := measure_ne_top (μ.prod ν) E) (c := (1 : ℂ)),
        (sub_eq_zero.mp hK0 ▸ EventuallyEq.rfl : (⇑indE : X × Y → ℂ) =ᵐ[μ.prod ν] ⇑(mE • oneXY)),
        Lp.coeFn_smul mE oneXY, one_lp_eq_const (μ := μ.prod ν)] with _ h1 h2 h3 h4
      rw [← h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one]
    have hK_inv : Lp.compMeasurePreservingₗᵢ ℂ (Prod.map T S) hTS K = K := by
      dsimp only [K]; rw [map_sub, map_smul,
        compMeasurePreserving_indicatorConstLp_of_preimage_eq hTS hEm hEinv,
        compMeasurePreserving_indicatorConstLp_of_preimage_eq hTS MeasurableSet.univ rfl]
    have hK_orth : ⟪oneXY, K⟫_ℂ = 0 := by
      dsimp only [K, mE]; rw [inner_sub_right, inner_smul_right,
        L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top (μ.prod ν) Set.univ),
        L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top (μ.prod ν) Set.univ),
        Measure.restrict_univ, integral_indicatorConstLp hEm (measure_ne_top (μ.prod ν) E),
        integral_indicatorConstLp MeasurableSet.univ (measure_ne_top (μ.prod ν) Set.univ)]
      simp only [Complex.real_smul, mul_one]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hprod_pos.ne', sub_self]
    set Uᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT.toMeasurePreserving
    set Vᵢ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ S hS.toMeasurePreserving
    set A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := hilbertSchmidtProdOp K
    set M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := A.adjoint ∘L A
    have hM_ne : M ≠ 0 := fun hM0 ↦ (hilbertSchmidtProdOp_eq_zero_iff K).not.mpr hK_ne <|
      ContinuousLinearMap.ext fun u ↦ inner_self_eq_zero.mp
        (by rw [← A.adjoint_inner_left]; change ⟪M u, u⟫_ℂ = 0; rw [hM0]; simp)
    have hM_comp : IsCompactOperator M :=
      (isCompactOperator_hilbertSchmidtProdOp K).clm_comp A.adjoint
    have hM_symm : (M : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric := fun u v ↦ by
      change ⟪A.adjoint (A u), v⟫_ℂ = ⟪u, A.adjoint (A v)⟫_ℂ
      rw [A.adjoint_inner_left, A.adjoint_inner_right]
    have hA_comm := hilbertSchmidtProdOp_comp_compMeasurePreserving
      hT.toMeasurePreserving hS.toMeasurePreserving hK_inv
    have hM_comm : M ∘L Uᵢ.toContinuousLinearMap = Uᵢ.toContinuousLinearMap ∘L M := by
      dsimp only [M]; rw [ContinuousLinearMap.comp_assoc, hA_comm, ← ContinuousLinearMap.comp_assoc,
        adjoint_hilbertSchmidtProdOp_comp_compMeasurePreserving
          hT.toMeasurePreserving hS.toMeasurePreserving hK_inv, ContinuousLinearMap.comp_assoc]
    have hA_oneX : A oneX = 0 := by
      have hfix : Vᵢ (A oneX) = A oneX := by
        have hcu := DFunLike.congr_fun hA_comm oneX
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcu
        rw [← hcu, compMeasurePreserving_indicatorConstLp_of_preimage_eq
          hT.toMeasurePreserving MeasurableSet.univ rfl]
      obtain ⟨b, hA_eq⟩ := eq_smul_one_lp_of_fixed hS hfix
      have h11 : Lp.prodMul oneX (star oneY) = oneXY := Lp.ext <| by
        filter_upwards [Lp.coeFn_prodMul oneX (star oneY),
          Measure.quasiMeasurePreserving_fst.tendsto_ae (one_lp_eq_const (μ := μ)),
          Measure.quasiMeasurePreserving_snd.tendsto_ae ((Lp.coeFn_star oneY).trans
            ((one_lp_eq_const (μ := ν)).mono fun _ hx ↦ congrArg star hx)),
          one_lp_eq_const (μ := μ.prod ν)] with _ hp hx hy h1; rw [hp, hx, hy, h1]; simp
      have hinner0 : ⟪A oneX, oneY⟫_ℂ = 0 := by rw [inner_hilbertSchmidtProdOp, h11, hK_orth]
      rw [hA_eq, inner_smul_left,
        L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top ν Set.univ),
        Measure.restrict_univ,
        integral_indicatorConstLp MeasurableSet.univ (measure_ne_top ν Set.univ)] at hinner0
      simp only [Complex.real_smul, mul_one] at hinner0
      rw [hA_eq, (map_eq_zero (starRingEnd ℂ)).mp <|
        (mul_eq_zero.mp hinner0).resolve_right (Complex.ofReal_ne_zero.mpr hν_pos.ne'), zero_smul]
    have hex_ev : ¬ ∀ α : ℂ, Module.End.HasEigenvalue (M : Module.End ℂ (Lp ℂ 2 μ)) α → α = 0 :=
      (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hM_comp hM_symm).not.mpr hM_ne
    push Not at hex_ev; obtain ⟨α, hα_ev, hα_ne⟩ := hex_ev
    let Eα := Module.End.eigenspace (M : Module.End ℂ (Lp ℂ 2 μ)) α
    have : FiniteDimensional ℂ Eα :=
      ContinuousLinearMap.finite_dimensional_eigenspace hM_comp α hα_ne
    have : Nontrivial Eα :=
      Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hα_ev)
    have hinv_Eα : ∀ v ∈ Eα, Uᵢ.toLinearMap v ∈ Eα := fun v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcv : M (Uᵢ v) = Uᵢ (M v) := DFunLike.congr_fun hM_comm v
      change M (Uᵢ v) = α • Uᵢ v; rw [hcv, show M v = α • v from hv, map_smul]
    obtain ⟨c, hc_ev⟩ := Module.End.exists_eigenvalue (Uᵢ.toLinearMap.restrict hinv_Eα)
    obtain ⟨⟨φ, hφ_Eα⟩, hφ_eig⟩ := hc_ev.exists_hasEigenvector
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hφ_eig.right (Subtype.ext h0)
    have hφ_U : Uᵢ φ = c • φ := congrArg Subtype.val hφ_eig.apply_eq_smul
    have hφ_M : M φ = α • φ := Module.End.mem_eigenspace_iff.mp hφ_Eα
    have hAφ_ne : A φ ≠ 0 := fun h0 ↦ by
      have hMφ0 : M φ = 0 := by change A.adjoint (A φ) = 0; rw [h0, map_zero]
      rw [hMφ0] at hφ_M; exact (smul_eq_zero.mp hφ_M.symm).elim hα_ne hφ_ne
    have hAφ_V : Vᵢ (A φ) = c • A φ := by
      have hcu := DFunLike.congr_fun hA_comm φ
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcu
      rw [← hcu, hφ_U, map_smul]
    have hc_mem : c ∈ koopmanPointSpectrum T μ ∩ koopmanPointSpectrum S ν :=
      ⟨hT.toMeasurePreserving.koopmanL2PointSpectrum_subset_koopmanPointSpectrum
          (mem_koopmanL2PointSpectrum_iff.mpr ⟨φ, hφ_ne, hφ_U⟩),
       hS.toMeasurePreserving.koopmanL2PointSpectrum_subset_koopmanPointSpectrum
          (mem_koopmanL2PointSpectrum_iff.mpr ⟨A φ, hAφ_ne, hAφ_V⟩)⟩
    have hc_eq_one : c = 1 := by rw [hinter, mem_singleton_iff] at hc_mem; exact hc_mem
    obtain ⟨_, hφ_eq⟩ := eq_smul_one_lp_of_fixed hT (by rwa [hc_eq_one, one_smul] at hφ_U)
    exact hAφ_ne (by rw [hφ_eq, map_smul, hA_oneX, smul_zero])
end ProductSpectrum
/-! ### 3. Total ergodicity, root-of-unity spectrum, and factor/product stability -/
section TotalErgodicity
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y}
/-- A transformation `T : X → X` is **totally ergodic** with respect to `μ` if every positive
iterate `T^[m]` (`1 ≤ m`) is ergodic with respect to `μ`. -/
def IsTotallyErgodic (T : X → X) (μ : Measure X := by volume_tac) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Ergodic (T^[m]) μ

/-- Definitional equality unfolding `MeasureTheory.IsTotallyErgodic`. -/
lemma isTotallyErgodic_def (T : X → X) (μ : Measure X) :
    IsTotallyErgodic T μ = (∀ m : ℕ, 1 ≤ m → Ergodic (T^[m]) μ) := by rfl

/-- Logical characterization of `MeasureTheory.IsTotallyErgodic`. -/
@[simp, grind =] lemma isTotallyErgodic_iff :
    IsTotallyErgodic T μ ↔ ∀ m : ℕ, 1 ≤ m → Ergodic (T^[m]) μ := by rfl

/-- Every totally ergodic transformation is ergodic. -/
theorem IsTotallyErgodic.ergodic (hT : IsTotallyErgodic T μ) : Ergodic T μ := by
  simpa using hT 1 le_rfl

/-- Every totally ergodic transformation preserves `μ`. -/
theorem IsTotallyErgodic.measurePreserving (hT : IsTotallyErgodic T μ) :
    MeasurePreserving T μ μ := hT.ergodic.toMeasurePreserving

/-- Every positive iterate of a totally ergodic transformation is totally ergodic. -/
theorem IsTotallyErgodic.iterate (hT : IsTotallyErgodic T μ) {m : ℕ} (hm : 1 ≤ m) :
    IsTotallyErgodic (T^[m]) μ := fun k hk ↦ by
  rw [← Function.iterate_mul]
  exact hT (m * k) (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)))

/-- **Almost-everywhere factor descent of total ergodicity:** if `T` is totally ergodic, `S`
preserves `ν`, `π` preserves `μ` to `ν`, and `π ∘ T =ᵐ[μ] S ∘ π`, then `S` is totally ergodic. -/
theorem IsTotallyErgodic.of_ae_comm (hT : IsTotallyErgodic T μ)
    (hS : MeasurePreserving S ν ν) {π : X → Y} (hπ : MeasurePreserving π μ ν)
    (hsemi : π ∘ T =ᵐ[μ] S ∘ π) : IsTotallyErgodic S ν := fun m hm ↦
  hπ.ergodic_of_ae_semiconj (hT m hm) (hS.iterate m)
    (hT.measurePreserving.ae_semiconj_iterate hsemi m)

private lemma koopman_iterate_apply (hT : MeasurePreserving T μ μ) (u : Lp ℂ 2 μ) (k : ℕ) :
    (⇑(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT))^[k] u =
      Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (T^[k]) (hT.iterate k) u := by
  induction k with
  | zero =>
    rw [Lp.compMeasurePreservingₗᵢ_apply (E := ℂ) (p := 2)]
    exact Lp.ext (Lp.coeFn_compMeasurePreserving u (hT.iterate 0)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Lp.compMeasurePreservingₗᵢ_apply (E := ℂ) (p := 2),
      Lp.compMeasurePreservingₗᵢ_apply (E := ℂ) (p := 2),
      Lp.compMeasurePreservingₗᵢ_apply (E := ℂ) (p := 2)]
    refine Lp.ext ?_; filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving
        (T^[k]) (hT.iterate k) u) hT,
      hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u (hT.iterate k)),
      Lp.coeFn_compMeasurePreserving u (hT.iterate (k + 1))] with _ h1 h2 h3
    rw [h1, h2, h3]; simp [Function.comp_apply]

private lemma exp_two_pi_I_div_pow_ne_one {m k : ℕ} (hm : 1 ≤ m) (hk0 : k ≠ 0) (hk : k < m) :
    Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ k ≠ 1 := by
  intro h1; rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm : (k : ℂ) = (n : ℂ) * (m : ℂ) := (div_eq_iff hm0).mp <| mul_right_cancel₀ hpi <| by
    calc ((k : ℂ) / (m : ℂ)) * (2 * Real.pi * Complex.I)
        = (k : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
  have hkm_int : (k : ℤ) = n * (m : ℤ) := by
    exact_mod_cast (by exact_mod_cast hkm : (k : ℝ) = n * m)
  have hk_pos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by omega)
  nlinarith [show (0 : ℤ) < n by nlinarith, Int.ofNat_lt.mpr hk]

private lemma exp_two_pi_I_div_pow_m {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) ^ m = 1 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hbase : ω ^ m = 1 := by
    dsimp only [ω]; rw [← Complex.exp_natCast_mul,
      show (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I by
        field_simp [hm0], Complex.exp_two_pi_mul_I]
  rw [← pow_mul, mul_comm, pow_mul, hbase, one_pow]

private lemma sum_pow_root_of_unity {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    ∑ j ∈ Finset.range m, (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j)⁻¹ ^ k =
      if k = 0 then (m : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]; set z : ℂ := ω⁻¹ ^ k
    rw [show ∑ j ∈ Finset.range m, (ω ^ j)⁻¹ ^ k = ∑ j ∈ Finset.range m, z ^ j from
      Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [z]; rw [inv_pow, ← pow_mul, ← pow_mul, inv_pow, mul_comm]]
    have hz_pow : z ^ m = 1 := by
      dsimp only [z, ω]; rw [← pow_mul, inv_pow, pow_mul, exp_two_pi_I_div_pow_m hm k, inv_one]
    have hz_ne1 : z ≠ 1 := fun hz1 ↦ exp_two_pi_I_div_pow_ne_one hm hk0 hk <| by
      simpa using congrArg Inv.inv (by simpa [z, inv_pow] using hz1 : (ω ^ k)⁻¹ = 1)
    have hgeom := geom_sum_mul z m; rw [hz_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne1)

private noncomputable def koopmanFourierComponent (hT : MeasurePreserving T μ μ) (m : ℕ)
    (ζ : ℂ) (g : Lp ℂ 2 μ) (j : ℕ) : Lp ℂ 2 μ :=
  ((m : ℂ)⁻¹) • ∑ r ∈ Finset.range m,
    (ζ * Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j)⁻¹ ^ r •
      ((⇑(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT))^[r] g)

private lemma koopmanFourierComponent_spec (hT : MeasurePreserving T μ μ) {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) {g : Lp ℂ 2 μ}
    (hg : (⇑(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT))^[m] g = ζ ^ m • g) :
    (∀ j : ℕ, Lp.compMeasurePreservingₗᵢ ℂ T hT (koopmanFourierComponent hT m ζ g j) =
        (ζ * Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ j) •
          koopmanFourierComponent hT m ζ g j) ∧
      ∑ j ∈ Finset.range m, koopmanFourierComponent hT m ζ g j = g := by
  set U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)); refine ⟨fun j ↦ ?_, ?_⟩
  · set c : ℂ := ζ * ω ^ j
    have hc_ne : c ≠ 0 := mul_ne_zero hζ0 (pow_ne_zero j (Complex.exp_ne_zero _))
    dsimp only [koopmanFourierComponent]
    change U (((m : ℂ)⁻¹) • ∑ r ∈ Finset.range m, c⁻¹ ^ r • ((⇑U)^[r] g)) =
      c • (((m : ℂ)⁻¹) • ∑ r ∈ Finset.range m, c⁻¹ ^ r • ((⇑U)^[r] g))
    rw [map_smul, map_sum, smul_comm c ((m : ℂ)⁻¹)]; congr 1
    rw [show ∑ r ∈ Finset.range m, U (c⁻¹ ^ r • (⇑U)^[r] g) =
      ∑ r ∈ Finset.range m, c⁻¹ ^ r • (⇑U)^[r + 1] g from
      Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, Function.iterate_succ_apply'],
      Finset.smul_sum]
    have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    have hsplit : ∑ r ∈ Finset.range m, c⁻¹ ^ r • (⇑U)^[r + 1] g =
        (∑ r ∈ Finset.range (m - 1), c⁻¹ ^ r • (⇑U)^[r + 1] g) + c⁻¹ ^ (m - 1) • (⇑U)^[m] g := by
      conv_lhs => rw [hm_eq, Finset.sum_range_succ]
      rw [Nat.sub_add_cancel hm]
    have hrhs : ∑ r ∈ Finset.range m, c • (c⁻¹ ^ r • (⇑U)^[r] g) =
        c • g + ∑ r ∈ Finset.range (m - 1), c • (c⁻¹ ^ (r + 1) • (⇑U)^[r + 1] g) := by
      conv_lhs => rw [hm_eq, Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit, hrhs, hg, smul_smul, add_comm]; congr 1
    · congr 1; have hcm : c ^ m = ζ ^ m := by
        dsimp only [c]; rw [mul_pow, exp_two_pi_I_div_pow_m hm j, mul_one]
      rw [← hcm, show c ^ m = c ^ (m - 1) * c by rw [← pow_succ, Nat.sub_add_cancel hm],
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc_ne, one_pow, one_mul]
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  · dsimp only [koopmanFourierComponent]; rw [← Finset.smul_sum, Finset.sum_comm]
    have h1 : ∀ r ∈ Finset.range m,
        ∑ j ∈ Finset.range m, (ζ * ω ^ j)⁻¹ ^ r • (⇑U)^[r] g =
          (if r = 0 then (m : ℂ) else 0) • (⇑U)^[r] g := fun r hr ↦ by
      rw [Finset.sum_congr rfl (fun _ _ ↦ show (ζ * ω ^ _)⁻¹ ^ r • (⇑U)^[r] g =
        (ω ^ _)⁻¹ ^ r • (ζ⁻¹ ^ r • (⇑U)^[r] g) by rw [smul_smul, mul_inv_rev, mul_pow]),
        ← Finset.sum_smul, sum_pow_root_of_unity hm (Finset.mem_range.mp hr)]
      by_cases hr0 : r = 0 <;> simp [hr0]
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_single 0 (fun _ _ hr0 ↦ by simp [hr0])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)]
    simp [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (m : ℂ) ≠ 0)]

/-- **Root-of-unity spectral characterization of total ergodicity.** On a nonzero finite measure
space `(X, μ)`, a measure-preserving map `T` is totally ergodic if and only if `T` is ergodic and
`1` is the only root of unity in `koopmanPointSpectrum T μ`. -/
theorem MeasurePreserving.isTotallyErgodic_iff_koopmanPointSpectrum
    [IsFiniteMeasure μ] [NeZero μ] (hT : MeasurePreserving T μ μ) :
    IsTotallyErgodic T μ ↔
      Ergodic T μ ∧ ∀ c ∈ koopmanPointSpectrum T μ, ∀ m : ℕ, 1 ≤ m → c ^ m = 1 → c = 1 := by
  constructor
  · intro htot; refine ⟨htot.ergodic, fun c hc m hm hcm ↦ ?_⟩
    rw [mem_koopmanPointSpectrum_iff] at hc; rcases hc with ⟨f, hf⟩
    have hf_iter : ∀ k : ℕ, f ∘ T^[k] =ᵐ[μ] fun x ↦ c ^ k * f x := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ, ← Function.comp_assoc]
        exact (hT.quasiMeasurePreserving.ae_eq_comp ih).trans (hf.comp_ae_eq.mono fun _ hx ↦ by
          dsimp [Function.comp_apply] at hx ⊢; rw [hx, pow_succ]; ring)
    obtain ⟨a, ha⟩ := (htot m hm).ae_eq_const_of_ae_eq_comp_ae hf.aestronglyMeasurable
      ((hf_iter m).mono fun _ hx ↦ by simpa [hcm] using hx)
    have ha_ne : a ≠ 0 := fun ha0 ↦
      hf.not_ae_eq_zero (ha.trans (Eventually.of_forall fun _ ↦ ha0))
    obtain ⟨_, hx⟩ := ((hT.quasiMeasurePreserving.ae_eq_comp ha).symm.trans
      (hf.comp_ae_eq.trans (ha.mono fun _ hx ↦ congrArg (c * ·) hx))).exists
    exact mul_right_cancel₀ ha_ne (hx.symm.trans (one_mul a).symm)
  · rintro ⟨hT_erg, hroots⟩ m hm; by_contra hnot_erg
    obtain ⟨A, hAm, hAinv, hA0, hAc0⟩ :=
      exists_invariant_nontrivial_of_not_ergodic (hT.iterate m) hnot_erg
    set g : Lp ℂ 2 μ := indicatorConstLp 2 hAm (measure_ne_top μ A) (1 : ℂ); have hg_inv :
        (⇑(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT))^[m] g = (1 : ℂ) ^ m • g := by
      rw [one_pow, one_smul, koopman_iterate_apply hT g m]
      exact compMeasurePreserving_indicatorConstLp_of_preimage_eq (hT.iterate m) hAm hAinv
    obtain ⟨hgj_eig, hsum_gj⟩ := koopmanFourierComponent_spec hT hm one_ne_zero hg_inv
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    have hgj0 : ∀ j ∈ Finset.range m, j ≠ 0 → koopmanFourierComponent hT m 1 g j = 0 :=
      fun j hj hj0 ↦ by
        by_contra hne
        have heig : Lp.compMeasurePreservingₗᵢ ℂ T hT (koopmanFourierComponent hT m 1 g j) =
            ω ^ j • koopmanFourierComponent hT m 1 g j := by simpa only [one_mul] using hgj_eig j
        exact exp_two_pi_I_div_pow_ne_one hm hj0 (Finset.mem_range.mp hj)
          (hroots (ω ^ j) (hT.koopmanL2PointSpectrum_subset_koopmanPointSpectrum
            (mem_koopmanL2PointSpectrum_iff.mpr ⟨_, hne, heig⟩)) m hm (exp_two_pi_I_div_pow_m hm j))
    have hg_eq_g0 : g = koopmanFourierComponent hT m 1 g 0 := hsum_gj.symm.trans <|
      Finset.sum_eq_single 0 hgj0 (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)
    have hg_U : Lp.compMeasurePreservingₗᵢ ℂ T hT g = g := by
      rw [hg_eq_g0]; simpa only [pow_zero, mul_one, one_smul] using hgj_eig 0
    obtain ⟨a, hg_eq⟩ := eq_smul_one_lp_of_fixed hT_erg hg_U
    exact not_ae_const_indicator_of_measure_ne_zero hA0 hAc0 a <| by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hAm)
          (hμs := measure_ne_top μ A) (c := (1 : ℂ)),
        (hg_eq ▸ EventuallyEq.rfl : (⇑g : X → ℂ) =ᵐ[μ] ⇑(a • indicatorConstLp 2 MeasurableSet.univ
          (measure_ne_top μ Set.univ) (1 : ℂ))),
        Lp.coeFn_smul a (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℂ)),
        one_lp_eq_const (μ := μ)] with _ h1 h2 h3 h4
      rw [← h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one]

/-- Every weakly mixing transformation is totally ergodic. -/
theorem IsWeaklyMixing.isTotallyErgodic (hT : IsWeaklyMixing T μ) : IsTotallyErgodic T μ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  by_cases hμ0 : μ = 0
  · subst hμ0; exact fun m _ ↦ Ergodic.of_preimage_eq (hT.measurePreserving.iterate m)
      fun _ _ _ ↦ eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr rfl))
  · have : NeZero μ := ⟨hμ0⟩; rw [hT.measurePreserving.isTotallyErgodic_iff_koopmanPointSpectrum]
    refine ⟨hT.ergodic, fun c hc _ _ _ ↦ ?_⟩
    rw [hT.koopmanPointSpectrum_eq_singleton hμ0, mem_singleton_iff] at hc; exact hc

/-- Every strongly mixing transformation is totally ergodic. -/
theorem IsStronglyMixing.isTotallyErgodic (hT : IsStronglyMixing T μ) : IsTotallyErgodic T μ :=
  hT.isWeaklyMixing.isTotallyErgodic

private lemma prodMap_iterate {α β : Type*} (f : α → α) (g : β → β) (m : ℕ) :
    (Prod.map f g)^[m] = Prod.map (f^[m]) (g^[m]) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ', ih, Function.iterate_succ', Function.iterate_succ',
      Prod.map_comp_map]

/-- Every positive iterate of a weakly mixing transformation is weakly mixing. -/
theorem IsWeaklyMixing.iterate (hT : IsWeaklyMixing T μ) {m : ℕ} (hm : 1 ≤ m) :
    IsWeaklyMixing (T^[m]) μ := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have hTT_iter : Ergodic ((Prod.map T T)^[m]) (μ.prod μ) := (hT.prod hT).isTotallyErgodic m hm
  rw [prodMap_iterate] at hTT_iter
  exact (hT.measurePreserving.iterate m).isWeaklyMixing_iff_ergodic_prod_self.mpr hTT_iter

/-- Product of a totally ergodic finite-measure system with a weakly mixing system is totally
ergodic. -/
theorem IsTotallyErgodic.prod_of_isWeaklyMixing [IsFiniteMeasure μ]
    (hT : IsTotallyErgodic T μ) (hS : IsWeaklyMixing S ν) :
    IsTotallyErgodic (Prod.map T S) (μ.prod ν) := fun m hm ↦ by
  rw [prodMap_iterate]; exact Ergodic.ergodic_prod_of_isWeaklyMixing (hT m hm) (hS.iterate hm)

/-- Product of a totally ergodic finite-measure system with a strongly mixing system is totally
ergodic. -/
theorem IsTotallyErgodic.prod_of_isStronglyMixing [IsFiniteMeasure μ]
    (hT : IsTotallyErgodic T μ) (hS : IsStronglyMixing S ν) :
    IsTotallyErgodic (Prod.map T S) (μ.prod ν) := hT.prod_of_isWeaklyMixing hS.isWeaklyMixing

/-- Every infinite-order additive Bernoulli shift is totally ergodic. -/
theorem isTotallyErgodic_coordShift_add_infinitePi {G α : Type*} [AddCancelMonoid G]
    [MeasurableSpace α] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {a : G} (ha : ∀ n : ℕ, n ≠ 0 → n • a ≠ 0) :
    IsTotallyErgodic (coordShift (· + a)) (Measure.infinitePi fun _ : G ↦ ρ) :=
  (isStronglyMixing_coordShift_add_infinitePi ρ ha).isTotallyErgodic
end TotalErgodicity
end MeasureTheory
/-! ### 4. Orbit density on `Circle`, countable spectrum, and generic rotation extensions -/
namespace Circle
/-- **Positive-power density on `Circle`:** if `u : Circle` is not a root of unity
(`∀ m ≥ 1, u ^ m ≠ 1`), then `{u ^ m | (m : ℕ) (_ : 1 ≤ m)}` is dense in `Circle`. -/
theorem dense_pow_pos_of_forall_pow_ne_one {u : Circle} (hu : ∀ m : ℕ, 1 ≤ m → u ^ m ≠ 1) :
    Dense {u ^ m | (m : ℕ) (_ : 1 ≤ m)} := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let a : UnitAddCircle := e.symm u; have hea : AddCircle.toCircle a = u := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero a, e.apply_symm_apply]
  have ha_ord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff]; intro hfin
    obtain ⟨m, hm_pos, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    exact hu m hm_pos (by rw [← hea, ← AddCircle.toCircle_nsmul, hma, AddCircle.toCircle_zero])
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hse := AddCircle.isStrictlyErgodic_add_left_iff.mpr ha_ord
  have horb0 : Dense (Set.range fun n : ℕ ↦ (a + ·)^[n] a) :=
    ((Dynamics.isMinimalSubset_univ_iff (continuous_const_add a)).mp hse.isMinimalSubset_univ).2 a
  refine (e.surjective.denseRange.dense_image e.continuous horb0).mono ?_
  rintro z ⟨_, ⟨n, rfl⟩, rfl⟩; refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
  have hiter : ∀ k : ℕ, (a + ·)^[k] a = (k + 1) • a := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, add_comm a, ← succ_nsmul]
  change u ^ (n + 1) = e ((a + ·)^[n] a)
  rw [hiter n, AddCircle.homeomorphCircle_apply one_ne_zero, AddCircle.toCircle_nsmul, hea]

/-- Every nonempty open set `I : Set Circle` contains a positive power `u ^ m` (`1 ≤ m`) whenever
`u : Circle` is not a root of unity. -/
theorem exists_pow_pos_mem_of_forall_pow_ne_one {u : Circle} (hu : ∀ m : ℕ, 1 ≤ m → u ^ m ≠ 1)
    {I : Set Circle} (hIo : IsOpen I) (hIne : I.Nonempty) : ∃ m : ℕ, 1 ≤ m ∧ u ^ m ∈ I := by
  obtain ⟨_, ⟨m, hm, rfl⟩, hzm⟩ := (dense_pow_pos_of_forall_pow_ne_one hu).exists_mem_open hIo hIne
  exact ⟨m, hm, hzm⟩
end Circle
namespace MeasureTheory
section CountableAndGeneric
variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X}
private lemma pow_mem_koopmanPointSpectrum [IsFiniteMeasure μ] [NeZero μ] (hT : Ergodic T μ)
    {c : ℂ} (hc : c ∈ koopmanPointSpectrum T μ) (k : ℕ) : c ^ k ∈ koopmanPointSpectrum T μ := by
  induction k with
  | zero => simpa using one_mem_koopmanPointSpectrum T (NeZero.ne μ)
  | succ k ih => rw [pow_succ]; exact Ergodic.mul_mem_koopmanPointSpectrum hT ih hc

private lemma add_left_iterate {G : Type*} [AddCommMonoid G] (a : G) (k : ℕ) :
    (a + ·)^[k] = ((k • a) + ·) := by
  induction k with
  | zero => ext; simp
  | succ k ih => ext; rw [Function.iterate_succ_apply', ih, succ_nsmul', add_assoc]

private lemma addOrderOf_nsmul_eq_zero {G : Type*} [AddMonoid G] {a : G} (ha : addOrderOf a = 0)
    {m : ℕ} (hm : 1 ≤ m) : addOrderOf (m • a) = 0 := by
  rw [addOrderOf_eq_zero_iff] at ha ⊢; intro hfin
  obtain ⟨k, hk, hkm⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin; rw [smul_smul] at hkm
  exact ha (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k * m, Nat.mul_pos hk hm, hkm⟩)

/-- **Density of nontrivial Koopman eigenvalues for totally ergodic systems:** if `T` is totally
ergodic on a nonzero finite measure space `(X, μ)` and `c ∈ koopmanPointSpectrum T μ` with `c ≠ 1`,
then every nonempty open subset `I ⊆ Circle` contains a positive power `⟨c ^ m, ...⟩ ∈ I \ {1}`
with `c ^ m ∈ koopmanPointSpectrum T μ`. -/
theorem IsTotallyErgodic.exists_pow_mem_open_diff_one_of_mem_koopmanPointSpectrum
    [IsFiniteMeasure μ] [NeZero μ] (hT : IsTotallyErgodic T μ) {c : ℂ}
    (hc : c ∈ koopmanPointSpectrum T μ) (hc1 : c ≠ 1) {I : Set Circle}
    (hIo : IsOpen I) (hIne : I.Nonempty) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (hcm : c ^ m ∈ Submonoid.unitSphere ℂ),
      (⟨c ^ m, hcm⟩ : Circle) ∈ I \ {1} ∧ c ^ m ∈ koopmanPointSpectrum T μ := by
  have hc_norm : ‖c‖ = 1 := Ergodic.norm_eq_one_of_mem_koopmanPointSpectrum hT.ergodic hc
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  have hroots := (hT.measurePreserving.isTotallyErgodic_iff_koopmanPointSpectrum.mp hT).2
  have hu_not_root : ∀ m : ℕ, 1 ≤ m → u ^ m ≠ 1 := fun m hm hum ↦
    hc1 (hroots c hc m hm ((Circle.coe_pow u m).symm.trans (congrArg Subtype.val hum)))
  obtain ⟨m, hm, hzm⟩ := Circle.exists_pow_pos_mem_of_forall_pow_ne_one hu_not_root hIo hIne
  have hcm_unit : c ^ m ∈ Submonoid.unitSphere ℂ :=
    mem_sphere_zero_iff_norm.mpr (by rw [norm_pow, hc_norm, one_pow])
  have heq : (⟨c ^ m, hcm_unit⟩ : Circle) = u ^ m := Subtype.ext (Circle.coe_pow u m).symm
  exact ⟨m, hm, hcm_unit, ⟨heq.symm ▸ hzm, fun h1 ↦ hu_not_root m hm (heq ▸ h1)⟩,
    pow_mem_koopmanPointSpectrum hT.ergodic hc m⟩

/-- **Countability of the Koopman point spectrum on separable `L²` spaces:** if `T` preserves a
finite measure `μ` and `Lp ℂ 2 μ` is second countable, then `koopmanPointSpectrum T μ` is
countable. -/
theorem MeasurePreserving.countable_koopmanPointSpectrum [IsFiniteMeasure μ]
    [SecondCountableTopology (Lp ℂ 2 μ)] (hT : MeasurePreserving T μ μ) :
    (koopmanPointSpectrum T μ).Countable := by
  by_cases hμ0 : μ = 0
  · rw [hμ0, koopmanPointSpectrum_zero]; exact Set.countable_empty
  have hmem_l2 : ∀ c ∈ koopmanPointSpectrum T μ,
      ∃ v : Lp ℂ 2 μ, ‖v‖ = 1 ∧ Lp.compMeasurePreservingₗᵢ ℂ T hT v = c • v := by
    intro c hc; rw [mem_koopmanPointSpectrum_iff] at hc; rcases hc with ⟨f, hf⟩
    have hc_norm : ‖c‖ = 1 := hT.norm_eq_one_of_isKoopmanEigenfunction hf
    let ψ : ℂ → ℂ := fun z ↦ (((1 + ‖z‖)⁻¹ : ℝ) : ℂ) * z
    have hψ_cont : Continuous ψ := (Complex.continuous_ofReal.comp
      ((continuous_const.add continuous_norm).inv₀ fun z ↦ (by positivity : 0 < 1 + ‖z‖).ne')).mul
      continuous_id
    let g : X → ℂ := fun x ↦ ψ (f x); have hg_mem : MemLp g 2 μ := by
      refine (memLp_top_of_bound (hψ_cont.comp_aestronglyMeasurable hf.aestronglyMeasurable) 1
        (Eventually.of_forall fun x ↦ ?_)).mono_exponent le_top
      dsimp only [g, ψ]
      rw [norm_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact inv_mul_le_one_of_le₀ (by linarith [norm_nonneg (f x)]) (by positivity)
    have hg_ne0 : ¬ (g =ᵐ[μ] 0) := fun hg0 ↦ hf.not_ae_eq_zero <| hg0.mono fun x hx ↦ by
      dsimp only [g, ψ, Pi.zero_apply] at hx; exact (mul_eq_zero.mp hx).resolve_left <|
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity : (0 : ℝ) < 1 + ‖f x‖).ne')
    have hg_inv : g ∘ T =ᵐ[μ] fun x ↦ c * g x := hf.comp_ae_eq.mono fun _ hx ↦ by
      dsimp only [g, ψ, Function.comp_apply] at hx ⊢; rw [hx, norm_mul, hc_norm, one_mul]; ring
    set u : Lp ℂ 2 μ := hg_mem.toLp g; have hu_ne : u ≠ 0 := fun h0 ↦ hg_ne0 <|
      hg_mem.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
    have hu_eig : Lp.compMeasurePreservingₗᵢ ℂ T hT u = c • u := by
      refine Lp.ext ?_; rw [Lp.compMeasurePreservingₗᵢ_apply]
      exact (Lp.coeFn_compMeasurePreserving u hT).trans <|
        (hT.quasiMeasurePreserving.ae_eq_comp hg_mem.coeFn_toLp).trans <| hg_inv.trans <|
          ((Lp.coeFn_smul c u).trans (hg_mem.coeFn_toLp.mono fun _ hx ↦ congrArg (c * ·) hx)).symm
    refine ⟨(‖u‖ : ℂ)⁻¹ • u, ?_, by rw [map_smul, hu_eig, smul_comm]⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  choose v hv_norm hv_eig using hmem_l2
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (koopmanPointSpectrum T μ))
      (fun c ↦ Metric.ball (v c.val c.property) (1 / 2)) := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
    have horth := hT.inner_eq_zero_of_koopman_smul_of_norm_eq_one (hv_eig c₁.val c₁.property)
      (hv_eig c₂.val c₂.property) (hT.norm_eq_one_of_isKoopmanEigenfunction
        (mem_koopmanPointSpectrum_iff.mp c₁.property).choose_spec) (Subtype.coe_ne_coe.mpr hne)
    have hdist_sq : dist (v c₁.val c₁.property) (v c₂.val c₂.property) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 :=
          ℂ), hv_norm c₁.val c₁.property, hv_norm c₂.val c₂.property, horth]
      norm_num
    have hdist_lt : dist (v c₁.val c₁.property) (v c₂.val c₂.property) < 1 := by
      linarith [dist_triangle (v c₁.val c₁.property) w (v c₂.val c₂.property), dist_comm
          (v c₁.val c₁.property) w,
        Metric.mem_ball.mp hw₁, Metric.mem_ball.mp hw₂]
    nlinarith [dist_nonneg (x := v c₁.val c₁.property) (y := v c₂.val c₂.property)]
  exact Set.countable_coe_iff.mp <| Set.countable_univ_iff.mp <|
    hdisj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun _ _ ↦ Metric.nonempty_ball.mpr (by norm_num))

private lemma finite_fourier_preimage_unit (n : ℤ) (hn : n ≠ 0) (c : ℂ) :
    ({a : UnitAddCircle | @AddCircle.fourier 1 n a = c}).Finite := by
  by_cases hex : ∃ a₀ : UnitAddCircle, @AddCircle.fourier 1 n a₀ = c
  · rcases hex with ⟨a₀, ha₀⟩
    have hsub : {a : UnitAddCircle | @AddCircle.fourier 1 n a = c} ⊆
        (a₀ + ·) '' {b : UnitAddCircle | n • b = 0} := fun a ha ↦ by
      refine ⟨a - a₀, ?_, add_sub_cancel a₀ a⟩; rw [Set.mem_ofPred_eq] at ha ⊢
      have hfa : AddCircle.toCircle (n • a) = AddCircle.toCircle (n • a₀) := Subtype.ext <| by
        simpa only [AddCircle.fourier_apply] using ha.trans ha₀.symm
      refine AddCircle.injective_toCircle one_ne_zero (?_ : _ = AddCircle.toCircle 0)
      rw [smul_sub, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, hfa,
        mul_inv_cancel, AddCircle.toCircle_zero]
    let P : Polynomial ℂ := Polynomial.X ^ n.natAbs - 1
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Int.natAbs_pos.mpr hn) 1
    have hroots_fin : ({z : ℂ | z ^ n.natAbs = 1}).Finite :=
      P.roots.toFinset.finite_toSet.subset fun z hz ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
        simpa [P] using sub_eq_zero.mpr hz
    have hinj : Function.Injective (fun b : UnitAddCircle ↦ (AddCircle.toCircle b : ℂ)) :=
      fun _ _ h ↦ AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)
    have hfin_n : ({b : UnitAddCircle | n.natAbs • b = 0}).Finite :=
      (hroots_fin.preimage hinj.injOn).subset fun b hb ↦ by
        rw [Set.mem_ofPred_eq] at hb
        rw [Set.mem_preimage, Set.mem_ofPred_eq, ← Circle.coe_pow, ← AddCircle.toCircle_nsmul,
          hb, AddCircle.toCircle_zero, Circle.coe_one]
    have hfin_tors : ({b : UnitAddCircle | n • b = 0}).Finite := hfin_n.subset fun b hb ↦ by
      rw [Set.mem_ofPred_eq] at hb ⊢; rcases Int.natAbs_eq n with hpos | hneg
      · exact_mod_cast (hpos ▸ hb)
      · exact_mod_cast neg_eq_zero.mp (by rwa [← neg_zsmul, ← hneg] : -((n.natAbs : ℤ) • b) = 0)
    exact (hfin_tors.image (a₀ + ·)).subset hsub
  · push Not at hex; exact Set.finite_empty.subset fun a ha ↦ False.elim (hex a ha)

/-- **Generic totally ergodic rotation extensions:** if `T` is totally ergodic on a nonzero finite
measure space `(X, μ)` with second-countable `Lp ℂ 2 μ`, then the set of angles `a : UnitAddCircle`
for which `Prod.map T (a + ·)` fails to be totally ergodic is countable. -/
theorem IsTotallyErgodic.countable_not_isTotallyErgodic_prod_addLeft
    [IsFiniteMeasure μ] [NeZero μ] [SecondCountableTopology (Lp ℂ 2 μ)]
    (hT : IsTotallyErgodic T μ) :
    {a : UnitAddCircle |
      ¬ IsTotallyErgodic (Prod.map T (a + ·)) (μ.prod AddCircle.haarAddCircle)}.Countable := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let lam : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hBad_cnt : (⋃ (n : ℤ) (_ : n ≠ 0), ⋃ c ∈ koopmanPointSpectrum T μ,
      {a : UnitAddCircle | @AddCircle.fourier 1 n a = c}).Countable :=
    Set.countable_iUnion fun n ↦ Set.countable_iUnion fun hn ↦
      (hT.measurePreserving.countable_koopmanPointSpectrum).biUnion fun c _ ↦
        (finite_fourier_preimage_unit n hn c).countable
  refine hBad_cnt.mono fun a ha ↦ ?_; rw [Set.mem_ofPred_eq] at ha; by_contra hnb; refine ha ?_
  have ha_ord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff]; intro hfin
    obtain ⟨m, hm_pos, hma⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine hnb <| Set.mem_iUnion.mpr ⟨(m : ℤ), Set.mem_iUnion.mpr ⟨Int.ofNat_ne_zero.mpr (by omega),
      Set.mem_iUnion.mpr ⟨1,
        Set.mem_iUnion.mpr ⟨one_mem_koopmanPointSpectrum T (NeZero.ne μ), ?_⟩⟩⟩⟩
    rw [Set.mem_ofPred_eq, AddCircle.fourier_apply, natCast_zsmul, hma, AddCircle.toCircle_zero,
      Circle.coe_one]
  intro m hm; rw [prodMap_iterate, add_left_iterate]
  have hma_ord := addOrderOf_nsmul_eq_zero ha_ord hm
  have hS_erg : Ergodic ((m • a) + ·) lam := AddCircle.ergodic_add_left_haarAddCircle.mpr hma_ord
  have hTm_erg : Ergodic (T^[m]) μ := hT m hm
  rw [Ergodic.ergodic_prod_iff_koopmanPointSpectrum_inter_eq_singleton hTm_erg hS_erg]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨one_mem_koopmanPointSpectrum (T^[m]) (NeZero.ne μ),
     one_mem_koopmanPointSpectrum ((m • a) + ·) (NeZero.ne lam)⟩)
  rintro z ⟨hz_Tm, hz_S⟩
  rw [mem_singleton_iff]; rw [AddCircle.koopmanPointSpectrum_add_left_eq_range hma_ord] at hz_S
  rcases hz_S with ⟨k, rfl⟩; by_cases hk0 : k = 0
  · subst hk0; simp
  exfalso; set ζ : ℂ := @AddCircle.fourier 1 k a
  have hζ_pow : ζ ^ m = @AddCircle.fourier 1 k (m • a) := by
    dsimp only [ζ]
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, ← Circle.coe_pow,
      ← AddCircle.toCircle_nsmul, smul_comm]
  rw [Ergodic.koopmanPointSpectrum_eq_koopmanL2PointSpectrum hTm_erg,
    mem_koopmanL2PointSpectrum_iff] at hz_Tm; rcases hz_Tm with ⟨g, hg_ne0, hg_Tm⟩
  have hg_Um :
      (⇑(Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT.measurePreserving))^[m] g =
        ζ ^ m • g := by
    rw [koopman_iterate_apply hT.measurePreserving g m, hζ_pow]; exact hg_Tm
  obtain ⟨hgj_eig, hsum_gj⟩ :=
    koopmanFourierComponent_spec hT.measurePreserving hm (Circle.coe_ne_zero _) hg_Um
  have hex_j : ∃ j ∈ Finset.range m, koopmanFourierComponent hT.measurePreserving m ζ g j ≠ 0 := by
    by_contra hall0; push Not at hall0
    exact hg_ne0 (hsum_gj.symm.trans (Finset.sum_eq_zero hall0))
  obtain ⟨j, _, hgj_ne0⟩ := hex_j; set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hcj_mem : ζ * ω ^ j ∈ koopmanPointSpectrum T μ :=
    hT.measurePreserving.koopmanL2PointSpectrum_subset_koopmanPointSpectrum
      (mem_koopmanL2PointSpectrum_iff.mpr ⟨_, hgj_ne0, hgj_eig j⟩)
  have hzm_mem : @AddCircle.fourier 1 (k * (m : ℤ)) a ∈ koopmanPointSpectrum T μ := by
    have hpow : (ζ * ω ^ j) ^ m = @AddCircle.fourier 1 (k * (m : ℤ)) a := by
      rw [mul_pow, exp_two_pi_I_div_pow_m hm j, mul_one, hζ_pow, AddCircle.fourier_apply,
        AddCircle.fourier_apply, mul_zsmul, natCast_zsmul, smul_comm]
    exact hpow ▸ pow_mem_koopmanPointSpectrum hT.ergodic hcj_mem m
  exact hnb <| Set.mem_iUnion.mpr ⟨k * (m : ℤ),
    Set.mem_iUnion.mpr ⟨mul_ne_zero hk0 (Int.ofNat_ne_zero.mpr (by omega)),
      Set.mem_iUnion.mpr ⟨@AddCircle.fourier 1 (k * (m : ℤ)) a, Set.mem_iUnion.mpr ⟨hzm_mem, rfl⟩⟩⟩⟩
end CountableAndGeneric
/-! ### 5. Domain-authentic `[Nontrivial]` separation witnesses -/
section Witnesses
private lemma addOrderOf_sqrt_two_unit : addOrderOf (((Real.sqrt 2 : ℝ) : UnitAddCircle)) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
  intro q hq; rw [div_one] at hq; exact irrational_sqrt_two ⟨q, hq⟩

/-- **Positive witness for `IsTotallyErgodic`:** the irrational rotation by `√2` on
`UnitAddCircle` is totally ergodic with respect to `AddCircle.haarAddCircle`. -/
theorem isTotallyErgodic_add_left_sqrt_two_unitAddCircle :
    IsTotallyErgodic ((((Real.sqrt 2 : ℝ) : UnitAddCircle)) + ·)
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := fun m hm ↦ by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [add_left_iterate, AddCircle.ergodic_add_left_haarAddCircle]
  exact addOrderOf_nsmul_eq_zero addOrderOf_sqrt_two_unit hm

/-- **Positive witness for `IsTotallyErgodic`:** the two-sided fair binary Bernoulli shift on
`ℤ → Bool` is totally ergodic. -/
theorem isTotallyErgodic_coordShift_unit_int_bool :
    IsTotallyErgodic (coordShift (α := Bool) (· + (1 : ℤ)))
      (Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure) :=
  isTotallyErgodic_coordShift_add_infinitePi uniformBoolMeasure fun n hn ↦ by
    simpa only [nsmul_eq_mul, mul_one] using Nat.cast_ne_zero.mpr hn

/-- **Negative witness for `IsTotallyErgodic`:** `Bool.not` on `(Bool, uniformBoolMeasure)` is
ergodic yet fails to be totally ergodic (its square is the identity). -/
theorem not_isTotallyErgodic_not_uniformBoolMeasure :
    ¬ IsTotallyErgodic Bool.not uniformBoolMeasure := fun htot ↦
  not_ergodic_id_uniformBoolMeasure
    ((show Bool.not^[2] = id by ext b; cases b <;> rfl) ▸ htot 2 (by norm_num))

/-- **Combined `[Nontrivial]` separation witness:** on `(UnitAddCircle, haarAddCircle)` an
irrational rotation is totally ergodic, whereas on `(Bool, uniformBoolMeasure)` Boolean negation is
ergodic yet not totally ergodic. -/
theorem exists_nontrivial_isTotallyErgodic_and_ergodic_not_isTotallyErgodic :
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (μ : Measure X) (T : X → X),
      IsProbabilityMeasure μ ∧ IsTotallyErgodic T μ) ∧
    (∃ (Y : Type) (_ : MeasurableSpace Y) (_ : Nontrivial Y) (ν : Measure Y) (S : Y → Y),
      IsProbabilityMeasure ν ∧ Ergodic S ν ∧ ¬ IsTotallyErgodic S ν) :=
  ⟨⟨UnitAddCircle, inferInstance,
      ⟨0, ((Real.sqrt 2 : ℝ) : UnitAddCircle), fun h ↦ by
        simpa [addOrderOf_sqrt_two_unit] using congrArg addOrderOf h⟩,
      AddCircle.haarAddCircle, ((((Real.sqrt 2 : ℝ) : UnitAddCircle)) + ·),
      inferInstance, isTotallyErgodic_add_left_sqrt_two_unitAddCircle⟩,
   ⟨Bool, inferInstance, inferInstance, uniformBoolMeasure, Bool.not,
      inferInstance, ergodic_not_uniformBoolMeasure, not_isTotallyErgodic_not_uniformBoolMeasure⟩⟩
end Witnesses
end MeasureTheory
