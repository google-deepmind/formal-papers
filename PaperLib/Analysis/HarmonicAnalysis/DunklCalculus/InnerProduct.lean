module

public import PaperLib.Analysis.HarmonicAnalysis.DunklCalculus.Basic
public import Mathlib.Analysis.Distribution.TestFunction

import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Weighted Dunkl Inner Product, Test Functions, and Integration by Parts

For arbitrary real multiplicity parameters `μ : Fin d → ℝ`, this module connects Mathlib's test
function space `𝓓(regularLocusOpens d, ℂ)` (`C_c^∞(Ω_d, ℂ)`) into
`SmoothMap (regularLocusOpens d) ℂ`, develops the reflection-invariant power weight
`dunklWeight μ x = ∏ i, |x_i| ^ (2 * μ_i)` on `Ω_d = regularLocus d`, and defines the weighted
sesquilinear inner product `dunklInner μ g f = ∫ x, conj(g.extend x) * f.extend x * w_μ(x)` on
`EuclideanSpace ℝ (Fin d)`.

We establish smooth bump cutoffs into `𝓓(regularLocusOpens d, ℂ)` and nontriviality, stability
of `LinearMap.range (testFunctionToSmoothMap d)` under conjugation, smooth multipliers,
reflections, partial derivatives, radial multipliers, and Dunkl operators, positive-definiteness of
`dunklInner μ`, symmetry of reflections and real multipliers, and the formal skew-adjointness
`⟨D_i g | f⟩_μ = -⟨g | D_i f⟩_μ` of Dunkl operators via integration by parts.

## Main declarations

- `DunklCalculus.testFunctionToSmoothMap`,
  `DunklCalculus.mem_range_testFunction_iff`,
  `DunklCalculus.mem_range_testFunction_iff_isCompact_closure_regularLocus`,
  `DunklCalculus.contDiff_extend_of_mem_range_testFunction`,
  `DunklCalculus.exists_testFunction_eventuallyEq_on_isCompact`,
  `DunklCalculus.exists_mem_range_testFunction_eventuallyEq_on_isCompact`,
  `DunklCalculus.exists_ne_zero_testFunction`,
  `DunklCalculus.exists_ne_zero_mem_range_testFunction`.
- `DunklCalculus.conjSmoothMap`, `DunklCalculus.conjTestFunction`,
  `DunklCalculus.partialTestFunction`, `DunklCalculus.mulSmoothTestFunction`,
  `DunklCalculus.reflTestFunction`, `DunklCalculus.conjSmoothMap_mem_range_testFunction`,
  `DunklCalculus.mul_mem_range_testFunction_left`,
  `DunklCalculus.mul_mem_range_testFunction_right`,
  `DunklCalculus.reflOp_mem_range_testFunction`, `DunklCalculus.partialOp_mem_range_testFunction`,
  `DunklCalculus.dunklOp_mem_range_testFunction`.
- `DunklCalculus.dunklWeight`, `DunklCalculus.contDiffOn_dunklWeight`,
  `DunklCalculus.fderiv_dunklWeight_single_of_mem`, `DunklCalculus.dunklInner`,
  `DunklCalculus.contDiff_integrand_dunklInner`,
  `DunklCalculus.hasCompactSupport_integrand_dunklInner`,
  `DunklCalculus.integrable_integrand_dunklInner`.
- `DunklCalculus.star_dunklInner`, `DunklCalculus.dunklInner_self_re_nonneg`,
  `DunklCalculus.dunklInner_self_eq_zero_iff`,
  `DunklCalculus.dunklInner_testFunction_self_eq_zero_iff`,
  `DunklCalculus.dunklInner_reflOp_left`, `DunklCalculus.dunklInner_coordOp_left`,
  `DunklCalculus.dunklInner_coordInvOp_left`,
  `DunklCalculus.integral_fderiv_single_eq_zero_of_hasCompactSupport`,
  `DunklCalculus.dunklInner_partialOp_left`, `DunklCalculus.dunklInner_dunklOp_left`.

## References

* Christiane Quesne, *Dynamical and invariance algebras of the $d$-dimensional Dunkl-Coulomb
  problem*, arXiv:2410.07862 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped ContDiff Distributions
open MeasureTheory

namespace DunklCalculus

/-! ### Embedding `𝓓(regularLocusOpens d, ℂ)` into `SmoothMap (regularLocusOpens d) ℂ` -/

section TestFunctions

/-- Canonical `ℂ`-linear inclusion of Mathlib's test function space `𝓓(regularLocusOpens d, ℂ)`
(`C_c^∞(Ω_d, ℂ)`) into `SmoothMap (regularLocusOpens d) ℂ`. -/
def testFunctionToSmoothMap (d : ℕ) :
    𝓓(regularLocusOpens d, ℂ) →ₗ[ℂ] SmoothMap (regularLocusOpens d) ℂ where
  toFun φ := SmoothMap.ofContDiffOn φ φ.contDiff.contDiffOn
  map_add' φ ψ := SmoothMap.ext fun x ↦ by
    simp only [SmoothMap.ofContDiffOn_apply, IsAddApply.add_apply]
  map_smul' c φ := SmoothMap.ext fun x ↦ by
    simp only [SmoothMap.ofContDiffOn_apply, RingHom.id_apply, IsSMulApply.smul_apply]

theorem testFunctionToSmoothMap_def (d : ℕ) (φ : 𝓓(regularLocusOpens d, ℂ)) :
    testFunctionToSmoothMap d φ = SmoothMap.ofContDiffOn φ φ.contDiff.contDiffOn := by rfl

@[simp, grind =] theorem testFunctionToSmoothMap_apply (d : ℕ) (φ : 𝓓(regularLocusOpens d, ℂ))
    (x : regularLocusOpens d) : testFunctionToSmoothMap d φ x = φ x.val := by rfl

/-- Zero-extension of `testFunctionToSmoothMap d φ` recovers the underlying test function `φ` on
all of `EuclideanSpace ℝ (Fin d)`. -/
@[simp] theorem extend_testFunctionToSmoothMap (d : ℕ) (φ : 𝓓(regularLocusOpens d, ℂ)) :
    (testFunctionToSmoothMap d φ).extend = φ := by
  ext y
  by_cases hy : y ∈ regularLocusOpens d
  · rw [SmoothMap.extend_apply_of_mem _ hy, testFunctionToSmoothMap_apply]
  · rw [SmoothMap.extend_apply_of_notMem _ hy]
    exact (φ.zero_on_compl hy).symm

/-- `testFunctionToSmoothMap d` is injective. -/
theorem testFunctionToSmoothMap_injective (d : ℕ) :
    Function.Injective (testFunctionToSmoothMap d) := by
  intro φ ψ h
  ext y
  have he := congrArg SmoothMap.extend h
  simpa only [extend_testFunctionToSmoothMap] using congrFun he y

/-- Characterization of `LinearMap.range (testFunctionToSmoothMap d)` via compact topological
support of the zero-extension inside `regularLocus d`. -/
theorem mem_range_testFunction_iff {d : ℕ} {f : SmoothMap (regularLocusOpens d) ℂ} :
    f ∈ LinearMap.range (testFunctionToSmoothMap d) ↔
      HasCompactSupport f.extend ∧ tsupport f.extend ⊆ regularLocus d := by
  constructor
  · rintro ⟨φ, rfl⟩
    rw [extend_testFunctionToSmoothMap]
    refine ⟨φ.hasCompactSupport, ?_⟩
    rw [← coe_regularLocusOpens]
    exact φ.tsupport_subset
  · rintro ⟨hcpt, hsub⟩
    have hsub' : tsupport f.extend ⊆ (regularLocusOpens d : Set _) := by
      rw [coe_regularLocusOpens]
      exact hsub
    have hf_cd : ContDiff ℝ ∞ f.extend := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ regularLocusOpens d
      · exact f.contDiffAt_extend hx
      · exact contDiffAt_const.congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsub' h))
    refine ⟨⟨f.extend, hf_cd, hcpt, hsub'⟩, SmoothMap.ext fun x ↦ ?_⟩
    rw [testFunctionToSmoothMap_apply, TestFunction.coe_mk, SmoothMap.extend_coe]

/-- For `f ∈ LinearMap.range (testFunctionToSmoothMap d)`, `f.extend` has compact support on
`ℝᵈ`. -/
theorem hasCompactSupport_extend_of_mem_range_testFunction {d : ℕ}
    {f : SmoothMap (regularLocusOpens d) ℂ} (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    HasCompactSupport f.extend :=
  (mem_range_testFunction_iff.mp hf).1

/-- For `f ∈ LinearMap.range (testFunctionToSmoothMap d)`, `tsupport f.extend ⊆ regularLocus d`. -/
theorem tsupport_extend_subset_regularLocus_of_mem_range_testFunction {d : ℕ}
    {f : SmoothMap (regularLocusOpens d) ℂ} (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    tsupport f.extend ⊆ regularLocus d :=
  (mem_range_testFunction_iff.mp hf).2

/-- Subspace characterization: `f ∈ LinearMap.range (testFunctionToSmoothMap d)` if and only if
the closure inside `regularLocusOpens d` of `{x : regularLocusOpens d | f x ≠ 0}` is compact. -/
theorem mem_range_testFunction_iff_isCompact_closure_regularLocus {d : ℕ}
    {f : SmoothMap (regularLocusOpens d) ℂ} :
    f ∈ LinearMap.range (testFunctionToSmoothMap d) ↔
      IsCompact (closure {x : regularLocusOpens d | f x ≠ 0}) := by
  let S : Set (regularLocusOpens d) := {x : regularLocusOpens d | f x ≠ 0}
  have himg : Subtype.val '' S = Function.support f.extend := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hfy, rfl⟩
      rw [Function.mem_support, SmoothMap.extend_apply_of_mem _ hy]
      exact hfy
    · intro hfy
      have hy : y ∈ regularLocusOpens d := by_contra fun h ↦
        hfy (SmoothMap.extend_apply_of_notMem _ h)
      rw [Function.mem_support, SmoothMap.extend_apply_of_mem _ hy] at hfy
      exact ⟨⟨y, hy⟩, hfy, rfl⟩
  rw [mem_range_testFunction_iff]
  constructor
  · rintro ⟨hcpt, hsub⟩
    have hsub' : tsupport f.extend ⊆
        Set.range (Subtype.val : regularLocusOpens d → EuclideanSpace ℝ (Fin d)) := by
      rw [Subtype.range_coe, coe_regularLocusOpens]
      exact hsub
    have hcl : closure S = (Subtype.val : regularLocusOpens d → _) ⁻¹' tsupport f.extend := by
      rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      congr 1
      rw [tsupport, ← himg]
      rfl
    rw [hcl, Subtype.isCompact_iff, Set.image_preimage_eq_iff.mpr hsub']
    exact hcpt
  · intro hK
    have hL : IsCompact (Subtype.val '' closure S) := hK.image continuous_subtypeVal
    have hsupp : Function.support f.extend ⊆ Subtype.val '' closure S := by
      rw [← himg]; exact Set.image_mono subset_closure
    have hts : tsupport f.extend ⊆ Subtype.val '' closure S :=
      closure_minimal hsupp hL.isClosed
    refine ⟨hL.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans ?_⟩
    rintro _ ⟨⟨y, hy⟩, _, rfl⟩
    exact mem_regularLocusOpens_iff_mem_regularLocus.mp hy

/-- Extending `f ∈ LinearMap.range (testFunctionToSmoothMap d)` by `0` outside `regularLocus d`
yields a globally `C^∞` function on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_extend_of_mem_range_testFunction {d : ℕ}
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    ContDiff ℝ ∞ f.extend := by
  rcases hf with ⟨φ, rfl⟩
  rw [extend_testFunctionToSmoothMap]
  exact φ.contDiff

/-- Smooth cutoff extension on `regularLocusOpens d`: for any
`f : SmoothMap (regularLocusOpens d) ℂ` and any compact subset `K ⊆ regularLocus d`, there exists
`φ : 𝓓(regularLocusOpens d, ℂ)` agreeing with `f.extend` on a neighborhood of every point of
`K`. -/
theorem exists_testFunction_eventuallyEq_on_isCompact {d : ℕ}
    (f : SmoothMap (regularLocusOpens d) ℂ) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ regularLocus d) :
    ∃ φ : 𝓓(regularLocusOpens d, ℂ), ∀ x ∈ K, (φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᶠ[nhds x]
      f.extend := by
  have hKU' : K ⊆ (regularLocusOpens d : Set _) := by
    rw [coe_regularLocusOpens]; exact hKU
  obtain ⟨g₀, hg₀, hcpt, hsupp, _, heq⟩ :=
    f.contDiffOn_extend.exists_contDiff_eventuallyEq_on_isCompact hK
      (regularLocusOpens d).isOpen hKU'
  exact ⟨⟨g₀, hg₀, hcpt, hsupp⟩, fun x hx ↦ heq x hx⟩

/-- Cutoff version inside `LinearMap.range (testFunctionToSmoothMap d)`: for any
`f : SmoothMap (regularLocusOpens d) ℂ` and compact `K ⊆ regularLocus d`, there exists
`g ∈ LinearMap.range (testFunctionToSmoothMap d)` agreeing with `f.extend` near every `x ∈ K`. -/
theorem exists_mem_range_testFunction_eventuallyEq_on_isCompact {d : ℕ}
    (f : SmoothMap (regularLocusOpens d) ℂ) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hKU : K ⊆ regularLocus d) :
    ∃ g : SmoothMap (regularLocusOpens d) ℂ,
      g ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ ∀ x ∈ K, g.extend =ᶠ[nhds x] f.extend := by
  obtain ⟨φ, hφ⟩ := exists_testFunction_eventuallyEq_on_isCompact f hK hKU
  refine ⟨testFunctionToSmoothMap d φ, LinearMap.mem_range_self _ φ, fun x hx ↦ ?_⟩
  rw [extend_testFunctionToSmoothMap]
  exact hφ x hx

/-- Nontriviality of `𝓓(regularLocusOpens d, ℂ)` in every dimension `d ≥ 0`. -/
theorem exists_ne_zero_testFunction (d : ℕ) : ∃ φ : 𝓓(regularLocusOpens d, ℂ), φ ≠ 0 := by
  obtain ⟨φ, heq⟩ := exists_testFunction_eventuallyEq_on_isCompact (1 : SmoothMap _ ℂ)
    (isCompact_singleton (x := onesVec d))
    (Set.singleton_subset_iff.mpr (onesVec_mem_regularLocus d))
  refine ⟨φ, fun h0 ↦ ?_⟩
  have hval : φ (onesVec d) = (1 : SmoothMap (regularLocusOpens d) ℂ).extend (onesVec d) :=
    (heq (onesVec d) (Set.mem_singleton _)).eq_of_nhds
  rw [h0, IsZeroApply.zero_apply, SmoothMap.extend_apply_of_mem _ (onesVec_mem_regularLocusOpens d),
    IsOneApply.one_apply] at hval
  exact zero_ne_one hval

/-- Nontriviality of `LinearMap.range (testFunctionToSmoothMap d)` in every dimension `d ≥ 0`. -/
theorem exists_ne_zero_mem_range_testFunction (d : ℕ) :
    ∃ f : SmoothMap (regularLocusOpens d) ℂ,
      f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ f ≠ 0 := by
  obtain ⟨φ, hne⟩ := exists_ne_zero_testFunction d
  refine ⟨testFunctionToSmoothMap d φ, LinearMap.mem_range_self _ φ, fun h0 ↦ hne ?_⟩
  exact testFunctionToSmoothMap_injective d (h0.trans (map_zero _).symm)

end TestFunctions

/-! ### Conjugation and Operator Stability of Test Functions -/

section TestOperations

/-- Pointwise complex conjugation on `SmoothMap (regularLocusOpens d) ℂ`. -/
def conjSmoothMap {d : ℕ} (f : SmoothMap (regularLocusOpens d) ℂ) :
    SmoothMap (regularLocusOpens d) ℂ :=
  SmoothMap.ofContDiffOn (fun y ↦ Complex.conjCLE (f.extend y))
    (Complex.conjCLE.contDiff.comp_contDiffOn f.contDiffOn_extend)

theorem conjSmoothMap_def {d : ℕ} (f : SmoothMap (regularLocusOpens d) ℂ) :
    conjSmoothMap f = SmoothMap.ofContDiffOn (fun y ↦ Complex.conjCLE (f.extend y))
      (Complex.conjCLE.contDiff.comp_contDiffOn f.contDiffOn_extend) := by rfl

@[simp, grind =] theorem conjSmoothMap_apply {d : ℕ} (f : SmoothMap (regularLocusOpens d) ℂ)
    (x : regularLocusOpens d) : conjSmoothMap f x = starRingEnd ℂ (f x) := by
  change SmoothMap.ofContDiffOn (fun y ↦ Complex.conjCLE (f.extend y))
    (Complex.conjCLE.contDiff.comp_contDiffOn f.contDiffOn_extend) x = starRingEnd ℂ (f x)
  rw [SmoothMap.ofContDiffOn_apply, Complex.conjCLE_apply, SmoothMap.extend_coe]

/-- Zero-extension of `conjSmoothMap f` equals pointwise complex conjugation of `f.extend`. -/
@[simp] theorem extend_conjSmoothMap {d : ℕ} (f : SmoothMap (regularLocusOpens d) ℂ)
    (y : EuclideanSpace ℝ (Fin d)) : (conjSmoothMap f).extend y = starRingEnd ℂ (f.extend y) := by
  by_cases hy : y ∈ regularLocusOpens d
  · rw [SmoothMap.extend_apply_of_mem _ hy, conjSmoothMap_apply,
      SmoothMap.extend_apply_of_mem _ hy]
  · rw [SmoothMap.extend_apply_of_notMem _ hy, SmoothMap.extend_apply_of_notMem _ hy, map_zero]

@[simp] theorem conjSmoothMap_conjSmoothMap {d : ℕ} (f : SmoothMap (regularLocusOpens d) ℂ) :
    conjSmoothMap (conjSmoothMap f) = f := by
  refine SmoothMap.ext fun x ↦ ?_
  simp

/-- Pointwise complex conjugation as an `ℝ`-continuous linear map on
`𝓓(regularLocusOpens d, ℂ)`, defined via `TestFunction.postcompCLM`. -/
def conjTestFunction {d : ℕ} :
    𝓓(regularLocusOpens d, ℂ) →L[ℝ] 𝓓(regularLocusOpens d, ℂ) :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

theorem conjTestFunction_def {d : ℕ} :
    (conjTestFunction : 𝓓(regularLocusOpens d, ℂ) →L[ℝ] 𝓓(regularLocusOpens d, ℂ)) =
      TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap := by rfl

@[simp, grind =] theorem conjTestFunction_apply {d : ℕ} (φ : 𝓓(regularLocusOpens d, ℂ))
    (y : EuclideanSpace ℝ (Fin d)) : conjTestFunction φ y = starRingEnd ℂ (φ y) := by
  rw [conjTestFunction_def, TestFunction.postcompCLM_apply]; rfl

/-- `testFunctionToSmoothMap d` intertwines `conjTestFunction` with `conjSmoothMap`. -/
theorem testFunctionToSmoothMap_conjTestFunction {d : ℕ} (φ : 𝓓(regularLocusOpens d, ℂ)) :
    testFunctionToSmoothMap d (conjTestFunction φ) = conjSmoothMap (testFunctionToSmoothMap d φ) :=
  SmoothMap.ext fun x ↦ by simp

/-- Coordinate partial derivative on `𝓓(regularLocusOpens d, ℂ)` via `TestFunction.lineDerivCLM`. -/
def partialTestFunction {d : ℕ} (i : Fin d) :
    𝓓(regularLocusOpens d, ℂ) →L[ℂ] 𝓓(regularLocusOpens d, ℂ) :=
  TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1)

theorem partialTestFunction_def {d : ℕ} (i : Fin d) :
    (partialTestFunction i : 𝓓(regularLocusOpens d, ℂ) →L[ℂ] 𝓓(regularLocusOpens d, ℂ)) =
      TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1) := by rfl

@[simp, grind =] theorem partialTestFunction_apply {d : ℕ} (i : Fin d)
    (φ : 𝓓(regularLocusOpens d, ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    partialTestFunction i φ y = fderiv ℝ φ y (EuclideanSpace.single i 1) := by
  rw [partialTestFunction_def, TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply]
  simp

/-- `testFunctionToSmoothMap d` intertwines `partialTestFunction i` with `partialOp d i`. -/
theorem testFunctionToSmoothMap_partialTestFunction {d : ℕ} (i : Fin d)
    (φ : 𝓓(regularLocusOpens d, ℂ)) :
    testFunctionToSmoothMap d (partialTestFunction i φ) =
      partialOp d i (testFunctionToSmoothMap d φ) :=
  SmoothMap.ext fun x ↦ by simp

private theorem hasCompactSupport_mul_extend {d : ℕ} (h : SmoothMap (regularLocusOpens d) ℂ)
    (φ : 𝓓(regularLocusOpens d, ℂ)) :
    HasCompactSupport (fun y ↦ h.extend y * φ y) := by
  have hsub : tsupport (fun y ↦ h.extend y * φ y) ⊆ tsupport φ :=
    closure_mono fun y hy ↦ by
      rw [Function.mem_support] at hy ⊢
      exact fun h0 ↦ hy (by simp [h0])
  exact φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsub

private theorem tsupport_mul_extend_subset {d : ℕ} (h : SmoothMap (regularLocusOpens d) ℂ)
    (φ : 𝓓(regularLocusOpens d, ℂ)) : tsupport (fun y ↦ h.extend y * φ y) ⊆
      (regularLocusOpens d : Set (EuclideanSpace ℝ (Fin d))) :=
  (closure_mono fun y hy ↦ by
    rw [Function.mem_support] at hy ⊢
    exact fun h0 ↦ hy (by simp [h0])).trans φ.tsupport_subset

/-- Left multiplication of `𝓓(regularLocusOpens d, ℂ)` by
`h : SmoothMap (regularLocusOpens d) ℂ`. -/
def mulSmoothTestFunction {d : ℕ} (h : SmoothMap (regularLocusOpens d) ℂ) :
    𝓓(regularLocusOpens d, ℂ) →ₗ[ℂ] 𝓓(regularLocusOpens d, ℂ) where
  toFun φ :=
    { toFun := fun y ↦ h.extend y * φ y
      contDiff' := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ regularLocusOpens d
        · exact (h.contDiffAt_extend hy).mul φ.contDiff.contDiffAt
        · have hy' : y ∉ tsupport φ := fun hmem ↦ hy (φ.tsupport_subset hmem)
          have hev : (fun z ↦ h.extend z * φ z) =ᶠ[nhds y] 0 := by
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz
            simp [hz]
          exact contDiffAt_const.congr_of_eventuallyEq hev
      hasCompactSupport' := hasCompactSupport_mul_extend h φ
      tsupport_subset' := tsupport_mul_extend_subset h φ }
  map_add' φ ψ := TestFunction.ext fun y ↦ by
    change h.extend y * (φ y + ψ y) = h.extend y * φ y + h.extend y * ψ y
    ring
  map_smul' c φ := TestFunction.ext fun y ↦ by
    change h.extend y * (c * φ y) = c * (h.extend y * φ y)
    ring

theorem mulSmoothTestFunction_def {d : ℕ} (h : SmoothMap (regularLocusOpens d) ℂ)
    (φ : 𝓓(regularLocusOpens d, ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    mulSmoothTestFunction h φ y = h.extend y * φ y := by rfl

@[simp, grind =] theorem mulSmoothTestFunction_apply {d : ℕ}
    (h : SmoothMap (regularLocusOpens d) ℂ) (φ : 𝓓(regularLocusOpens d, ℂ))
    (y : EuclideanSpace ℝ (Fin d)) : mulSmoothTestFunction h φ y = h.extend y * φ y := by rfl

/-- `testFunctionToSmoothMap d` intertwines `mulSmoothTestFunction h` with multiplication by `h`. -/
theorem testFunctionToSmoothMap_mulSmoothTestFunction {d : ℕ}
    (h : SmoothMap (regularLocusOpens d) ℂ) (φ : 𝓓(regularLocusOpens d, ℂ)) :
    testFunctionToSmoothMap d (mulSmoothTestFunction h φ) = h * testFunctionToSmoothMap d φ :=
  SmoothMap.ext fun x ↦ by simp

private theorem tsupport_comp_coordRefl_subset {d : ℕ} (i : Fin d)
    (φ : 𝓓(regularLocusOpens d, ℂ)) :
    tsupport (fun y ↦ φ (coordRefl d i y)) ⊆ coordRefl d i '' tsupport φ := by
  have hK' : IsCompact (coordRefl d i '' tsupport φ) :=
    φ.hasCompactSupport.image (coordRefl d i).continuous
  have hsupp : Function.support (fun y ↦ φ (coordRefl d i y)) ⊆ coordRefl d i '' tsupport φ :=
    fun y hy ↦ ⟨coordRefl d i y, subset_tsupport φ hy, coordRefl_apply_coordRefl d i y⟩
  exact closure_minimal hsupp hK'.isClosed

/-- Coordinate reflection operator on `𝓓(regularLocusOpens d, ℂ)`. -/
def reflTestFunction {d : ℕ} (i : Fin d) :
    𝓓(regularLocusOpens d, ℂ) →ₗ[ℂ] 𝓓(regularLocusOpens d, ℂ) where
  toFun φ :=
    { toFun := fun y ↦ φ (coordRefl d i y)
      contDiff' := φ.contDiff.comp (coordRefl d i).contDiff
      hasCompactSupport' :=
        (φ.hasCompactSupport.image (coordRefl d i).continuous).of_isClosed_subset
          (isClosed_tsupport _) (tsupport_comp_coordRefl_subset i φ)
      tsupport_subset' := (tsupport_comp_coordRefl_subset i φ).trans (by
        rintro _ ⟨y, hy, rfl⟩
        exact coordRefl_mem_regularLocusOpens_iff.mpr (φ.tsupport_subset hy)) }
  map_add' _ _ := TestFunction.ext fun _ ↦ rfl
  map_smul' _ _ := TestFunction.ext fun _ ↦ rfl

theorem reflTestFunction_def {d : ℕ} (i : Fin d) (φ : 𝓓(regularLocusOpens d, ℂ))
    (y : EuclideanSpace ℝ (Fin d)) : reflTestFunction i φ y = φ (coordRefl d i y) := by rfl

@[simp, grind =] theorem reflTestFunction_apply {d : ℕ} (i : Fin d)
    (φ : 𝓓(regularLocusOpens d, ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    reflTestFunction i φ y = φ (coordRefl d i y) := by rfl

/-- `testFunctionToSmoothMap d` intertwines `reflTestFunction i` with `reflOp d i`. -/
theorem testFunctionToSmoothMap_reflTestFunction {d : ℕ} (i : Fin d)
    (φ : 𝓓(regularLocusOpens d, ℂ)) :
    testFunctionToSmoothMap d (reflTestFunction i φ) = reflOp d i (testFunctionToSmoothMap d φ) :=
  SmoothMap.ext fun x ↦ by simp

end TestOperations

section OperatorStability
variable {d : ℕ}

/-- `LinearMap.range (testFunctionToSmoothMap d)` is closed under `conjSmoothMap`. -/
theorem conjSmoothMap_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    conjSmoothMap f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rcases hf with ⟨φ, rfl⟩
  rw [← testFunctionToSmoothMap_conjTestFunction]
  exact LinearMap.mem_range_self _ _

/-- `LinearMap.range (testFunctionToSmoothMap d)` is a left ideal under multiplication by
`SmoothMap (regularLocusOpens d) ℂ`. -/
theorem mul_mem_range_testFunction_left (h : SmoothMap (regularLocusOpens d) ℂ)
    {f : SmoothMap (regularLocusOpens d) ℂ} (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    h * f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rcases hf with ⟨φ, rfl⟩
  rw [← testFunctionToSmoothMap_mulSmoothTestFunction]
  exact LinearMap.mem_range_self _ _

/-- `LinearMap.range (testFunctionToSmoothMap d)` is a right ideal under multiplication by
`SmoothMap (regularLocusOpens d) ℂ`. -/
theorem mul_mem_range_testFunction_right (h : SmoothMap (regularLocusOpens d) ℂ)
    {f : SmoothMap (regularLocusOpens d) ℂ} (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    f * h ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [mul_comm]
  exact mul_mem_range_testFunction_left h hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is preserved by `mulBySmooth`. -/
theorem mulBySmooth_mem_range_testFunction (φ : SmoothMap (regularLocusOpens d) ℂ)
    {f : SmoothMap (regularLocusOpens d) ℂ} (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    mulBySmooth φ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : mulBySmooth φ f = φ * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left φ hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `reflOp d i`. -/
theorem reflOp_mem_range_testFunction (i : Fin d) {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    reflOp d i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rcases hf with ⟨φ, rfl⟩
  rw [← testFunctionToSmoothMap_reflTestFunction]
  exact LinearMap.mem_range_self _ _

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `coordOp d i`. -/
theorem coordOp_mem_range_testFunction (i : Fin d) {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    coordOp d i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : coordOp d i f = coordOp d i 1 * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left _ hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `coordInvOp d i`. -/
theorem coordInvOp_mem_range_testFunction (i : Fin d) {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    coordInvOp d i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : coordInvOp d i f = coordInvOp d i 1 * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left _ hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `partialOp d i`. -/
theorem partialOp_mem_range_testFunction (i : Fin d) {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    partialOp d i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rcases hf with ⟨φ, rfl⟩
  rw [← testFunctionToSmoothMap_partialTestFunction]
  exact LinearMap.mem_range_self _ _

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dunklOp μ i`. -/
theorem dunklOp_mem_range_testFunction (μ : Fin d → ℝ) (i : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ} (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklOp μ i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dunklOp_def, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self]
  exact Submodule.add_mem _ (partialOp_mem_range_testFunction i hf)
    (Submodule.smul_mem _ _ (coordInvOp_mem_range_testFunction i
      (Submodule.sub_mem _ hf (reflOp_mem_range_testFunction i hf))))

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `radialSqOp d`. -/
theorem radialSqOp_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialSqOp d f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : radialSqOp d f = radialSqOp d 1 * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left _ hf

end OperatorStability

section RadialStability
variable {d : ℕ} [NeZero d]

/-- In dimension `d ≥ 1`, `LinearMap.range (testFunctionToSmoothMap d)` is invariant under
`radialOp d`. -/
theorem radialOp_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialOp d f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : radialOp d f = radialOp d 1 * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left _ hf

/-- In dimension `d ≥ 1`, `LinearMap.range (testFunctionToSmoothMap d)` is invariant under
`radialInvOp d`. -/
theorem radialInvOp_mem_range_testFunction {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialInvOp d f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : radialInvOp d f = radialInvOp d 1 * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left _ hf

/-- In dimension `d ≥ 1`, `LinearMap.range (testFunctionToSmoothMap d)` is invariant under
`radialZPowOp d m` for every `m : ℤ`. -/
theorem radialZPowOp_mem_range_testFunction (m : ℤ) {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialZPowOp d m f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have heq : radialZPowOp d m f = radialZPowOp d m 1 * f := SmoothMap.ext fun x ↦ by simp
  rw [heq]
  exact mul_mem_range_testFunction_left _ hf

end RadialStability

/-! ### Reflection-Invariant Dunkl Weight `dunklWeight` -/

/-- The reflection-invariant Dunkl power weight `w_μ(x) = ∏ i, |x_i| ^ (2 * μ_i)` on
`regularLocus d`, extended by `0` on the hyperplane union `(regularLocus d)ᶜ`. -/
def dunklWeight {d : ℕ} (μ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator (regularLocus d) (fun y ↦ ∏ i : Fin d, |y i| ^ (2 * μ i)) x

/-- Definitional formula for `dunklWeight μ x`. -/
theorem dunklWeight_def {d : ℕ} (μ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dunklWeight μ x =
      Set.indicator (regularLocus d) (fun y ↦ ∏ i : Fin d, |y i| ^ (2 * μ i)) x := by rfl

/-- On `regularLocus d`, `dunklWeight μ x` equals `∏ i : Fin d, |x i| ^ (2 * μ i)`. -/
theorem dunklWeight_of_mem {d : ℕ} (μ : Fin d → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularLocus d) : dunklWeight μ x = ∏ i : Fin d, |x i| ^ (2 * μ i) :=
  Set.indicator_of_mem hx _

/-- Outside `regularLocus d`, `dunklWeight μ x` vanishes. -/
theorem dunklWeight_of_notMem {d : ℕ} (μ : Fin d → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ regularLocus d) : dunklWeight μ x = 0 :=
  Set.indicator_of_notMem hx _

/-- On `regularLocus d`, the Dunkl weight `dunklWeight μ x` is strictly positive. -/
theorem dunklWeight_pos_of_mem {d : ℕ} (μ : Fin d → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularLocus d) : 0 < dunklWeight μ x := by
  rw [dunklWeight_of_mem μ hx]
  exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos
    (abs_pos.mpr ((mem_regularLocus_iff.mp hx) i)) (2 * μ i)

/-- The Dunkl weight `dunklWeight μ x` is nonnegative everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem dunklWeight_nonneg {d : ℕ} (μ : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ dunklWeight μ x := by
  by_cases hx : x ∈ regularLocus d
  · exact (dunklWeight_pos_of_mem μ hx).le
  · rw [dunklWeight_of_notMem μ hx]

@[simp] theorem dunklWeight_coordRefl {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : dunklWeight μ (coordRefl d i x) = dunklWeight μ x := by
  by_cases hx : x ∈ regularLocus d
  · rw [dunklWeight_of_mem μ (coordRefl_mem_regularLocus_iff.mpr hx), dunklWeight_of_mem μ hx]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [coordRefl_apply]
    split_ifs with hji
    · subst hji; rw [abs_neg]
    · rfl
  · rw [dunklWeight_of_notMem μ (mt coordRefl_mem_regularLocus_iff.mp hx),
      dunklWeight_of_notMem μ hx]

/-- For zero multiplicity `μ = 0`, `dunklWeight 0 x = 1` at every `x ∈ regularLocus d`. -/
theorem dunklWeight_zero_param_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularLocus d) : dunklWeight (0 : Fin d → ℝ) x = 1 := by
  rw [dunklWeight_of_mem _ hx]
  simp

private theorem abs_rpow_two_mul_eq_sq_rpow (t a : ℝ) : |t| ^ (2 * a) = (t ^ 2) ^ a := by
  rw [Real.rpow_mul (abs_nonneg t), Real.rpow_two, sq_abs]

private theorem dunklWeight_eq_prod_sq_rpow_of_mem {d : ℕ} (μ : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ regularLocus d) :
    dunklWeight μ x = ∏ i : Fin d, (x i ^ 2) ^ μ i := by
  rw [dunklWeight_of_mem μ hx]
  exact Finset.prod_congr rfl fun i _ ↦ abs_rpow_two_mul_eq_sq_rpow (x i) (μ i)

private theorem hasFDerivAt_coord_sq_rpow {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularLocus d) (j : Fin d) (a : ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j ^ 2) ^ a)
      ((a * (x j ^ 2) ^ (a - 1) * (2 * x j)) • (EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hd1 := (hasDerivAt_pow 2 (x j)).comp_hasFDerivAt x hproj
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j ^ 2)
      ((2 * x j) • (EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
    refine HasFDerivAt.congr_fderiv hd1 ?_
    ext v; simp [smul_apply]
  have hd2 := (Real.hasDerivAt_rpow_const (p := a)
    (Or.inl (pow_ne_zero 2 ((mem_regularLocus_iff.mp hx) j)))).comp_hasFDerivAt x hsq
  refine HasFDerivAt.congr_fderiv hd2 ?_
  ext v; simp [smul_apply]; ring

/-- The Dunkl weight `dunklWeight μ` is smooth (`C^∞`) on `regularLocus d` across `ℝᵈ`. -/
theorem contDiffOn_dunklWeight {d : ℕ} (μ : Fin d → ℝ) :
    ContDiffOn ℝ ∞ (dunklWeight μ) (regularLocus d) := by
  have hprod : ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (y i ^ 2) ^ μ i) (regularLocus d) :=
    contDiffOn_prod fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2).contDiffOn).rpow_const_of_ne
        fun y hy ↦ pow_ne_zero 2 ((mem_regularLocus_iff.mp hy) i)
  exact hprod.congr fun y hy ↦ dunklWeight_eq_prod_sq_rpow_of_mem μ hy

/-- Logarithmic partial derivative formula `∂_i w_μ(x) = 2 μ_i x_i⁻¹ w_μ(x)` on `regularLocus d`. -/
theorem fderiv_dunklWeight_single_of_mem {d : ℕ} (μ : Fin d → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularLocus d) (i : Fin d) :
    fderiv ℝ (dunklWeight μ) x (EuclideanSpace.single i 1) =
      2 * μ i * (x i)⁻¹ * dunklWeight μ x := by
  have heq : dunklWeight μ =ᶠ[nhds x]
      fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (y j ^ 2) ^ μ j := by
    filter_upwards [(isOpen_regularLocus d).mem_nhds hx] with y hy
    exact dunklWeight_eq_prod_sq_rpow_of_mem μ hy
  have hprod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ j ∈ (Finset.univ : Finset (Fin d)), (y j ^ 2) ^ μ j)
      (∑ j ∈ (Finset.univ : Finset (Fin d)),
        (∏ k ∈ Finset.univ.erase j, (x k ^ 2) ^ μ k) •
          ((μ j * (x j ^ 2) ^ (μ j - 1) * (2 * x j)) •
            (EuclideanSpace.proj (𝕜 := ℝ) j))) x :=
    HasFDerivAt.finsetProd fun j _ ↦ hasFDerivAt_coord_sq_rpow hx j (μ j)
  rw [heq.fderiv_eq, hprod.fderiv, sum_apply, Finset.sum_eq_single i]
  · simp only [smul_apply, smul_eq_mul, EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply,
      ↓reduceIte, mul_one]
    have hxi : x i ≠ 0 := (mem_regularLocus_iff.mp hx) i
    have hxsq_pos : 0 < x i ^ 2 := sq_pos_of_ne_zero hxi
    rw [Real.rpow_sub hxsq_pos, Real.rpow_one, dunklWeight_eq_prod_sq_rpow_of_mem μ hx,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    field_simp [hxi]
  · intro j _ hji
    simp [smul_apply, EuclideanSpace.proj, Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### Weighted Dunkl Inner Product `dunklInner` and Integrand Regularity -/

/-- The weighted Dunkl sesquilinear inner product
`⟨g | f⟩_μ = ∫ x, conj(g.extend x) * f.extend x * w_μ(x)` (conjugate-linear in `g`, `ℂ`-linear in
`f`) wrt Lebesgue `volume` on `EuclideanSpace ℝ (Fin d)`. -/
def dunklInner {d : ℕ} (μ : Fin d → ℝ) (g f : SmoothMap (regularLocusOpens d) ℂ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)

/-- Definitional formula for `dunklInner μ g f`. -/
theorem dunklInner_def {d : ℕ} (μ : Fin d → ℝ) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ g f =
      ∫ x : EuclideanSpace ℝ (Fin d),
        starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ) := by rfl

/-- The full-space integral `dunklInner μ g f` equals the set integral over `regularLocus d`. -/
theorem dunklInner_eq_setIntegral_regularLocus {d : ℕ} (μ : Fin d → ℝ)
    (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ g f =
      ∫ x in regularLocus d, starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ) := by
  rw [dunklInner_def]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    simp [dunklWeight_of_notMem μ hx]).symm

private theorem tsupport_integrand_dunklInner_subset {d : ℕ} (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (h : g ∈ LinearMap.range (testFunctionToSmoothMap d) ∨
      f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
        starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) ∧
      tsupport (fun x : EuclideanSpace ℝ (Fin d) ↦
        starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) ⊆ regularLocus d := by
  rcases h with hg | hf
  · have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦
        starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) ⊆
          Function.support g.extend :=
      fun x hx hgx ↦ hx (by simp [hgx])
    have hts := closure_mono hsub
    exact ⟨(hasCompactSupport_extend_of_mem_range_testFunction hg).of_isClosed_subset
      (isClosed_tsupport _) hts,
      hts.trans (tsupport_extend_subset_regularLocus_of_mem_range_testFunction hg)⟩
  · have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦
        starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) ⊆
          Function.support f.extend :=
      fun x hx hfx ↦ hx (by simp [hfx])
    have hts := closure_mono hsub
    exact ⟨(hasCompactSupport_extend_of_mem_range_testFunction hf).of_isClosed_subset
      (isClosed_tsupport _) hts,
      hts.trans (tsupport_extend_subset_regularLocus_of_mem_range_testFunction hf)⟩

/-- Whenever either `g` or `f` lies in `LinearMap.range (testFunctionToSmoothMap d)`, the Dunkl
inner-product integrand `x ↦ conj(g.extend x) * f.extend x * w_μ(x)` has compact support. -/
theorem hasCompactSupport_integrand_dunklInner {d : ℕ} (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (h : g ∈ LinearMap.range (testFunctionToSmoothMap d) ∨
      f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦
      starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) :=
  (tsupport_integrand_dunklInner_subset μ h).1

/-- Whenever either `g` or `f` lies in `LinearMap.range (testFunctionToSmoothMap d)`, the
Dunkl inner-product integrand is globally `C^∞` on `ℝᵈ`. -/
theorem contDiff_integrand_dunklInner {d : ℕ} (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (h : g ∈ LinearMap.range (testFunctionToSmoothMap d) ∨
      f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) := by
  have hts := (tsupport_integrand_dunklInner_subset μ h).2
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ regularLocus d
  · have hxo : x ∈ regularLocusOpens d := mem_regularLocusOpens_iff_mem_regularLocus.mpr hx
    have hg' : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ starRingEnd ℂ (g.extend y)) x :=
      Complex.conjCLE.contDiff.contDiffAt.comp x (g.contDiffAt_extend hxo)
    have hw' : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ (dunklWeight μ y : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((contDiffOn_dunklWeight μ).contDiffAt ((isOpen_regularLocus d).mem_nhds hx))
    exact (hg'.mul (f.contDiffAt_extend hxo)).mul hw'
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun hx' ↦ hx (hts hx'))

/-- Whenever either `g` or `f` lies in `LinearMap.range (testFunctionToSmoothMap d)`, the Dunkl
inner-product integrand is Lebesgue integrable on `ℝᵈ` via `TestFunction.integrable_bilin`. -/
theorem integrable_integrand_dunklInner {d : ℕ} (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (h : g ∈ LinearMap.range (testFunctionToSmoothMap d) ∨
      f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) := by
  have hw_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (dunklWeight μ x : ℂ))
      (regularLocusOpens d) := by
    rw [coe_regularLocusOpens]
    exact Complex.continuous_ofReal.comp_continuousOn (contDiffOn_dunklWeight μ).continuousOn
  have hreg_meas : MeasurableSet (regularLocusOpens d : Set (EuclideanSpace ℝ (Fin d))) :=
    (regularLocusOpens d).isOpen.measurableSet
  rcases h with ⟨γ, rfl⟩ | ⟨φ, rfl⟩
  · have hloc : LocallyIntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ f.extend x * (dunklWeight μ x : ℂ))
        (regularLocusOpens d) volume :=
      (f.contDiffOn_extend.continuousOn.mul hw_cont).locallyIntegrableOn hreg_meas
    have hint := (conjTestFunction γ).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hloc
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', extend_testFunctionToSmoothMap,
      conjTestFunction_apply, mul_assoc]
  · have hg_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦
        starRingEnd ℂ (g.extend x) * (dunklWeight μ x : ℂ)) (regularLocusOpens d) :=
      (Complex.conjCLE.continuous.comp_continuousOn g.contDiffOn_extend.continuousOn).mul hw_cont
    have hloc : LocallyIntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ starRingEnd ℂ (g.extend x) * (dunklWeight μ x : ℂ))
        (regularLocusOpens d) volume := hg_cont.locallyIntegrableOn hreg_meas
    have hint := φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hloc
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', extend_testFunctionToSmoothMap]
    ring

/-! ### Sesquilinearity, Hermitian Symmetry, and Positive-Definiteness -/

section Sesquilinear
variable {d : ℕ} (μ : Fin d → ℝ)

@[simp] theorem dunklInner_zero_left (f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ 0 f = 0 := by
  simp [dunklInner_def, SmoothMap.extend_zero]

@[simp] theorem dunklInner_zero_right (g : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ g 0 = 0 := by
  simp [dunklInner_def, SmoothMap.extend_zero]

/-- Left additivity of `dunklInner μ` when `f ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_add_left {g₁ g₂ f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (g₁ + g₂) f = dunklInner μ g₁ f + dunklInner μ g₂ f := by
  simp only [dunklInner_def, SmoothMap.extend_add, Pi.add_apply, map_add, add_mul]
  exact integral_add (integrable_integrand_dunklInner μ (.inr hf))
    (integrable_integrand_dunklInner μ (.inr hf))

/-- Right additivity of `dunklInner μ` when `g ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_add_right {g f₁ f₂ : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ g (f₁ + f₂) = dunklInner μ g f₁ + dunklInner μ g f₂ := by
  simp only [dunklInner_def, SmoothMap.extend_add, Pi.add_apply, mul_add, add_mul]
  exact integral_add (integrable_integrand_dunklInner μ (.inl hg))
    (integrable_integrand_dunklInner μ (.inl hg))

/-- Left negation invariance `⟨-g | f⟩_μ = -⟨g | f⟩_μ`. -/
theorem dunklInner_neg_left (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (-g) f = -dunklInner μ g f := by
  simp only [dunklInner_def, SmoothMap.extend_neg, Pi.neg_apply, map_neg, neg_mul, integral_neg]

/-- Right negation invariance `⟨g | -f⟩_μ = -⟨g | f⟩_μ`. -/
theorem dunklInner_neg_right (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ g (-f) = -dunklInner μ g f := by
  simp only [dunklInner_def, SmoothMap.extend_neg, Pi.neg_apply, mul_neg, neg_mul, integral_neg]

/-- Left subtraction linearity of `dunklInner μ` when
`f ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_sub_left {g₁ g₂ f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (g₁ - g₂) f = dunklInner μ g₁ f - dunklInner μ g₂ f := by
  rw [sub_eq_add_neg, dunklInner_add_left μ hf, dunklInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `dunklInner μ` when
`g ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_sub_right {g f₁ f₂ : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ g (f₁ - f₂) = dunklInner μ g f₁ - dunklInner μ g f₂ := by
  rw [sub_eq_add_neg, dunklInner_add_right μ hg, dunklInner_neg_right, sub_eq_add_neg]

/-- Conjugate-linearity `⟨c • g | f⟩_μ = conj(c) * ⟨g | f⟩_μ` in the first entry. -/
theorem dunklInner_smul_left (c : ℂ) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (c • g) f = starRingEnd ℂ c * dunklInner μ g f := by
  simp only [dunklInner_def, SmoothMap.extend_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    integral_const_mul]

/-- Complex-linearity `⟨g | c • f⟩_μ = c * ⟨g | f⟩_μ` in the second entry. -/
theorem dunklInner_smul_right (c : ℂ) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ g (c • f) = c * dunklInner μ g f := by
  rw [dunklInner_def, dunklInner_def, ← integral_const_mul]
  congr 1; ext x; rw [SmoothMap.extend_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Finite-sum left linearity of `dunklInner μ` when
`f ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_sum_left {ι : Type*} (s : Finset ι)
    (g : ι → SmoothMap (regularLocusOpens d) ℂ) {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (∑ i ∈ s, g i) f = ∑ i ∈ s, dunklInner μ (g i) f := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dunklInner_add_left μ hf, ih, Finset.sum_insert ha]

/-- Finite-sum right linearity of `dunklInner μ` when
`g ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_sum_right {ι : Type*} (s : Finset ι)
    (f : ι → SmoothMap (regularLocusOpens d) ℂ) {g : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ g (∑ i ∈ s, f i) = ∑ i ∈ s, dunklInner μ g (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dunklInner_add_right μ hg, ih, Finset.sum_insert ha]

/-- Hermitian conjugate symmetry `star (dunklInner μ g f) = dunklInner μ f g`. -/
theorem star_dunklInner (g f : SmoothMap (regularLocusOpens d) ℂ) :
    star (dunklInner μ g f) = dunklInner μ f g := by
  rw [dunklInner_def, dunklInner_def]
  change (starRingEnd ℂ) (∫ x : EuclideanSpace ℝ (Fin d),
      starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)) = _
  rw [← integral_conj]; congr 1; ext x
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]; ring

private theorem dunklInner_self_eq_integral_normSq (f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ f f =
      ((∫ x : EuclideanSpace ℝ (Fin d),
        Complex.normSq (f.extend x) * dunklWeight μ x : ℝ) : ℂ) := by
  rw [dunklInner_def, ← integral_complex_ofReal]
  congr 1; ext x
  rw [mul_comm (starRingEnd ℂ (f.extend x)) (f.extend x), Complex.mul_conj, Complex.ofReal_mul]

/-- The imaginary part of `dunklInner μ f f` vanishes for every
`f : SmoothMap (regularLocusOpens d) ℂ`. -/
theorem dunklInner_self_im (f : SmoothMap (regularLocusOpens d) ℂ) :
    (dunklInner μ f f).im = 0 := by
  rw [dunklInner_self_eq_integral_normSq, Complex.ofReal_im]

/-- Every self-inner-product `dunklInner μ f f` equals the coercion of its real part. -/
theorem dunklInner_self_eq_ofReal_re (f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ f f = ((dunklInner μ f f).re : ℂ) :=
  Complex.ext (by simp) (by simp [dunklInner_self_im])

/-- The real part of `dunklInner μ f f` is nonnegative for every
`f : SmoothMap (regularLocusOpens d) ℂ`. -/
theorem dunklInner_self_re_nonneg (f : SmoothMap (regularLocusOpens d) ℂ) :
    0 ≤ (dunklInner μ f f).re := by
  rw [dunklInner_self_eq_integral_normSq, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ mul_nonneg (Complex.normSq_nonneg _) (dunklWeight_nonneg μ x)

/-- Positive-definiteness of `dunklInner μ` on `LinearMap.range (testFunctionToSmoothMap d)`:
`dunklInner μ f f = 0 ↔ f = 0`. -/
theorem dunklInner_self_eq_zero_iff {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) : dunklInner μ f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Complex.normSq (f.extend x) * dunklWeight μ x
    have hψ_eq : ψ = fun x ↦ Complex.reCLM
        (starRingEnd ℂ (f.extend x) * f.extend x * (dunklWeight μ x : ℂ)) := by
      ext x
      rw [Complex.reCLM_apply, mul_comm (starRingEnd ℂ (f.extend x)) (f.extend x),
        Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hψ_cont : Continuous ψ := by
      rw [hψ_eq]
      exact Complex.reCLM.continuous.comp (contDiff_integrand_dunklInner μ (.inr hf)).continuous
    have hψ_int : Integrable ψ := by
      rw [hψ_eq]
      exact Complex.reCLM.integrable_comp (integrable_integrand_dunklInner μ (.inr hf))
    have hψ_nonneg : ∀ x, 0 ≤ ψ x :=
      fun x ↦ mul_nonneg (Complex.normSq_nonneg _) (dunklWeight_nonneg μ x)
    have hint0 : ∫ x, ψ x = 0 := by
      have hre := congrArg Complex.re h0
      rw [dunklInner_self_eq_integral_normSq, Complex.ofReal_re] at hre
      exact hre
    have hae : ψ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hψ_nonneg) hψ_int).mp hint0
    have hall : ψ = 0 := Measure.eq_of_ae_eq hae hψ_cont continuous_zero
    refine SmoothMap.ext fun x ↦ ?_
    have hψx : ψ x.val = 0 := congrFun hall x.val
    dsimp only [ψ] at hψx
    rw [SmoothMap.extend_coe] at hψx
    rw [IsZeroApply.zero_apply]
    rcases mul_eq_zero.mp hψx with hfx | hwx
    · exact Complex.normSq_eq_zero.mp hfx
    · exact absurd hwx
        (dunklWeight_pos_of_mem μ (mem_regularLocusOpens_iff_mem_regularLocus.mp x.property)).ne'
  · rintro rfl
    exact dunklInner_zero_left μ 0

/-- Direct positive-definiteness of `dunklInner μ` on `𝓓(regularLocusOpens d, ℂ)`. -/
theorem dunklInner_testFunction_self_eq_zero_iff (φ : 𝓓(regularLocusOpens d, ℂ)) :
    dunklInner μ (testFunctionToSmoothMap d φ) (testFunctionToSmoothMap d φ) = 0 ↔ φ = 0 := by
  rw [dunklInner_self_eq_zero_iff μ (LinearMap.mem_range_self _ φ)]
  exact ⟨fun h ↦ testFunctionToSmoothMap_injective d (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- Strict positivity `0 < (dunklInner μ f f).re` for nonzero
`f ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_self_re_pos_of_ne_zero {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) (hne : f ≠ 0) :
    0 < (dunklInner μ f f).re := by
  refine lt_of_le_of_ne (dunklInner_self_re_nonneg μ f) fun hre ↦ hne ?_
  apply (dunklInner_self_eq_zero_iff μ hf).mp
  rw [dunklInner_self_eq_ofReal_re, ← hre, Complex.ofReal_zero]

end Sesquilinear

/-! ### Symmetry of Reflections and Real Multipliers -/

section MultiplierSymmetry
variable {d : ℕ} (μ : Fin d → ℝ)

/-- Coordinate reflections `reflOp d i` are formally self-adjoint wrt `dunklInner μ`. -/
theorem dunklInner_reflOp_left (i : Fin d) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (reflOp d i g) f = dunklInner μ g (reflOp d i f) := by
  rw [dunklInner_def, dunklInner_def]
  have hmp : MeasurePreserving (coordRefl d i).toMeasurableEquiv volume volume :=
    (coordRefl d i).measurePreserving
  rw [← hmp.integral_comp']
  congr 1; ext x
  simp [extend_reflOp, coordRefl_apply_coordRefl, dunklWeight_coordRefl]

/-- Coordinate multipliers `coordOp d i` are formally self-adjoint wrt `dunklInner μ`. -/
theorem dunklInner_coordOp_left (i : Fin d) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (coordOp d i g) f = dunklInner μ g (coordOp d i f) := by
  rw [dunklInner_def, dunklInner_def]
  congr 1; ext x
  simp only [extend_coordOp, map_mul, Complex.conj_ofReal]
  ring

/-- Inverse-coordinate multipliers `coordInvOp d i` are formally self-adjoint wrt `dunklInner μ`. -/
theorem dunklInner_coordInvOp_left (i : Fin d) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (coordInvOp d i g) f = dunklInner μ g (coordInvOp d i f) := by
  rw [dunklInner_def, dunklInner_def]
  congr 1; ext x
  simp only [extend_coordInvOp, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- The squared radial multiplier `radialSqOp d` is formally self-adjoint wrt `dunklInner μ`. -/
theorem dunklInner_radialSqOp_left (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (radialSqOp d g) f = dunklInner μ g (radialSqOp d f) := by
  rw [dunklInner_def, dunklInner_def]
  congr 1; ext x
  simp only [extend_radialSqOp, map_mul, Complex.conj_ofReal]
  ring

end MultiplierSymmetry

section RadialSymmetry
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

/-- In dimension `d ≥ 1`, the radial multiplier `radialOp d` is symmetric wrt `dunklInner μ`. -/
theorem dunklInner_radialOp_left (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (radialOp d g) f = dunklInner μ g (radialOp d f) := by
  rw [dunklInner_def, dunklInner_def]
  congr 1; ext x
  simp only [extend_radialOp, map_mul, Complex.conj_ofReal]
  ring

/-- In dimension `d ≥ 1`, `radialInvOp d` is symmetric wrt `dunklInner μ`. -/
theorem dunklInner_radialInvOp_left (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (radialInvOp d g) f = dunklInner μ g (radialInvOp d f) := by
  rw [dunklInner_def, dunklInner_def]
  congr 1; ext x
  simp only [extend_radialInvOp, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- In dimension `d ≥ 1`, every integer radial power `radialZPowOp d m` is symmetric wrt
`dunklInner μ`. -/
theorem dunklInner_radialZPowOp_left (m : ℤ) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    dunklInner μ (radialZPowOp d m g) f = dunklInner μ g (radialZPowOp d m f) := by
  rw [dunklInner_def, dunklInner_def]
  congr 1; ext x
  simp only [extend_radialZPowOp, map_mul, Complex.conj_ofReal]
  ring

end RadialSymmetry

/-! ### Dunkl Integration by Parts (`⟨D_i g | f⟩_μ = -⟨g | D_i f⟩_μ`) -/

/-- The integral over `EuclideanSpace ℝ (Fin d)` of any directional coordinate derivative of a
compactly supported `C¹` function `Φ : ℝᵈ → ℂ` vanishes. -/
theorem integral_fderiv_single_eq_zero_of_hasCompactSupport {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℂ} (hΦ : ContDiff ℝ 1 Φ) (hcpt : HasCompactSupport Φ)
    (i : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), fderiv ℝ Φ x (EuclideanSpace.single i 1) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    let Ψ : (Fin (n + 1) → ℝ) → ℂ := Φ ∘ eL.symm
    have hΨ : ContDiff ℝ 1 Ψ := hΦ.comp eL.symm.contDiff
    have hΨ_diff : Differentiable ℝ Ψ := hΨ.differentiable one_ne_zero
    obtain ⟨R, hR⟩ := hcpt.isBounded.subset_ball 0
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hsuppM : tsupport Φ ⊆ Metric.ball 0 M :=
      hR.trans (Metric.ball_subset_ball (le_max_left R 1))
    let a : Fin (n + 1) → ℝ := fun _ ↦ -M
    let b : Fin (n + 1) → ℝ := fun _ ↦ M
    have hab : a ≤ b := fun _ ↦ by dsimp [a, b]; linarith
    have hΦ_zero_of_norm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), M ≤ ‖x‖ → Φ x = 0 := by
      intro x hxM
      refine Function.notMem_support.mp fun hs ↦ ?_
      have hlt : ‖x‖ < M := by simpa using hsuppM (subset_tsupport Φ hs)
      linarith
    have hΨ_fderiv_compl : ∀ y ∉ Set.Icc a b, fderiv ℝ Ψ y (Pi.single i 1) = 0 := by
      intro y hy
      have hy_not_tsupp : eL.symm y ∉ tsupport Φ := by
        intro hts
        apply hy
        have hlt : ‖eL.symm y‖ < M := by simpa using hsuppM hts
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> dsimp [a, b]
        · have hj : |y j| ≤ ‖eL.symm y‖ := by
            simpa [eL, Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm y) j
          linarith [neg_abs_le (y j)]
        · have hj : |y j| ≤ ‖eL.symm y‖ := by
            simpa [eL, Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm y) j
          linarith [le_abs_self (y j)]
      have hev : Φ =ᶠ[nhds (eL.symm y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_not_tsupp
      have hevΨ : Ψ =ᶠ[nhds y] 0 := eL.symm.continuous.continuousAt.eventually hev
      rw [hevΨ.fderiv_eq]; simp
    have htrans : ∫ x : EuclideanSpace ℝ (Fin (n + 1)),
          fderiv ℝ Φ x (EuclideanSpace.single i 1) =
        ∫ y : Fin (n + 1) → ℝ, fderiv ℝ Ψ y (Pi.single i 1) := by
      rw [← he_vol.map_eq, he_emb.integral_map]
      congr 1; ext x
      have hdf : HasFDerivAt Ψ
          ((fderiv ℝ Φ (eL.symm (eL x))).comp eL.symm.toContinuousLinearMap) (eL x) :=
        ((hΦ.differentiable one_ne_zero) (eL.symm (eL x))).hasFDerivAt.comp
          (eL x) eL.symm.hasFDerivAt
      rw [hdf.fderiv, ContinuousLinearMap.comp_apply, eL.symm_apply_apply]
      rfl
    rw [htrans, ← setIntegral_eq_integral_of_forall_compl_eq_zero hΨ_fderiv_compl]
    let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ := fun j y ↦ if j = i then Ψ y else 0
    let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℂ :=
      fun j y ↦ if j = i then fderiv ℝ Ψ y else 0
    have hsum : ∀ y, (∑ j : Fin (n + 1), F' j y (Pi.single j 1)) =
        fderiv ℝ Ψ y (Pi.single i 1) := fun y ↦ by
      rw [Finset.sum_eq_single i]
      · simp [F']
      · intro j _ hji; simp [F', hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [← hsum]
    have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab F F' ∅
      Set.countable_empty
      (fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [F] using hΨ.continuous.continuousOn
        · simpa [F, hji] using continuousOn_const)
      (fun y _ j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [F, F'] using (hΨ_diff y).hasFDerivAt
        · simpa [F, F', hji] using hasFDerivAt_const (0 : ℂ) y)
      (by
        simp_rw [hsum]
        exact ((hΨ.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
    rw [hdiv]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      have hface : ∀ (c : ℝ), |c| = M → ∀ z : Fin n → ℝ, F j (j.insertNth c z) = 0 := by
        intro c hc z
        simp only [F, ↓reduceIte, Ψ, Function.comp_apply]
        apply hΦ_zero_of_norm
        have hj : |j.insertNth (α := fun _ ↦ ℝ) c z j| ≤
            ‖eL.symm (j.insertNth (α := fun _ ↦ ℝ) c z)‖ := by
          simpa [eL, Real.norm_eq_abs] using
            PiLp.norm_apply_le (eL.symm (j.insertNth (α := fun _ ↦ ℝ) c z)) j
        rw [Fin.insertNth_apply_same, hc] at hj
        exact hj
      have hb_abs : |b j| = M := abs_of_pos hM_pos
      have ha_abs : |a j| = M := by dsimp [a]; rw [abs_neg, abs_of_pos hM_pos]
      rw [setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ hface (b j) hb_abs z,
        setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ hface (a j) ha_abs z, sub_self]
    · simp [F, hji]

/-- Integration by parts for classical partial derivatives `partialOp d i` against the Dunkl
weight `w_μ`: `⟨∂_i g | f⟩_μ = -⟨g | ∂_i f⟩_μ - 2 μ_i ⟨g | X_i⁻¹ f⟩_μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_partialOp_left {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (partialOp d i g) f =
      -dunklInner μ g (partialOp d i f) - (2 * (μ i : ℂ)) * dunklInner μ g (coordInvOp d i f) := by
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ starRingEnd ℂ (g.extend x) * f.extend x * (dunklWeight μ x : ℂ)
  have hΦ_zero : ∫ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ Φ x (EuclideanSpace.single i 1) = 0 :=
    integral_fderiv_single_eq_zero_of_hasCompactSupport
      ((contDiff_integrand_dunklInner μ (.inl hg)).of_le (by simp))
      (hasCompactSupport_integrand_dunklInner μ (.inr hf)) i
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ Φ x (EuclideanSpace.single i 1) =
        (starRingEnd ℂ ((partialOp d i g).extend x) * f.extend x * (dunklWeight μ x : ℂ) +
          starRingEnd ℂ (g.extend x) * (partialOp d i f).extend x * (dunklWeight μ x : ℂ)) +
          (2 * (μ i : ℂ)) *
            (starRingEnd ℂ (g.extend x) * (coordInvOp d i f).extend x * (dunklWeight μ x : ℂ)) := by
    intro x
    by_cases hx : x ∈ regularLocus d
    · have hxo : x ∈ regularLocusOpens d := mem_regularLocusOpens_iff_mem_regularLocus.mpr hx
      have hd_g : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ starRingEnd ℂ (g.extend y))
          (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g.extend x)) x :=
        Complex.conjCLE.hasFDerivAt.comp x
          ((g.contDiffAt_extend hxo).differentiableAt (by simp)).hasFDerivAt
      have hd_f : HasFDerivAt f.extend (fderiv ℝ f.extend x) x :=
        ((f.contDiffAt_extend hxo).differentiableAt (by simp)).hasFDerivAt
      have hd_w : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (dunklWeight μ y : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ (dunklWeight μ) x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x (((contDiffOn_dunklWeight μ).contDiffAt
          ((isOpen_regularLocus d).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hd_Φ : HasFDerivAt Φ _ x := (hd_g.mul hd_f).mul hd_w
      rw [hd_Φ.fderiv]
      simp only [add_apply, smul_apply, Pi.mul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        fderiv_dunklWeight_single_of_mem μ hx i, SmoothMap.extend_apply_of_mem _ hxo,
        partialOp_apply, coordInvOp_apply]
      push_cast
      ring
    · have hx' : x ∉ tsupport Φ :=
        fun hts ↦ hx ((tsupport_integrand_dunklInner_subset μ (.inr hf)).2 hts)
      rw [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq]
      simp [dunklWeight_of_notMem μ hx]
  simp_rw [hpt] at hΦ_zero
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      starRingEnd ℂ ((partialOp d i g).extend x) * f.extend x * (dunklWeight μ x : ℂ)) :=
    integrable_integrand_dunklInner μ (.inr hf)
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      starRingEnd ℂ (g.extend x) * (partialOp d i f).extend x * (dunklWeight μ x : ℂ)) :=
    integrable_integrand_dunklInner μ (.inl hg)
  have hint12 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      starRingEnd ℂ ((partialOp d i g).extend x) * f.extend x * (dunklWeight μ x : ℂ) +
        starRingEnd ℂ (g.extend x) * (partialOp d i f).extend x * (dunklWeight μ x : ℂ)) :=
    hint1.add hint2
  have hint3 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 * (μ i : ℂ)) *
        (starRingEnd ℂ (g.extend x) * (coordInvOp d i f).extend x * (dunklWeight μ x : ℂ))) :=
    (integrable_integrand_dunklInner μ (.inl hg)).const_mul _
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const_mul,
    ← dunklInner_def, ← dunklInner_def, ← dunklInner_def] at hΦ_zero
  linear_combination hΦ_zero

/-- Dunkl integration by parts (formal skew-adjointness of `D_i`):
`⟨D_i g | f⟩_μ = -⟨g | D_i f⟩_μ` for all `g, f ∈ LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_dunklOp_left {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (dunklOp μ i g) f = -dunklInner μ g (dunklOp μ i f) := by
  have hT_left : dunklInner μ ((coordInvOp d i * (1 - reflOp d i)) g) f =
      dunklInner μ g (coordInvOp d i f) + dunklInner μ g (coordInvOp d i (reflOp d i f)) := by
    rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      dunklInner_coordInvOp_left,
      dunklInner_sub_left μ (coordInvOp_mem_range_testFunction i hf),
      dunklInner_reflOp_left]
    have hac : reflOp d i (coordInvOp d i f) = -coordInvOp d i (reflOp d i f) := by
      simpa only [mul_apply_eq_comp, LinearMap.neg_apply] using
        congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L f)
          (reflOp_mul_coordInvOp_self d i)
    rw [hac, dunklInner_neg_right, sub_neg_eq_add]
  have hT_right : dunklInner μ g ((coordInvOp d i * (1 - reflOp d i)) f) =
      dunklInner μ g (coordInvOp d i f) - dunklInner μ g (coordInvOp d i (reflOp d i f)) := by
    rw [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub,
      dunklInner_sub_right μ hg]
  rw [dunklOp_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, dunklInner_add_left μ hf, dunklInner_add_right μ hg,
    dunklInner_smul_left, dunklInner_smul_right, Complex.conj_ofReal,
    dunklInner_partialOp_left μ i hg hf, hT_left, hT_right]
  ring

end DunklCalculus
