module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Analysis.Bochner.LocallyCompactGroup

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Plancherel Measure on the Pontryagin Dual of a Locally Compact Abelian Group

For a locally compact Hausdorff abelian topological group $G$ equipped with a regular Haar measure
$\mu_G$, this module constructs the canonical Plancherel measure $\widehat{\mu}_G$ on the
Pontryagin dual $\widehat{G}$ (`PontryaginDual G`) via Bochner's representation theorem and the
Riesz–Markov–Kakutani representation theorem, proves the Plancherel identity on
$C_c(G, \mathbb{C})$, and establishes Haar invariance, regularity, and uniqueness of the Plancherel
measure.

## Main declarations

* `PontryaginDual.IsPositiveDefiniteMul`: positive-definiteness on multiplicative groups.
* `PontryaginDual.existsUnique_innerRegular_bochnerMeasure`: multiplicative Bochner theorem.
* `PontryaginDual.regular_of_innerRegular_of_isFiniteMeasure`: finite inner regular implies regular.
* `PontryaginDual.selfConv`, `PontryaginDual.bochnerMeasure`: self-convolution $f * f^*$ and its
  representing Bochner measure on `PontryaginDual G`.
* `PontryaginDual.hasCompactSupport_convStar`, `PontryaginDual.l1FourierTransform_convStar`,
  `PontryaginDual.aestronglyMeasurable_prod_of_continuous_of_exhaustion`,
  `PontryaginDual.continuous_norm_sq_l1FourierTransform`: cross-convolution, product measurability,
  and Fourier transform regularity properties.
* `PontryaginDual.plancherelFunctional`, `PontryaginDual.plancherelMeasure`: Plancherel functional
  on $C_c(\widehat{G}, \mathbb{R})$ and its Riesz–Markov–Kakutani Plancherel measure.
* `PontryaginDual.bochnerMeasure_eq_withDensity_plancherelMeasure`:
  $\mathrm{d}\sigma_f(\chi) = |\widehat{f}(\chi)|^2\,\mathrm{d}\widehat{\mu}_G(\chi)$.
* `PontryaginDual.plancherelMeasure_isHaarMeasure`, `PontryaginDual.plancherelMeasure_regular`,
  `PontryaginDual.plancherelMeasure_unique`: regularity, Haar property, and uniqueness.
* `PontryaginDual.integral_norm_sq_l1FourierTransform_eq`: Plancherel identity on
  $C_c(G, \mathbb{C})$.

## Source correspondence

* Situation D.1.2.6 (existence and uniqueness of the Plancherel measure on the Pontryagin dual).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ComplexOrder ENNReal NNReal Pointwise

namespace PontryaginDual

/-! ### Section 1: Multiplicative Bochner Bridge and Regularity -/

section PositiveDefiniteMul

variable {G : Type*} [CommGroup G]

/-- A complex-valued function `φ : G → ℂ` on a commutative group is **positive definite** if every
Hermitian quadratic form `∑ i, ∑ j, c i * star (c j) * φ (v i * (v j)⁻¹)` is a nonnegative real
number. -/
def IsPositiveDefiniteMul (φ : G → ℂ) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℂ) (v : Fin n → G),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ (v i * (v j)⁻¹)

/-- Definitional unfolding of `IsPositiveDefiniteMul`. -/
theorem isPositiveDefiniteMul_def (φ : G → ℂ) :
    IsPositiveDefiniteMul φ ↔
      ∀ (n : ℕ) (c : Fin n → ℂ) (v : Fin n → G),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * φ (v i * (v j)⁻¹) := Iff.rfl

/-- Multiplicative positive definiteness is equivalent to additive positive definiteness on
`Additive G`. -/
@[simp, grind =]
theorem isPositiveDefiniteMul_iff_isPositiveDefiniteSub (φ : G → ℂ) :
    IsPositiveDefiniteMul φ ↔
      TauCeti.IsPositiveDefiniteSub (fun x : Additive G ↦ φ (Additive.toMul x)) := by
  rw [isPositiveDefiniteMul_def, TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  exact ⟨fun h n c v ↦ by simpa [RCLike.star_def, sub_eq_add_neg] using h n c (Additive.toMul ∘ v),
    fun h n c v ↦ by simpa [RCLike.star_def, sub_eq_add_neg] using h n c (Additive.ofMul ∘ v)⟩

end PositiveDefiniteMul

section BochnerBridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Any finite inner regular Borel measure on a Hausdorff space is regular. -/
theorem regular_of_innerRegular_of_isFiniteMeasure {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] :
    μ.Regular := inferInstance

private def toMultAdditiveHom : Multiplicative (Additive G) →ₜ* G :=
  { toFun := fun g ↦ Additive.toMul (Multiplicative.toAdd g), map_one' := rfl,
    map_mul' := fun _ _ ↦ rfl, continuous_toFun := continuous_id }

private def ofMultAdditiveHom : G →ₜ* Multiplicative (Additive G) :=
  { toFun := fun g ↦ Multiplicative.ofAdd (Additive.ofMul g), map_one' := rfl,
    map_mul' := fun _ _ ↦ rfl, continuous_toFun := continuous_id }

private def dualEquivMultAdditive :
    PontryaginDual G ≃ₜ* PontryaginDual (Multiplicative (Additive G)) :=
  { toFun := PontryaginDual.map toMultAdditiveHom,
    invFun := PontryaginDual.map ofMultAdditiveHom,
    left_inv := fun _ ↦ PontryaginDual.ext fun _ ↦ rfl,
    right_inv := fun _ ↦ PontryaginDual.ext fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ PontryaginDual.ext fun _ ↦ rfl,
    continuous_toFun := map_continuous _, continuous_invFun := map_continuous _ }

private lemma map_dualEquiv_eval_eq
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    [MeasurableSpace (PontryaginDual (Multiplicative (Additive G)))]
    [BorelSpace (PontryaginDual (Multiplicative (Additive G)))]
    (σ : FiniteMeasure (PontryaginDual G)) (x : Additive G) :
    FiniteMeasure.pontryaginMeasureTransform
        (⟨σ.toMeasure.map (dualEquivMultAdditive (G := G)).toHomeomorph.toMeasurableEquiv,
          inferInstance⟩ :
          FiniteMeasure (PontryaginDual (Multiplicative (Additive G)))) x =
      ∫ χ, (χ (Additive.toMul x) : ℂ) ∂σ.toMeasure := by
  let em := (dualEquivMultAdditive (G := G)).toHomeomorph.toMeasurableEquiv
  let ν : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
    ⟨σ.toMeasure.map em, inferInstance⟩
  change ν.pontryaginMeasureTransform x = _; rw [FiniteMeasure.pontryaginMeasureTransform_apply ν x]
  exact (integral_map_equiv em _).trans (integral_congr_ae (.of_forall fun _ ↦ rfl))

private lemma dualEquiv_map_symm_map
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    [MeasurableSpace (PontryaginDual (Multiplicative (Additive G)))]
    [BorelSpace (PontryaginDual (Multiplicative (Additive G)))] (μ : Measure (PontryaginDual G)) :
    (μ.map (dualEquivMultAdditive (G := G)).toHomeomorph.toMeasurableEquiv).map
        (dualEquivMultAdditive (G := G)).toHomeomorph.toMeasurableEquiv.symm = μ := by
  let em := (dualEquivMultAdditive (G := G)).toHomeomorph.toMeasurableEquiv
  rw [Measure.map_map em.symm.measurable em.measurable]; simp

/-- **Multiplicative Bochner representation theorem**: on a locally compact abelian group `G`,
every continuous positive-definite function `φ : G → ℂ` is represented by a unique finite inner
regular Borel measure `σ` on `PontryaginDual G` via
`∀ g : G, ∫ χ, (χ g : ℂ) ∂σ.toMeasure = φ g`. -/
theorem existsUnique_innerRegular_bochnerMeasure [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    {φ : G → ℂ} (hcont : Continuous φ) (hpd : IsPositiveDefiniteMul φ) :
    ∃! σ : FiniteMeasure (PontryaginDual G),
      σ.toMeasure.InnerRegular ∧ ∀ g : G, ∫ χ, (χ g : ℂ) ∂σ.toMeasure = φ g := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let e := dualEquivMultAdditive (G := G); let em := e.toHomeomorph.toMeasurableEquiv
  obtain ⟨μ, ⟨_, hμ_eq⟩, hμ_uniq⟩ := ((isPositiveDefiniteMul_iff_isPositiveDefiniteSub φ).mp
    hpd).existsUnique_innerRegular_pontryaginMeasureTransform_eq_of_continuousAt hcont.continuousAt
  refine ⟨⟨μ.toMeasure.map em.symm, inferInstance⟩,
    ⟨Measure.InnerRegular.map_of_continuous (μ := μ.toMeasure) e.symm.continuous, fun g ↦ ?_⟩,
    fun τ ⟨_, hτ_eq⟩ ↦ ?_⟩
  · change ∫ χ, (χ g : ℂ) ∂(μ.toMeasure.map em.symm) = φ g; rw [integral_map_equiv em.symm]
    exact (integral_congr_ae (.of_forall fun _ ↦ rfl)).trans
      ((FiniteMeasure.pontryaginMeasureTransform_apply μ (Additive.ofMul g)).symm.trans
        (congrFun hμ_eq (Additive.ofMul g)))
  · let τ' : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
      ⟨τ.toMeasure.map em, inferInstance⟩
    have hmap : τ.toMeasure.map em = μ.toMeasure := congrArg FiniteMeasure.toMeasure
      (hμ_uniq τ' ⟨Measure.InnerRegular.map_of_continuous (μ := τ.toMeasure) e.continuous,
        funext fun x ↦ (map_dualEquiv_eval_eq τ x).trans (hτ_eq (Additive.toMul x))⟩)
    apply FiniteMeasure.toMeasure_injective; change τ.toMeasure = μ.toMeasure.map em.symm
    rw [← hmap, dualEquiv_map_symm_map τ.toMeasure]

/-- Uniqueness of finite inner regular measures on `PontryaginDual G` determined by their
Fourier–Stieltjes transforms. -/
theorem ext_finiteMeasure_of_forall_integral_char_eq [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace (PontryaginDual G)]
    [BorelSpace (PontryaginDual G)]
    {σ₁ σ₂ : FiniteMeasure (PontryaginDual G)}
    [σ₁.toMeasure.InnerRegular] [σ₂.toMeasure.InnerRegular]
    (h : ∀ g : G, ∫ χ, (χ g : ℂ) ∂σ₁.toMeasure = ∫ χ, (χ g : ℂ) ∂σ₂.toMeasure) : σ₁ = σ₂ := by
  let _ : MeasurableSpace (PontryaginDual (Multiplicative (Additive G))) := borel _
  have _ : BorelSpace (PontryaginDual (Multiplicative (Additive G))) := ⟨rfl⟩
  let e := dualEquivMultAdditive (G := G); let em := e.toHomeomorph.toMeasurableEquiv
  let ν₁ : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
    ⟨σ₁.toMeasure.map em, inferInstance⟩
  let ν₂ : FiniteMeasure (PontryaginDual (Multiplicative (Additive G))) :=
    ⟨σ₂.toMeasure.map em, inferInstance⟩
  have _ : ν₁.toMeasure.InnerRegular := Measure.InnerRegular.map_of_continuous e.continuous
  have _ : ν₂.toMeasure.InnerRegular := Measure.InnerRegular.map_of_continuous e.continuous
  have hmap : σ₁.toMeasure.map em = σ₂.toMeasure.map em := congrArg FiniteMeasure.toMeasure <|
    FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq_of_innerRegular (P := ν₁) (Q := ν₂)
      fun x ↦ (map_dualEquiv_eval_eq σ₁ x).trans
        ((h (Additive.toMul x)).trans (map_dualEquiv_eval_eq σ₂ x).symm)
  apply FiniteMeasure.toMeasure_injective
  rw [← dualEquiv_map_symm_map σ₁.toMeasure, hmap, dualEquiv_map_symm_map σ₂.toMeasure]

end BochnerBridge

/-! ### Section 2: Self-Convolution, Bochner Measure, and Compatibility -/

section SelfConvDef

variable {G : Type*} [CommGroup G] [MeasurableSpace G]

/-- Self-convolution $f * f^*(x) = \int_G f(x y)\,\overline{f(y)}\,\mathrm{d}\mu_G(y)$. -/
def selfConv (μG : Measure G) (f : G → ℂ) (x : G) : ℂ := ∫ y : G, f (x * y) * star (f y) ∂μG

/-- Definitional unfolding of `selfConv`. -/
theorem selfConv_def (μG : Measure G) (f : G → ℂ) (x : G) :
    selfConv μG f x = ∫ y : G, f (x * y) * star (f y) ∂μG := rfl

/-- Evaluation formula for `selfConv`. -/
@[simp, grind =]
theorem selfConv_apply (μG : Measure G) (f : G → ℂ) (x : G) :
    selfConv μG f x = ∫ y : G, f (x * y) * star (f y) ∂μG := rfl

/-- At the identity element, `selfConv μG f 1` equals the $L^2$ norm squared of `f`. -/
theorem selfConv_one (μG : Measure G) (f : G → ℂ) :
    selfConv μG f 1 = ∫ y : G, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂μG :=
  integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [one_mul, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow])

end SelfConvDef

private lemma norm_integral_sub_mul_le {G : Type*} [MeasurableSpace G] {μG : Measure G}
    {a b f : G → ℂ} (ha : Integrable (fun x ↦ a x * f x) μG)
    (hb : Integrable (fun x ↦ b x * f x) μG) {k : G → ℝ} (hk : Integrable k μG)
    (hbound : ∀ x, ‖a x - b x‖ * ‖f x‖ ≤ k x) :
    ‖(∫ x, a x * f x ∂μG) - ∫ x, b x * f x ∂μG‖ ≤ ∫ x, k x ∂μG := by
  have hd := (ha.sub hb).congr (.of_forall fun x ↦ (sub_mul _ _ _).symm)
  rw [← integral_sub ha hb,
    show (fun x ↦ a x * f x - b x * f x) = fun x ↦ (a x - b x) * f x by ext; ring]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hd.norm hk fun x ↦ by rw [norm_mul]; exact hbound x)

section SelfConvAndBochner

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
private def ccOfReal (ψ : C_c(G, ℝ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun _ hx ↦ by
      by_contra h; exact hx (by simp [image_eq_zero_of_notMem_tsupport h])⟩

omit [CommGroup G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma hasCompactSupport_norm_sq (f : C_c(G, ℂ)) : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun _ hy ↦ by
    by_contra hn; exact hy (by simp [image_eq_zero_of_notMem_tsupport hn])

omit [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
/-- The cross-convolution `x ↦ ∫ y, a (x * y) * star (b y) ∂μG` of two compactly supported
continuous functions has compact support. -/
theorem hasCompactSupport_convStar (μG : Measure G) (a b : C_c(G, ℂ)) :
    HasCompactSupport (fun x ↦ ∫ y, a (x * y) * star (b y) ∂μG) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((a.hasCompactSupport.prod b.hasCompactSupport).image (continuous_fst.mul continuous_snd.inv))
    fun x hx ↦ ?_; by_contra hxnot; apply hx
  have hz (y : G) : a (x * y) * star (b y) = 0 := by
    by_cases hy : y ∈ tsupport (b : G → ℂ)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hxnot ⟨(x * y, y), ⟨hm, hy⟩, by simp⟩), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, star_zero, mul_zero]
  simp_rw [hz]; simp

omit [LocallyCompactSpace G] [T2Space G] in
/-- The $L^1$ Fourier transform of the cross-convolution `x ↦ ∫ y, a (x * y) * star (b y) ∂μG`
equals `l1FourierTransform μG a χ * star (l1FourierTransform μG b χ)`. -/
theorem l1FourierTransform_convStar (μG : Measure G) [μG.IsHaarMeasure]
    (a b : C_c(G, ℂ)) (χ : PontryaginDual G) :
    l1FourierTransform μG (fun x ↦ ∫ y, a (x * y) * star (b y) ∂μG) χ =
      l1FourierTransform μG a χ * star (l1FourierTransform μG b χ) := by
  rw [l1FourierTransform_def]
  have hcont : Continuous (Function.uncurry fun x y : G ↦
      a (x * y) * star (b y) * star (χ x : ℂ)) :=
    ((a.continuous.comp continuous_mul).mul
      (continuous_star.comp (b.continuous.comp continuous_snd))).mul
      (continuous_star.comp (continuous_subtypeVal.comp ((map_continuous χ).comp continuous_fst)))
  have hsupp : HasCompactSupport (Function.uncurry fun x y : G ↦
      a (x * y) * star (b y) * star (χ x : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (((a.hasCompactSupport.prod b.hasCompactSupport).image
        (continuous_fst.mul continuous_snd.inv)).prod b.hasCompactSupport) fun ⟨x, y⟩ hp ↦ ?_
    by_contra hnot; apply hp; change a (x * y) * star (b y) * star (χ x : ℂ) = 0
    by_cases hy : y ∈ tsupport (b : G → ℂ)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hm ↦ hnot ⟨⟨(x * y, y), ⟨hm, hy⟩, by simp⟩, hy⟩), zero_mul, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, star_zero, mul_zero, zero_mul]
  calc ∫ x, (∫ y, a (x * y) * star (b y) ∂μG) * star (χ x : ℂ) ∂μG
      = ∫ x, ∫ y, a (x * y) * star (b y) * star (χ x : ℂ) ∂μG ∂μG :=
        integral_congr_ae (.of_forall fun x ↦ (integral_mul_const _ _).symm)
    _ = ∫ y, ∫ x, a (x * y) * star (b y) * star (χ x : ℂ) ∂μG ∂μG :=
        integral_integral_swap_of_hasCompactSupport hcont hsupp
    _ = ∫ y, (star (b y) * (χ y : ℂ)) * l1FourierTransform μG a χ ∂μG := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        rw [show ∫ x, a (x * y) * star (b y) * star (χ x : ℂ) ∂μG =
            star (b y) * ∫ x, a (y * x) * star (χ x : ℂ) ∂μG by
          rw [← integral_const_mul]
          exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [mul_comm x y]; ring),
          ← l1FourierTransform_def, l1FourierTransform_mul_left]; ring
    _ = l1FourierTransform μG a χ * star (l1FourierTransform μG b χ) := by
        rw [integral_mul_const, mul_comm]; congr 1
        rw [l1FourierTransform_def, RCLike.star_def, ← integral_conj]
        exact integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [← RCLike.star_def, star_mul', star_star, mul_comm])

omit [LocallyCompactSpace G] in
/-- `selfConv μG f` is continuous for `f : C_c(G, ℂ)`. -/
theorem continuous_selfConv (μG : Measure G) [IsFiniteMeasureOnCompacts μG] (f : C_c(G, ℂ)) :
    Continuous (selfConv μG f) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let K : Set G := tsupport (f : G → ℂ); have hK : IsCompact K := f.hasCompactSupport
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support hK
  let denom : ℝ := (max M 0 + 1) * (μG.real K + 1)
  have hdenom : 0 < denom :=
    mul_pos (by linarith [le_max_right M 0]) (add_pos_of_nonneg_of_pos measureReal_nonneg one_pos)
  let δ : ℝ := ε / denom; have hδ : 0 < δ := div_pos hε hdenom
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, ‖f (x * y) - f (x₀ * y)‖ < δ :=
    hK.eventually_forall_of_forall_eventually fun y _ ↦
      (((f.continuous.comp continuous_mul).sub
        (f.continuous.comp (continuous_const.mul continuous_snd))).norm).continuousAt.eventually
          (isOpen_Iio.mem_nhds (by simpa using hδ))
  filter_upwards [hnear] with x hx
  rw [dist_eq_norm, selfConv_def, selfConv_def]
  have hint (z : G) : Integrable (fun y : G ↦ f (z * y) * star (f y)) μG :=
    ((f.continuous.comp (continuous_const_mul z)).mul
      (continuous_star.comp f.continuous)).integrable_of_hasCompactSupport
      ((f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z)).mul_right)
  have hind := norm_integral_sub_mul_le (hint x) (hint x₀)
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK_meas)
    (k := K.indicator fun _ ↦ δ * (max M 0 + 1)) fun y ↦ by
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy, norm_star]
        exact mul_le_mul (hx y hy).le ((hM y).trans (by linarith [le_max_left M 0]))
          (norm_nonneg _) hδ.le
      · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, star_zero, norm_zero,
          mul_zero]
  rw [integral_indicator_const _ hK.isClosed.measurableSet, smul_eq_mul, mul_comm (μG.real K)]
    at hind
  refine hind.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left (lt_add_one _)
    (mul_pos hδ (by linarith [le_max_right M 0]))) ?_)
  dsimp [δ, denom]; field_simp [hdenom.ne']; exact le_rfl

omit [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
/-- `selfConv μG f` has compact support for `f : C_c(G, ℂ)`. -/
theorem hasCompactSupport_selfConv (μG : Measure G) (f : C_c(G, ℂ)) :
    HasCompactSupport (selfConv μG f) := hasCompactSupport_convStar μG f f

omit [LocallyCompactSpace G] [T2Space G] in
/-- `selfConv μG f` is positive definite for `f : C_c(G, ℂ)` when `μG` is a Haar measure. -/
theorem isPositiveDefiniteMul_selfConv (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) : IsPositiveDefiniteMul (selfConv μG f) := by
  intro n c v
  have hint_prod (i j : Fin n) :
      Integrable (fun y : G ↦ c i * star (c j) * (f (v i * y) * star (f (v j * y)))) μG :=
    (((f.continuous.comp (continuous_const_mul (v i))).mul (continuous_star.comp (f.continuous.comp
      (continuous_const_mul (v j))))).integrable_of_hasCompactSupport
        ((f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft (v i))).mul_right)).const_mul _
  have hshift (i j : Fin n) :
      selfConv μG f (v i * (v j)⁻¹) = ∫ y : G, f (v i * y) * star (f (v j * y)) ∂μG := by
    rw [selfConv_def, ← MeasureTheory.integral_mul_left_eq_self
      (fun y : G ↦ f (v i * (v j)⁻¹ * y) * star (f y)) (v j) (μ := μG)]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [mul_assoc])
  have hsum_eq : ∑ i, ∑ j, c i * star (c j) * selfConv μG f (v i * (v j)⁻¹) =
      ∫ y : G, ((‖∑ i : Fin n, c i * f (v i * y)‖ ^ 2 : ℝ) : ℂ) ∂μG := by
    simp_rw [hshift, ← integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_prod i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul']; ring
  have hcont : Continuous (fun y : G ↦ ‖∑ i : Fin n, c i * f (v i * y)‖ ^ 2) :=
    ((continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (f.continuous.comp (continuous_const_mul (v i)))).norm).pow 2
  have hsupp : HasCompactSupport (fun y : G ↦ ‖∑ i : Fin n, c i * f (v i * y)‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i ↦ f.hasCompactSupport.image (continuous_const_mul (v i)⁻¹))
      fun y hy ↦ by
        by_contra hn; apply hy
        have hz (i : Fin n) : f (v i * y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hn (mem_iUnion.mpr ⟨i, v i * y, hm, by simp⟩)
        simp [hz]
  have hre : ∫ y : G, ((‖∑ i : Fin n, c i * f (v i * y)‖ ^ 2 : ℝ) : ℂ) ∂μG =
      ((∫ y : G, ‖∑ i : Fin n, c i * f (v i * y)‖ ^ 2 ∂μG : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (hcont.integrable_of_hasCompactSupport (μ := μG) hsupp)
  rw [hsum_eq, hre]; exact Complex.zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)

omit [LocallyCompactSpace G] [T2Space G] in
/-- The $L^1$ Fourier transform of `selfConv μG f` is `|f̂(χ)|²`. -/
theorem l1FourierTransform_selfConv (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) (χ : PontryaginDual G) :
    l1FourierTransform μG (selfConv μG f) χ = ((‖l1FourierTransform μG f χ‖ ^ 2 : ℝ) : ℂ) := by
  change l1FourierTransform μG (fun x ↦ ∫ y, f (x * y) * star (f y) ∂μG) χ = _
  rw [l1FourierTransform_convStar μG f f χ, RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]

section BochnerMeasure

variable [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- The unique finite inner regular Bochner measure on `PontryaginDual G` representing the
positive-definite self-convolution `selfConv μG f` of `f : C_c(G, ℂ)`. -/
def bochnerMeasure (μG : Measure G) [μG.IsHaarMeasure] (f : C_c(G, ℂ)) :
    FiniteMeasure (PontryaginDual G) :=
  (existsUnique_innerRegular_bochnerMeasure
    (continuous_selfConv μG f) (isPositiveDefiniteMul_selfConv μG f)).choose

/-- `bochnerMeasure μG f` is inner regular. -/
instance bochnerMeasure_innerRegular (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) : (bochnerMeasure μG f).toMeasure.InnerRegular :=
  (existsUnique_innerRegular_bochnerMeasure
    (continuous_selfConv μG f) (isPositiveDefiniteMul_selfConv μG f)).choose_spec.1.1

/-- `bochnerMeasure μG f` is regular. -/
instance bochnerMeasure_regular (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) : (bochnerMeasure μG f).toMeasure.Regular :=
  regular_of_innerRegular_of_isFiniteMeasure (bochnerMeasure μG f).toMeasure

/-- The Fourier–Stieltjes transform of `bochnerMeasure μG f` is `selfConv μG f`. -/
theorem integral_char_bochnerMeasure (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) (g : G) :
    ∫ χ, (χ g : ℂ) ∂(bochnerMeasure μG f).toMeasure = selfConv μG f g :=
  (existsUnique_innerRegular_bochnerMeasure
    (continuous_selfConv μG f) (isPositiveDefiniteMul_selfConv μG f)).choose_spec.1.2 g

/-- The total mass of `bochnerMeasure μG f` equals the $L^2$ norm squared of `f`. -/
theorem bochnerMeasure_univ_real (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) :
    (bochnerMeasure μG f).toMeasure.real Set.univ = ∫ y, ‖f y‖ ^ 2 ∂μG := by
  have h1 := integral_char_bochnerMeasure μG f 1; rw [selfConv_one] at h1
  have h2 : ∫ χ : PontryaginDual G, ((χ 1 : Circle) : ℂ) ∂(bochnerMeasure μG f).toMeasure =
      (((bochnerMeasure μG f).toMeasure.real Set.univ : ℝ) : ℂ) := by
    simp [integral_const, Complex.real_smul]
  have h3 : ∫ y, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂μG = ((∫ y, ‖f y‖ ^ 2 ∂μG : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm
      ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport (μ := μG)
        (hasCompactSupport_norm_sq f))
  rw [h2, h3] at h1; exact Complex.ofReal_injective h1

/-- A continuous function on a product of locally compact Hausdorff spaces is a.e. strongly
measurable with respect to `μ.prod ν` whenever `μ` and `ν` admit countable compact exhaustions. -/
theorem aestronglyMeasurable_prod_of_continuous_of_exhaustion
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}
    {K : ℕ → Set X} (hKc : ∀ n, IsCompact (K n)) (hKae : ∀ᵐ x ∂μ, x ∈ ⋃ n, K n)
    {L : ℕ → Set Y} (hLc : ∀ n, IsCompact (L n)) (hLae : ∀ᵐ y ∂ν, y ∈ ⋃ n, L n)
    {F : X × Y → ℂ} (hF : Continuous F) : AEStronglyMeasurable F (μ.prod ν) := by
  choose φ hφ1 _ hφs _ using fun n ↦ exists_continuous_one_zero_of_isCompact
    ((Set.finite_le_nat n).isCompact_biUnion fun k _ ↦ hKc k) isClosed_empty (disjoint_empty _)
  choose ψ hψ1 _ hψs _ using fun n ↦ exists_continuous_one_zero_of_isCompact
    ((Set.finite_le_nat n).isCompact_biUnion fun k _ ↦ hLc k) isClosed_empty (disjoint_empty _)
  let Gseq : ℕ → X × Y → ℂ := fun n p ↦ ((φ n p.1 * ψ n p.2 : ℝ) : ℂ) * F p
  refine aestronglyMeasurable_of_tendsto_ae (f := Gseq) (atTop : Filter ℕ) (fun n ↦ ?_) ?_
  · have hc := (Complex.continuous_ofReal.comp
      (((φ n).continuous.comp continuous_fst).mul ((ψ n).continuous.comp continuous_snd))).mul hF
    have hs : HasCompactSupport (Gseq n) :=
      HasCompactSupport.of_support_subset_isCompact ((hφs n).prod (hψs n)) fun p hp ↦ by
        by_contra hnot; apply hp
        by_cases h1 : p.1 ∈ tsupport (φ n)
        · simp [Gseq, image_eq_zero_of_notMem_tsupport (fun h2 ↦ hnot ⟨h1, h2⟩)]
        · simp [Gseq, image_eq_zero_of_notMem_tsupport h1]
    exact (hs.stronglyMeasurable_of_prod hc).aestronglyMeasurable
  · filter_upwards [(QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hKae).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hLae)] with p hp
    obtain ⟨n₁, hn₁⟩ := mem_iUnion.mp hp.1; obtain ⟨n₂, hn₂⟩ := mem_iUnion.mp hp.2
    refine tendsto_atTop_of_eventually_const (i₀ := max n₁ n₂) fun n hn ↦ ?_
    simp [Gseq, hφ1 n (mem_iUnion₂.mpr ⟨n₁, (le_max_left n₁ n₂).trans hn, hn₁⟩),
      hψ1 n (mem_iUnion₂.mpr ⟨n₂, (le_max_right n₁ n₂).trans hn, hn₂⟩)]

private lemma exists_compact_exhaustion_ae {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ ∀ᵐ x ∂μ, x ∈ ⋃ n, K n := by
  have hex (n : ℕ) : ∃ C : Set X, IsCompact C ∧ μ Cᶜ < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    obtain ⟨C, -, hC, hlt⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ univ)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
    exact ⟨C, hC, by rwa [Set.compl_eq_univ_sdiff]⟩
  choose K hKc hKlt using hex
  refine ⟨K, hKc, ae_iff.mpr (le_antisymm
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le)⟩
  rw [zero_add]; obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε by exact_mod_cast hε)
  have hle := (measure_mono (compl_subset_compl.mpr (subset_iUnion K N))).trans (hKlt N).le
  have hinv : (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (N + 1 : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast
  exact hle.trans (hinv ▸ (ENNReal.ofReal_le_ofReal hN.le).trans (by simp))

/-- **Fubini convolution–multiplication identity**: for any `h : C_c(G, ℂ)` and finite inner regular
measure `σ` on `PontryaginDual G`, the convolution of `h` with the Fourier–Stieltjes transform of
`σ` equals the Fourier–Stieltjes transform of `l1FourierTransform μG h · σ`. -/
theorem integral_mul_integral_char_eq (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (h : C_c(G, ℂ)) (σ : FiniteMeasure (PontryaginDual G)) [σ.toMeasure.InnerRegular] (x : G) :
    ∫ y, h y * (∫ χ, (χ (y⁻¹ * x) : ℂ) ∂σ.toMeasure) ∂μG =
      ∫ χ, l1FourierTransform μG h χ * (χ x : ℂ) ∂σ.toMeasure := by
  let K : Set G := tsupport (h : G → ℂ); have hK : IsCompact K := h.hasCompactSupport
  let μK : Measure G := μG.restrict K
  have _ : IsFiniteMeasure μK := ⟨by simp [μK, hK.measure_lt_top]⟩
  obtain ⟨L, hLc, hLae⟩ := exists_compact_exhaustion_ae σ.toMeasure
  let F : G → PontryaginDual G → ℂ := fun y χ ↦ h y * (χ (y⁻¹ * x) : ℂ)
  have hcont : Continuous (Function.uncurry F) := (h.continuous.comp continuous_fst).mul <|
    (continuous_subtypeVal.comp (continuous_eval (F := G →ₜ* Circle))).comp
      (continuous_snd.prodMk (continuous_fst.inv.mul continuous_const))
  obtain ⟨M, hM⟩ := h.continuous.bounded_above_of_compact_support hK
  have hint : Integrable (Function.uncurry F) (μK.prod σ.toMeasure) := Integrable.of_bound
    (aestronglyMeasurable_prod_of_continuous_of_exhaustion (K := fun _ ↦ K) (fun _ ↦ hK)
      (by simpa [iUnion_const] using ae_restrict_mem hK.isClosed.measurableSet) hLc hLae hcont)
    M (.of_forall fun p ↦ by
      change ‖h p.1 * (p.2 (p.1⁻¹ * x) : ℂ)‖ ≤ M
      rw [norm_mul, Circle.norm_coe, mul_one]; exact hM p.1)
  rw [integral_congr_ae (.of_forall fun y ↦ (integral_const_mul _ _).symm),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun y hy ↦ by
      change ∫ χ, h y * (χ (y⁻¹ * x) : ℂ) ∂σ.toMeasure = 0
      simp [image_eq_zero_of_notMem_tsupport hy], integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_); dsimp only [F]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport hy], l1FourierTransform_def, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [_root_.map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
      RCLike.star_def, mul_assoc])

private lemma isFiniteMeasure_withDensity_ofReal_bdd {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {w : X → ℝ} {C : ℝ} (hC : ∀ x, w x ≤ C) :
    IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) :=
  isFiniteMeasure_withDensity <|
    ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hC x)).trans_eq (lintegral_const _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)) |>.ne

/-- **Bochner measure compatibility identity**: for any `f, g : C_c(G, ℂ)`,
`|ĝ|² · σ_f = |f̂|² · σ_g`. -/
theorem bochnerMeasure_withDensity_comm (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (f g : C_c(G, ℂ)) :
    (bochnerMeasure μG f).toMeasure.withDensity
        (fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG g χ‖ ^ 2)) =
      (bochnerMeasure μG g).toMeasure.withDensity
        (fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG f χ‖ ^ 2)) := by
  have hnorm_sq_c (a : C_c(G, ℂ)) : Continuous (fun χ ↦ ‖l1FourierTransform μG a χ‖ ^ 2) :=
    ((continuous_l1FourierTransform
      (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport)).norm).pow 2
  have hfin1 := isFiniteMeasure_withDensity_ofReal_bdd (bochnerMeasure μG f).toMeasure
    (C := (∫ x, ‖g x‖ ∂μG) ^ 2) fun χ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_l1FourierTransform_le μG g χ) 2
  have hfin2 := isFiniteMeasure_withDensity_ofReal_bdd (bochnerMeasure μG g).toMeasure
    (C := (∫ x, ‖f x‖ ∂μG) ^ 2) fun χ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_l1FourierTransform_le μG f χ) 2
  let ν₁ : FiniteMeasure (PontryaginDual G) := ⟨_, hfin1⟩
  let ν₂ : FiniteMeasure (PontryaginDual G) := ⟨_, hfin2⟩
  have _ : ν₁.toMeasure.InnerRegular := (withDensity_absolutelyContinuous _ _).innerRegular
  have _ : ν₂.toMeasure.InnerRegular := (withDensity_absolutelyContinuous _ _).innerRegular
  refine congrArg FiniteMeasure.toMeasure <|
      ext_finiteMeasure_of_forall_integral_char_eq (σ₁ := ν₁) (σ₂ := ν₂) fun x ↦ ?_
  change ∫ χ, (χ x : ℂ) ∂((bochnerMeasure μG f).toMeasure.withDensity _) =
    ∫ χ, (χ x : ℂ) ∂((bochnerMeasure μG g).toMeasure.withDensity _)
  rw [integral_withDensity_eq_integral_toReal_smul (hnorm_sq_c g).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (hnorm_sq_c f).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hside (a b : C_c(G, ℂ)) :
      ∫ χ, (ENNReal.ofReal (‖l1FourierTransform μG b χ‖ ^ 2)).toReal • (χ x : ℂ)
          ∂(bochnerMeasure μG a).toMeasure =
        ∫ y, selfConv μG b y * selfConv μG a (y⁻¹ * x) ∂μG := by
    let sb : C_c(G, ℂ) :=
      ⟨⟨selfConv μG b, continuous_selfConv μG b⟩, hasCompactSupport_selfConv μG b⟩
    simp_rw [show ∀ χ : PontryaginDual G,
      (ENNReal.ofReal (‖l1FourierTransform μG b χ‖ ^ 2)).toReal • (χ x : ℂ) =
        l1FourierTransform μG sb χ * (χ x : ℂ) from fun χ ↦ by
      rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
      exact congrArg (· * (χ x : ℂ)) (l1FourierTransform_selfConv μG b χ).symm]
    rw [← integral_mul_integral_char_eq μG sb (bochnerMeasure μG a) x]
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [sb]; rw [integral_char_bochnerMeasure]; rfl)
  rw [hside f g, hside g f, ← MeasureTheory.integral_div_left_eq_self
    (fun y : G ↦ selfConv μG g y * selfConv μG f (y⁻¹ * x)) x (μ := μG)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
  rw [show (x / y)⁻¹ * x = y by
      rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul],
    show x / y = y⁻¹ * x by rw [div_eq_mul_inv, mul_comm], mul_comm]

end BochnerMeasure

end SelfConvAndBochner

/-! ### Section 3: Construction and Properties of the Plancherel Measure -/

section PlancherelConstruction

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

omit [T2Space G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma exists_cc_l1FourierTransform_ne_zero (μG : Measure G) [μG.IsHaarMeasure]
    (χ₀ : PontryaginDual G) : ∃ f : C_c(G, ℂ), l1FourierTransform μG f χ₀ ≠ 0 := by
  obtain ⟨g, hg1, _, hg_supp, hg_range⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) isClosed_empty (disjoint_empty _)
  refine ⟨⟨⟨fun x ↦ (g x : ℂ) * (χ₀ x : ℂ), (Complex.continuous_ofReal.comp g.continuous).mul
    (continuous_subtypeVal.comp (map_continuous χ₀))⟩,
    HasCompactSupport.of_support_subset_isCompact hg_supp fun x hx ↦ by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnot])⟩, ?_⟩
  have hpos := g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μG) hg_supp
    (fun x ↦ (hg_range x).1) (x := 1) (by simp [hg1 (mem_singleton 1)])
  have hval : l1FourierTransform μG (fun x ↦ (g x : ℂ) * (χ₀ x : ℂ)) χ₀ =
      ((∫ x, g x ∂μG : ℝ) : ℂ) := by
    rw [l1FourierTransform_def, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      (g.continuous.integrable_of_hasCompactSupport (μ := μG) hg_supp)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [mul_assoc, RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num)
  exact hval ▸ Complex.ofReal_ne_zero.mpr hpos.ne'

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- For every compact set `K ⊆ PontryaginDual G`, there exists a finite family
`f : Fin n → C_c(G, ℂ)` whose squared Fourier transform sum `∑ i, ‖f̂_i(χ)‖²` is strictly positive
everywhere on `K`. -/
theorem exists_fin_cc_sum_norm_sq_l1FourierTransform_pos (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] {K : Set (PontryaginDual G)} (hK : IsCompact K) :
    ∃ (n : ℕ) (f : Fin n → C_c(G, ℂ)),
      ∀ χ ∈ K, 0 < ∑ i : Fin n, ‖l1FourierTransform μG (f i) χ‖ ^ 2 := by
  classical
  have hcov (χ : PontryaginDual G) : ∃ f : C_c(G, ℂ), 0 < ‖l1FourierTransform μG f χ‖ ^ 2 := by
    obtain ⟨f, hf⟩ := exists_cc_l1FourierTransform_ne_zero μG χ
    exact ⟨f, sq_pos_of_pos (norm_pos_iff.mpr hf)⟩
  choose g hg using hcov
  let U (χ : PontryaginDual G) : Set (PontryaginDual G) :=
    {ψ | 0 < ‖l1FourierTransform μG (g χ) ψ‖ ^ 2}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun χ ↦ isOpen_lt continuous_const
    (((continuous_l1FourierTransform ((g χ).continuous.integrable_of_hasCompactSupport
      (g χ).hasCompactSupport)).norm).pow 2)) fun χ _ ↦ mem_iUnion.mpr ⟨χ, hg χ⟩
  let e := s.equivFin; refine ⟨s.card, fun i ↦ g (e.symm i).val, fun χ hχ ↦ ?_⟩
  obtain ⟨ψ, hψs, hχU⟩ := mem_iUnion₂.mp (hs hχ); let i₀ : Fin s.card := e ⟨ψ, hψs⟩
  have hterm : 0 < ‖l1FourierTransform μG (g (e.symm i₀).val) χ‖ ^ 2 := by
    rw [show (e.symm i₀).val = ψ by simp [i₀, e]]; exact hχU
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (f := fun i : Fin s.card ↦ ‖l1FourierTransform μG (g (e.symm i).val) χ‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

private def sumNormSqHat (μG : Measure G) {n : ℕ} (f : Fin n → C_c(G, ℂ))
    (χ : PontryaginDual G) : ℝ := ∑ i : Fin n, ‖l1FourierTransform μG (f i) χ‖ ^ 2

private def sumBochnerMeasure (μG : Measure G) [μG.IsHaarMeasure]
    {n : ℕ} (f : Fin n → C_c(G, ℂ)) : Measure (PontryaginDual G) :=
  ∑ i : Fin n, (bochnerMeasure μG (f i)).toMeasure

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma sumNormSqHat_nonneg (μG : Measure G) {n : ℕ} (f : Fin n → C_c(G, ℂ))
    (χ : PontryaginDual G) : 0 ≤ sumNormSqHat μG f χ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
/-- The squared modulus `χ ↦ ‖l1FourierTransform μG f χ‖ ^ 2` of the Fourier transform of a
compactly supported continuous function is continuous on `PontryaginDual G`. -/
theorem continuous_norm_sq_l1FourierTransform (μG : Measure G) [μG.Regular] (f : C_c(G, ℂ)) :
    Continuous (fun χ ↦ ‖l1FourierTransform μG f χ‖ ^ 2) :=
  ((continuous_l1FourierTransform
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)).norm).pow 2

omit [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma continuous_sumNormSqHat (μG : Measure G) [μG.Regular]
    {n : ℕ} (f : Fin n → C_c(G, ℂ)) : Continuous (sumNormSqHat μG f) :=
  continuous_finsetSum _ fun i _ ↦ continuous_norm_sq_l1FourierTransform μG (f i)

private lemma sumBochnerMeasure_withDensity_comm (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    {n m : ℕ} (f : Fin n → C_c(G, ℂ)) (g : Fin m → C_c(G, ℂ)) :
    (sumBochnerMeasure μG f).withDensity (fun χ ↦ ENNReal.ofReal (sumNormSqHat μG g χ)) =
      (sumBochnerMeasure μG g).withDensity (fun χ ↦ ENNReal.ofReal (sumNormSqHat μG f χ)) := by
  classical
  have hsum_m {k : ℕ} (μ : Fin k → Measure (PontryaginDual G)) (w : PontryaginDual G → ℝ≥0∞) :
      (∑ i : Fin k, μ i).withDensity w = ∑ i : Fin k, (μ i).withDensity w :=
    Finset.univ.induction_on (by simp) fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, withDensity_add_measure, ih]
  have hsum_d (ν : Measure (PontryaginDual G)) {k : ℕ} (a : Fin k → C_c(G, ℂ)) :
      ν.withDensity (fun χ ↦ ENNReal.ofReal (sumNormSqHat μG a χ)) =
        ∑ i : Fin k,
          ν.withDensity (fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG (a i) χ‖ ^ 2)) := by
    rw [show (fun χ ↦ ENNReal.ofReal (sumNormSqHat μG a χ)) =
      fun χ ↦ ∑ i : Fin k, ENNReal.ofReal (‖l1FourierTransform μG (a i) χ‖ ^ 2) from
        funext fun χ ↦ ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    exact Finset.univ.induction_on (by simp) fun i s hi ih ↦ by
      rw [show (fun χ ↦ ∑ j ∈ insert i s, ENNReal.ofReal (‖l1FourierTransform μG (a j) χ‖ ^ 2)) =
          (fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG (a i) χ‖ ^ 2)) +
            fun χ ↦ ∑ j ∈ s, ENNReal.ofReal (‖l1FourierTransform μG (a j) χ‖ ^ 2) by
              ext χ; simp [Finset.sum_insert hi],
        withDensity_add_left
          (continuous_norm_sq_l1FourierTransform μG (a i)).measurable.ennreal_ofReal,
        Finset.sum_insert hi, ih]
  unfold sumBochnerMeasure; rw [hsum_m, hsum_m]
  simp_rw [hsum_d _ g, hsum_d _ f]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (bochnerMeasure_withDensity_comm μG _ _).symm

private lemma integrable_div_sumNormSqHat (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    {n : ℕ} (f : Fin n → C_c(G, ℂ)) {k : C_c(PontryaginDual G, ℝ)}
    (hpos : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ) :
    Integrable (fun χ ↦ if sumNormSqHat μG f χ = 0 then 0 else k χ / sumNormSqHat μG f χ)
      (sumBochnerMeasure μG f) := by
  have _ : IsFiniteMeasure (sumBochnerMeasure μG f) := by unfold sumBochnerMeasure; infer_instance
  have hW_cont := continuous_sumNormSqHat μG f
  have hcont : Continuous
      (fun χ ↦ if sumNormSqHat μG f χ = 0 then 0 else k χ / sumNormSqHat μG f χ) := by
    rw [continuous_iff_continuousAt]; intro χ₀
    by_cases h0 : sumNormSqHat μG f χ₀ = 0
    · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
      filter_upwards [k.hasCompactSupport.isClosed.isOpen_compl.mem_nhds
        (fun hm ↦ (hpos χ₀ hm).ne' h0)] with χ hχ
      have hk0 : k χ = 0 := image_eq_zero_of_notMem_tsupport hχ; split_ifs <;> simp [hk0]
    · refine (k.continuous.continuousAt.div hW_cont.continuousAt h0).congr ?_
      filter_upwards [(isOpen_ne_fun hW_cont continuous_const).mem_nhds h0] with χ hχ; simp [hχ]
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    k.hasCompactSupport fun χ hχ ↦ ?_)
  by_contra hn; have hk0 : k χ = 0 := image_eq_zero_of_notMem_tsupport hn
  apply hχ; dsimp only; split_ifs <;> simp [hk0]

private lemma integral_div_sumNormSqHat_eq (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    {n m : ℕ} (f : Fin n → C_c(G, ℂ)) (g : Fin m → C_c(G, ℂ))
    (k : C_c(PontryaginDual G, ℝ))
    (hf : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ)
    (hg : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG g χ) :
    ∫ χ, (if sumNormSqHat μG f χ = 0 then 0 else k χ / sumNormSqHat μG f χ)
        ∂(sumBochnerMeasure μG f) =
      ∫ χ, (if sumNormSqHat μG g χ = 0 then 0 else k χ / sumNormSqHat μG g χ)
        ∂(sumBochnerMeasure μG g) := by
  have hside {a b : ℕ} (fa : Fin a → C_c(G, ℂ)) (fb : Fin b → C_c(G, ℂ))
      (hfa : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG fa χ)
      (hfb : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG fb χ) :
      ∫ χ, (if sumNormSqHat μG fa χ * sumNormSqHat μG fb χ = 0 then 0
          else k χ / (sumNormSqHat μG fa χ * sumNormSqHat μG fb χ))
        ∂((sumBochnerMeasure μG fa).withDensity fun χ ↦ ENNReal.ofReal (sumNormSqHat μG fb χ)) =
      ∫ χ, (if sumNormSqHat μG fa χ = 0 then 0 else k χ / sumNormSqHat μG fa χ)
        ∂(sumBochnerMeasure μG fa) := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (continuous_sumNormSqHat μG fb).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (sumNormSqHat_nonneg μG fb χ), smul_eq_mul]
    by_cases hmem : χ ∈ tsupport (k : PontryaginDual G → ℝ)
    · have ha := (hfa χ hmem).ne'; have hb := (hfb χ hmem).ne'
      simp only [mul_ne_zero ha hb, ↓reduceIte, ha]; field_simp [ha, hb]
    · have hk0 : k χ = 0 := image_eq_zero_of_notMem_tsupport hmem; split_ifs <;> simp [hk0]
  rw [← hside f g hf hg, sumBochnerMeasure_withDensity_comm μG f g,
    show (fun χ ↦ if sumNormSqHat μG f χ * sumNormSqHat μG g χ = 0 then 0
      else k χ / (sumNormSqHat μG f χ * sumNormSqHat μG g χ)) =
      fun χ ↦ if sumNormSqHat μG g χ * sumNormSqHat μG f χ = 0 then 0
      else k χ / (sumNormSqHat μG g χ * sumNormSqHat μG f χ) by
        ext χ; rw [mul_comm (sumNormSqHat μG f χ)], hside g f hg hf]

private lemma plancherel_choose_eq (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (k : C_c(PontryaginDual G, ℝ)) {n : ℕ} (f : Fin n → C_c(G, ℂ))
    (hf : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ) :
    (let h := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG k.hasCompactSupport
     let f₀ := h.choose_spec.choose
     ∫ χ, (if ∑ i, ‖l1FourierTransform μG (f₀ i) χ‖ ^ 2 = 0 then 0
       else k χ / ∑ i, ‖l1FourierTransform μG (f₀ i) χ‖ ^ 2)
       ∂(∑ i, (bochnerMeasure μG (f₀ i)).toMeasure)) =
      ∫ χ, (if sumNormSqHat μG f χ = 0 then 0 else k χ / sumNormSqHat μG f χ)
        ∂(sumBochnerMeasure μG f) :=
  let h := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG k.hasCompactSupport
  integral_div_sumNormSqHat_eq μG h.choose_spec.choose f k h.choose_spec.choose_spec hf

/-- The Plancherel positive linear functional on `C_c(PontryaginDual G, ℝ)` induced by the
compatible family of Bochner measures `bochnerMeasure μG f`. -/
def plancherelFunctional (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    C_c(PontryaginDual G, ℝ) →ₚ[ℝ] ℝ where
  toFun k :=
    let h := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG k.hasCompactSupport
    let f := h.choose_spec.choose
    ∫ χ, (if ∑ i, ‖l1FourierTransform μG (f i) χ‖ ^ 2 = 0 then 0
      else k χ / ∑ i, ‖l1FourierTransform μG (f i) χ‖ ^ 2)
      ∂(∑ i, (bochnerMeasure μG (f i)).toMeasure)
  map_add' k₁ k₂ := by
    obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG
      (k₁.hasCompactSupport.union k₂.hasCompactSupport)
    have hf₁ : ∀ χ ∈ tsupport (k₁ : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ :=
      fun χ hχ ↦ hf χ (.inl hχ)
    have hf₂ : ∀ χ ∈ tsupport (k₂ : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ :=
      fun χ hχ ↦ hf χ (.inr hχ)
    dsimp only
    rw [plancherel_choose_eq μG (k₁ + k₂) f (fun χ hχ ↦ hf χ (tsupport_add k₁ k₂ hχ)),
      plancherel_choose_eq μG k₁ f hf₁, plancherel_choose_eq μG k₂ f hf₂,
      ← integral_add (integrable_div_sumNormSqHat μG f hf₁) (integrable_div_sumNormSqHat μG f hf₂)]
    exact integral_congr_ae (.of_forall fun χ ↦ by
      dsimp only; split_ifs <;> [simp; exact add_div _ _ _])
  map_smul' c k := by
    obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG k.hasCompactSupport
    dsimp only; simp only [RingHom.id_apply, smul_eq_mul]
    rw [plancherel_choose_eq μG (c • k) f
        (fun χ hχ ↦ hf χ (tsupport_smul_subset_right (fun _ ↦ c) k hχ)),
      plancherel_choose_eq μG k f hf, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun χ ↦ by
      dsimp only; split_ifs <;> [simp; exact mul_div_assoc c _ _])
  monotone' k₁ k₂ hle := by
    obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG
      (k₁.hasCompactSupport.union k₂.hasCompactSupport)
    have hf₁ : ∀ χ ∈ tsupport (k₁ : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ :=
      fun χ hχ ↦ hf χ (.inl hχ)
    have hf₂ : ∀ χ ∈ tsupport (k₂ : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ :=
      fun χ hχ ↦ hf χ (.inr hχ)
    dsimp only; rw [plancherel_choose_eq μG k₁ f hf₁, plancherel_choose_eq μG k₂ f hf₂]
    refine integral_mono (integrable_div_sumNormSqHat μG f hf₁)
      (integrable_div_sumNormSqHat μG f hf₂) fun χ ↦ ?_
    split_ifs <;>
      [exact le_rfl; exact div_le_div_of_nonneg_right (hle χ) (sumNormSqHat_nonneg μG f χ)]

/-- The **Plancherel measure** on `PontryaginDual G` dual to the regular Haar measure `μG`,
constructed via Riesz–Markov–Kakutani from `plancherelFunctional μG`. -/
def plancherelMeasure (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    Measure (PontryaginDual G) := RealRMK.rieszMeasure (plancherelFunctional μG)

/-- Definitional unfolding of `plancherelMeasure`. -/
theorem plancherelMeasure_def (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    plancherelMeasure μG = RealRMK.rieszMeasure (plancherelFunctional μG) := rfl

/-- `plancherelMeasure μG` is a regular Borel measure on `PontryaginDual G`. -/
instance plancherelMeasure_regular (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    (plancherelMeasure μG).Regular := by rw [plancherelMeasure_def]; infer_instance

private lemma integral_plancherelMeasure_eq (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (k : C_c(PontryaginDual G, ℝ)) {n : ℕ} (f : Fin n → C_c(G, ℂ))
    (hf : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG f χ) :
    ∫ χ, k χ ∂(plancherelMeasure μG) =
      ∫ χ, (if sumNormSqHat μG f χ = 0 then 0 else k χ / sumNormSqHat μG f χ)
        ∂(sumBochnerMeasure μG f) := by
  rw [plancherelMeasure_def, RealRMK.integral_rieszMeasure]; exact plancherel_choose_eq μG k f hf

private lemma exists_compact_lt_withDensity_of_lt_top {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]
    {w : X → ℝ} (hwc : Continuous w) (hw0 : ∀ x, 0 ≤ w x) {M : ℝ} (hM : 0 < M)
    (hwM : ∀ x, w x ≤ M) {A : Set X} (hA : MeasurableSet A)
    (hfin : ∀ n : ℕ, μ (A ∩ {x | 1 / ((n : ℝ) + 1) < w x}) ≠ ∞)
    {r : ℝ≥0∞} (hr : r < (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) A) :
    ∃ K ⊆ A, IsCompact K ∧ r < (μ.withDensity fun x ↦ ENNReal.ofReal (w x)) K := by
  let ρ : Measure X := μ.withDensity fun x ↦ ENNReal.ofReal (w x)
  let V (n : ℕ) : Set X := A ∩ {x | 1 / ((n : ℝ) + 1) < w x}
  have hV_meas (n : ℕ) : MeasurableSet (V n) :=
    hA.inter (isOpen_lt continuous_const hwc).measurableSet
  have hV_mono : Monotone V := fun m n hmn x ⟨hxA, hxw⟩ ↦ ⟨hxA, lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)) hxw⟩
  have hV_sup : ⨆ n, ρ (V n) = ρ A := by
    rw [← hV_mono.measure_iUnion]; dsimp only [ρ]
    rw [withDensity_apply _ (MeasurableSet.iUnion hV_meas), withDensity_apply _ hA,
      ← lintegral_indicator (MeasurableSet.iUnion hV_meas), ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxA : x ∈ A
    · by_cases hwz : w x = 0
      · have hnot : x ∉ ⋃ n, V n := by
          simp only [mem_iUnion, V, mem_inter_iff, mem_ofPred_eq, hwz, not_exists, not_and]
          exact fun n _ ↦ not_lt.mpr (by positivity)
        simp [hxA, hnot, hwz]
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (hw0 x) (Ne.symm hwz))
        have hmem : x ∈ ⋃ k, V k := mem_iUnion.mpr ⟨n, hxA, hn⟩; simp [hxA, hmem]
    · have hnot : x ∉ ⋃ n, V n := by
        simp only [mem_iUnion, V, mem_inter_iff, not_exists, not_and]
        exact fun n h1 ↦ (hxA h1).elim
      simp [hxA, hnot]
  rw [← hV_sup] at hr; obtain ⟨n, hn⟩ := lt_iSup_iff.mp hr
  have hρ_le_M {s : Set X} (hs : MeasurableSet s) : ρ s ≤ ENNReal.ofReal M * μ s := by
    dsimp only [ρ]; rw [withDensity_apply _ hs, ← setLIntegral_const]
    exact setLIntegral_mono' hs fun x _ ↦ ENNReal.ofReal_le_ofReal (hwM x)
  obtain ⟨K, hKV, hK_comp, hK_diff⟩ := (hV_meas n).exists_isCompact_sdiff_lt (hfin n)
    (ENNReal.div_ne_zero.mpr ⟨(tsub_pos_of_lt hn).ne', ENNReal.ofReal_ne_top⟩)
  refine ⟨K, hKV.trans inter_subset_left, hK_comp, ?_⟩
  have hM_ne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hM).ne'
  have hρ_diff : ρ (V n \ K) < ρ (V n) - r :=
    (hρ_le_M ((hV_meas n).diff hK_comp.measurableSet)).trans_lt ((ENNReal.mul_lt_mul_right hM_ne0
      ENNReal.ofReal_ne_top hK_diff).trans_eq (ENNReal.mul_div_cancel hM_ne0 ENNReal.ofReal_ne_top))
  have hadd : ρ (V n) = ρ K + ρ (V n \ K) := by
    rw [← measure_union disjoint_sdiff_self_right ((hV_meas n).diff hK_comp.measurableSet),
      union_sdiff_cancel hKV]
  have hlt := ENNReal.add_lt_add_left (a := r) (lt_top_iff_ne_top.mp (hn.trans_le le_top)) hρ_diff
  rw [add_tsub_cancel_of_le hn.le, hadd] at hlt; exact lt_of_add_lt_add_right hlt

/-- **Density identification of Bochner measures**: for every `f : C_c(G, ℂ)`,
`bochnerMeasure μG f = |f̂|² · plancherelMeasure μG`. -/
theorem bochnerMeasure_eq_withDensity_plancherelMeasure (μG : Measure G) [μG.IsHaarMeasure]
    [μG.Regular] (f : C_c(G, ℂ)) :
    (bochnerMeasure μG f).toMeasure =
      (plancherelMeasure μG).withDensity
        (fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG f χ‖ ^ 2)) := by
  have hf_hat_cont := continuous_norm_sq_l1FourierTransform μG f
  let M : ℝ := (∫ x, ‖f x‖ ∂μG) ^ 2 + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
  have hwM (χ : PontryaginDual G) : ‖l1FourierTransform μG f χ‖ ^ 2 ≤ M :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_l1FourierTransform_le μG f χ) 2).trans
      (le_add_of_nonneg_right zero_le_one)
  let ρ : Measure (PontryaginDual G) :=
    (plancherelMeasure μG).withDensity (fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG f χ‖ ^ 2))
  have hρ_cc (k : C_c(PontryaginDual G, ℝ)) :
      ∫ χ, k χ ∂ρ = ∫ χ, k χ ∂(bochnerMeasure μG f).toMeasure := by
    let kf : C_c(PontryaginDual G, ℝ) :=
      ⟨⟨fun χ ↦ k χ * ‖l1FourierTransform μG f χ‖ ^ 2, k.continuous.mul hf_hat_cont⟩,
        k.hasCompactSupport.mul_right⟩
    obtain ⟨n, g, hg⟩ := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG k.hasCompactSupport
    have hρ_eq : ∫ χ, k χ ∂ρ = ∫ χ, kf χ ∂(plancherelMeasure μG) := by
      dsimp only [ρ]
      rw [integral_withDensity_eq_integral_toReal_smul hf_hat_cont.measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (.of_forall fun χ ↦ by
        dsimp only [kf]; rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]; rfl)
    rw [hρ_eq, integral_plancherelMeasure_eq μG kf g
      (fun χ hχ ↦ hg χ (tsupport_mul_subset_left hχ))]
    let f1 : Fin 1 → C_c(G, ℂ) := fun _ ↦ f
    have hcomm := sumBochnerMeasure_withDensity_comm μG g f1
    rw [show sumBochnerMeasure μG f1 = (bochnerMeasure μG f).toMeasure by
        simp [sumBochnerMeasure, f1],
      show sumNormSqHat μG f1 = fun χ ↦ ‖l1FourierTransform μG f χ‖ ^ 2 by
        ext χ; simp [sumNormSqHat, f1]] at hcomm
    let q : PontryaginDual G → ℝ := fun χ ↦
      if sumNormSqHat μG g χ = 0 then 0 else k χ / sumNormSqHat μG g χ
    have h1 : ∫ χ, q χ ∂((sumBochnerMeasure μG g).withDensity
        fun χ ↦ ENNReal.ofReal (‖l1FourierTransform μG f χ‖ ^ 2)) =
        ∫ χ, (if sumNormSqHat μG g χ = 0 then 0 else kf χ / sumNormSqHat μG g χ)
          ∂(sumBochnerMeasure μG g) := by
      rw [integral_withDensity_eq_integral_toReal_smul hf_hat_cont.measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      dsimp only [q, kf]; rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
      split_ifs with h0
      · simp
      · change ‖l1FourierTransform μG f χ‖ ^ 2 * (k χ / sumNormSqHat μG g χ) =
          (k χ * ‖l1FourierTransform μG f χ‖ ^ 2) / sumNormSqHat μG g χ; ring
    have h2 : ∫ χ, q χ ∂((bochnerMeasure μG f).toMeasure.withDensity
        fun χ ↦ ENNReal.ofReal (sumNormSqHat μG g χ)) =
        ∫ χ, k χ ∂(bochnerMeasure μG f).toMeasure := by
      rw [integral_withDensity_eq_integral_toReal_smul (continuous_sumNormSqHat μG
        g).measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun χ ↦ ?_)
      dsimp only [q]; rw [ENNReal.toReal_ofReal (sumNormSqHat_nonneg μG g χ), smul_eq_mul]
      by_cases hmem : χ ∈ tsupport (k : PontryaginDual G → ℝ)
      · have hgp : sumNormSqHat μG g χ ≠ 0 := (hg χ hmem).ne'
        simp only [hgp, ↓reduceIte]; field_simp [hgp]
      · have hk0 : k χ = 0 := image_eq_zero_of_notMem_tsupport hmem; split_ifs <;> simp [hk0]
    rw [← h1, hcomm, h2]
  have _ : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK ↦ by
    dsimp only [ρ]; rw [withDensity_apply _ hK.measurableSet]
    exact (setLIntegral_mono' hK.measurableSet (fun χ _ ↦ ENNReal.ofReal_le_ofReal (hwM
      χ))).trans_lt (by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)⟩
  have hρ_le (K : Set (PontryaginDual G)) (hK : IsCompact K) :
      ρ K ≤ (bochnerMeasure μG f).toMeasure K :=
    RealRMK.measure_le_of_isCompact_of_integral (fun k ↦ (hρ_cc k).le) hK
  have hsuper_lt (n : ℕ) :
      plancherelMeasure μG {χ | 1 / ((n : ℝ) + 1) < ‖l1FourierTransform μG f χ‖ ^ 2} ≠ ∞ := by
    have hle : plancherelMeasure μG {χ | 1 / ((n : ℝ) + 1) < ‖l1FourierTransform μG f χ‖ ^ 2} ≤
        ENNReal.ofReal ((n : ℝ) + 1) * (bochnerMeasure μG f).toMeasure Set.univ := by
      rw [(isOpen_lt continuous_const hf_hat_cont).measure_eq_iSup_isCompact]
      refine iSup₂_le fun K hKV ↦ iSup_le fun hK ↦ ?_
      have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) * plancherelMeasure μG K ≤ ρ K := by
        dsimp only [ρ]; rw [withDensity_apply _ hK.measurableSet, ← setLIntegral_const]
        exact setLIntegral_mono' hK.measurableSet fun χ hχK ↦ ENNReal.ofReal_le_ofReal (hKV hχK).le
      have hmul := mul_le_mul_right (h1.trans ((hρ_le K hK).trans (measure_mono (subset_univ K))))
        (ENNReal.ofReal ((n : ℝ) + 1))
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_one_div_cancel (by positivity : ((n : ℝ) + 1) ≠ 0), ENNReal.ofReal_one, one_mul] at hmul
    exact (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  have _ : ρ.InnerRegular :=
    ⟨fun A hA _ hr ↦ exists_compact_lt_withDensity_of_lt_top hf_hat_cont (fun _ ↦ sq_nonneg _)
      hM_pos hwM hA (fun n ↦ ne_top_of_le_ne_top (hsuper_lt n)
        (measure_mono inter_subset_right)) hr⟩
  have _ : IsFiniteMeasure ρ := ⟨by
    have hle : ρ Set.univ ≤ (bochnerMeasure μG f).toMeasure Set.univ := by
      rw [MeasurableSet.univ.measure_eq_iSup_isCompact]
      exact iSup₂_le fun K _ ↦ iSup_le fun hK ↦ (hρ_le K hK).trans (measure_mono (subset_univ K))
    exact hle.trans_lt (measure_lt_top _ _)⟩
  have _ : ρ.Regular := regular_of_innerRegular_of_isFiniteMeasure ρ
  exact (Measure.ext_of_integral_eq_on_compactlySupported hρ_cc).symm

/-- **Plancherel integrability on `C_c(G, ℂ)`**: for `f : C_c(G, ℂ)`, `χ ↦ ‖f̂(χ)‖²` is integrable
with respect to `plancherelMeasure μG`. -/
theorem integrable_norm_sq_l1FourierTransform (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (f : C_c(G, ℂ)) :
    Integrable (fun χ ↦ ‖l1FourierTransform μG f χ‖ ^ 2) (plancherelMeasure μG) := by
  have heval := congrArg (fun m : Measure (PontryaginDual G) ↦ m Set.univ)
    (bochnerMeasure_eq_withDensity_plancherelMeasure μG f)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at heval
  exact ⟨(continuous_norm_sq_l1FourierTransform μG f).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
      (heval ▸ measure_lt_top _ _)⟩

/-- **Plancherel Identity on `C_c(G, ℂ)`**: for every `f : C_c(G, ℂ)`,
`∫ χ, ‖f̂(χ)‖² ∂(plancherelMeasure μG) = ∫ x, ‖f x‖² ∂μG`. -/
theorem integral_norm_sq_l1FourierTransform_eq (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (f : C_c(G, ℂ)) :
    ∫ χ, ‖l1FourierTransform μG f χ‖ ^ 2 ∂(plancherelMeasure μG) = ∫ x, ‖f x‖ ^ 2 ∂μG := by
  rw [← bochnerMeasure_univ_real μG f, measureReal_def,
    bochnerMeasure_eq_withDensity_plancherelMeasure μG f,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (continuous_norm_sq_l1FourierTransform μG f).aestronglyMeasurable

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private def mulCharCC (χ₀ : PontryaginDual G) (f : C_c(G, ℂ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ (χ₀ x : ℂ) * f x, (continuous_subtypeVal.comp (map_continuous χ₀)).mul f.continuous⟩,
    f.hasCompactSupport.mul_left⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma char_mul_star_self (χ : PontryaginDual G) (x : G) :
    (χ x : ℂ) * star (χ x : ℂ) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num

private lemma bochnerMeasure_mul_char (μG : Measure G) [μG.IsHaarMeasure]
    (f : C_c(G, ℂ)) (χ₀ : PontryaginDual G) :
    (bochnerMeasure μG (mulCharCC χ₀ f)).toMeasure =
      (bochnerMeasure μG f).toMeasure.map (χ₀ * ·) := by
  let σ : FiniteMeasure (PontryaginDual G) :=
    ⟨(bochnerMeasure μG f).toMeasure.map (χ₀ * ·), inferInstance⟩
  have _ : σ.toMeasure.InnerRegular :=
    Measure.InnerRegular.map_of_continuous (continuous_const_mul χ₀)
  refine congrArg FiniteMeasure.toMeasure <| ext_finiteMeasure_of_forall_integral_char_eq
      (σ₁ := bochnerMeasure μG (mulCharCC χ₀ f)) (σ₂ := σ) fun g ↦ ?_
  rw [integral_char_bochnerMeasure]
  change selfConv μG (mulCharCC χ₀ f) g =
    ∫ χ, (χ g : ℂ) ∂((bochnerMeasure μG f).toMeasure.map (χ₀ * ·))
  rw [integral_map (continuous_const_mul χ₀).measurable.aemeasurable
    (TauCeti.PontryaginDual.continuous_coe_eval_const g).aestronglyMeasurable,
    show ∫ χ, (((χ₀ * χ) g : Circle) : ℂ) ∂(bochnerMeasure μG f).toMeasure =
        (χ₀ g : ℂ) * selfConv μG f g by
      rw [← integral_char_bochnerMeasure μG f g, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun χ ↦ Circle.coe_mul _ _),
    selfConv_def, selfConv_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change (χ₀ (g * y) : ℂ) * f (g * y) * star ((χ₀ y : ℂ) * f y) =
    (χ₀ g : ℂ) * (f (g * y) * star (f y))
  rw [_root_.map_mul, Circle.coe_mul, star_mul']
  calc (χ₀ g : ℂ) * (χ₀ y : ℂ) * f (g * y) * (star (χ₀ y : ℂ) * star (f y))
      = (χ₀ g : ℂ) * ((χ₀ y : ℂ) * star (χ₀ y : ℂ)) * (f (g * y) * star (f y)) := by ring
    _ = (χ₀ g : ℂ) * (f (g * y) * star (f y)) := by rw [char_mul_star_self, mul_one]

/-- `plancherelMeasure μG` is left translation invariant on `PontryaginDual G`. -/
instance plancherelMeasure_isMulLeftInvariant (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    (plancherelMeasure μG).IsMulLeftInvariant := by
  refine ⟨fun χ₀ ↦ ?_⟩
  let e : PontryaginDual G ≃ₜ PontryaginDual G := Homeomorph.mulLeft χ₀
  let em : PontryaginDual G ≃ᵐ PontryaginDual G := e.toMeasurableEquiv
  have _ : ((plancherelMeasure μG).map (χ₀ * ·)).Regular := by
    change ((plancherelMeasure μG).map e).Regular; exact Measure.Regular.map e
  refine Measure.ext_of_integral_eq_on_compactlySupported fun k ↦ ?_
  change ∫ χ, k χ ∂((plancherelMeasure μG).map em) = ∫ χ, k χ ∂(plancherelMeasure μG)
  rw [integral_map_equiv em]
  let k' : C_c(PontryaginDual G, ℝ) :=
    ⟨⟨fun χ ↦ k (χ₀ * χ), k.continuous.comp (continuous_const_mul χ₀)⟩,
      k.hasCompactSupport.comp_homeomorph e⟩
  change ∫ χ, k' χ ∂(plancherelMeasure μG) = ∫ χ, k χ ∂(plancherelMeasure μG)
  obtain ⟨n, f, hf⟩ := exists_fin_cc_sum_norm_sq_l1FourierTransform_pos μG k'.hasCompactSupport
  let fχ : Fin n → C_c(G, ℂ) := fun i ↦ mulCharCC χ₀ (f i)
  have hW_shift (χ : PontryaginDual G) : sumNormSqHat μG fχ (χ₀ * χ) = sumNormSqHat μG f χ := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (‖·‖ ^ 2) ?_
    rw [l1FourierTransform_def, l1FourierTransform_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (χ₀ x : ℂ) * f i x * star (((χ₀ * χ) x : Circle) : ℂ) = f i x * star (χ x : ℂ)
    rw [PontryaginDual.mul_apply, Circle.coe_mul, star_mul']
    calc (χ₀ x : ℂ) * f i x * (star (χ₀ x : ℂ) * star (χ x : ℂ))
        = ((χ₀ x : ℂ) * star (χ₀ x : ℂ)) * (f i x * star (χ x : ℂ)) := by ring
      _ = f i x * star (χ x : ℂ) := by rw [char_mul_star_self, one_mul]
  have hfχ_pos : ∀ χ ∈ tsupport (k : PontryaginDual G → ℝ), 0 < sumNormSqHat μG fχ χ :=
    fun χ hχ ↦ by
      have hpre :
          tsupport (k' : PontryaginDual G → ℝ) = e ⁻¹' tsupport (k : PontryaginDual G → ℝ) :=
        tsupport_comp_eq_preimage (k : PontryaginDual G → ℝ) e
      have hmem : χ₀⁻¹ * χ ∈ tsupport (k' : PontryaginDual G → ℝ) := by
        rw [hpre]; simpa [e] using hχ
      have h := hW_shift (χ₀⁻¹ * χ); rw [mul_inv_cancel_left] at h; exact h ▸ hf _ hmem
  rw [integral_plancherelMeasure_eq μG k' f hf, integral_plancherelMeasure_eq μG k fχ hfχ_pos]
  have hsum_map : sumBochnerMeasure μG fχ = (sumBochnerMeasure μG f).map em := by
    unfold sumBochnerMeasure
    rw [show ((∑ i : Fin n, (bochnerMeasure μG (f i)).toMeasure).map em) =
        ∑ i : Fin n, ((bochnerMeasure μG (f i)).toMeasure).map em by
      ext s hs; simp [Measure.map_apply em.measurable hs]]
    exact Finset.sum_congr rfl fun i _ ↦ bochnerMeasure_mul_char μG (f i) χ₀
  rw [hsum_map, integral_map_equiv em]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  change (if sumNormSqHat μG f χ = 0 then 0 else k (χ₀ * χ) / sumNormSqHat μG f χ) =
    if sumNormSqHat μG fχ (χ₀ * χ) = 0 then 0 else k (χ₀ * χ) / sumNormSqHat μG fχ (χ₀ * χ)
  rw [hW_shift χ]

omit [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma integral_norm_sq_pos_of_fourier_ne_zero (μG : Measure G) [μG.IsHaarMeasure]
    {f : C_c(G, ℂ)} {χ₀ : PontryaginDual G} (hf : l1FourierTransform μG f χ₀ ≠ 0) :
    0 < ∫ x, ‖f x‖ ^ 2 ∂μG := by
  obtain ⟨x₀, hx₀⟩ : ∃ x : G, f x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf (by rw [l1FourierTransform_def]; simp [hall])
  exact (f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_norm_sq f) (fun _ ↦ sq_nonneg _) (x := x₀)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀))

/-- `plancherelMeasure μG` is positive on every nonempty open set of `PontryaginDual G`. -/
instance plancherelMeasure_isOpenPosMeasure (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    (plancherelMeasure μG).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨χ₀, hχ₀⟩ hzero ↦ ?_⟩
  obtain ⟨f, hf_ne⟩ := exists_cc_l1FourierTransform_ne_zero μG χ₀
  have hμ_zero : plancherelMeasure μG = 0 := by
    refine Measure.OuterRegular.ext_isOpen fun W hW ↦ ?_
    rw [hW.measure_eq_iSup_isCompact, FunLike.coe_zero, Pi.zero_apply]
    refine le_antisymm (iSup₂_le fun K _ ↦ iSup_le fun hK ↦ ?_) zero_le
    let V (ψ : PontryaginDual G) : Set (PontryaginDual G) := (fun χ ↦ ψ * χ₀⁻¹ * χ) '' U
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover V
      (fun ψ ↦ (Homeomorph.mulLeft (ψ * χ₀⁻¹)).isOpenMap U hU)
      (fun ψ _ ↦ mem_iUnion.mpr ⟨ψ, χ₀, hχ₀, by simp⟩)
    have hV_zero (ψ : PontryaginDual G) : plancherelMeasure μG (V ψ) = 0 := by
      have hpre : V ψ = (fun χ ↦ (ψ * χ₀⁻¹)⁻¹ * χ) ⁻¹' U := by
        ext χ; simp only [V, mem_image, mem_preimage]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ by rw [← heq, inv_mul_cancel_left]; exact hu,
          fun hmem ↦ ⟨(ψ * χ₀⁻¹)⁻¹ * χ, hmem, mul_inv_cancel_left _ _⟩⟩
      rw [hpre, measure_preimage_mul, hzero]
    exact ((measure_mono hs).trans (measure_biUnion_finset_le s V)).trans
      (by simp_rw [hV_zero, Finset.sum_const_zero]; exact le_rfl)
  have h1 := integral_norm_sq_l1FourierTransform_eq μG f
  rw [hμ_zero, integral_zero_measure] at h1
  linarith [integral_norm_sq_pos_of_fourier_ne_zero μG hf_ne]

/-- `plancherelMeasure μG` is a Haar measure on `PontryaginDual G`. -/
instance plancherelMeasure_isHaarMeasure (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular] :
    (plancherelMeasure μG).IsHaarMeasure where

/-- **Uniqueness of the Plancherel measure**: any regular Haar measure `ν` on `PontryaginDual G`
satisfying the Plancherel identity on `C_c(G, ℂ)` equals `plancherelMeasure μG`. -/
theorem plancherelMeasure_unique (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (hplanch : ∀ f : C_c(G, ℂ),
      ∫ χ, ‖l1FourierTransform μG f χ‖ ^ 2 ∂ν = ∫ x, ‖f x‖ ^ 2 ∂μG) :
    ν = plancherelMeasure μG := by
  have hsmul : ν = Measure.haarScalarFactor ν (plancherelMeasure μG) • plancherelMeasure μG :=
    Measure.isMulLeftInvariant_eq_smul_of_regular ν (plancherelMeasure μG)
  set c : ℝ≥0 := Measure.haarScalarFactor ν (plancherelMeasure μG)
  obtain ⟨f, hf_ne⟩ := exists_cc_l1FourierTransform_ne_zero μG 1
  have h1 := hplanch f
  rw [hsmul, integral_smul_nnreal_measure, integral_norm_sq_l1FourierTransform_eq μG f,
    NNReal.smul_def, smul_eq_mul] at h1
  have hpos := integral_norm_sq_pos_of_fourier_ne_zero μG hf_ne
  have hc1 : c = 1 := NNReal.coe_injective (by nlinarith : (c : ℝ) = 1)
  rw [hsmul, hc1, one_smul]

end PlancherelConstruction

end PontryaginDual
