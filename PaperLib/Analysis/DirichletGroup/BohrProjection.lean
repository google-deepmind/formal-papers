module

public import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
public import PaperLib.Analysis.CompactAbelianProjection.LebesgueConstant
public import PaperLib.Analysis.CompactAbelianProjection.SidonMonomial
public import PaperLib.Analysis.DirichletGroup.Ergodic
public import PaperLib.Analysis.DirichletGroup.Polynomial

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Nth

/-!
# Bohr Isometric Isomorphism and Projection Constants of Generalized Dirichlet Polynomials

Bohr linear isometric correspondence $\mathcal{H}_\infty^J(\omega) \simeq_{\mathrm{li}}
C_{E_{\omega, J}}(G)$ on any $\omega$-adapted compact commutative Dirichlet group $(G, \beta)$,
with Haar, intrinsic ergodic mean-value, $\mathbb{Q}$-linearly independent, and finite-prime
ordinary torus formulas for projection constants and unconditional monomial basis constants.

## Main declarations

- `DirichletGroup.adaptedSpectrum`, `DirichletGroup.adaptedSpectrum_def`,
  `DirichletGroup.mem_adaptedSpectrum_iff`, `DirichletGroup.card_adaptedSpectrum_of_injOn`,
  `DirichletGroup.card_adaptedSpectrum`, `DirichletGroup.adaptedSpectrum_empty`,
  `DirichletGroup.adaptedSpectrum_mono`
- `DirichletGroup.bohrEquiv`, `DirichletGroup.bohrEquiv_symm_apply`,
  `DirichletGroup.bohrEquiv_apply_expChar`, `DirichletGroup.bohrEquiv_apply_sum`,
  `DirichletGroup.fourierCoeff_bohrEquiv_sum`, `DirichletGroup.fourierCoeff_bohrEquiv`,
  `DirichletGroup.projectionConstant_submodule_eq_trigPolySubmodule`,
  `DirichletGroup.monomialBasisConstant_eq_sidonConstant`
- `DirichletGroup.projectionConstant_submodule_eq_integral`,
  `DirichletGroup.projectionConstant_submodule_eq_integral_of_injective`,
  `DirichletGroup.toReal_projectionConstant_submodule_eq_integral`,
  `DirichletGroup.projectionConstant_submodule_le_sqrt_card`,
  `DirichletGroup.tendsto_mean_norm_sum_expChar_projectionConstant`,
  `DirichletGroup.tendsto_mean_norm_sum_cexp_projectionConstant`
- `DirichletGroup.piLpOneEquivSubmodule`, `DirichletGroup.piLpOneFinEquivSubmodule`,
  `DirichletGroup.norm_sum_smul_expChar_eq_sum_norm_of_linearIndependent`,
  `DirichletGroup.monomialBasisConstant_eq_one_of_linearIndependent`,
  `DirichletGroup.projectionConstant_submodule_eq_piLp_one_of_linearIndependent`,
  `DirichletGroup.projectionConstant_submodule_eq_torus_integral_of_linearIndependent`,
  `DirichletGroup.projectionConstant_submodule_eq_bessel_integral_of_linearIndependent`,
  `DirichletGroup.tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent`,
  `DirichletGroup.tendsto_toReal_projectionConstant_submodule_range_div_sqrt_of_linearIndependent`
- `DirichletGroup.ordinaryPrimeExpTrunc`, `DirichletGroup.ordinaryDelta`,
  `DirichletGroup.card_ordinaryDelta`, `DirichletGroup.ordinaryBohrTorusEquiv`,
  `DirichletGroup.projectionConstant_ordinarySubmodule_eq_torus_integral`,
  `DirichletGroup.projectionConstant_ordinarySubmodule_eq_countTorus_integral`,
  `DirichletGroup.monomialBasisConstant_ordinary_eq_torus_sidonConstant`,
  `DirichletGroup.monomialBasisConstant_ordinary_eq_countTorus_sidonConstant`
- `DirichletGroup.projectionConstant_leSubmodule_nat_eq_analyticLebesgueConst`,
  `DirichletGroup.ordinarySubmodule_one_two_witness`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Real

namespace DirichletGroup

/-! ### 1. Adapted Character Spectrum and the Bohr Isometric Isomorphism -/

section AdaptedSpectrum
variable {ι G : Type*} [CommGroup G] [TopologicalSpace G]

/-- Finite character spectrum $E_{\omega, J} = \{h_{\omega_j} : j \in J\} \subseteq \widehat{G}$
for an $\omega$-adapted Dirichlet map $\beta : \mathbb{R} \to G$ and `J : Finset ι`. -/
def adaptedSpectrum (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (J : Finset ι) :
    Finset (PontryaginDual G) := by classical exact J.image (adaptedChar ω β)

theorem adaptedSpectrum_def (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    [DecidableEq (PontryaginDual G)] (J : Finset ι) :
    adaptedSpectrum ω β J = J.image (adaptedChar ω β) := by rw [adaptedSpectrum]; ext χ; simp

@[simp, grind =]
theorem mem_adaptedSpectrum_iff {ω : ι → ℝ} {β : ℝ → G} [IsAdaptedDirichletMap ω β]
    {J : Finset ι} {χ : PontryaginDual G} :
    χ ∈ adaptedSpectrum ω β J ↔ ∃ j ∈ J, adaptedChar ω β j = χ := by
  classical rw [adaptedSpectrum_def, Finset.mem_image]

@[simp]
theorem adaptedSpectrum_empty (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] :
    adaptedSpectrum ω β (∅ : Finset ι) = ∅ := by
  classical rw [adaptedSpectrum_def, Finset.image_empty]

theorem adaptedSpectrum_mono {ω : ι → ℝ} {β : ℝ → G} [IsAdaptedDirichletMap ω β]
    {J₁ J₂ : Finset ι} (h : J₁ ⊆ J₂) : adaptedSpectrum ω β J₁ ⊆ adaptedSpectrum ω β J₂ := by
  classical rw [adaptedSpectrum_def, adaptedSpectrum_def]; exact Finset.image_subset_image h

/-- Local injectivity of `adaptedChar ω β` on `J` whenever `ω` is injective on `J`. -/
theorem injOn_adaptedChar_of_injOn {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) : Set.InjOn (adaptedChar ω β) (J : Set ι) :=
  fun _ hi _ hj hij ↦ hω hi hj <| by
    have hf := congrArg (freqOf β) hij; rwa [freqOf_adaptedChar, freqOf_adaptedChar] at hf

/-- When `ω` is injective on `J`, `#(adaptedSpectrum ω β J) = #J`. -/
theorem card_adaptedSpectrum_of_injOn {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) : (adaptedSpectrum ω β J).card = J.card := by
  let _ : DecidableEq (PontryaginDual G) := Classical.decEq _
  rw [adaptedSpectrum_def]; exact Finset.card_image_of_injOn (injOn_adaptedChar_of_injOn β hω)

/-- When `ω` is globally injective, `#(adaptedSpectrum ω β J) = #J`. -/
@[simp]
theorem card_adaptedSpectrum {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (hω : Function.Injective ω) (J : Finset ι) : (adaptedSpectrum ω β J).card = J.card :=
  card_adaptedSpectrum_of_injOn β hω.injOn

end AdaptedSpectrum

private lemma pullbackBCF_sum {X : Type*} [TopologicalSpace X] [CompactSpace X] (β : ℝ → X)
    (hβ : Continuous β) {α : Type*} (s : Finset α) (f : α → C(X, ℂ)) :
    pullbackBCF β hβ (∑ a ∈ s, f a) = ∑ a ∈ s, pullbackBCF β hβ (f a) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, pullbackBCF_add, ih, Finset.sum_insert ha]

section BohrIsometry
variable {ι G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G]

private lemma pullbackBCF_adaptedChar (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (j : ι) :
    pullbackBCF β IsDirichletMap.continuous_map
      (PontryaginDual.toContinuousMap (adaptedChar ω β j)) = DirichletPolynomial.expChar (ω j) := by
  ext t; rw [pullbackBCF_apply, PontryaginDual.toContinuousMap_apply, adaptedChar_apply_map,
    Circle.coe_exp, DirichletPolynomial.expChar_apply]; congr 1; push_cast; ring

private lemma pullbackBCF_sum_adaptedChar (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (J : Finset ι) (a : ι → ℂ) :
    pullbackBCF β IsDirichletMap.continuous_map
        (∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j)) =
      ∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j) := by
  rw [pullbackBCF_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pullbackBCF_smul, pullbackBCF_adaptedChar]

private def pullbackToSubmodule (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (J : Finset ι) :
    PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J) →ₗᵢ[ℂ]
      DirichletPolynomial.submodule ω J where
  toFun P := ⟨pullbackBCF β IsDirichletMap.continuous_map (P : C(G, ℂ)), by
    rcases PaperLib.PontryaginDual.mem_trigPolySubmodule_iff.mp P.property with ⟨c, hP⟩
    rw [hP, pullbackBCF_sum]; refine Submodule.sum_mem _ fun χ hχ ↦ ?_
    rcases mem_adaptedSpectrum_iff.mp hχ with ⟨j, hj, rfl⟩
    rw [pullbackBCF_smul, pullbackBCF_adaptedChar]
    exact Submodule.smul_mem _ _ (DirichletPolynomial.expChar_mem_submodule hj)⟩
  map_add' P Q := Subtype.ext (pullbackBCF_add β IsDirichletMap.continuous_map P.val Q.val)
  map_smul' c P := Subtype.ext (pullbackBCF_smul β IsDirichletMap.continuous_map c P.val)
  norm_map' P := norm_pullbackBCF β (P : C(G, ℂ))

private theorem surjective_pullbackToSubmodule (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (J : Finset ι) : Function.Surjective (pullbackToSubmodule ω β J) := fun D ↦ by
  rcases DirichletPolynomial.mem_submodule_iff_exists_sum.mp D.property with ⟨a, hD⟩
  exact ⟨⟨∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j),
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (PaperLib.PontryaginDual.toContinuousMap_mem_trigPolySubmodule
        (mem_adaptedSpectrum_iff.mpr ⟨j, hj, rfl⟩))⟩,
    Subtype.ext <| (pullbackBCF_sum_adaptedChar ω β J a).trans hD.symm⟩

/-- **Bohr linear isometric isomorphism**
$\mathcal{B}_{\omega, J} : \mathcal{H}_\infty^J(\omega) \simeq_{\mathrm{li}}
C_{E_{\omega, J}}(G)$ on any compact commutative $\omega$-adapted Dirichlet group $(G, \beta)$
(without `[T2Space G]` or injectivity of `ω`), defined as the inverse of pullback along $\beta$. -/
def bohrEquiv (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (J : Finset ι) :
    DirichletPolynomial.submodule ω J ≃ₗᵢ[ℂ]
      PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J) :=
  (LinearIsometryEquiv.ofSurjective (pullbackToSubmodule ω β J)
    (surjective_pullbackToSubmodule ω β J)).symm

/-- The inverse of `bohrEquiv ω β J` is bounded continuous pullback $P \mapsto P \circ \beta$. -/
@[simp, grind =]
theorem bohrEquiv_symm_apply (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β] (J : Finset ι)
    (P : PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J)) :
    (((bohrEquiv ω β J).symm P : DirichletPolynomial.submodule ω J) : ℝ →ᵇ ℂ) =
      pullbackBCF β IsDirichletMap.continuous_map (P : C(G, ℂ)) := by rw [bohrEquiv]; rfl

/-- `bohrEquiv ω β J` sends `expChar (ω j)` ($j \in J$) to `adaptedChar ω β j`. -/
@[simp]
theorem bohrEquiv_apply_expChar (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    {J : Finset ι} {j : ι} (hj : j ∈ J) :
    ((bohrEquiv ω β J ⟨DirichletPolynomial.expChar (ω j),
        DirichletPolynomial.expChar_mem_submodule hj⟩ :
        PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J)) : C(G, ℂ)) =
      PontryaginDual.toContinuousMap (adaptedChar ω β j) := by
  have hmem : PontryaginDual.toContinuousMap (adaptedChar ω β j) ∈
      PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J) :=
    PaperLib.PontryaginDual.toContinuousMap_mem_trigPolySubmodule
      (mem_adaptedSpectrum_iff.mpr ⟨j, hj, rfl⟩)
  have hsymm : (bohrEquiv ω β J).symm ⟨PontryaginDual.toContinuousMap (adaptedChar ω β j), hmem⟩ =
      ⟨DirichletPolynomial.expChar (ω j), DirichletPolynomial.expChar_mem_submodule hj⟩ :=
    Subtype.ext <| (bohrEquiv_symm_apply ω β J _).trans (pullbackBCF_adaptedChar ω β j)
  exact congrArg Subtype.val <| show bohrEquiv ω β J _ = ⟨_, hmem⟩ by
    rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]

/-- `bohrEquiv ω β J` sends $\sum_{j \in J} a_j e_{\omega_j}$ to
$\sum_{j \in J} a_j h_{\omega_j}$. -/
@[simp]
theorem bohrEquiv_apply_sum (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (J : Finset ι) (a : ι → ℂ) :
    ((bohrEquiv ω β J ⟨∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j),
        DirichletPolynomial.sum_smul_expChar_mem_submodule ω J a⟩ :
        PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J)) : C(G, ℂ)) =
      ∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j) := by
  have hmem : (∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j)) ∈
      PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J) :=
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
      (PaperLib.PontryaginDual.toContinuousMap_mem_trigPolySubmodule
        (mem_adaptedSpectrum_iff.mpr ⟨j, hj, rfl⟩))
  have hsymm : (bohrEquiv ω β J).symm ⟨_, hmem⟩ =
      ⟨∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j),
        DirichletPolynomial.sum_smul_expChar_mem_submodule ω J a⟩ :=
    Subtype.ext <| (bohrEquiv_symm_apply ω β J _).trans (pullbackBCF_sum_adaptedChar ω β J a)
  exact congrArg Subtype.val <| show bohrEquiv ω β J _ = ⟨_, hmem⟩ by
    rw [← hsymm, LinearIsometryEquiv.apply_symm_apply]

/-- Norm preservation under `bohrEquiv ω β J` in explicit finite-sum form. -/
theorem norm_sum_smul_expChar_eq_norm_sum_adaptedChar (ω : ι → ℝ) (β : ℝ → G)
    [IsAdaptedDirichletMap ω β] (J : Finset ι) (a : ι → ℂ) :
    ‖∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j)‖ =
      ‖(∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j) : C(G, ℂ))‖ := by
  let D : DirichletPolynomial.submodule ω J :=
    ⟨∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j),
      DirichletPolynomial.sum_smul_expChar_mem_submodule ω J a⟩
  calc ‖∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j)‖
      = ‖bohrEquiv ω β J D‖ := ((bohrEquiv ω β J).norm_map D).symm
    _ = ‖(∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j) : C(G, ℂ))‖ := by
        rw [← Submodule.norm_coe, bohrEquiv_apply_sum]

private lemma fourierCoeff_sum_smul_of_injOn [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {α : Type*} {s : Finset α} {χ : α → PontryaginDual G}
    (hχ : Set.InjOn χ (s : Set α)) (a : α → ℂ) {j : α} (hj : j ∈ s) :
    PontryaginDual.fourierCoeff
        ((∑ i ∈ s, a i • PontryaginDual.toContinuousMap (χ i) : C(G, ℂ)) : G → ℂ) (χ j) = a j := by
  classical
  have hclm : PaperLib.PontryaginDual.pontryaginFourierCoeffCLM (χ j)
      (∑ i ∈ s, a i • PontryaginDual.toContinuousMap (χ i)) = a j := by
    rw [map_sum]
    have hterm : ∀ i ∈ s, PaperLib.PontryaginDual.pontryaginFourierCoeffCLM (χ j)
        (a i • PontryaginDual.toContinuousMap (χ i)) = if i = j then a i else 0 := fun i hi ↦ by
      rw [map_smul, PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply,
        PontryaginDual.fourierCoeff_toContinuousMap, smul_eq_mul]
      have hiff : χ j = χ i ↔ i = j := ⟨fun h ↦ (hχ hj hi h).symm, fun h ↦ h ▸ rfl⟩
      by_cases hij : i = j
      · subst hij; simp
      · simp [mt hiff.mp hij, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j]; simp only [hj, ↓reduceIte]
  simpa only [PaperLib.PontryaginDual.pontryaginFourierCoeffCLM_apply] using hclm

/-- Fourier coefficients of `bohrEquiv ω β J` on $\sum_{i \in J} a_i e_{\omega_i}$ recover `a j`
for every `j ∈ J` whenever `ω` is injective on `J`. -/
theorem fourierCoeff_bohrEquiv_sum [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) (a : ι → ℂ) {j : ι} (hj : j ∈ J) :
    PontryaginDual.fourierCoeff
        ((bohrEquiv ω β J ⟨∑ i ∈ J, a i • DirichletPolynomial.expChar (ω i),
          DirichletPolynomial.sum_smul_expChar_mem_submodule ω J a⟩ :
          PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J)) : C(G, ℂ))
        (adaptedChar ω β j) = a j := by
  rw [bohrEquiv_apply_sum]
  exact fourierCoeff_sum_smul_of_injOn (injOn_adaptedChar_of_injOn β hω) a hj

/-- For globally injective `ω` and $D \in \mathcal{H}_\infty^J(\omega)$, the Fourier coefficient of
`bohrEquiv ω β J D` at `adaptedChar ω β j` equals `(DirichletPolynomial.basis hω J).repr D ⟨j, hj⟩`.
-/
theorem fourierCoeff_bohrEquiv [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (hω : Function.Injective ω) (J : Finset ι) (D : DirichletPolynomial.submodule ω J)
    {j : ι} (hj : j ∈ J) :
    PontryaginDual.fourierCoeff
        ((bohrEquiv ω β J D :
          PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J)) : C(G, ℂ))
        (adaptedChar ω β j) = (DirichletPolynomial.basis hω J).repr D ⟨j, hj⟩ := by
  classical
  let a : ι → ℂ := fun i ↦
    if hi : i ∈ J then (DirichletPolynomial.basis hω J).repr D ⟨i, hi⟩ else 0
  have hD_val : (D : ℝ →ᵇ ℂ) = ∑ i ∈ J, a i • DirichletPolynomial.expChar (ω i) := by
    conv_lhs => rw [← (DirichletPolynomial.basis hω J).sum_repr D]
    change (DirichletPolynomial.submodule ω J).subtype
        (∑ k : J, (DirichletPolynomial.basis hω J).repr D k • DirichletPolynomial.basis hω J k) = _
    rw [map_sum, ← Finset.sum_attach J fun i ↦ a i • DirichletPolynomial.expChar (ω i)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [a, k.property, ↓reduceDIte, Submodule.subtype_apply, SetLike.val_smul,
        DirichletPolynomial.coe_basis_apply]
  have hD_eq : D = ⟨∑ i ∈ J, a i • DirichletPolynomial.expChar (ω i),
      DirichletPolynomial.sum_smul_expChar_mem_submodule ω J a⟩ := Subtype.ext hD_val
  have hcoeff := fourierCoeff_bohrEquiv_sum β hω.injOn a hj
  rw [← hD_eq] at hcoeff; simpa only [a, hj, ↓reduceDIte] using hcoeff

/-- **Exact Sidon-constant identification of the monomial unconditional basis constant**:
for injective `ω : ι → ℝ` and any $\omega$-adapted compact commutative Borel Dirichlet group
`(G, β)`, $\chi_{\mathrm{mon}}(\mathcal{H}_\infty^J(\omega)) = \mathrm{Sid}(E_{\omega, J})$. -/
theorem monomialBasisConstant_eq_sidonConstant [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (hω : Function.Injective ω) (J : Finset ι) :
    DirichletPolynomial.monomialBasisConstant hω J =
      PontryaginDual.sidonConstant (adaptedSpectrum ω β J) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [DirichletPolynomial.monomialBasisConstant_le_iff hω (PontryaginDual.sidonConstant_nonneg _)]
    intro a; let D : DirichletPolynomial.submodule ω J :=
      ⟨∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j),
        DirichletPolynomial.sum_smul_expChar_mem_submodule ω J a⟩
    let P := bohrEquiv ω β J D; let fP : C(G, ℂ) := P
    have hsum : ∑ j ∈ J, ‖a j‖ =
        ∑ χ ∈ adaptedSpectrum ω β J, ‖PontryaginDual.fourierCoeff fP χ‖ := by
      rw [adaptedSpectrum_def, Finset.sum_image (injOn_adaptedChar_of_injOn β hω.injOn)]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [show PontryaginDual.fourierCoeff fP (adaptedChar ω β j) = a j from
          fourierCoeff_bohrEquiv_sum β hω.injOn a hj]
    rw [hsum]; exact (PontryaginDual.sum_norm_fourierCoeff_le_sidonConstant_mul_norm P).trans_eq <|
      by rw [(bohrEquiv ω β J).norm_map D]; rfl
  · rw [PontryaginDual.sidonConstant_le_iff (DirichletPolynomial.monomialBasisConstant_nonneg hω J)]
    intro P; let fP : C(G, ℂ) := P; let D := (bohrEquiv ω β J).symm P
    let a : ι → ℂ := fun j ↦ PontryaginDual.fourierCoeff fP (adaptedChar ω β j)
    have hP_eq : fP = ∑ j ∈ J, a j • PontryaginDual.toContinuousMap (adaptedChar ω β j) := by
      have hexp : fP = ∑ γ ∈ adaptedSpectrum ω β J,
          PontryaginDual.fourierCoeff fP γ • PontryaginDual.toContinuousMap γ :=
        PaperLib.PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule P.property
      rwa [adaptedSpectrum_def, Finset.sum_image (injOn_adaptedChar_of_injOn β hω.injOn)] at hexp
    have hD_eq : (D : ℝ →ᵇ ℂ) = ∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j) := by
      change (((bohrEquiv ω β J).symm P : DirichletPolynomial.submodule ω J) : ℝ →ᵇ ℂ) = _
      rw [bohrEquiv_symm_apply]; change pullbackBCF β IsDirichletMap.continuous_map fP = _
      rw [hP_eq, pullbackBCF_sum_adaptedChar]
    have hsum : ∑ χ ∈ adaptedSpectrum ω β J, ‖PontryaginDual.fourierCoeff fP χ‖ =
        ∑ j ∈ J, ‖a j‖ := by
      rw [adaptedSpectrum_def, Finset.sum_image (injOn_adaptedChar_of_injOn β hω.injOn)]
    change ∑ χ ∈ adaptedSpectrum ω β J, ‖PontryaginDual.fourierCoeff fP χ‖ ≤ _; rw [hsum]
    exact (DirichletPolynomial.sum_norm_le_monomialBasisConstant_mul_norm hω J a).trans_eq <| by
      rw [← hD_eq, Submodule.norm_coe, (bohrEquiv ω β J).symm.norm_map P]

end BohrIsometry

/-- **Isometric invariance of the projection constant under the Bohr map**
(for compact commutative `G : Type`, matching the universe of `ℝ →ᵇ ℂ`). -/
theorem projectionConstant_submodule_eq_trigPolySubmodule {ι : Type*} {G : Type} [CommGroup G]
    [TopologicalSpace G] [CompactSpace G] (ω : ι → ℝ) (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    (J : Finset ι) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) =
      NormedSpace.projectionConstant ℂ
        (PaperLib.PontryaginDual.trigPolySubmodule (adaptedSpectrum ω β J)) :=
  (bohrEquiv ω β J).projectionConstant_eq

/-! ### 2. Haar Integral and Intrinsic Ergodic Mean-Value Formulas -/

section ProjectionFormulas
variable {ι : Type*}

private lemma dirichletKernel_adaptedSpectrum_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β] {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) (x : G) :
    PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω β J) x =
      ∑ j ∈ J, (adaptedChar ω β j x : ℂ) := by
  classical rw [PaperLib.PontryaginDual.dirichletKernel_apply, adaptedSpectrum_def,
    Finset.sum_image (injOn_adaptedChar_of_injOn β hω)]

/-- **Haar integral formula for the projection constant of $\mathcal{H}_\infty^J(\omega)$** on any
compact commutative Borel $\omega$-adapted Dirichlet group `(G, β)` when `ω` is injective on `J`.
-/
theorem projectionConstant_submodule_eq_integral {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β]
    {J : Finset ι} (hω : Set.InjOn ω (J : Set ι)) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) =
      ENNReal.ofReal (∫ x : G, ‖∑ j ∈ J, (adaptedChar ω β j x : ℂ)‖ ∂TauCeti.haarProb G) := by
  let fG : C(G, ℝ) :=
    ⟨fun x ↦ ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω β J) x‖,
      (PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω β J)).continuous.norm⟩
  let fB : C(BohrReal, ℝ) :=
    ⟨fun x ↦ ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J) x‖,
      (PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J)).continuous.norm⟩
  have hcomp : ∀ t : ℝ, fG (β t) = fB (bohrMap t) := fun t ↦ by
    change ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω β J) (β t)‖ =
      ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J) (bohrMap t)‖
    rw [dirichletKernel_adaptedSpectrum_apply β hω,
      dirichletKernel_adaptedSpectrum_apply bohrMap hω]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [adaptedChar_apply_map, adaptedChar_apply_map]
  have hEqInt : (∫ x : BohrReal, fB x ∂TauCeti.haarProb BohrReal) =
      ∫ x : G, fG x ∂TauCeti.haarProb G :=
    tendsto_nhds_unique ((tendsto_ergodic_mean_real (β := bohrMap) fB).congr fun T ↦ by
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ (hcomp t).symm)
      (tendsto_ergodic_mean_real (β := β) fG)
  rw [projectionConstant_submodule_eq_trigPolySubmodule ω bohrMap J,
    PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule]
  change ENNReal.ofReal (∫ x : BohrReal, fB x ∂TauCeti.haarProb BohrReal) = _
  rw [hEqInt]; exact congrArg ENNReal.ofReal <| integral_congr_ae (Eventually.of_forall fun x ↦ by
    change ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω β J) x‖ = _
    rw [dirichletKernel_adaptedSpectrum_apply β hω x])

/-- Convenience specialization of `projectionConstant_submodule_eq_integral` for globally injective
`ω : ι → ℝ`. -/
theorem projectionConstant_submodule_eq_integral_of_injective {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β] (hω : Function.Injective ω)
    (J : Finset ι) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) =
      ENNReal.ofReal (∫ x : G, ‖∑ j ∈ J, (adaptedChar ω β j x : ℂ)‖ ∂TauCeti.haarProb G) :=
  projectionConstant_submodule_eq_integral β hω.injOn

/-- Real-valued form of `projectionConstant_submodule_eq_integral`. -/
theorem toReal_projectionConstant_submodule_eq_integral {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {ω : ι → ℝ} (β : ℝ → G) [IsAdaptedDirichletMap ω β] {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) :
    (NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J)).toReal =
      ∫ x : G, ‖∑ j ∈ J, (adaptedChar ω β j x : ℂ)‖ ∂TauCeti.haarProb G := by
  rw [projectionConstant_submodule_eq_integral β hω,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- **Universal Cauchy–Schwarz upper bound**: for `ω : ι → ℝ` injective on `J : Finset ι`,
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J(\omega)) \le \sqrt{|J|}$. -/
theorem projectionConstant_submodule_le_sqrt_card {ω : ι → ℝ} {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) ≤
      ENNReal.ofReal √(J.card : ℝ) := by
  rw [projectionConstant_submodule_eq_trigPolySubmodule ω bohrMap J,
    ← card_adaptedSpectrum_of_injOn bohrMap hω]
  exact PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule_le_sqrt_card _

/-- **Intrinsic ergodic mean-value formula for the projection constant of
$\mathcal{H}_\infty^J(\omega)$** (independent of any auxiliary group). -/
theorem tendsto_mean_norm_sum_expChar_projectionConstant {ω : ι → ℝ} {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) :
    Tendsto
      (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T, ‖∑ j ∈ J, DirichletPolynomial.expChar (ω j) t‖)
      atTop (𝓝 (NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J)).toReal) := by
  let fB : C(BohrReal, ℝ) :=
    ⟨fun x ↦ ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J) x‖,
      (PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J)).continuous.norm⟩
  have hrhs : (∫ x : BohrReal, fB x ∂TauCeti.haarProb BohrReal) =
      (NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J)).toReal := by
    rw [toReal_projectionConstant_submodule_eq_integral bohrMap hω]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      change ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J) x‖ = _
      rw [dirichletKernel_adaptedSpectrum_apply bohrMap hω x])
  refine (hrhs ▸ tendsto_ergodic_mean_real (β := bohrMap) fB).congr fun T ↦ ?_; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change ‖PaperLib.PontryaginDual.dirichletKernel (adaptedSpectrum ω bohrMap J) (bohrMap t)‖ = _
  rw [dirichletKernel_adaptedSpectrum_apply bohrMap hω]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adaptedChar_apply_map, Circle.coe_exp, DirichletPolynomial.expChar_apply]
  congr 1; push_cast; ring

/-- Explicit complex-exponential form of `tendsto_mean_norm_sum_expChar_projectionConstant`. -/
theorem tendsto_mean_norm_sum_cexp_projectionConstant {ω : ι → ℝ} {J : Finset ι}
    (hω : Set.InjOn ω (J : Set ι)) :
    Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ t in (-T)..T,
        ‖∑ j ∈ J, Complex.exp (-((ω j : ℂ) * (t : ℂ) * Complex.I))‖)
      atTop (𝓝 (NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J)).toReal) := by
  simpa only [DirichletPolynomial.expChar_apply] using
    tendsto_mean_norm_sum_expChar_projectionConstant hω

end ProjectionFormulas

/-! ### 3. $\mathbb{Q}$-Linearly Independent Frequencies and $\ell_1$-Identification -/

section QLinearIndependent
variable {ι : Type*}

private lemma norm_sum_smul_piCircle_single_eq_sum {α : Type*} [Fintype α] (a : α → ℂ) :
    ‖(∑ j : α, a j • PontryaginDual.toContinuousMap
        (PontryaginDual.piCircleMonomial (Finsupp.single j 1)) : C(α → Circle, ℂ))‖ =
      ∑ j : α, ‖a j‖ := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let v : PiLp 1 (fun _ : Fin (Fintype.card α) ↦ ℂ) := WithLp.toLp 1 (fun k ↦ a (e k))
  let hIso := (PontryaginDual.piLpOneEquivCoordTrigPoly (Fintype.card α)).norm_map v
  rw [PiLp.norm_eq_of_L1] at hIso
  have hL : ‖(∑ j : α, a j • PontryaginDual.toContinuousMap
      (PontryaginDual.piCircleMonomial (Finsupp.single j 1)) : C(α → Circle, ℂ))‖ =
      ‖((PontryaginDual.piLpOneEquivCoordTrigPoly (Fintype.card α) v :
        PaperLib.PontryaginDual.trigPolySubmodule _) :
        C(Fin (Fintype.card α) → Circle, ℂ))‖ := by
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_
      have h := ContinuousMap.norm_coe_le_norm
        ((PontryaginDual.piLpOneEquivCoordTrigPoly (Fintype.card α) v :
          PaperLib.PontryaginDual.trigPolySubmodule _) : C(Fin (Fintype.card α) → Circle, ℂ))
        (fun k ↦ z (e k))
      rw [PontryaginDual.piLpOneEquivCoordTrigPoly_apply] at h; convert h using 2
      rw [FunLike.coe_sum, Finset.sum_apply, ← e.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_apply, smul_eq_mul, PontryaginDual.toContinuousMap_apply,
          PontryaginDual.piCircleMonomial_single_apply, zpow_one]
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun w ↦ ?_
      rw [PontryaginDual.piLpOneEquivCoordTrigPoly_apply]
      have h := ContinuousMap.norm_coe_le_norm
        (∑ j : α, a j • PontryaginDual.toContinuousMap
          (PontryaginDual.piCircleMonomial (Finsupp.single j 1))) (fun j ↦ w (e.symm j))
      convert h using 2; rw [FunLike.coe_sum, Finset.sum_apply, ← e.sum_comp]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [smul_apply, smul_eq_mul, PontryaginDual.toContinuousMap_apply,
          PontryaginDual.piCircleMonomial_single_apply, zpow_one, Equiv.symm_apply_apply]
  rw [hL, Submodule.norm_coe, hIso, ← e.sum_comp]

/-- **Exact $\ell^1$-norm equality for $\mathbb{Q}$-linearly independent frequencies**:
$\|\sum_{j \in J} a_j e_{\omega_j}\|_\infty = \sum_{j \in J} \|a_j\|$. -/
theorem norm_sum_smul_expChar_eq_sum_norm_of_linearIndependent {ω : ι → ℝ} {J : Finset ι}
    (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) (a : ι → ℂ) :
    ‖∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j)‖ = ∑ j ∈ J, ‖a j‖ := by
  let s : J → ℝ := fun j ↦ ω j.val
  let _ : IsAdaptedDirichletMap s (kroneckerTorusMap s) :=
    isAdaptedDirichletMap_kroneckerTorusMap hlin
  have hsum_eq : ∑ j ∈ J, a j • DirichletPolynomial.expChar (ω j) =
      ∑ j : J, a j.val • DirichletPolynomial.expChar (s j) :=
    (Finset.sum_attach J fun j ↦ a j • DirichletPolynomial.expChar (ω j)).symm
  rw [hsum_eq, norm_sum_smul_expChar_eq_norm_sum_adaptedChar s (kroneckerTorusMap s) Finset.univ]
  have hchar : (∑ j : J, a j.val • PontryaginDual.toContinuousMap
        (adaptedChar s (kroneckerTorusMap s) j) : C(J → Circle, ℂ)) =
      ∑ j : J, a j.val • PontryaginDual.toContinuousMap
        (PontryaginDual.piCircleMonomial (Finsupp.single j 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [adaptedChar_kroneckerTorusMap hlin j]
  rw [hchar, norm_sum_smul_piCircle_single_eq_sum (fun j : J ↦ a j.val)]
  exact Finset.sum_attach J fun j ↦ ‖a j‖

/-- Explicit linear isometric isomorphism
$\ell_1(J, \mathbb{C}) \simeq_{\mathrm{li}} \mathcal{H}_\infty^J(\omega)$ sending
$a \mapsto \sum_{j \in J} a_j e_{\omega_j}$ under $\mathbb{Q}$-linear independence on `J`. -/
def piLpOneEquivSubmodule {ω : ι → ℝ} {J : Finset ι}
    (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) :
    PiLp 1 (fun _ : J ↦ ℂ) ≃ₗᵢ[ℂ] DirichletPolynomial.submodule ω J := by
  classical
  let toSub : PiLp 1 (fun _ : J ↦ ℂ) →ₗ[ℂ] DirichletPolynomial.submodule ω J :=
    { toFun := fun a ↦ ⟨∑ j : J, a j • DirichletPolynomial.expChar (ω j.val),
        Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (DirichletPolynomial.expChar_mem_submodule j.property)⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ Subtype.ext <| by simp [PiLp.smul_apply, mul_smul, Finset.smul_sum] }
  have hiso : ∀ a : PiLp 1 (fun _ : J ↦ ℂ), ‖toSub a‖ = ‖a‖ := fun a ↦ by
    change ‖∑ j : J, a j • DirichletPolynomial.expChar (ω j.val)‖ = ‖a‖; rw [PiLp.norm_eq_of_L1]
    let aExt : ι → ℂ := fun i ↦ if hi : i ∈ J then a ⟨i, hi⟩ else 0
    have h1 : ∑ j : J, a j • DirichletPolynomial.expChar (ω j.val) =
        ∑ i ∈ J, aExt i • DirichletPolynomial.expChar (ω i) := by
      rw [← Finset.sum_attach J fun i ↦ aExt i • DirichletPolynomial.expChar (ω i)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [aExt, j.property]
    have h2 : ∑ j : J, ‖a j‖ = ∑ i ∈ J, ‖aExt i‖ := by
      rw [← Finset.sum_attach J fun i ↦ ‖aExt i‖]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [aExt, j.property]
    rw [h1, h2]; exact norm_sum_smul_expChar_eq_sum_norm_of_linearIndependent hlin aExt
  have hsurj : Function.Surjective toSub := fun D ↦ by
    rcases DirichletPolynomial.mem_submodule_iff_exists_sum.mp D.property with ⟨a, hD⟩
    refine ⟨WithLp.toLp 1 (fun j : J ↦ a j.val), Subtype.ext ?_⟩
    change ∑ j : J, a j.val • DirichletPolynomial.expChar (ω j.val) = (D : ℝ →ᵇ ℂ)
    rw [hD]; exact Finset.sum_attach J fun j ↦ a j • DirichletPolynomial.expChar (ω j)
  exact LinearIsometryEquiv.ofSurjective { toLinearMap := toSub, norm_map' := hiso } hsurj

@[simp, grind =]
theorem coe_piLpOneEquivSubmodule_apply {ω : ι → ℝ} {J : Finset ι}
    (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) (a : PiLp 1 (fun _ : J ↦ ℂ)) :
    ((piLpOneEquivSubmodule hlin a : DirichletPolynomial.submodule ω J) : ℝ →ᵇ ℂ) =
      ∑ j : J, a j • DirichletPolynomial.expChar (ω j.val) := by rw [piLpOneEquivSubmodule]; rfl

/-- Explicit linear isometric isomorphism
$\ell_1^{|J|}(\mathbb{C}) \simeq_{\mathrm{li}} \mathcal{H}_\infty^J(\omega)$. -/
def piLpOneFinEquivSubmodule {ω : ι → ℝ} {J : Finset ι}
    (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) :
    PiLp 1 (fun _ : Fin J.card ↦ ℂ) ≃ₗᵢ[ℂ] DirichletPolynomial.submodule ω J :=
  (LinearIsometryEquiv.piLpCongrLeft 1 ℂ ℂ
    (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm).trans (piLpOneEquivSubmodule hlin)

theorem piLpOneFinEquivSubmodule_def {ω : ι → ℝ} {J : Finset ι}
    (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) :
    piLpOneFinEquivSubmodule hlin =
      (LinearIsometryEquiv.piLpCongrLeft 1 ℂ ℂ
        (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm).trans (piLpOneEquivSubmodule hlin) :=
  by rw [piLpOneFinEquivSubmodule]

/-- Under $\mathbb{Q}$-linear independence of `ω` on nonempty `J`, `monomialBasisConstant = 1`. -/
theorem monomialBasisConstant_eq_one_of_linearIndependent {ω : ι → ℝ}
    (hω : LinearIndependent ℚ ω) {J : Finset ι} (hJ : J.Nonempty) :
    DirichletPolynomial.monomialBasisConstant hω.injective J = 1 := by
  refine le_antisymm ?_
    (DirichletPolynomial.one_le_monomialBasisConstant_of_nonempty hω.injective hJ)
  rw [DirichletPolynomial.monomialBasisConstant_le_iff hω.injective zero_le_one]; intro a
  rw [one_mul, norm_sum_smul_expChar_eq_sum_norm_of_linearIndependent
    (hω.comp Subtype.val Subtype.val_injective)]

/-- Under $\mathbb{Q}$-linear independence on `J`, `projectionConstant` equals that of
`PiLp 1 (fun _ : Fin J.card ↦ ℂ)`. -/
theorem projectionConstant_submodule_eq_piLp_one_of_linearIndependent {ω : ι → ℝ} {J : Finset ι}
    (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) =
      NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin J.card ↦ ℂ)) :=
  (piLpOneFinEquivSubmodule hlin).symm.projectionConstant_eq

/-- Under $\mathbb{Q}$-linear independence on `J`, `projectionConstant` equals the
$\mathbb{T}^{|J|}$ linear-sum Haar integral. -/
theorem projectionConstant_submodule_eq_torus_integral_of_linearIndependent {ω : ι → ℝ}
    {J : Finset ι} (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) =
      ENNReal.ofReal (∫ z : Fin J.card → Circle, ‖∑ k : Fin J.card, (z k : ℂ)‖
        ∂TauCeti.haarProb (Fin J.card → Circle)) := by
  rw [projectionConstant_submodule_eq_piLp_one_of_linearIndependent hlin,
    PontryaginDual.projectionConstant_piLp_one_complex,
    Circle.integral_norm_sum_coe_eq_integral_besselJ_zero_pow]

/-- Under $\mathbb{Q}$-linear independence on `J`, `projectionConstant` equals
$\int_0^\infty \frac{1 - J_0(t)^{|J|}}{t^2}\,dt$. -/
theorem projectionConstant_submodule_eq_bessel_integral_of_linearIndependent {ω : ι → ℝ}
    {J : Finset ι} (hlin : LinearIndependent ℚ (fun j : J ↦ ω j.val)) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.submodule ω J) =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), (1 - Real.besselJ 0 t ^ J.card) / t ^ 2) := by
  rw [projectionConstant_submodule_eq_piLp_one_of_linearIndependent hlin,
    PontryaginDual.projectionConstant_piLp_one_complex]

/-- **$\frac{\sqrt{\pi}}{2}\sqrt{N}$ asymptotic** along `Finset.Icc 1 x`. -/
theorem tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent
    {ω : ℕ → ℝ} (hω : LinearIndependent ℚ (fun n : {n : ℕ // 1 ≤ n} ↦ ω n.val)) :
    Tendsto (fun x : ℕ ↦ (NormedSpace.projectionConstant ℂ
      (DirichletPolynomial.submodule ω (Finset.Icc 1 x))).toReal / √(x : ℝ))
      atTop (𝓝 (√Real.pi / 2)) := by
  have heq : ∀ x : ℕ, (NormedSpace.projectionConstant ℂ
      (DirichletPolynomial.submodule ω (Finset.Icc 1 x))).toReal =
      (NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin x ↦ ℂ))).toReal := fun x ↦ by
    let emb : Finset.Icc 1 x → {n : ℕ // 1 ≤ n} := fun n ↦ ⟨n.val, (Finset.mem_Icc.mp n.property).1⟩
    have hlin : LinearIndependent ℚ (fun n : Finset.Icc 1 x ↦ ω n.val) :=
      hω.comp emb fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {n : ℕ // 1 ≤ n} → ℕ) h)
    have hcard : (Finset.Icc 1 x).card = x := by rw [Nat.card_Icc]; omega
    rw [projectionConstant_submodule_eq_piLp_one_of_linearIndependent hlin, hcard]
  simpa only [heq] using PontryaginDual.tendsto_toReal_projectionConstant_piLp_one_complex_div_sqrt

/-- Convenience specialization for globally $\mathbb{Q}$-linearly independent `ω : ℕ → ℝ` along
`Finset.Icc 1 x`. -/
theorem tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent_nat
    {ω : ℕ → ℝ} (hω : LinearIndependent ℚ ω) :
    Tendsto (fun x : ℕ ↦ (NormedSpace.projectionConstant ℂ
      (DirichletPolynomial.submodule ω (Finset.Icc 1 x))).toReal / √(x : ℝ))
      atTop (𝓝 (√Real.pi / 2)) :=
  tendsto_toReal_projectionConstant_submodule_Icc_div_sqrt_of_linearIndependent
    (hω.comp Subtype.val Subtype.val_injective)

/-- **$\frac{\sqrt{\pi}}{2}\sqrt{N}$ asymptotic** along `Finset.range x`. -/
theorem tendsto_toReal_projectionConstant_submodule_range_div_sqrt_of_linearIndependent
    {ω : ℕ → ℝ} (hω : LinearIndependent ℚ ω) :
    Tendsto (fun x : ℕ ↦ (NormedSpace.projectionConstant ℂ
      (DirichletPolynomial.submodule ω (Finset.range x))).toReal / √(x : ℝ))
      atTop (𝓝 (√Real.pi / 2)) := by
  have heq : ∀ x : ℕ, (NormedSpace.projectionConstant ℂ
      (DirichletPolynomial.submodule ω (Finset.range x))).toReal =
      (NormedSpace.projectionConstant ℂ (PiLp 1 (fun _ : Fin x ↦ ℂ))).toReal := fun x ↦ by
    rw [projectionConstant_submodule_eq_piLp_one_of_linearIndependent
      (hω.comp Subtype.val Subtype.val_injective), Finset.card_range]
  simpa only [heq] using PontryaginDual.tendsto_toReal_projectionConstant_piLp_one_complex_div_sqrt

end QLinearIndependent

/-! ### 4. Ordinary Dirichlet Polynomials and Finite-Prime Bohr Reduction -/

section OrdinaryDirichlet

/-- Injectivity of the positive-integer logarithmic frequency map on `{n : ℕ // 1 ≤ n}`. -/
theorem injective_log_posNat :
    Function.Injective (fun n : {n : ℕ // 1 ≤ n} ↦ Real.log (n.val : ℝ)) :=
  fun a b h ↦ Subtype.ext (DirichletPolynomial.injOn_log_Ici_one a.property b.property h)

/-- Restricted prime-exponent vector $(\alpha_0(n), \dots, \alpha_{r-1}(n)) : \mathrm{Fin}\,r \to
\mathbb{Z}$ for `n : ℕ`. -/
def ordinaryPrimeExpTrunc (r n : ℕ) : Fin r → ℤ := fun j ↦ primeExpVec n j.val

theorem ordinaryPrimeExpTrunc_def (r n : ℕ) :
    ordinaryPrimeExpTrunc r n = fun j ↦ primeExpVec n j.val := by rfl

@[simp, grind =]
theorem ordinaryPrimeExpTrunc_apply (r n : ℕ) (j : Fin r) :
    ordinaryPrimeExpTrunc r n j = primeExpVec n j.val := by rfl

/-- Finite set $\Delta_r(J) \subseteq \mathbb{Z}^r$ of restricted prime-exponent vectors for
$n \in J$. -/
def ordinaryDelta (r : ℕ) (J : Finset ℕ) : Finset (Fin r → ℤ) := J.image (ordinaryPrimeExpTrunc r)

theorem ordinaryDelta_def (r : ℕ) (J : Finset ℕ) :
    ordinaryDelta r J = J.image (ordinaryPrimeExpTrunc r) := by rw [ordinaryDelta]

@[simp, grind =]
theorem mem_ordinaryDelta_iff {r : ℕ} {J : Finset ℕ} {α : Fin r → ℤ} :
    α ∈ ordinaryDelta r J ↔ ∃ n ∈ J, ordinaryPrimeExpTrunc r n = α := by
  rw [ordinaryDelta_def, Finset.mem_image]

/-- Local injectivity of `primeExpVec` on `{n : ℕ | 1 ≤ n}`. -/
theorem injOn_primeExpVec_Ici_one : Set.InjOn primeExpVec {n : ℕ | 1 ≤ n} := fun m hm n hn hmn ↦
  DirichletPolynomial.injOn_log_Ici_one hm hn <| by
    dsimp only; rw [log_eq_sum_primeExpVec hm, log_eq_sum_primeExpVec hn, hmn]

/-- Local injectivity of `ordinaryPrimeExpTrunc r` on `J` when $n \ge 1$ and $\alpha_k(n) = 0$
for all $k \ge r$. -/
theorem injOn_ordinaryPrimeExpTrunc {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) :
    Set.InjOn (ordinaryPrimeExpTrunc r) (J : Set ℕ) := fun m hm n hn hmn ↦
  injOn_primeExpVec_Ici_one (hJ m hm) (hJ n hn) <| by
    ext k; by_cases hk : k < r
    · exact congrFun hmn ⟨k, hk⟩
    · rw [hr m hm k (Nat.not_lt.mp hk), hr n hn k (Nat.not_lt.mp hk)]

/-- Cardinality `#(ordinaryDelta r J) = #J` when every $n \in J$ satisfies $n \ge 1$ and has all
prime exponents vanishing at $k \ge r$. -/
theorem card_ordinaryDelta {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) :
    (ordinaryDelta r J).card = J.card := by
  rw [ordinaryDelta_def]; exact Finset.card_image_of_injOn (injOn_ordinaryPrimeExpTrunc hJ hr)

private def finitePrimeKroneckerMap (r : ℕ) : ℝ → (Fin r → Circle) :=
  kroneckerTorusMap (fun j : Fin r ↦ Real.log (Nat.nth Nat.Prime j.val : ℝ))

private lemma piChar_zpowHom_ordinaryPrimeExpTrunc_apply {r n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k ≥ r, primeExpVec n k = 0) (t : ℝ) :
    PaperLib.PontryaginDual.piChar
        (fun j : Fin r ↦ PontryaginDual.zpowHom (ordinaryPrimeExpTrunc r n j))
        (finitePrimeKroneckerMap r t) = Circle.exp (-Real.log (n : ℝ) * t) := by
  classical
  have hsupp : (primeExpVec n).support ⊆ Finset.range r := fun k hk ↦ by
    rw [Finset.mem_range]; by_contra hge
    exact Finsupp.mem_support_iff.mp hk (hr k (Nat.not_lt.mp hge))
  have hlog : Real.log (n : ℝ) =
      ∑ j : Fin r, (primeExpVec n j.val : ℝ) * Real.log (Nat.nth Nat.Prime j.val : ℝ) := by
    rw [log_eq_sum_primeExpVec hn, Finsupp.sum,
      Finset.sum_subset hsupp (fun k _ hk ↦ by rw [Finsupp.notMem_support_iff.mp hk]; simp),
      ← Fin.sum_univ_eq_sum_range]
  rw [PaperLib.PontryaginDual.piChar_apply, hlog]
  have hprod : ∀ s : Finset (Fin r),
      ∏ j ∈ s, (Circle.exp (-Real.log (Nat.nth Nat.Prime j.val : ℝ) * t)) ^ primeExpVec n j.val =
        Circle.exp (-(∑ j ∈ s, (primeExpVec n j.val : ℝ) *
          Real.log (Nat.nth Nat.Prime j.val : ℝ)) * t) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← Circle.exp_intCast_mul,
        ← Circle.exp_add]; exact congrArg Circle.exp (by ring)
  simpa [finitePrimeKroneckerMap, kroneckerTorusMap_apply, PontryaginDual.zpowHom_apply,
    ordinaryPrimeExpTrunc_apply] using hprod Finset.univ

private lemma isAdaptedDirichletMap_ordinary_finitePrime {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) :
    IsAdaptedDirichletMap (fun n : J ↦ Real.log (n.val : ℝ)) (finitePrimeKroneckerMap r) :=
  { toIsDirichletMap := isDirichletMap_kroneckerTorusMap
      (linearIndependent_rat_log_nth_prime.comp (fun j : Fin r ↦ j.val) Fin.val_injective)
    exists_char_lift := fun n ↦
      ⟨PaperLib.PontryaginDual.piChar
        (fun j : Fin r ↦ PontryaginDual.zpowHom (ordinaryPrimeExpTrunc r n.val j)),
        piChar_zpowHom_ordinaryPrimeExpTrunc_apply (hJ n.val n.property) (hr n.val n.property)⟩ }

private lemma adaptedChar_ordinary_finitePrime {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) (n : J) :
    @adaptedChar J (Fin r → Circle) _ _ (fun m : J ↦ Real.log (m.val : ℝ))
        (finitePrimeKroneckerMap r) (isAdaptedDirichletMap_ordinary_finitePrime hJ hr) n =
      PaperLib.PontryaginDual.piChar
        (fun j : Fin r ↦ PontryaginDual.zpowHom (ordinaryPrimeExpTrunc r n.val j)) := by
  let inst := isAdaptedDirichletMap_ordinary_finitePrime hJ hr
  exact (adaptedChar_eq_iff _ _ n _).mpr
    (piChar_zpowHom_ordinaryPrimeExpTrunc_apply (hJ n.val n.property) (hr n.val n.property))

private lemma adaptedSpectrum_ordinary_finitePrime {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) :
    @adaptedSpectrum J (Fin r → Circle) _ _ (fun n : J ↦ Real.log (n.val : ℝ))
        (finitePrimeKroneckerMap r) (isAdaptedDirichletMap_ordinary_finitePrime hJ hr) Finset.univ =
      PontryaginDual.torusSpectrum (ordinaryDelta r J) := by
  let inst := isAdaptedDirichletMap_ordinary_finitePrime hJ hr
  ext χ; rw [mem_adaptedSpectrum_iff, PontryaginDual.mem_torusSpectrum_iff]
  exact ⟨fun ⟨n, _, h⟩ ↦ ⟨ordinaryPrimeExpTrunc r n.val,
      mem_ordinaryDelta_iff.mpr ⟨n.val, n.property, rfl⟩,
      (adaptedChar_ordinary_finitePrime hJ hr n).symm.trans h⟩,
    fun ⟨_, hα, h⟩ ↦ let ⟨n, hn, hnα⟩ := mem_ordinaryDelta_iff.mp hα
      ⟨⟨n, hn⟩, Finset.mem_univ _, (adaptedChar_ordinary_finitePrime hJ hr ⟨n, hn⟩).trans
        (hnα ▸ h)⟩⟩

private def ordinarySubmoduleEquivSubtype (J : Finset ℕ) :
    DirichletPolynomial.ordinarySubmodule J ≃ₗᵢ[ℂ]
      DirichletPolynomial.submodule (fun n : J ↦ Real.log (n.val : ℝ)) Finset.univ :=
  LinearIsometryEquiv.ofEq _ _ <| by
    rw [DirichletPolynomial.ordinarySubmodule_def, DirichletPolynomial.submodule_def,
      DirichletPolynomial.submodule_def]
    congr 1; ext f
    exact ⟨fun ⟨n, hn, hf⟩ ↦ ⟨⟨n, hn⟩, Finset.mem_univ _, hf⟩,
      fun ⟨⟨n, hn⟩, _, hf⟩ ↦ ⟨n, hn, hf⟩⟩

/-- **Finite-prime Bohr linear isometric isomorphism for ordinary Dirichlet polynomials**:
$\mathcal{H}_\infty^J((\log n)) \simeq_{\mathrm{li}} C_{\Delta_r(J)}(\mathbb{T}^r)$. -/
def ordinaryBohrTorusEquiv {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) :
    DirichletPolynomial.ordinarySubmodule J ≃ₗᵢ[ℂ]
      PaperLib.PontryaginDual.trigPolySubmodule
        (PontryaginDual.torusSpectrum (ordinaryDelta r J)) := by
  let inst := isAdaptedDirichletMap_ordinary_finitePrime hJ hr
  exact (ordinarySubmoduleEquivSubtype J).trans <|
    (bohrEquiv (fun n : J ↦ Real.log (n.val : ℝ)) (finitePrimeKroneckerMap r) Finset.univ).trans <|
      LinearIsometryEquiv.ofEq _ _ (congrArg PaperLib.PontryaginDual.trigPolySubmodule
        (adaptedSpectrum_ordinary_finitePrime hJ hr))

/-- `ordinaryBohrTorusEquiv` sends $\sum_{n \in J} a_n e_{\log n}$ to
$\sum_{n \in J} a_n z^{\alpha^{(r)}(n)}$ in $C_{\Delta_r(J)}(\mathbb{T}^r)$. -/
@[simp]
theorem ordinaryBohrTorusEquiv_apply_sum {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) (a : ℕ → ℂ) :
    ((ordinaryBohrTorusEquiv hJ hr
        ⟨∑ n ∈ J, a n • DirichletPolynomial.expChar (Real.log (n : ℝ)), by
          rw [DirichletPolynomial.ordinarySubmodule_def]
          exact DirichletPolynomial.sum_smul_expChar_mem_submodule _ J a⟩ :
        PaperLib.PontryaginDual.trigPolySubmodule
          (PontryaginDual.torusSpectrum (ordinaryDelta r J))) :
        C(Fin r → Circle, ℂ)) =
      ∑ n ∈ J, a n • PontryaginDual.toContinuousMap (PaperLib.PontryaginDual.piChar
        (fun j : Fin r ↦ PontryaginDual.zpowHom (ordinaryPrimeExpTrunc r n j))) := by
  let inst := isAdaptedDirichletMap_ordinary_finitePrime hJ hr
  have hsum : (⟨∑ n ∈ J, a n • DirichletPolynomial.expChar (Real.log (n : ℝ)), by
      rw [DirichletPolynomial.ordinarySubmodule_def]
      exact DirichletPolynomial.sum_smul_expChar_mem_submodule _ J a⟩ :
      DirichletPolynomial.ordinarySubmodule J) =
    (ordinarySubmoduleEquivSubtype J).symm
      ⟨∑ n : J, a n.val • DirichletPolynomial.expChar (Real.log (n.val : ℝ)),
        DirichletPolynomial.sum_smul_expChar_mem_submodule _ Finset.univ (fun n : J ↦ a n.val)⟩ :=
    Subtype.ext
      (Finset.sum_attach J fun n ↦ a n • DirichletPolynomial.expChar (Real.log (n : ℝ))).symm
  rw [hsum, ordinaryBohrTorusEquiv]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.coe_ofEq_apply]
  rw [bohrEquiv_apply_sum]; simp_rw [adaptedChar_ordinary_finitePrime hJ hr]
  exact Finset.sum_attach J fun n ↦ a n • PontryaginDual.toContinuousMap
    (PaperLib.PontryaginDual.piChar
      (fun j : Fin r ↦ PontryaginDual.zpowHom (ordinaryPrimeExpTrunc r n j)))

/-- Fourier coefficient preservation under `ordinaryBohrTorusEquiv`. -/
theorem fourierCoeff_ordinaryBohrTorusEquiv_sum {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) (a : ℕ → ℂ)
    {n : ℕ} (hn : n ∈ J) :
    PontryaginDual.fourierCoeff
        ((ordinaryBohrTorusEquiv hJ hr
          ⟨∑ m ∈ J, a m • DirichletPolynomial.expChar (Real.log (m : ℝ)), by
            rw [DirichletPolynomial.ordinarySubmodule_def]
            exact DirichletPolynomial.sum_smul_expChar_mem_submodule _ J a⟩ :
          PaperLib.PontryaginDual.trigPolySubmodule
            (PontryaginDual.torusSpectrum (ordinaryDelta r J))) :
          C(Fin r → Circle, ℂ))
        (PaperLib.PontryaginDual.piChar
          (fun j : Fin r ↦ PontryaginDual.zpowHom (ordinaryPrimeExpTrunc r n j))) = a n := by
  rw [ordinaryBohrTorusEquiv_apply_sum]
  exact fourierCoeff_sum_smul_of_injOn (fun _ hm₁ _ hm₂ h ↦
    injOn_ordinaryPrimeExpTrunc hJ hr hm₁ hm₂ (PontryaginDual.piChar_zpowHom_injective h)) a hn

/-- **Finite-prime torus Haar formula for the projection constant of ordinary Dirichlet
polynomials**: $\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J((\log n))) =
\int_{\mathbb{T}^r} \|\sum_{\alpha \in \Delta_r(J)} z^\alpha\|\,d\mu_{\mathbb{T}^r}(z)$. -/
theorem projectionConstant_ordinarySubmodule_eq_torus_integral {r : ℕ} {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n k = 0) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.ordinarySubmodule J) =
      ENNReal.ofReal
        (∫ z : Fin r → Circle, ‖∑ α ∈ ordinaryDelta r J, ∏ j : Fin r, (z j : ℂ) ^ (α j)‖
          ∂TauCeti.haarProb (Fin r → Circle)) := by
  rw [(ordinaryBohrTorusEquiv hJ hr).projectionConstant_eq,
    PontryaginDual.projectionConstant_trigPolySubmodule_torusSpectrum]

/-- **Countable-torus Haar formula for the projection constant of ordinary Dirichlet polynomials**:
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^J((\log n))) = \int_{\mathbb{T}^{\mathbb{N}}}
\|\sum_{n \in J} z^{\alpha(n)}\|\,d\mu_{\mathbb{T}^{\mathbb{N}}}(z)$. -/
theorem projectionConstant_ordinarySubmodule_eq_countTorus_integral {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 1 ≤ n) :
    NormedSpace.projectionConstant ℂ (DirichletPolynomial.ordinarySubmodule J) =
      ENNReal.ofReal (∫ z : ℕ → Circle,
        ‖∑ n ∈ J, (PontryaginDual.piCircleMonomial (primeExpVec n) z : ℂ)‖
        ∂TauCeti.haarProb (ℕ → Circle)) := by
  classical
  let emb : J ↪ {n : ℕ // 1 ≤ n} :=
    ⟨fun x ↦ ⟨x.val, hJ x.val x.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {n : ℕ // 1 ≤ n} → ℕ) h)⟩
  let Jpos : Finset {n : ℕ // 1 ≤ n} := J.attach.map emb
  have hsub : DirichletPolynomial.ordinarySubmodule J =
      DirichletPolynomial.submodule (fun n : {n : ℕ // 1 ≤ n} ↦ Real.log (n.val : ℝ)) Jpos := by
    rw [DirichletPolynomial.ordinarySubmodule_def, DirichletPolynomial.submodule_def,
      DirichletPolynomial.submodule_def]; congr 1; ext f
    simp only [Jpos, emb, Set.mem_image, Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
      true_and, Subtype.exists]
    exact ⟨fun ⟨n, hn, hf⟩ ↦ ⟨n, hJ n hn, ⟨n, hn, rfl⟩, hf⟩,
      fun ⟨_, _, ⟨m, hm, heq⟩, hf⟩ ↦ ⟨m, hm, by rcases congrArg Subtype.val heq with rfl; exact hf⟩⟩
  rw [hsub, projectionConstant_submodule_eq_integral_of_injective ordinaryKroneckerMap
    injective_log_posNat Jpos]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only; congr 1
  simp only [Jpos, emb, Finset.sum_map, adaptedChar_subtype_ordinaryKroneckerMap]
  exact Finset.sum_attach J fun n ↦ (PontryaginDual.piCircleMonomial (primeExpVec n) z : ℂ)

/-- **Finite-prime Sidon-constant identity for ordinary Dirichlet polynomials**:
$\chi_{\mathrm{mon}}(\mathcal{H}_\infty^J((\log n))) = \mathrm{Sid}(\Delta_r(J))$. -/
theorem monomialBasisConstant_ordinary_eq_torus_sidonConstant {r : ℕ}
    {J : Finset {n : ℕ // 1 ≤ n}} (hr : ∀ n ∈ J, ∀ k ≥ r, primeExpVec n.val k = 0) :
    DirichletPolynomial.monomialBasisConstant injective_log_posNat J =
      PontryaginDual.sidonConstant
        (PontryaginDual.torusSpectrum (ordinaryDelta r (J.image Subtype.val))) := by
  classical
  let Jnat : Finset ℕ := J.image Subtype.val
  have hJnat : ∀ n ∈ Jnat, 1 ≤ n := fun _ hn ↦
    let ⟨m, _, h⟩ := Finset.mem_image.mp hn; h ▸ m.property
  have hrnat : ∀ n ∈ Jnat, ∀ k ≥ r, primeExpVec n k = 0 := fun _ hn ↦
    let ⟨m, hm, h⟩ := Finset.mem_image.mp hn; h ▸ hr m hm
  let inst := isAdaptedDirichletMap_ordinary_finitePrime hJnat hrnat
  let hlogJ : Function.Injective (fun n : Jnat ↦ Real.log (n.val : ℝ)) := fun a b h ↦
    Subtype.ext
      (DirichletPolynomial.injOn_log_Ici_one (hJnat a.val a.property) (hJnat b.val b.property) h)
  have hre : ∀ {M : Type} [AddCommMonoid M] (g : {n : ℕ // 1 ≤ n} → M),
      ∑ n ∈ J, g n = ∑ m : Jnat, g ⟨m.val, hJnat m.val m.property⟩ := fun g ↦
    Finset.sum_bij (fun n hn ↦ (⟨n.val, Finset.mem_image_of_mem Subtype.val hn⟩ : Jnat))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Jnat → ℕ) h))
      (fun m _ ↦ let ⟨k, hk, hkm⟩ := Finset.mem_image.mp m.property; ⟨k, hk, Subtype.ext hkm⟩)
      (fun _ _ ↦ rfl)
  have hmon_eq : DirichletPolynomial.monomialBasisConstant injective_log_posNat J =
      DirichletPolynomial.monomialBasisConstant hlogJ Finset.univ := by
    refine le_antisymm ?_ ?_
    · rw [DirichletPolynomial.monomialBasisConstant_le_iff injective_log_posNat
        (DirichletPolynomial.monomialBasisConstant_nonneg hlogJ Finset.univ)]
      intro a; rw [hre (fun n ↦ ‖a n‖),
        hre (fun n ↦ a n • DirichletPolynomial.expChar (Real.log (n.val : ℝ)))]
      exact DirichletPolynomial.sum_norm_le_monomialBasisConstant_mul_norm hlogJ Finset.univ
        (fun m ↦ a ⟨m.val, hJnat m.val m.property⟩)
    · rw [DirichletPolynomial.monomialBasisConstant_le_iff hlogJ
        (DirichletPolynomial.monomialBasisConstant_nonneg injective_log_posNat J)]
      intro b
      let a : {n : ℕ // 1 ≤ n} → ℂ := fun n ↦ if hn : n.val ∈ Jnat then b ⟨n.val, hn⟩ else 0
      have h1 : ∑ m : Jnat, ‖b m‖ = ∑ n ∈ J, ‖a n‖ := by
        rw [hre (fun n ↦ ‖a n‖)]; exact Finset.sum_congr rfl fun m _ ↦ by simp [a, m.property]
      have h2 : ∑ m : Jnat, b m • DirichletPolynomial.expChar (Real.log (m.val : ℝ)) =
          ∑ n ∈ J, a n • DirichletPolynomial.expChar (Real.log (n.val : ℝ)) := by
        rw [hre (fun n ↦ a n • DirichletPolynomial.expChar (Real.log (n.val : ℝ)))]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [a, m.property]
      rw [h1, h2]
      exact DirichletPolynomial.sum_norm_le_monomialBasisConstant_mul_norm injective_log_posNat J a
  rw [hmon_eq, monomialBasisConstant_eq_sidonConstant (finitePrimeKroneckerMap r) hlogJ Finset.univ,
    adaptedSpectrum_ordinary_finitePrime hJnat hrnat]

/-- **Countable-torus Sidon-constant identity for ordinary Dirichlet polynomials**. -/
theorem monomialBasisConstant_ordinary_eq_countTorus_sidonConstant
    (J : Finset {n : ℕ // 1 ≤ n}) [DecidableEq (PontryaginDual (ℕ → Circle))] :
    DirichletPolynomial.monomialBasisConstant injective_log_posNat J =
      PontryaginDual.sidonConstant
        ((J.image Subtype.val).image fun n ↦ PontryaginDual.piCircleMonomial (primeExpVec n)) := by
  rw [monomialBasisConstant_eq_sidonConstant ordinaryKroneckerMap injective_log_posNat J,
    adaptedSpectrum_def, Finset.image_image]
  congr 1; ext χ
  simp only [Finset.mem_image, Function.comp_apply, adaptedChar_subtype_ordinaryKroneckerMap]

end OrdinaryDirichlet

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Exact analytic Lebesgue constant evaluation on integer frequencies**:
$\lambda_{\mathbb{C}}(\mathcal{H}_\infty^{\le m}((n)_{n \in \mathbb{N}})) = L_m^+$. -/
theorem projectionConstant_leSubmodule_nat_eq_analyticLebesgueConst (m : ℕ) :
    NormedSpace.projectionConstant ℂ
        (DirichletPolynomial.leSubmodule (fun n : ℕ ↦ (n : ℝ)) (m : ℝ)) =
      ENNReal.ofReal (Circle.analyticLebesgueConst m) := by
  classical
  have hcut : DirichletPolynomial.natCutoffFinset (m : ℝ) = Finset.range (m + 1) := by
    rw [DirichletPolynomial.natCutoffFinset_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Nat.cast_nonneg m)), Nat.floor_natCast]
  rw [DirichletPolynomial.leSubmodule_def, hcut,
    projectionConstant_submodule_eq_trigPolySubmodule _ circleDirichletMap]
  have hspec : adaptedSpectrum (fun n : ℕ ↦ (n : ℝ)) circleDirichletMap (Finset.range (m + 1)) =
      PontryaginDual.circleSpectrum
        ((Finset.range (m + 1)).map ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat.inj h⟩) := by
    ext χ; rw [mem_adaptedSpectrum_iff, PontryaginDual.mem_circleSpectrum_iff]
    simp only [Finset.mem_map, adaptedChar_nat_circleDirichletMap]
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨(n : ℤ), ⟨n, hn, rfl⟩, h⟩,
      fun ⟨_, ⟨n, hn, rfl⟩, h⟩ ↦ ⟨n, hn, h⟩⟩
  rw [hspec, PontryaginDual.projectionConstant_analyticCircle]

private lemma integral_norm_one_add_coe_circle :
    ∫ z : Circle, ‖(1 : ℂ) + (z : ℂ)‖ ∂TauCeti.haarProb Circle = 4 / Real.pi := by
  rw [Circle.integral_haarProb_eq_neg_pi_pi, smul_eq_mul]
  have hpt : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      ‖(1 : ℂ) + (Circle.exp θ : ℂ)‖ = 2 * Real.cos (θ / 2) := fun θ hθ ↦ by
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hfactor : (1 : ℂ) + (Circle.exp θ : ℂ) =
        (Circle.exp (θ / 2) : ℂ) * ((2 * Real.cos (θ / 2) : ℝ) : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_cos, Complex.cos]
      have harg : (θ : ℂ) * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I +
          ((θ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hexp0 : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [harg, Complex.exp_add, neg_mul]
      calc (1 : ℂ) + Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
          = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I)) +
            Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by rw [hexp0]
        _ = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
              (2 * ((Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) +
                Complex.exp (-(((θ / 2 : ℝ) : ℂ) * Complex.I))) / 2)) := by ring
    rw [hfactor, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg zero_le_two hcos_nn)]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (a := -Real.pi) (b := Real.pi) Real.cos
    (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [smul_eq_mul, integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two] at hsub
  rw [hsub]; field_simp [Real.pi_ne_zero]; ring

/-- Concrete `[Nontrivial]` witness for ordinary Dirichlet polynomials on `{1, 2}`:
`ordinarySubmodule {1, 2}` is nontrivial, has exact projection constant $4 / \pi > 1$, and has
unconditional monomial basis constant $1$. -/
theorem ordinarySubmodule_one_two_witness :
    let J : Finset ℕ := {1, 2}
    let Jpos : Finset {n : ℕ // 1 ≤ n} := {⟨1, le_rfl⟩, ⟨2, by omega⟩}
    Nontrivial (DirichletPolynomial.ordinarySubmodule J) ∧
      NormedSpace.projectionConstant ℂ (DirichletPolynomial.ordinarySubmodule J) =
        ENNReal.ofReal (4 / Real.pi) ∧
      1 < NormedSpace.projectionConstant ℂ (DirichletPolynomial.ordinarySubmodule J) ∧
      DirichletPolynomial.monomialBasisConstant injective_log_posNat Jpos = 1 := by
  intro J Jpos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hJ1 : ∀ n ∈ J, 1 ≤ n := fun n hn ↦ by
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hn; omega
  have hr1 : ∀ n ∈ J, ∀ k ≥ 1, primeExpVec n k = 0 := fun n hn k hk ↦ by
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl
    · simp [primeExpVec_one]
    · rw [primeExpVec_apply, Nat.cast_eq_zero, Nat.Prime.factorization Nat.prime_two]
      exact Finsupp.single_eq_of_ne fun heq ↦ (Nat.ne_of_gt hk)
        (Nat.nth_injective Nat.infinite_setOfPred_prime (heq.trans Nat.nth_prime_zero_eq_two.symm))
  have hnt : Nontrivial (DirichletPolynomial.ordinarySubmodule J) := by
    rw [DirichletPolynomial.ordinarySubmodule_def, DirichletPolynomial.nontrivial_submodule_iff]
    exact ⟨1, by simp [J]⟩
  have hdelta : ordinaryDelta 1 J = {fun _ : Fin 1 ↦ (0 : ℤ), fun _ : Fin 1 ↦ (1 : ℤ)} := by
    rw [ordinaryDelta_def]
    have h1 : ordinaryPrimeExpTrunc 1 1 = fun _ ↦ (0 : ℤ) := by ext j; simp
    have h2 : ordinaryPrimeExpTrunc 1 2 = fun _ ↦ (1 : ℤ) := by
      ext j; rw [Fin.eq_zero j, ordinaryPrimeExpTrunc_apply, primeExpVec_apply, Fin.val_zero,
        Nat.nth_prime_zero_eq_two, Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same]
      rfl
    simp [J, h1, h2]
  have hne01 : (fun _ : Fin 1 ↦ (0 : ℤ)) ≠ (fun _ : Fin 1 ↦ (1 : ℤ)) := fun h ↦
    zero_ne_one (congrFun h 0)
  have hproj : NormedSpace.projectionConstant ℂ (DirichletPolynomial.ordinarySubmodule J) =
      ENNReal.ofReal (4 / Real.pi) := by
    rw [projectionConstant_ordinarySubmodule_eq_torus_integral hJ1 hr1, hdelta]; congr 1
    let e : (Fin 1 → Circle) ≃ₜ* Circle :=
      { toMulEquiv :=
          { toFun := fun z ↦ z 0, invFun := fun w _ ↦ w
            left_inv := fun z ↦ funext fun i ↦ by rw [Fin.eq_zero i]
            right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
        continuous_toFun := continuous_apply 0
        continuous_invFun := continuous_pi fun _ ↦ continuous_id }
    have hmp : MeasurePreserving e (TauCeti.haarProb (Fin 1 → Circle)) (TauCeti.haarProb Circle) :=
      MonoidHom.measurePreserving (f := e.toMulEquiv.toMonoidHom) e.continuous e.surjective
        (by rw [MeasureTheory.measure_univ, MeasureTheory.measure_univ])
    rw [← integral_norm_one_add_coe_circle,
      ← hmp.integral_comp e.toHomeomorph.measurableEmbedding (fun w : Circle ↦ ‖(1 : ℂ) + (w : ℂ)‖)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    change ‖∑ α ∈ ({fun _ : Fin 1 ↦ (0 : ℤ), fun _ : Fin 1 ↦ (1 : ℤ)} : Finset (Fin 1 → ℤ)),
      ∏ j : Fin 1, (z j : ℂ) ^ (α j)‖ = ‖(1 : ℂ) + (z 0 : ℂ)‖
    rw [Finset.sum_pair hne01, Fin.prod_univ_one, Fin.prod_univ_one, zpow_zero, zpow_one]
  have hgt1 : 1 < NormedSpace.projectionConstant ℂ (DirichletPolynomial.ordinarySubmodule J) := by
    rw [hproj, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr
      ((one_lt_div Real.pi_pos).mpr (by linarith [Real.pi_lt_d2]))
  have hmon : DirichletPolynomial.monomialBasisConstant injective_log_posNat Jpos = 1 := by
    refine le_antisymm ?_ (DirichletPolynomial.one_le_monomialBasisConstant_of_nonempty
      injective_log_posNat ⟨⟨1, le_rfl⟩, Finset.mem_insert_self _ _⟩)
    rw [DirichletPolynomial.monomialBasisConstant_le_iff injective_log_posNat zero_le_one]
    intro a; rw [one_mul]
    have hne12 : (⟨1, le_rfl⟩ : {n : ℕ // 1 ≤ n}) ≠ ⟨2, by omega⟩ := fun h ↦ by cases h
    rw [show ∑ j ∈ Jpos, ‖a j‖ = ‖a ⟨1, le_rfl⟩‖ + ‖a ⟨2, by omega⟩‖ from Finset.sum_pair hne12,
      show ∑ j ∈ Jpos, a j • DirichletPolynomial.expChar (Real.log (j.val : ℝ)) =
        a ⟨1, le_rfl⟩ • DirichletPolynomial.expChar (Real.log ((1 : ℕ) : ℝ)) +
          a ⟨2, by omega⟩ • DirichletPolynomial.expChar (Real.log ((2 : ℕ) : ℝ)) from
        Finset.sum_pair hne12]
    set c1 := a ⟨1, le_rfl⟩; set c2 := a ⟨2, by omega⟩
    let D : ℝ →ᵇ ℂ := c1 • DirichletPolynomial.expChar (Real.log ((1 : ℕ) : ℝ)) +
      c2 • DirichletPolynomial.expChar (Real.log ((2 : ℕ) : ℝ))
    by_cases hc2 : c2 = 0
    · rw [hc2]; simp only [norm_zero, add_zero, zero_smul, Nat.cast_one, Real.log_one,
        DirichletPolynomial.expChar_zero, norm_smul, norm_one, mul_one, le_rfl]
    · by_cases hc1 : c1 = 0
      · rw [hc1]; simp only [norm_zero, zero_add, zero_smul, norm_smul,
          DirichletPolynomial.norm_expChar, mul_one, le_rfl]
      · let θ : ℝ := Complex.arg (c2 / c1); let t0 : ℝ := θ / Real.log 2
        have ht0 : Complex.exp (-((Real.log 2 : ℂ) * (t0 : ℂ) * Complex.I)) =
            Complex.exp (-(θ : ℂ) * Complex.I) := by
          congr 1; have h1 : (Real.log 2 : ℂ) * (t0 : ℂ) = (θ : ℂ) := by
            dsimp [t0]; push_cast; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hlog2.ne')]
          rw [h1, neg_mul]
        have hphase : c2 * Complex.exp (-(θ : ℂ) * Complex.I) = ((‖c2‖ / ‖c1‖ : ℝ) : ℂ) * c1 := by
          have hmul := congrArg (fun z : ℂ ↦ z * Complex.exp (-(θ : ℂ) * Complex.I))
            (Complex.norm_mul_exp_arg_mul_I (c2 / c1))
          dsimp only [θ] at hmul ⊢
          rw [mul_assoc, ← Complex.exp_add, show (Complex.arg (c2 / c1) : ℂ) * Complex.I +
            -(Complex.arg (c2 / c1) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one,
            norm_div] at hmul
          calc c2 * Complex.exp (-(Complex.arg (c2 / c1) : ℂ) * Complex.I)
              = (c2 / c1 * Complex.exp (-(Complex.arg (c2 / c1) : ℂ) * Complex.I)) * c1 := by
                  field_simp [hc1]
            _ = ((‖c2‖ / ‖c1‖ : ℝ) : ℂ) * c1 := by rw [← hmul]
        have hDt0 : D t0 = ((1 + ‖c2‖ / ‖c1‖ : ℝ) : ℂ) * c1 := by
          dsimp only [D]
          rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
            Pi.smul_apply, Nat.cast_one, Nat.cast_ofNat, Real.log_one,
            DirichletPolynomial.expChar_zero, FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one,
            DirichletPolynomial.expChar_apply, smul_eq_mul, ht0, hphase]
          push_cast; ring
        have hnorm_t0 : ‖D t0‖ = ‖c1‖ + ‖c2‖ := by
          rw [hDt0, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖c2‖ / ‖c1‖)]
          field_simp [norm_ne_zero_iff.mpr hc1]
        exact hnorm_t0 ▸ D.norm_coe_le_norm t0
  exact ⟨hnt, hproj, hgt1, hmon⟩

end Witnesses

end DirichletGroup

end
