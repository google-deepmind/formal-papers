module

public import PaperLib.Combinatorics.BohrRank.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Haar

import PaperLib.RepresentationTheory.Compact.BochnerGodement.Pontryagin
import TauCeti.RepresentationTheory.Compact.Character.Basis

/-!
# Haar Probability, Fourier Series, and Convolution on Compact Abelian Groups

For a compact Borel additive abelian group `K`, this module constructs the normalized Haar
probability measure `TopologicalAddGroup.addHaarProb K`, bridges it to
`TauCeti.haarProb (Multiplicative K)`, and develops character Fourier series, large-spectrum
bounds, and compact convolution for complex- and real-valued functions on `K`.

## Main declarations

- `TopologicalAddGroup.addHaarProb`, `TopologicalAddGroup.eq_addHaarProb_of_isAddLeftInvariant`,
  `TopologicalAddGroup.map_addHaarProb_eq`: Haar probability, uniqueness, and quotient pushforward.
- `TopologicalAddGroup.haarCharacterBasis`, `TopologicalAddGroup.haarFourierCoeff`,
  `TopologicalAddGroup.hasSum_star_haarFourierCoeff_mul`, `TopologicalAddGroup.largeSpectrumFinset`,
  `TopologicalAddGroup.card_largeSpectrumFinset_le_natFloor`: character `HilbertBasis`,
  Parseval–Plancherel identities, and `θ`-large spectrum bounds.
- `TopologicalAddGroup.haarConv`, `TopologicalAddGroup.haarRealConv`,
  `TopologicalAddGroup.hasSum_haarConv`, `TopologicalAddGroup.continuous_haarConv`,
  `TopologicalAddGroup.haarConv_assoc`, `TopologicalAddGroup.mem_add_of_haarRealConv_ne_zero`,
  `TopologicalAddGroup.haarRealConv_threefold_eq_integral_prod`: compact convolution, Fourier
  series, continuity, associativity, Fubini formula, and sumset support inclusions.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexConjugate ENNReal InnerProductSpace Pointwise Topology

namespace TopologicalAddGroup

/-! ### 1. Normalized additive Haar probability measure -/

section AddHaarProb

variable (K : Type*) [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Normalized additive Haar probability measure on a compact Borel additive abelian group `K`. -/
def addHaarProb : Measure K := ((Measure.addHaar : Measure K) univ)⁻¹ • Measure.addHaar

/-- Definitional unfolding of `TopologicalAddGroup.addHaarProb`. -/
theorem addHaarProb_def :
    addHaarProb K = ((Measure.addHaar : Measure K) univ)⁻¹ • Measure.addHaar := by
  rw [addHaarProb]

instance isProbabilityMeasure_addHaarProb : IsProbabilityMeasure (addHaarProb K) := by
  rw [addHaarProb_def]; infer_instance

instance isAddHaarMeasure_addHaarProb : (addHaarProb K).IsAddHaarMeasure := by
  rw [addHaarProb_def]; exact Measure.IsAddHaarMeasure.smul Measure.addHaar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr (NeZero.ne _))

instance isAddRightInvariant_addHaarProb : (addHaarProb K).IsAddRightInvariant :=
  Measure.isAddRightInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _

instance isNegInvariant_addHaarProb : (addHaarProb K).IsNegInvariant :=
  Measure.isNegInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _

instance regular_addHaarProb : (addHaarProb K).Regular := by
  rw [addHaarProb_def]; exact Measure.Regular.smul (ENNReal.inv_ne_top.mpr (NeZero.ne _))

attribute [local irreducible] addHaarProb

/-- `addHaarProb K` assigns strictly positive measure to every nonempty open subset of `K`. -/
theorem addHaarProb_pos_of_isOpen {U : Set K} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < addHaarProb K U := hU.measure_pos (addHaarProb K) hne

/-- Every Bohr set of positive radius has strictly positive `addHaarProb` measure. -/
theorem addHaarProb_bohrSet_pos (Λ : Finset (PontryaginDual (Multiplicative K))) {η : ℝ}
    (hη : 0 < η) : 0 < addHaarProb K (bohrSet Λ η) :=
  addHaarProb_pos_of_isOpen K (isOpen_bohrSet Λ η) ⟨0, zero_mem_bohrSet Λ hη⟩

/-- Every Bohr-`(k, η)` subset of `K` has strictly positive `addHaarProb` measure. -/
theorem IsBohrSetOfRank.addHaarProb_pos {k : ℕ} {η : ℝ} {B : Set K} (hB : IsBohrSetOfRank k η B) :
    0 < addHaarProb K B := addHaarProb_pos_of_isOpen K hB.isOpen ⟨0, hB.zero_mem⟩

/-- Any left-invariant Borel probability measure on `K` equals `addHaarProb K`. -/
theorem eq_addHaarProb_of_isAddLeftInvariant (μ : Measure K) [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant] : μ = addHaarProb K :=
  Measure.isAddLeftInvariant_eq_of_measure_univ_eq μ (addHaarProb K) (by simp)

/-- Uniqueness of additive Haar probability measure in pushforward form. -/
theorem eq_addHaarProb_of_map_add_left (μ : Measure K) [IsProbabilityMeasure μ]
    (hinv : ∀ x : K, Measure.map (x + ·) μ = μ) : μ = addHaarProb K := by
  have _ : μ.IsAddLeftInvariant := ⟨hinv⟩; exact eq_addHaarProb_of_isAddLeftInvariant K μ

/-- On `Multiplicative K`, `TauCeti.haarProb` coincides with `addHaarProb K`. -/
theorem haarProb_multiplicative_eq_addHaarProb :
    TauCeti.haarProb (Multiplicative K) = (addHaarProb K : Measure (Multiplicative K)) :=
  (Measure.isHaarMeasure_eq_of_isProbabilityMeasure (G := Multiplicative K) (addHaarProb K) _).symm

/-- `Multiplicative.ofAdd` is measure-preserving from `addHaarProb K` to `TauCeti.haarProb`. -/
theorem measurePreserving_ofAdd_addHaarProb :
    MeasurePreserving (Multiplicative.ofAdd : K → Multiplicative K)
      (addHaarProb K) (TauCeti.haarProb (Multiplicative K)) := by
  rw [haarProb_multiplicative_eq_addHaarProb]; exact MeasurePreserving.id _

/-- `Multiplicative.toAdd` is measure-preserving from `TauCeti.haarProb` to `addHaarProb K`. -/
theorem measurePreserving_toAdd_addHaarProb :
    MeasurePreserving (Multiplicative.toAdd : Multiplicative K → K)
      (TauCeti.haarProb (Multiplicative K)) (addHaarProb K) := by
  rw [haarProb_multiplicative_eq_addHaarProb]; exact MeasurePreserving.id _

/-- Subtraction from a fixed group element `y ↦ a - y` preserves `addHaarProb K`. -/
theorem measurePreserving_sub_left_addHaarProb (a : K) :
    MeasurePreserving (fun y : K ↦ a - y) (addHaarProb K) (addHaarProb K) := by
  rw [show (fun y : K ↦ a - y) = (a + ·) ∘ Neg.neg from funext (sub_eq_add_neg a)]
  exact (measurePreserving_add_left (addHaarProb K) a).comp (Measure.measurePreserving_neg _)

section IntegralInvariance

variable {K} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-translation invariance of the Bochner integral against `addHaarProb K`. -/
@[simp] theorem integral_addHaarProb_add_left (a : K) (f : K → E) :
    ∫ x, f (a + x) ∂(addHaarProb K) = ∫ x, f x ∂(addHaarProb K) := integral_add_left_eq_self f a

/-- Right-translation invariance of the Bochner integral against `addHaarProb K`. -/
@[simp] theorem integral_addHaarProb_add_right (a : K) (f : K → E) :
    ∫ x, f (x + a) ∂(addHaarProb K) = ∫ x, f x ∂(addHaarProb K) := integral_add_right_eq_self f a

/-- Negation invariance of the Bochner integral against `addHaarProb K`. -/
@[simp] theorem integral_addHaarProb_neg (f : K → E) :
    ∫ x, f (-x) ∂(addHaarProb K) = ∫ x, f x ∂(addHaarProb K) :=
  integral_neg_eq_self f (addHaarProb K)

/-- Left-subtraction invariance `x ↦ a - x` of the Bochner integral against `addHaarProb K`. -/
@[simp] theorem integral_addHaarProb_sub_left (a : K) (f : K → E) :
    ∫ x, f (a - x) ∂(addHaarProb K) = ∫ x, f x ∂(addHaarProb K) :=
  integral_sub_left_eq_self f (addHaarProb K) a

/-- Right-subtraction invariance `x ↦ x - a` of the Bochner integral against `addHaarProb K`. -/
@[simp] theorem integral_addHaarProb_sub_right (a : K) (f : K → E) :
    ∫ x, f (x - a) ∂(addHaarProb K) = ∫ x, f x ∂(addHaarProb K) := integral_sub_right_eq_self f a

end IntegralInvariance

section Pushforward

variable {K} {L : Type*} [AddCommGroup L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [CompactSpace L] [MeasurableSpace L] [BorelSpace L]

/-- Pushforward of `addHaarProb K` along a surjective continuous homomorphism `π : K →+ L`. -/
theorem map_addHaarProb_eq_of_continuous (π : K →+ L) (hπ : Continuous π)
    (hsurj : Function.Surjective π) : Measure.map π (addHaarProb K) = addHaarProb L := by
  have _ : (Measure.map π (addHaarProb K)).IsAddLeftInvariant :=
    isAddLeftInvariant_map π.toAddHom hπ.measurable hsurj
  exact eq_addHaarProb_of_isAddLeftInvariant L _

/-- Pushforward of `addHaarProb K` along a surjective bundled morphism `π : K →ₜ+ L`. -/
theorem map_addHaarProb_eq (π : K →ₜ+ L) (hsurj : Function.Surjective π) :
    Measure.map π (addHaarProb K) = addHaarProb L :=
  map_addHaarProb_eq_of_continuous π.toAddMonoidHom π.continuous hsurj

end Pushforward

end AddHaarProb

/-! ### 2. Character Hilbert basis, Fourier coefficients, Parseval, Plancherel, and spectrum -/

section FourierAndBasis

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K]

/-- A Pontryagin character `γ : PontryaginDual (Multiplicative K)` viewed in `C(K, ℂ)`. -/
def haarCharacterCMap (γ : PontryaginDual (Multiplicative K)) : C(K, ℂ) :=
  ⟨fun x ↦ (γ (Multiplicative.ofAdd x) : ℂ),
    continuous_subtypeVal.comp ((map_continuous γ).comp continuous_ofAdd)⟩

/-- Pointwise evaluation of `TopologicalAddGroup.haarCharacterCMap`. -/
@[simp, grind =] theorem haarCharacterCMap_apply (γ : PontryaginDual (Multiplicative K)) (x : K) :
    haarCharacterCMap γ x = (γ (Multiplicative.ofAdd x) : ℂ) := by rw [haarCharacterCMap]; rfl

variable [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The `γ`-th Fourier coefficient `∫ x, f x * star (γ x) ∂(addHaarProb K)` of `f : K → ℂ`. -/
def haarFourierCoeff (f : K → ℂ) (γ : PontryaginDual (Multiplicative K)) : ℂ :=
  ∫ x, f x * star (γ (Multiplicative.ofAdd x) : ℂ) ∂(addHaarProb K)

/-- Definitional unfolding of `TopologicalAddGroup.haarFourierCoeff`. -/
theorem haarFourierCoeff_def (f : K → ℂ) (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff f γ = ∫ x, f x * star (γ (Multiplicative.ofAdd x) : ℂ) ∂(addHaarProb K) := by
  rw [haarFourierCoeff]

/-- Almost-everywhere congruence for `haarFourierCoeff`. -/
theorem haarFourierCoeff_congr_ae {f g : K → ℂ} (hfg : f =ᵐ[addHaarProb K] g)
    (γ : PontryaginDual (Multiplicative K)) : haarFourierCoeff f γ = haarFourierCoeff g γ := by
  rw [haarFourierCoeff_def, haarFourierCoeff_def]
  exact integral_congr_ae (hfg.mono fun x hx ↦ by dsimp only; rw [hx])

/-- `L¹` bound `‖haarFourierCoeff f γ‖ ≤ ∫ x, ‖f x‖ ∂(addHaarProb K)` for every character `γ`. -/
theorem norm_haarFourierCoeff_le_integral_norm (f : K → ℂ)
    (γ : PontryaginDual (Multiplicative K)) :
    ‖haarFourierCoeff f γ‖ ≤ ∫ x, ‖f x‖ ∂(addHaarProb K) := by
  rw [haarFourierCoeff_def]; refine (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae <| Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_mul, norm_star, Circle.norm_coe, mul_one]

/-- The Fourier coefficients of the zero function vanish. -/
@[simp, grind =] theorem haarFourierCoeff_zero (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (0 : K → ℂ) γ = 0 := by simp [haarFourierCoeff_def]

/-- Linearity of `haarFourierCoeff` under scalar multiplication. -/
@[simp] theorem haarFourierCoeff_smul (c : ℂ) (f : K → ℂ)
    (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (c • f) γ = c * haarFourierCoeff f γ := by
  simp only [haarFourierCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

private lemma integrable_mul_star_char {f : K → ℂ} (hf : Integrable f (addHaarProb K))
    (γ : PontryaginDual (Multiplicative K)) :
    Integrable (fun x ↦ f x * star (γ (Multiplicative.ofAdd x) : ℂ)) (addHaarProb K) :=
  hf.norm.mono' (hf.aestronglyMeasurable.mul
    (continuous_star.comp (haarCharacterCMap γ).continuous).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_star, Circle.norm_coe, mul_one])

/-- Additivity of `haarFourierCoeff` on `addHaarProb K`-integrable functions. -/
theorem haarFourierCoeff_add {f g : K → ℂ} (hf : Integrable f (addHaarProb K))
    (hg : Integrable g (addHaarProb K)) (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (f + g) γ = haarFourierCoeff f γ + haarFourierCoeff g γ := by
  simp only [haarFourierCoeff_def, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_star_char hf γ) (integrable_mul_star_char hg γ)

/-- Fourier coefficient of a right-subtracted translate `x ↦ f (x - a)`. -/
theorem haarFourierCoeff_translate_sub (f : K → ℂ) (a : K)
    (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (fun x ↦ f (x - a)) γ =
      haarFourierCoeff f γ * star (γ (Multiplicative.ofAdd a) : ℂ) := by
  rw [haarFourierCoeff_def, haarFourierCoeff_def, ← integral_addHaarProb_add_right a]
  simp only [add_sub_cancel_right, ofAdd_add, map_mul, Circle.coe_mul, star_mul]
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Fourier coefficient of a left translate `x ↦ f (a + x)`. -/
theorem haarFourierCoeff_translate_add (f : K → ℂ) (a : K)
    (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (fun x ↦ f (a + x)) γ =
      haarFourierCoeff f γ * (γ (Multiplicative.ofAdd a) : ℂ) := by
  have heq : (fun x ↦ f (a + x)) = fun x ↦ f (x - (-a)) := by ext x; rw [sub_neg_eq_add, add_comm]
  rw [heq, haarFourierCoeff_translate_sub, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj,
    ← RCLike.star_def, star_star]

/-- Fourier coefficient of `x ↦ f (-x)`. -/
theorem haarFourierCoeff_neg (f : K → ℂ) (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (fun x ↦ f (-x)) γ = haarFourierCoeff f γ⁻¹ := by
  rw [haarFourierCoeff_def, haarFourierCoeff_def, ← integral_addHaarProb_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [neg_neg, ofAdd_neg, map_inv]; rfl

/-- Fourier coefficient of the pointwise conjugate `x ↦ star (f x)`. -/
theorem haarFourierCoeff_star (f : K → ℂ) (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (fun x ↦ star (f x)) γ = star (haarFourierCoeff f γ⁻¹) := by
  rw [haarFourierCoeff_def, haarFourierCoeff_def, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [show γ⁻¹ (Multiplicative.ofAdd x) = (γ (Multiplicative.ofAdd x))⁻¹ from rfl,
    Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star, RCLike.star_def, map_mul]

variable (K) in
private def classFunctionToAddLpEquiv :
    TauCeti.classFunctionLp ℂ ℂ 2 (TauCeti.haarProb (Multiplicative K)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (addHaarProb K) :=
  (LinearIsometryEquiv.ofTop _ _ (TauCeti.classFunctionLp_eq_top_of_commGroup ℂ)).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_ofAdd_addHaarProb K)
      (measurePreserving_toAdd_addHaarProb K) Filter.EventuallyEq.rfl)

variable (K) in
/-- **Orthonormal Hilbert basis of Pontryagin characters in `Lp ℂ 2 (addHaarProb K)`.** -/
def haarCharacterBasis :
    HilbertBasis (PontryaginDual (Multiplicative K)) ℂ (Lp ℂ 2 (addHaarProb K)) :=
  HilbertBasis.ofRepr ((classFunctionToAddLpEquiv K).symm.trans
    (TauCeti.characterBasis
      (TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual (G := Multiplicative K))).repr)

/-- Each vector `haarCharacterBasis K γ` is the `Lp` class of `haarCharacterCMap γ`. -/
theorem haarCharacterBasis_apply (γ : PontryaginDual (Multiplicative K)) :
    haarCharacterBasis K γ = ContinuousMap.toLp 2 (addHaarProb K) ℂ (haarCharacterCMap γ) := by
  let b₀ := TauCeti.characterBasis
    (TauCeti.isIrrepSkeleton_irrepModelOfPontryaginDual (G := Multiplicative K))
  have hb : haarCharacterBasis K γ = classFunctionToAddLpEquiv K (b₀ γ) := by
    classical rw [haarCharacterBasis, ← HilbertBasis.repr_symm_single, ← b₀.repr_symm_single]; rfl
  rw [hb, classFunctionToAddLpEquiv, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.ofTop_apply, TauCeti.coe_characterBasis, TauCeti.coe_characterFamily,
    ContRepresentation.characterLp_def, Lp.compMeasurePreservingₗᵢEquiv_apply]
  refine (Lp.compMeasurePreserving_toLp ℂ _ ⟨Multiplicative.ofAdd, continuous_ofAdd⟩
    (measurePreserving_ofAdd_addHaarProb K)).trans
    (congrArg (ContinuousMap.toLp 2 (addHaarProb K) ℂ) ?_)
  ext x; exact TauCeti.character_irrepModelOfPontryaginDual_apply γ (Multiplicative.ofAdd x)

/-- Almost-everywhere evaluation of `haarCharacterBasis K γ` as `haarCharacterCMap γ`. -/
theorem coeFn_haarCharacterBasis (γ : PontryaginDual (Multiplicative K)) :
    ⇑(haarCharacterBasis K γ) =ᵐ[addHaarProb K] ⇑(haarCharacterCMap γ) := by
  rw [haarCharacterBasis_apply]; exact ContinuousMap.coeFn_toLp (addHaarProb K) _

/-- For `f ∈ L²(addHaarProb K)`, `⟪haarCharacterBasis K γ, hf.toLp f⟫_ℂ = haarFourierCoeff f γ`. -/
theorem inner_haarCharacterBasis_toLp {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (γ : PontryaginDual (Multiplicative K)) :
    ⟪haarCharacterBasis K γ, hf.toLp f⟫_ℂ = haarFourierCoeff f γ := by
  rw [L2.inner_def, haarFourierCoeff_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_haarCharacterBasis γ, hf.coeFn_toLp] with x hγ hx
  rw [hγ, hx, haarCharacterCMap_apply, RCLike.inner_apply, RCLike.star_def]

private lemma inner_haarCharacterBasis_continuousMap_toLp (F : C(K, ℂ))
    (γ : PontryaginDual (Multiplicative K)) :
    ⟪haarCharacterBasis K γ, ContinuousMap.toLp 2 (addHaarProb K) ℂ F⟫_ℂ =
      haarFourierCoeff F γ := by
  have hmem : MemLp (F : K → ℂ) 2 (addHaarProb K) := ContinuousMap.memLp (addHaarProb K) ℂ F
  have hEq : ContinuousMap.toLp 2 (addHaarProb K) ℂ F = hmem.toLp F :=
    Lp.ext ((ContinuousMap.coeFn_toLp (addHaarProb K) F).trans hmem.coeFn_toLp.symm)
  rw [hEq, inner_haarCharacterBasis_toLp hmem γ]

/-- Diagonal character normalization `haarFourierCoeff (haarCharacterCMap γ) γ = 1`. -/
@[simp] theorem haarFourierCoeff_char_self (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (haarCharacterCMap γ) γ = 1 := by
  rw [← inner_haarCharacterBasis_continuousMap_toLp, ← haarCharacterBasis_apply γ,
    inner_self_eq_norm_sq_to_K, (haarCharacterBasis K).orthonormal.1 γ]; norm_num

/-- Off-diagonal character orthogonality `haarFourierCoeff (haarCharacterCMap χ) γ = 0`. -/
theorem haarFourierCoeff_char_of_ne {χ γ : PontryaginDual (Multiplicative K)} (hne : χ ≠ γ) :
    haarFourierCoeff (haarCharacterCMap χ) γ = 0 := by
  rw [← inner_haarCharacterBasis_continuousMap_toLp, ← haarCharacterBasis_apply χ]
  exact (haarCharacterBasis K).orthonormal.2 hne.symm

/-- **Polarized Parseval identity:** `∑ γ, star (f̂(γ)) * ĝ(γ) = ∫ x, star (f x) * g x`. -/
theorem hasSum_star_haarFourierCoeff_mul {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) :
    HasSum (fun γ : PontryaginDual (Multiplicative K) ↦
        star (haarFourierCoeff f γ) * haarFourierCoeff g γ)
      (∫ x, star (f x) * g x ∂(addHaarProb K)) := by
  have hparseval := (haarCharacterBasis K).hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  have hterm : (fun γ ↦ ⟪hf.toLp f, haarCharacterBasis K γ⟫_ℂ *
      ⟪haarCharacterBasis K γ, hg.toLp g⟫_ℂ) =
      fun γ ↦ star (haarFourierCoeff f γ) * haarFourierCoeff g γ := by
    ext γ; rw [← inner_conj_symm (hf.toLp f) (haarCharacterBasis K γ), RCLike.star_def,
      inner_haarCharacterBasis_toLp hf γ, inner_haarCharacterBasis_toLp hg γ]
  have hrhs : ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x, star (f x) * g x ∂(addHaarProb K) := by
    rw [L2.inner_def]; refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono ?_)
    rintro x ⟨hfx, hgx⟩; dsimp only; rw [hfx, hgx, RCLike.inner_apply, RCLike.star_def, mul_comm]
  rwa [hterm, hrhs] at hparseval

/-- Symmetric polarized Parseval identity `∑ γ, f̂(γ) * star (ĝ(γ)) = ∫ x, f x * star (g x)`. -/
theorem hasSum_haarFourierCoeff_mul_star {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) :
    HasSum (fun γ : PontryaginDual (Multiplicative K) ↦
        haarFourierCoeff f γ * star (haarFourierCoeff g γ))
      (∫ x, f x * star (g x) ∂(addHaarProb K)) := by
  have h := (hasSum_star_haarFourierCoeff_mul hf hg).star
  have hterm : (fun γ ↦ star (star (haarFourierCoeff f γ) * haarFourierCoeff g γ)) =
      fun γ ↦ haarFourierCoeff f γ * star (haarFourierCoeff g γ) := by ext γ; simp [mul_comm]
  have hrhs : star (∫ x, star (f x) * g x ∂(addHaarProb K)) =
      ∫ x, f x * star (g x) ∂(addHaarProb K) :=
    integral_conj.symm.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; simp))
  rwa [hterm, hrhs] at h

/-- `tsum` form of the polarized Parseval identity. -/
theorem tsum_star_haarFourierCoeff_mul {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) :
    (∑' γ : PontryaginDual (Multiplicative K),
        star (haarFourierCoeff f γ) * haarFourierCoeff g γ) =
      ∫ x, star (f x) * g x ∂(addHaarProb K) :=
  (hasSum_star_haarFourierCoeff_mul hf hg).tsum_eq

/-- **Plancherel identity** (`HasSum` form): `HasSum (fun γ ↦ ‖f̂(γ)‖ ^ 2) (∫ x, ‖f x‖ ^ 2)`. -/
theorem hasSum_norm_haarFourierCoeff_sq {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K)) :
    HasSum (fun γ : PontryaginDual (Multiplicative K) ↦ ‖haarFourierCoeff f γ‖ ^ 2)
      (∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K)) := by
  have hre := Complex.hasSum_re (hasSum_star_haarFourierCoeff_mul hf hf)
  have hterm : (fun γ ↦ (star (haarFourierCoeff f γ) * haarFourierCoeff f γ).re) =
      fun γ ↦ ‖haarFourierCoeff f γ‖ ^ 2 := by
    ext γ; rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : (∫ x, star (f x) * f x ∂(addHaarProb K)).re = ∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K) := by
    have heq : (fun x ↦ star (f x) * f x) = fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hint : (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂(addHaarProb K)) =
        ((∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K) : ℝ) : ℂ) := integral_ofReal
    rw [heq, hint, Complex.ofReal_re]
  rwa [hterm, hrhs] at hre

/-- Summability of squared Fourier coefficient norms for `f ∈ L²(addHaarProb K)`. -/
theorem summable_norm_haarFourierCoeff_sq {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K)) :
    Summable fun γ : PontryaginDual (Multiplicative K) ↦ ‖haarFourierCoeff f γ‖ ^ 2 :=
  (hasSum_norm_haarFourierCoeff_sq hf).summable

/-- **Plancherel identity** (`tsum` form): `∑' γ, ‖f̂(γ)‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K)`. -/
theorem tsum_norm_haarFourierCoeff_sq {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K)) :
    (∑' γ : PontryaginDual (Multiplicative K), ‖haarFourierCoeff f γ‖ ^ 2) =
      ∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K) :=
  (hasSum_norm_haarFourierCoeff_sq hf).tsum_eq

/-- Fourier uniqueness: continuous functions with equal Fourier coefficients coincide on `K`. -/
theorem eq_of_continuous_of_haarFourierCoeff_eq {f g : K → ℂ} (hf : Continuous f)
    (hg : Continuous g)
    (heq : ∀ γ : PontryaginDual (Multiplicative K), haarFourierCoeff f γ = haarFourierCoeff g γ) :
    f = g := by
  refine congrArg DFunLike.coe <| ContinuousMap.toLp_injective (p := 2) (addHaarProb K) (𝕜 := ℂ)
    (a₁ := ⟨f, hf⟩) (a₂ := ⟨g, hg⟩) <|
      (haarCharacterBasis K).repr.injective <| lp.ext <| funext fun γ ↦ ?_
  rw [(haarCharacterBasis K).repr_apply_apply, (haarCharacterBasis K).repr_apply_apply,
    inner_haarCharacterBasis_continuousMap_toLp ⟨f, hf⟩ γ,
    inner_haarCharacterBasis_continuousMap_toLp ⟨g, hg⟩ γ]
  exact heq γ

/-- **Finiteness of the `θ`-large spectrum** for `f ∈ L²(addHaarProb K)` and `0 < θ`. -/
theorem finite_largeSpectrum {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K)) {θ : ℝ} (hθ : 0 < θ) :
    {γ : PontryaginDual (Multiplicative K) | θ ≤ ‖haarFourierCoeff f γ‖}.Finite :=
  ((summable_norm_haarFourierCoeff_sq hf).tendsto_cofinite_zero.eventually
    (gt_mem_nhds (sq_pos_of_pos hθ))).subset fun _ hγ ↦ not_lt.mpr (pow_le_pow_left₀ hθ.le hγ 2)

/-- The `θ`-large spectrum `{γ | θ ≤ ‖haarFourierCoeff f γ‖}` packaged as a `Finset`. -/
def largeSpectrumFinset (f : K → ℂ) (hf : MemLp f 2 (addHaarProb K)) (θ : ℝ) (hθ : 0 < θ) :
    Finset (PontryaginDual (Multiplicative K)) := (finite_largeSpectrum hf hθ).toFinset

/-- Membership characterization for `TopologicalAddGroup.largeSpectrumFinset`. -/
@[simp, grind =] theorem mem_largeSpectrumFinset {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    {θ : ℝ} (hθ : 0 < θ) {γ : PontryaginDual (Multiplicative K)} :
    γ ∈ largeSpectrumFinset f hf θ hθ ↔ θ ≤ ‖haarFourierCoeff f γ‖ :=
  (finite_largeSpectrum hf hθ).mem_toFinset

/-- **`L²` energy bound on the `θ`-large spectrum.** -/
theorem mul_card_largeSpectrumFinset_le_integral_norm_sq {f : K → ℂ}
    (hf : MemLp f 2 (addHaarProb K)) {θ : ℝ} (hθ : 0 < θ) :
    θ ^ 2 * ((largeSpectrumFinset f hf θ hθ).card : ℝ) ≤ ∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K) := by
  calc θ ^ 2 * ((largeSpectrumFinset f hf θ hθ).card : ℝ)
      = ∑ _γ ∈ largeSpectrumFinset f hf θ hθ, θ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ γ ∈ largeSpectrumFinset f hf θ hθ, ‖haarFourierCoeff f γ‖ ^ 2 :=
        Finset.sum_le_sum fun _ h ↦ pow_le_pow_left₀ hθ.le ((mem_largeSpectrumFinset hf hθ).mp h) 2
    _ ≤ ∑' γ, ‖haarFourierCoeff f γ‖ ^ 2 :=
        (summable_norm_haarFourierCoeff_sq hf).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    _ = ∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K) := tsum_norm_haarFourierCoeff_sq hf

/-- **`L^∞`-bounded large spectrum cardinality bound:** `|Spec_θ(f)| ≤ ⌊1 / θ ^ 2⌋₊`. -/
theorem card_largeSpectrumFinset_le_natFloor {f : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    {θ : ℝ} (hθ : 0 < θ) (hbound : ∀ᵐ x ∂(addHaarProb K), ‖f x‖ ≤ 1) :
    (largeSpectrumFinset f hf θ hθ).card ≤ ⌊1 / θ ^ 2⌋₊ := by
  have hint_le : ∫ x, ‖f x‖ ^ 2 ∂(addHaarProb K) ≤ 1 :=
    (integral_mono_ae (hf.integrable_norm_pow (by norm_num)) (integrable_const (1 : ℝ))
      (hbound.mono fun x hx ↦ by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans (by simp)
  exact Nat.le_floor ((le_div_iff₀' (sq_pos_of_pos hθ)).mpr
    ((mul_card_largeSpectrumFinset_le_integral_norm_sq hf hθ).trans hint_le))

end FourierAndBasis

/-! ### 3. Compact convolution, Fourier series, continuity, associativity, and sumset support -/

section Convolution

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Complex convolution `(f ∗ g)(x) = ∫ y, f y * g (x - y) ∂(addHaarProb K)` on `K`. -/
def haarConv (f g : K → ℂ) (x : K) : ℂ := ∫ y, f y * g (x - y) ∂(addHaarProb K)

/-- Definitional unfolding of `TopologicalAddGroup.haarConv`. -/
theorem haarConv_def (f g : K → ℂ) (x : K) :
    haarConv f g x = ∫ y, f y * g (x - y) ∂(addHaarProb K) := by rw [haarConv]

/-- Real convolution `(f ∗ g)(x) = ∫ y, f y * g (x - y) ∂(addHaarProb K)` on `K`. -/
def haarRealConv (f g : K → ℝ) (x : K) : ℝ := ∫ y, f y * g (x - y) ∂(addHaarProb K)

/-- Definitional unfolding of `TopologicalAddGroup.haarRealConv`. -/
theorem haarRealConv_def (f g : K → ℝ) (x : K) :
    haarRealConv f g x = ∫ y, f y * g (x - y) ∂(addHaarProb K) := by rw [haarRealConv]

/-- Compatibility bridge between `haarRealConv` and `haarConv` along `ℝ → ℂ`. -/
@[simp] theorem ofReal_haarRealConv (f g : K → ℝ) (x : K) :
    (haarRealConv f g x : ℂ) = haarConv (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) x := by
  simp only [haarRealConv_def, haarConv_def, ← Complex.ofReal_mul]; exact integral_ofReal.symm

/-- Commutativity of `haarConv` on a compact abelian group. -/
theorem haarConv_comm (f g : K → ℂ) : haarConv f g = haarConv g f := by
  ext x; rw [haarConv_def, haarConv_def, ← integral_addHaarProb_sub_left x]
  refine integral_congr_ae <| Eventually.of_forall fun _ ↦ ?_
  dsimp only; rw [sub_sub_cancel, mul_comm]

/-- Commutativity of `haarRealConv` on a compact abelian group. -/
theorem haarRealConv_comm (f g : K → ℝ) : haarRealConv f g = haarRealConv g f := by
  ext x; rw [haarRealConv_def, haarRealConv_def, ← integral_addHaarProb_sub_left x]
  refine integral_congr_ae <| Eventually.of_forall fun _ ↦ ?_
  dsimp only; rw [sub_sub_cancel, mul_comm]

/-- Nonnegativity of `haarRealConv` for almost-everywhere nonnegative operands. -/
theorem haarRealConv_nonneg {f g : K → ℝ} (hf : 0 ≤ᵐ[addHaarProb K] f)
    (hg : 0 ≤ᵐ[addHaarProb K] g) (x : K) : 0 ≤ haarRealConv f g x := by
  rw [haarRealConv_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [hf, (measurePreserving_sub_left_addHaarProb K x).quasiMeasurePreserving.ae
    (p := fun z ↦ 0 ≤ g z) hg] with y hfy hgy
  exact mul_nonneg hfy hgy

/-- **Sumset support of two-fold convolution:** `haarRealConv f g x ≠ 0 → x ∈ A + B`. -/
theorem mem_add_of_haarRealConv_ne_zero {A B : Set K} {f g : K → ℝ}
    (hf : ∀ y ∉ A, f y = 0) (hg : ∀ z ∉ B, g z = 0) {x : K}
    (hne : haarRealConv f g x ≠ 0) : x ∈ A + B := by
  by_contra hx; apply hne; rw [haarRealConv_def]
  rw [show (fun y ↦ f y * g (x - y)) = 0 by
    ext y; by_cases hy : y ∈ A
    · rw [hg (x - y) fun hB ↦ hx ⟨y, hy, x - y, hB, add_sub_cancel y x⟩, mul_zero, Pi.zero_apply]
    · rw [hf y hy, zero_mul, Pi.zero_apply], Pi.zero_def, integral_zero]

/-- **Sumset support of three-fold convolution:** `haarRealConv (haarRealConv f₁ f₂) f₃ x ≠ 0 →
x ∈ A + B + C`. -/
theorem mem_add3_of_haarRealConv3_ne_zero {A B C : Set K} {f₁ f₂ f₃ : K → ℝ}
    (hf₁ : ∀ x ∉ A, f₁ x = 0) (hf₂ : ∀ y ∉ B, f₂ y = 0) (hf₃ : ∀ z ∉ C, f₃ z = 0) {x : K}
    (hne : haarRealConv (haarRealConv f₁ f₂) f₃ x ≠ 0) : x ∈ A + B + C :=
  mem_add_of_haarRealConv_ne_zero
    (fun _ hu ↦ Classical.not_not.mp fun hc ↦ hu (mem_add_of_haarRealConv_ne_zero hf₁ hf₂ hc))
    hf₃ hne

/-- Absolute `ℓ¹` summability of `γ ↦ ‖f̂(γ)‖ * ‖ĝ(γ)‖` for `f, g ∈ L²(addHaarProb K)`. -/
theorem summable_norm_haarFourierCoeff_mul {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) :
    Summable fun γ : PontryaginDual (Multiplicative K) ↦
      ‖haarFourierCoeff f γ‖ * ‖haarFourierCoeff g γ‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun γ ↦ by linarith [two_mul_le_add_sq ‖haarFourierCoeff f γ‖ ‖haarFourierCoeff g γ‖])
    (((summable_norm_haarFourierCoeff_sq hf).add
      (summable_norm_haarFourierCoeff_sq hg)).div_const 2)

/-- **Pointwise Fourier series expansion of `L²` convolution.** -/
theorem hasSum_haarConv {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) (x : K) :
    HasSum (fun γ : PontryaginDual (Multiplicative K) ↦
        haarFourierCoeff f γ * haarFourierCoeff g γ * (γ (Multiplicative.ofAdd x) : ℂ))
      (haarConv f g x) := by
  have hF : MemLp (fun y ↦ star (f y)) 2 (addHaarProb K) :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf
  have hG : MemLp (fun y ↦ g (x - y)) 2 (addHaarProb K) :=
    hg.comp_measurePreserving (measurePreserving_sub_left_addHaarProb K x)
  have hp := (Equiv.inv (PontryaginDual (Multiplicative K))).hasSum_iff.mpr
    (hasSum_star_haarFourierCoeff_mul hF hG)
  have hrhs : (∫ y, star (star (f y)) * g (x - y) ∂(addHaarProb K)) = haarConv f g x := by
    simp only [star_star, haarConv_def]
  have hG_coeff : ∀ γ : PontryaginDual (Multiplicative K),
      haarFourierCoeff (fun y ↦ g (x - y)) γ⁻¹ =
        haarFourierCoeff g γ * (γ (Multiplicative.ofAdd x) : ℂ) := fun γ ↦ by
    have h1 : haarFourierCoeff (fun y ↦ g (x - y)) γ⁻¹ =
        haarFourierCoeff (fun z ↦ g (z - (-x))) γ := by
      rw [← haarFourierCoeff_neg]
      exact haarFourierCoeff_congr_ae (Eventually.of_forall fun z ↦ congrArg g (by abel)) γ
    rw [h1, haarFourierCoeff_translate_sub, ofAdd_neg, map_inv, Circle.coe_inv_eq_conj,
      ← RCLike.star_def, star_star]
  have hterm : ((fun γ ↦ star (haarFourierCoeff (fun y ↦ star (f y)) γ) *
      haarFourierCoeff (fun y ↦ g (x - y)) γ) ∘ Equiv.inv (PontryaginDual (Multiplicative K))) =
      fun γ ↦ haarFourierCoeff f γ * haarFourierCoeff g γ * (γ (Multiplicative.ofAdd x) : ℂ) := by
    ext γ; simp only [Function.comp_apply, Equiv.inv_apply, haarFourierCoeff_star, inv_inv,
      star_star, hG_coeff, mul_assoc]
  rwa [hrhs, hterm] at hp

/-- `tsum` Fourier expansion of `haarConv f g x` for `f, g ∈ L²(addHaarProb K)`. -/
theorem haarConv_eq_tsum {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) (x : K) :
    haarConv f g x = ∑' γ : PontryaginDual (Multiplicative K),
      haarFourierCoeff f γ * haarFourierCoeff g γ * (γ (Multiplicative.ofAdd x) : ℂ) :=
  (hasSum_haarConv hf hg x).tsum_eq.symm

private lemma summable_haarConv_charTerm {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) :
    Summable fun γ : PontryaginDual (Multiplicative K) ↦
      (haarFourierCoeff f γ * haarFourierCoeff g γ) • haarCharacterCMap γ := by
  refine Summable.of_norm_bounded (summable_norm_haarFourierCoeff_mul hf hg) fun γ ↦
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x ↦ ?_
  rw [smul_apply, haarCharacterCMap_apply, smul_eq_mul, norm_mul, norm_mul,
    Circle.norm_coe, mul_one]

/-- **Continuity of the convolution of two `L²` functions** on any compact Borel abelian group. -/
theorem continuous_haarConv {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) : Continuous (haarConv f g) := by
  rw [funext (haarConv_eq_tsum hf hg)]
  refine continuous_tsum (fun γ ↦ continuous_const.mul (haarCharacterCMap γ).continuous)
    (summable_norm_haarFourierCoeff_mul hf hg) fun γ x ↦ ?_
  rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]

/-- **Continuity of the real convolution of two `L²` functions** on a compact abelian group. -/
theorem continuous_haarRealConv {f g : K → ℝ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) : Continuous (haarRealConv f g) := by
  rw [show haarRealConv f g = fun x ↦ (haarConv (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) x).re by
    ext x; rw [← ofReal_haarRealConv, Complex.ofReal_re]]
  exact Complex.continuous_re.comp
    (continuous_haarConv (Complex.ofRealCLM.comp_memLp' hf) (Complex.ofRealCLM.comp_memLp' hg))

/-- The convolution of two `L²` functions belongs to `L²(addHaarProb K)`. -/
theorem memLp_haarConv {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) : MemLp (haarConv f g) 2 (addHaarProb K) :=
  ContinuousMap.memLp (addHaarProb K) ℂ ⟨haarConv f g, continuous_haarConv hf hg⟩

/-- The real convolution of two `L²` functions belongs to `L²(addHaarProb K)`. -/
theorem memLp_haarRealConv {f g : K → ℝ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) : MemLp (haarRealConv f g) 2 (addHaarProb K) :=
  ContinuousMap.memLp (addHaarProb K) ℝ ⟨haarRealConv f g, continuous_haarRealConv hf hg⟩

/-- **Convolution-to-product Fourier multiplier:** `f ∗ g` has `γ`-th coefficient `f̂(γ) * ĝ(γ)`. -/
@[simp] theorem haarFourierCoeff_haarConv {f g : K → ℂ} (hf : MemLp f 2 (addHaarProb K))
    (hg : MemLp g 2 (addHaarProb K)) (γ : PontryaginDual (Multiplicative K)) :
    haarFourierCoeff (haarConv f g) γ = haarFourierCoeff f γ * haarFourierCoeff g γ := by
  let term := fun χ ↦ (haarFourierCoeff f χ * haarFourierCoeff g χ) • haarCharacterCMap χ
  have hsumC : HasSum term ⟨haarConv f g, continuous_haarConv hf hg⟩ := by
    have htsum := (summable_haarConv_charTerm hf hg).hasSum
    have heq : (∑' χ, term χ) = ⟨haarConv f g, continuous_haarConv hf hg⟩ := by
      ext x; exact (htsum.map (ContinuousMap.evalCLM ℂ x)
        (ContinuousMap.evalCLM ℂ x).continuous).unique (hasSum_haarConv hf hg x)
    rwa [heq] at htsum
  let L := (innerSL ℂ (haarCharacterBasis K γ)).comp (ContinuousMap.toLp 2 (addHaarProb K) ℂ)
  have hL_diag : L (term γ) = haarFourierCoeff f γ * haarFourierCoeff g γ := by
    change ⟪haarCharacterBasis K γ, ContinuousMap.toLp 2 (addHaarProb K) ℂ (term γ)⟫_ℂ = _
    rw [map_smul, inner_smul_right, ← haarCharacterBasis_apply γ, inner_self_eq_norm_sq_to_K,
      (haarCharacterBasis K).orthonormal.1 γ]; norm_num
  have hL_ne : ∀ χ ≠ γ, L (term χ) = 0 := fun χ hne ↦ by
    change ⟪haarCharacterBasis K γ, ContinuousMap.toLp 2 (addHaarProb K) ℂ (term χ)⟫_ℂ = 0
    rw [map_smul, inner_smul_right, ← haarCharacterBasis_apply χ,
      (haarCharacterBasis K).orthonormal.2 (Ne.symm hne), mul_zero]
  have hmapped := hsumC.map L L.continuous
  rw [show L ⟨haarConv f g, continuous_haarConv hf hg⟩ = haarFourierCoeff (haarConv f g) γ from
    inner_haarCharacterBasis_continuousMap_toLp _ γ] at hmapped
  exact hmapped.unique (hL_diag ▸ hasSum_single γ hL_ne)

/-- **Associativity of `haarConv`** for three `L²(addHaarProb K)` functions on `K`. -/
theorem haarConv_assoc {f₁ f₂ f₃ : K → ℂ} (hf₁ : MemLp f₁ 2 (addHaarProb K))
    (hf₂ : MemLp f₂ 2 (addHaarProb K)) (hf₃ : MemLp f₃ 2 (addHaarProb K)) :
    haarConv (haarConv f₁ f₂) f₃ = haarConv f₁ (haarConv f₂ f₃) := by
  refine eq_of_continuous_of_haarFourierCoeff_eq
    (continuous_haarConv (memLp_haarConv hf₁ hf₂) hf₃)
    (continuous_haarConv hf₁ (memLp_haarConv hf₂ hf₃)) fun γ ↦ ?_
  rw [haarFourierCoeff_haarConv (memLp_haarConv hf₁ hf₂) hf₃, haarFourierCoeff_haarConv hf₁ hf₂,
    haarFourierCoeff_haarConv hf₁ (memLp_haarConv hf₂ hf₃), haarFourierCoeff_haarConv hf₂ hf₃,
    mul_assoc]

/-- **Associativity of `haarRealConv`** for three `L²(addHaarProb K)` functions on `K`. -/
theorem haarRealConv_assoc {f₁ f₂ f₃ : K → ℝ} (hf₁ : MemLp f₁ 2 (addHaarProb K))
    (hf₂ : MemLp f₂ 2 (addHaarProb K)) (hf₃ : MemLp f₃ 2 (addHaarProb K)) :
    haarRealConv (haarRealConv f₁ f₂) f₃ = haarRealConv f₁ (haarRealConv f₂ f₃) := by
  ext x; refine Complex.ofReal_injective ?_
  rw [ofReal_haarRealConv, funext (ofReal_haarRealConv f₁ f₂),
    ofReal_haarRealConv, funext (ofReal_haarRealConv f₂ f₃)]
  exact congrFun (haarConv_assoc (Complex.ofRealCLM.comp_memLp' hf₁)
    (Complex.ofRealCLM.comp_memLp' hf₂) (Complex.ofRealCLM.comp_memLp' hf₃)) x

end Convolution

/-! ### 3b. Product-measure Fubini representation of three-fold convolution -/

section ThreefoldProductIntegral

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableAdd₂ K]

private lemma integrable_threefold_haarRealConv_prod {f₁ f₂ f₃ : K → ℝ}
    (hf₁ : MemLp f₁ 2 (addHaarProb K)) (hf₂ : MemLp f₂ 2 (addHaarProb K))
    (hf₃ : MemLp f₃ 2 (addHaarProb K)) (x : K) :
    Integrable (fun p : K × K ↦ f₁ p.1 * f₂ p.2 * f₃ (x - p.1 - p.2))
      ((addHaarProb K).prod (addHaarProb K)) := by
  have hshear := measurePreserving_prod_add (addHaarProb K) (addHaarProb K)
  have hf₁_int : Integrable (fun y ↦ ‖f₁ y‖) (addHaarProb K) := (hf₁.integrable one_le_two).norm
  have hf₃_sub : MemLp (fun z ↦ f₃ (x - z)) 2 (addHaarProb K) :=
    hf₃.comp_measurePreserving (measurePreserving_sub_left_addHaarProb K x)
  have hdom₁ := hf₁_int.mul_prod (hf₂.integrable_norm_pow (by norm_num))
  have hdom₂ : Integrable (fun p : K × K ↦ ‖f₁ p.1‖ * ‖f₃ (x - p.1 - p.2)‖ ^ 2)
      ((addHaarProb K).prod (addHaarProb K)) := by
    have hpull := (hshear.integrable_comp_emb
      (MeasurableEquiv.shearAddRight K).measurableEmbedding).mpr
      (hf₁_int.mul_prod (hf₃_sub.integrable_norm_pow (by norm_num)))
    rwa [show ((fun q : K × K ↦ ‖f₁ q.1‖ * ‖f₃ (x - q.2)‖ ^ 2) ∘ fun z ↦ (z.1, z.1 + z.2)) =
      fun p : K × K ↦ ‖f₁ p.1‖ * ‖f₃ (x - p.1 - p.2)‖ ^ 2 by
        ext ⟨p₁, p₂⟩; dsimp only [Function.comp_apply]; rw [sub_add_eq_sub_sub]] at hpull
  have hf₃_aesm : AEStronglyMeasurable (fun p : K × K ↦ f₃ (x - p.1 - p.2))
      ((addHaarProb K).prod (addHaarProb K)) := by
    have h2 := hf₃_sub.aestronglyMeasurable.comp_snd.comp_quasiMeasurePreserving
      hshear.quasiMeasurePreserving
    rwa [show ((fun q : K × K ↦ f₃ (x - q.2)) ∘ fun z : K × K ↦ (z.1, z.1 + z.2)) =
      fun p : K × K ↦ f₃ (x - p.1 - p.2) by
        ext ⟨p₁, p₂⟩; dsimp only [Function.comp_apply]; rw [sub_add_eq_sub_sub]] at h2
  refine (hdom₁.add hdom₂).mono'
    ((hf₁.aestronglyMeasurable.comp_fst.mul hf₂.aestronglyMeasurable.comp_snd).mul hf₃_aesm)
    (Eventually.of_forall fun p ↦ ?_)
  dsimp only [Pi.add_apply]; rw [mul_assoc, norm_mul, norm_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  linarith [two_mul_le_add_sq ‖f₂ p.2‖ ‖f₃ (x - p.1 - p.2)‖,
    mul_nonneg (norm_nonneg (f₂ p.2)) (norm_nonneg (f₃ (x - p.1 - p.2)))]

/-- **Double-integral formula for three-fold `L²` convolution** on `[MeasurableAdd₂ K]`. -/
theorem haarRealConv_threefold_eq_integral_prod {f₁ f₂ f₃ : K → ℝ}
    (hf₁ : MemLp f₁ 2 (addHaarProb K)) (hf₂ : MemLp f₂ 2 (addHaarProb K))
    (hf₃ : MemLp f₃ 2 (addHaarProb K)) (x : K) :
    haarRealConv (haarRealConv f₁ f₂) f₃ x =
      ∫ p : K × K, f₁ p.1 * f₂ p.2 * f₃ (x - p.1 - p.2) ∂
        ((addHaarProb K).prod (addHaarProb K)) := by
  let shear : K × K ≃ᵐ K × K := (MeasurableEquiv.shearAddRight K).trans .prodComm
  have hmp : MeasurePreserving shear
      ((addHaarProb K).prod (addHaarProb K)) ((addHaarProb K).prod (addHaarProb K)) := by
    change MeasurePreserving (Prod.swap ∘ fun z : K × K ↦ (z.1, z.1 + z.2)) _ _
    exact Measure.measurePreserving_swap.comp (measurePreserving_prod_add _ _)
  let H : K × K → ℝ := fun q ↦ f₁ q.2 * f₂ (q.1 - q.2) * f₃ (x - q.1)
  have hH_comp : (H ∘ shear) = fun p : K × K ↦ f₁ p.1 * f₂ p.2 * f₃ (x - p.1 - p.2) := by
    ext ⟨p₁, p₂⟩; change f₁ p₁ * f₂ (p₁ + p₂ - p₁) * f₃ (x - (p₁ + p₂)) = _
    rw [add_sub_cancel_left, sub_add_eq_sub_sub]
  have hH_int : Integrable H ((addHaarProb K).prod (addHaarProb K)) :=
    (hmp.integrable_comp_emb shear.measurableEmbedding).mp
      (hH_comp ▸ integrable_threefold_haarRealConv_prod hf₁ hf₂ hf₃ x)
  rw [haarRealConv_def]
  calc ∫ u, haarRealConv f₁ f₂ u * f₃ (x - u) ∂(addHaarProb K)
      = ∫ u, ∫ p₁, H (u, p₁) ∂(addHaarProb K) ∂(addHaarProb K) :=
        integral_congr_ae (Eventually.of_forall fun u ↦ by
          dsimp only [H]; rw [haarRealConv_def, ← integral_mul_const])
    _ = ∫ q, H q ∂((addHaarProb K).prod (addHaarProb K)) := (integral_prod H hH_int).symm
    _ = ∫ p, H (shear p) ∂((addHaarProb K).prod (addHaarProb K)) :=
        (hmp.integral_comp shear.measurableEmbedding H).symm
    _ = ∫ p : K × K, f₁ p.1 * f₂ p.2 * f₃ (x - p.1 - p.2) ∂
          ((addHaarProb K).prod (addHaarProb K)) := by rw [← Function.comp_def, hH_comp]

end ThreefoldProductIntegral

/-! ### 4. Concrete `[Nontrivial]` witnesses on `ZMod 2` -/

section ZModTwoWitnesses

/-- Concrete `[Nontrivial]` evaluation: every singleton in `ZMod 2` has `addHaarProb` `1 / 2`. -/
@[simp] theorem addHaarProb_singleton_zmodTwo (x : ZMod 2) :
    addHaarProb (ZMod 2) {x} = 1 / 2 := by
  have huniv_fin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have htrans : addHaarProb (ZMod 2) {(1 : ZMod 2)} = addHaarProb (ZMod 2) {(0 : ZMod 2)} := by
    have hpre : ((1 : ZMod 2) + ·) ⁻¹' {1} = {0} := by ext y; exact add_eq_left
    rw [← hpre, measure_preimage_add]
  have huniv : (univ : Set (ZMod 2)) = {(0 : ZMod 2)} ∪ {(1 : ZMod 2)} := by
    simpa only [Finset.coe_univ, Finset.coe_insert, Finset.coe_singleton, insert_eq] using
      congrArg (fun s : Finset (ZMod 2) ↦ (s : Set (ZMod 2))) huniv_fin
  have hsum : (1 : ℝ≥0∞) = 2 * addHaarProb (ZMod 2) {(0 : ZMod 2)} := by
    rw [← measure_univ (μ := addHaarProb (ZMod 2)), huniv,
      measure_union (by simp) (MeasurableSet.singleton _), htrans, two_mul]
  have h0 : addHaarProb (ZMod 2) {(0 : ZMod 2)} = 1 / 2 :=
    (ENNReal.eq_div_iff (by norm_num) (by norm_num)).mpr hsum.symm
  rcases Finset.mem_insert.mp (huniv_fin ▸ Finset.mem_univ x) with rfl | hx
  · exact h0
  · rw [Finset.mem_singleton.mp hx]; exact htrans.trans h0

/-- Concrete `[Nontrivial]` witness: `(1_{1} ∗ 1_{1})(0) = 1 / 2` on `ZMod 2`. -/
theorem haarRealConv_indicator_one_zmodTwo_zero :
    haarRealConv (indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ))
      (indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ)) (0 : ZMod 2) = 1 / 2 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [haarRealConv_def, integral_fintype Integrable.of_finite, huniv,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), sub_zero, (by decide : (0 : ZMod 2) - 1 = 1)]
  simp [Measure.real, indicator_of_notMem, indicator_of_mem]

/-- Concrete `[Nontrivial]` witness: `(1_{1} ∗ 1_{1})(1) = 0` on `ZMod 2`. -/
theorem haarRealConv_indicator_one_zmodTwo_one :
    haarRealConv (indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ))
      (indicator {(1 : ZMod 2)} (1 : ZMod 2 → ℝ)) (1 : ZMod 2) = 0 := by
  by_contra hne
  rcases mem_add_of_haarRealConv_ne_zero (A := {(1 : ZMod 2)}) (B := {(1 : ZMod 2)})
    (fun _ hx ↦ indicator_of_notMem hx _) (fun _ hy ↦ indicator_of_notMem hy _) hne with
    ⟨a, ha, b, hb, hab⟩
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb] at hab; exact absurd hab (by decide)

end ZModTwoWitnesses

end TopologicalAddGroup
