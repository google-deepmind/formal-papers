module

public import PaperLib.MeasureTheory.Group.BorelFundamentalDomain
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Analysis.Normed.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Fourier.Pontryagin.DualEval
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous

/-!
# Discrete Pontryagin Plancherel Theorem and Unitary Group Zak Transform

This module establishes the discrete abelian Pontryagin character orthonormal basis, the Parseval
determining identity on `L¹(PontryaginDual Γ)`, the vector-valued discrete Pontryagin Plancherel
isomorphism `ℓ²(Γ; H) ≃ₗᵢ[ℂ] L²(PontryaginDual Γ; H)`, and Iverson's unitary group Zak transform
(Iverson, 2015) for any discrete commutative subgroup `Γ` of a second-countable topological group
`G` equipped with a `σ`-finite left-invariant Borel measure `μG`:

1. **Evaluation characters and point separation (`PontryaginDual.exists_apply_ne_one_of_discrete`,
   `PontryaginDual.dualEvalChar`, `PontryaginDual.dualEvalLp`)**:
   divisible-module duality on `CharacterModule (Additive Γ)` separates nontrivial elements of any
   discrete commutative group `Γ`, and `dualEvalChar γ (α) = star (α γ)` defines a `⋆`-subalgebra
   dense in `C(PontryaginDual Γ, ℂ)` by Stone–Weierstrass.
2. **Character Hilbert basis and `L¹` Parseval determining identity
   (`PontryaginDual.dualEvalHilbertBasis`,
   `PontryaginDual.tsum_enorm_integral_mul_star_dualEvalLp_sq`)**:
   normalized Haar left-invariance makes `(dualEvalChar γ)` an orthonormal basis of
   `L²(PontryaginDual Γ)` and proves the `ℝ≥0∞`-valued Parseval identity on all of
   `L¹(PontryaginDual Γ)`.
3. **Vector-valued Plancherel isomorphism (`PontryaginDual.discreteFourierVecEquiv`)**:
   summing vector Fourier modes `PontryaginDual.fourierModeₗᵢ H γ` identifies `ℓ²(Γ; H)` unitarily
   with `L²(PontryaginDual Γ; H)` and intertwines `lp.leftTranslation 2 ℂ γ₀` with
   `Lp.multiplicationOperator (dualEvalLp γ₀)`.
4. **Coset `L²` Fubini decomposition and unitary group Zak transform
   (`MeasureTheory.l2CosetDecompEquiv`, `MeasureTheory.groupZakTransform`,
   `MeasureTheory.groupZakTransform_leftTranslation`)**:
   composing Mackey's measure-preserving right-coset decomposition `G ≃ᵐ Γ × (Γ \ G)` with
   `discreteFourierVecEquiv` produces `groupZakTransform Γ μG : L²(G) ≃ₗᵢ[ℂ] L²(Γ̂; L²(Γ \ G))`
   intertwining `Lp.leftTranslation μG 2 ℂ (γ : G)` with
   `Lp.multiplicationOperator (dualEvalLp γ)`.
5. **Non-degenerate Euclidean lattice witness
   (`MeasureTheory.groupZakTransform_indicator_multiplicativeReal_witness`)**:
   unit-norm and shift-orthogonality witness for `ℤ ≤ Multiplicative ℝ`.

## Main declarations

* `PontryaginDual.exists_apply_ne_one_of_discrete`, `PontryaginDual.dualEvalChar`,
  `PontryaginDual.dualEvalLp`, `PontryaginDual.ae_norm_dualEvalLp_eq_one`,
  `PontryaginDual.measurable_integral_mul_star_dualEvalLp`.
* `PontryaginDual.orthonormal_dualEvalChar_toLp`, `PontryaginDual.dualEvalHilbertBasis`,
  `PontryaginDual.coeFn_dualEvalHilbertBasis_ae_eq_dualEvalLp`,
  `PontryaginDual.tsum_enorm_integral_mul_star_dualEvalLp_sq`,
  `PontryaginDual.lintegral_count_enorm_integral_mul_star_dualEvalLp_sq`.
* `PontryaginDual.fourierModeₗᵢ`, `PontryaginDual.discreteFourierVecEquiv`,
  `PontryaginDual.hasSum_discreteFourierVecEquiv`,
  `PontryaginDual.discreteFourierVecEquiv_leftTranslation`.
* `MeasureTheory.instCountablyGeneratedRightCosetQuotient`, `MeasureTheory.l2CosetDecompEquiv`,
  `MeasureTheory.coeFn_l2CosetDecompEquiv_apply`,
  `MeasureTheory.l2CosetDecompEquiv_leftTranslation`,
  `MeasureTheory.groupZakTransform`, `MeasureTheory.hasSum_groupZakTransform`,
  `MeasureTheory.groupZakTransform_leftTranslation`,
  `MeasureTheory.groupZakTransform_symm_multiplicationOperator`.
* `MeasureTheory.groupZakTransform_indicator_multiplicativeReal_witness`.

## References

* Sudipta Sarkar, Niraj K. Shukla, *A characterization of MG Dual frames using infimum cosine
  angle*, arXiv:2301.07448 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace PontryaginDual

/-! ### Section 1: Point Separation and Evaluation Characters on Discrete Abelian Groups -/

section Characters

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

private lemma ratCast_addCircle_injective :
    Function.Injective
      (QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
        (Rat.castHom ℝ).toAddMonoidHom fun x hx ↦ by
          obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨k, Rat.cast_injective (α := ℝ) ?_⟩
  simpa using hk

/-- Pontryagin characters separate nontrivial elements of any discrete commutative group `Γ`: if
`γ ≠ 1`, there exists a continuous character `α : PontryaginDual Γ` with `α γ ≠ 1`. -/
theorem exists_apply_ne_one_of_discrete [IsMulCommutative Γ] [DiscreteTopology Γ]
    {γ : Γ} (hγ : γ ≠ 1) :
    ∃ α : PontryaginDual Γ, α γ ≠ 1 := by
  let _ : CommGroup Γ := { ‹Group Γ› with mul_comm := mul_comm' }
  have hne0 : Additive.ofMul γ ≠ 0 := fun h ↦ hγ (Additive.ofMul.injective h)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne0
  let ι := QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom fun x hx ↦ by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp⟩
  let χ : Γ →* Circle :=
    { toFun := fun g ↦ AddCircle.toCircle (ι (c (Additive.ofMul g)))
      map_one' := by simp [AddCircle.toCircle_zero]
      map_mul' := fun g₁ g₂ ↦ by
        rw [ofMul_mul, map_add, map_add, AddCircle.toCircle_add] }
  refine ⟨⟨χ, continuous_of_discreteTopology⟩, fun h1 ↦ hc ?_⟩
  apply ratCast_addCircle_injective
  rw [map_zero]
  change AddCircle.toCircle (ι (c (Additive.ofMul γ))) = 1 at h1
  rw [← AddCircle.toCircle_zero] at h1
  exact AddCircle.injective_toCircle one_ne_zero h1

/-- Continuous evaluation character `φ_γ : C(PontryaginDual Γ, ℂ)` defined by
`φ_γ(α) = conj(α(γ)) = α(γ⁻¹)`. -/
def dualEvalChar (γ : Γ) : C(PontryaginDual Γ, ℂ) :=
  ⟨fun α ↦ star ((α γ : Circle) : ℂ),
    continuous_star.comp (TauCeti.PontryaginDual.continuous_coe_eval_const γ)⟩

@[simp, grind =]
theorem dualEvalChar_apply (γ : Γ) (α : PontryaginDual Γ) :
    dualEvalChar γ α = star ((α γ : Circle) : ℂ) := by rfl

/-- Evaluation of `dualEvalChar γ` equals evaluation at `γ⁻¹`. -/
theorem dualEvalChar_apply_eq_inv (γ : Γ) (α : PontryaginDual Γ) :
    dualEvalChar γ α = ((α γ⁻¹ : Circle) : ℂ) := by
  rw [dualEvalChar_apply, map_inv, Circle.coe_inv_eq_conj, RCLike.star_def]

@[simp, grind =]
theorem dualEvalChar_one : dualEvalChar (1 : Γ) = 1 := by
  ext α; simp

@[simp, grind =]
theorem dualEvalChar_mul (γ₁ γ₂ : Γ) :
    dualEvalChar (γ₁ * γ₂) = dualEvalChar γ₁ * dualEvalChar γ₂ := by
  ext α
  simp only [_root_.mul_apply, dualEvalChar_apply, MulHomClass.map_mul, Circle.coe_mul,
    star_mul, mul_comm]

@[simp, grind =]
theorem dualEvalChar_inv (γ : Γ) : dualEvalChar γ⁻¹ = star (dualEvalChar γ) := by
  ext α
  rw [ContinuousMap.star_apply, dualEvalChar_apply_eq_inv, inv_inv, dualEvalChar_apply, star_star]

/-- Pointwise modulus of `dualEvalChar γ` is identically `1`. -/
@[grind =]
theorem norm_dualEvalChar_apply (γ : Γ) (α : PontryaginDual Γ) :
    ‖dualEvalChar γ α‖ = 1 := by
  simp

private def dualEvalStarSubalgebra : StarSubalgebra ℂ C(PontryaginDual Γ, ℂ) where
  toSubalgebra :=
    { Submodule.span ℂ (range (dualEvalChar (Γ := Γ))) with
      one_mem' := dualEvalChar_one (Γ := Γ) ▸ Submodule.subset_span ⟨1, rfl⟩
      mul_mem' := fun {f g} hf hg ↦ by
        change f * g ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ)))
        induction (hf : f ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ)))),
            (hg : g ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ)))) using
            Submodule.span_induction₂ with
        | mem_mem _ _ hx hy =>
          obtain ⟨γ₁, rfl⟩ := hx; obtain ⟨γ₂, rfl⟩ := hy
          exact dualEvalChar_mul γ₁ γ₂ ▸ Submodule.subset_span ⟨γ₁ * γ₂, rfl⟩
        | zero_left _ _ => simp
        | zero_right _ _ => simp
        | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
        | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
        | smul_left r _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
        | smul_right r _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
      algebraMap_mem' := fun r ↦ by
        change algebraMap ℂ C(PontryaginDual Γ, ℂ) r ∈
          Submodule.span ℂ (range (dualEvalChar (Γ := Γ)))
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (dualEvalChar_one (Γ := Γ) ▸ Submodule.subset_span ⟨1, rfl⟩) }
  star_mem' := fun {f} hf ↦ by
    change star f ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ)))
    induction (hf : f ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ)))) using
        Submodule.span_induction with
    | mem _ hx => obtain ⟨γ, rfl⟩ := hx; exact dualEvalChar_inv γ ▸ Submodule.subset_span ⟨γ⁻¹, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [star_add]; exact add_mem h₁ h₂
    | smul c _ _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

private lemma separatesPoints_dualEvalStarSubalgebra :
    (dualEvalStarSubalgebra (Γ := Γ)).SeparatesPoints := by
  intro α₁ α₂ hne
  obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.mp hne
  refine ⟨dualEvalChar γ, ⟨dualEvalChar γ, Submodule.subset_span ⟨γ, rfl⟩, rfl⟩, ?_⟩
  simp only [dualEvalChar_apply, ne_eq, star_inj]
  exact Subtype.coe_ne_coe.mpr hγ

private lemma dense_span_dualEvalChar [DiscreteTopology Γ] :
    Dense (Submodule.span ℂ (range (dualEvalChar (Γ := Γ))) : Set C(PontryaginDual Γ, ℂ)) := by
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (dualEvalStarSubalgebra (Γ := Γ)) separatesPoints_dualEvalStarSubalgebra
  intro φ
  have hmem : φ ∈ (⊤ : StarSubalgebra ℂ C(PontryaginDual Γ, ℂ)) := trivial
  rwa [← htop] at hmem

/-- Essentially bounded symbol `φ_γ ∈ L^∞(PontryaginDual Γ, μ)` representing
`α ↦ star ((α γ : Circle) : ℂ)`. -/
def dualEvalLp [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μ : Measure (PontryaginDual Γ)} (γ : Γ) : Lp ℂ ∞ μ :=
  (memLp_top_of_bound (dualEvalChar γ).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun α ↦ by simp)).toLp (dualEvalChar γ)

/-- Almost-everywhere agreement of `dualEvalLp γ` with `dualEvalChar γ`. -/
theorem coeFn_dualEvalLp [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μ : Measure (PontryaginDual Γ)} (γ : Γ) :
    (dualEvalLp (μ := μ) γ : PontryaginDual Γ → ℂ) =ᵐ[μ] dualEvalChar γ :=
  MemLp.coeFn_toLp _

/-- `dualEvalLp γ` has pointwise modulus `1` almost everywhere. -/
theorem ae_norm_dualEvalLp_eq_one [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] {μ : Measure (PontryaginDual Γ)} (γ : Γ) :
    ∀ᵐ α ∂μ, ‖(dualEvalLp (μ := μ) γ : PontryaginDual Γ → ℂ) α‖ = 1 := by
  filter_upwards [coeFn_dualEvalLp (μ := μ) γ] with α hα
  simp [hα]

@[simp, grind =]
theorem dualEvalLp_one [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μ : Measure (PontryaginDual Γ)} :
    dualEvalLp (μ := μ) (1 : Γ) = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_dualEvalLp (μ := μ) (1 : Γ),
    (Lp.coeFn_one : ((1 : Lp ℂ ∞ μ) : PontryaginDual Γ → ℂ) =ᵐ[μ] 1)] with α h₁ h₂
  rw [h₁, h₂]; simp

@[simp, grind =]
theorem dualEvalLp_mul [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μ : Measure (PontryaginDual Γ)} (γ₁ γ₂ : Γ) :
    dualEvalLp (μ := μ) (γ₁ * γ₂) = dualEvalLp (μ := μ) γ₁ * dualEvalLp (μ := μ) γ₂ := by
  apply Lp.ext
  filter_upwards [coeFn_dualEvalLp (μ := μ) (γ₁ * γ₂), coeFn_dualEvalLp (μ := μ) γ₁,
    coeFn_dualEvalLp (μ := μ) γ₂, Lp.coeFn_mul (dualEvalLp (μ := μ) γ₁)
      (dualEvalLp (μ := μ) γ₂)] with α h₁₂ h₁ h₂ hmul
  simp [h₁₂, h₁, h₂, hmul]

@[simp, grind =]
theorem dualEvalLp_inv [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μ : Measure (PontryaginDual Γ)} (γ : Γ) :
    dualEvalLp (μ := μ) γ⁻¹ = star (dualEvalLp (μ := μ) γ) := by
  apply Lp.ext
  filter_upwards [coeFn_dualEvalLp (μ := μ) γ⁻¹, coeFn_dualEvalLp (μ := μ) γ,
    Lp.coeFn_star (dualEvalLp (μ := μ) γ)] with α hinv h hstar
  simp [hinv, h, hstar]

/-- On a discrete measurable group `Γ`, the Fourier coefficient map
`γ ↦ ∫ α, f α * star (dualEvalLp γ α) ∂μ` is measurable for every measure `μ` on
`PontryaginDual Γ`. -/
theorem measurable_integral_mul_star_dualEvalLp [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    {μ : Measure (PontryaginDual Γ)} (f : PontryaginDual Γ → ℂ) :
    Measurable fun γ : Γ ↦
      ∫ α, f α * star ((dualEvalLp (μ := μ) γ : PontryaginDual Γ → ℂ) α) ∂μ :=
  Measurable.of_discrete

end Characters

/-! ### Section 2: Character Hilbert Basis and Parseval Determining Identity on `L¹(Γ̂)` -/

section HilbertBasisAndParseval

private lemma ae_eq_zero_of_forall_integral_dualEvalChar_eq_zero {Γ : Type*} [Group Γ]
    [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace (PontryaginDual Γ)]
    [BorelSpace (PontryaginDual Γ)] {h : PontryaginDual Γ → ℂ}
    (hh : Integrable h (TauCeti.haarProb (PontryaginDual Γ)))
    (hzero : ∀ γ : Γ, ∫ α, dualEvalChar γ α * h α ∂TauCeti.haarProb (PontryaginDual Γ) = 0) :
    h =ᵐ[TauCeti.haarProb (PontryaginDual Γ)] 0 := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  have hspan : ∀ p ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ))),
      ∫ α, p α * h α ∂μ = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ hx => obtain ⟨γ, rfl⟩ := hx; exact hzero γ
    | zero => simp
    | add p₁ p₂ _ _ hp₁ hp₂ =>
      simp_rw [add_apply, add_mul]
      rw [integral_add (hh.bdd_mul p₁.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm p₁ x))
        (hh.bdd_mul p₂.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm p₂ x)), hp₁, hp₂, add_zero]
    | smul c _ _ hp₁ =>
      simp_rw [smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hp₁, mul_zero]
  have hcont : ∀ φ : C(PontryaginDual Γ, ℂ), ∫ α, φ α * h α ∂μ = 0 := by
    intro φ
    apply norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    set C := ∫ α, ‖h α‖ ∂μ + 1
    have hC : 0 < C := by positivity
    obtain ⟨p, hp_span, hp_dist⟩ := Metric.mem_closure_iff.mp (dense_span_dualEvalChar φ)
      (ε / C) (div_pos hε hC)
    have hdiff : ∫ α, φ α * h α ∂μ = ∫ α, (φ α - p α) * h α ∂μ := by
      have hintφ := hh.bdd_mul φ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm φ x)
      have hintp := hh.bdd_mul p.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm p x)
      simp_rw [sub_mul]
      rw [integral_sub hintφ hintp, hspan p hp_span, sub_zero]
    rw [hdiff]
    calc ‖∫ α, (φ α - p α) * h α ∂μ‖
        ≤ ∫ α, ‖(φ α - p α) * h α‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ α, (ε / C) * ‖h α‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hh.norm.const_mul _) (Eventually.of_forall fun α ↦ ?_)
        dsimp only
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousMap.norm_coe_le_norm (φ - p) α).trans
          (le_of_lt (by simpa [dist_eq_norm] using hp_dist))
      _ = (ε / C) * ∫ α, ‖h α‖ ∂μ := integral_const_mul _ _
      _ ≤ (ε / C) * C := mul_le_mul_of_nonneg_left (by linarith) (div_pos hε hC).le
      _ = ε := div_mul_cancel₀ ε hC.ne'
  refine hh.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun ψ hψ _ ↦ ?_
  simpa [Complex.real_smul] using hcont ⟨fun α ↦ (ψ α : ℂ), Complex.continuous_ofReal.comp hψ⟩

variable {Γ : Type*} [Group Γ] [IsMulCommutative Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]

/-- Orthonormality of the evaluation characters `γ ↦ (dualEvalChar γ).toLp 2 (haarProb Γ̂)` in
`L²(PontryaginDual Γ)`. -/
theorem orthonormal_dualEvalChar_toLp :
    Orthonormal ℂ fun γ : Γ ↦
      ContinuousMap.toLp 2 (TauCeti.haarProb (PontryaginDual Γ)) ℂ (dualEvalChar γ) := by
  classical
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  rw [orthonormal_iff_ite]
  intro γ₁ γ₂
  rw [L2.inner_def]
  have hae : (fun α ↦ ⟪ContinuousMap.toLp 2 μ ℂ (dualEvalChar γ₁) α,
      ContinuousMap.toLp 2 μ ℂ (dualEvalChar γ₂) α⟫_ℂ) =ᵐ[μ]
      fun α : PontryaginDual Γ ↦ ((α (γ₁ * γ₂⁻¹) : Circle) : ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (dualEvalChar γ₁),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (dualEvalChar γ₂)] with α h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, ← RCLike.star_def, dualEvalChar_apply_eq_inv γ₂,
      dualEvalChar_apply γ₁, star_star, mul_comm, ← Circle.coe_mul, ← MulHomClass.map_mul]
  rw [integral_congr_ae hae]
  by_cases h : γ₁ = γ₂
  · subst h; simp [μ]
  · simp only [h, ↓reduceIte]
    have hne1 : γ₁ * γ₂⁻¹ ≠ 1 := fun heq ↦ h (mul_inv_eq_one.mp heq)
    obtain ⟨α₀, hα₀⟩ := exists_apply_ne_one_of_discrete hne1
    set I : ℂ := ∫ α : PontryaginDual Γ, ((α (γ₁ * γ₂⁻¹) : Circle) : ℂ) ∂μ
    have hinv : I = ((α₀ (γ₁ * γ₂⁻¹) : Circle) : ℂ) * I := by
      calc I = ∫ α : PontryaginDual Γ, (((α₀ * α) (γ₁ * γ₂⁻¹) : Circle) : ℂ) ∂μ :=
          (integral_mul_left_eq_self (μ := μ)
            (fun α : PontryaginDual Γ ↦ ((α (γ₁ * γ₂⁻¹) : Circle) : ℂ)) α₀).symm
        _ = ∫ α : PontryaginDual Γ,
            ((α₀ (γ₁ * γ₂⁻¹) : Circle) : ℂ) * ((α (γ₁ * γ₂⁻¹) : Circle) : ℂ) ∂μ := by
          simp_rw [PontryaginDual.mul_apply, Circle.coe_mul]
        _ = ((α₀ (γ₁ * γ₂⁻¹) : Circle) : ℂ) * I := integral_const_mul _ _
    have hsub : (((α₀ (γ₁ * γ₂⁻¹) : Circle) : ℂ) - 1) * I = 0 := by
      linear_combination hinv.symm
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hα₀))

variable (Γ) in
/-- The evaluation characters `α ↦ star (α γ)` form a Hilbert basis of
`L²(PontryaginDual Γ, haarProb (PontryaginDual Γ))`. -/
def dualEvalHilbertBasis :
    HilbertBasis Γ ℂ (Lp ℂ 2 (TauCeti.haarProb (PontryaginDual Γ))) := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  let T : C(PontryaginDual Γ, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  refine HilbertBasis.mkOfOrthogonalEqBot orthonormal_dualEvalChar_toLp ?_
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hT_span : ∀ p ∈ Submodule.span ℂ (range (dualEvalChar (Γ := Γ))), ⟪T p, f⟫_ℂ = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨γ, rfl⟩ := hx
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal' _ f).mp hf _ (Submodule.subset_span ⟨γ, rfl⟩))
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]
    | smul c _ _ hx => rw [map_smul, inner_smul_left, hx, mul_zero]
  have hT_all : ∀ g : C(PontryaginDual Γ, ℂ), ⟪T g, f⟫_ℂ = 0 := by
    have hclosed : IsClosed {g : C(PontryaginDual Γ, ℂ) | ⟪T g, f⟫_ℂ = 0} :=
      isClosed_eq (continuous_inner.comp (T.continuous.prodMk continuous_const)) continuous_const
    exact fun g ↦ hclosed.closure_subset_iff.mpr hT_span (dense_span_dualEvalChar g)
  have h_all : ∀ x : Lp ℂ 2 μ, ⟪x, f⟫_ℂ = 0 := by
    have hdenseT : DenseRange T := ContinuousMap.toLp_denseRange _ _ ℂ ENNReal.ofNat_ne_top
    have hclosed : IsClosed {x : Lp ℂ 2 μ | ⟪x, f⟫_ℂ = 0} :=
      isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
    refine fun x ↦ hclosed.closure_subset_iff.mpr ?_ (hdenseT x)
    rintro _ ⟨g, rfl⟩; exact hT_all g
  exact inner_self_eq_zero.mp (h_all f)

/-- Underlying vector of `dualEvalHilbertBasis Γ γ`. -/
theorem dualEvalHilbertBasis_apply (γ : Γ) :
    dualEvalHilbertBasis Γ γ =
      ContinuousMap.toLp 2 (TauCeti.haarProb (PontryaginDual Γ)) ℂ (dualEvalChar γ) := by
  simp [dualEvalHilbertBasis]

/-- Almost-everywhere agreement of `dualEvalHilbertBasis Γ γ` with `dualEvalChar γ`. -/
theorem coeFn_dualEvalHilbertBasis (γ : Γ) :
    (dualEvalHilbertBasis Γ γ : PontryaginDual Γ → ℂ) =ᵐ[TauCeti.haarProb (PontryaginDual Γ)]
      dualEvalChar γ := by
  rw [dualEvalHilbertBasis_apply]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ (dualEvalChar γ)

/-- Almost-everywhere agreement of `dualEvalHilbertBasis Γ γ` and `dualEvalLp γ`. -/
theorem coeFn_dualEvalHilbertBasis_ae_eq_dualEvalLp (γ : Γ) :
    (dualEvalHilbertBasis Γ γ : PontryaginDual Γ → ℂ) =ᵐ[TauCeti.haarProb (PontryaginDual Γ)]
      (dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ : PontryaginDual Γ → ℂ) :=
  (coeFn_dualEvalHilbertBasis γ).trans (coeFn_dualEvalLp γ).symm

/-- **Parseval determining property on `L¹(PontryaginDual Γ)`**: for every Haar-integrable
`f : PontryaginDual Γ → ℂ`, the `ℓ²` sum of its squared Fourier coefficients against
`dualEvalLp γ` equals `∫⁻ α, ‖f α‖ₑ ^ 2` in `ℝ≥0∞`. -/
theorem tsum_enorm_integral_mul_star_dualEvalLp_sq {f : PontryaginDual Γ → ℂ}
    (hf : Integrable f (TauCeti.haarProb (PontryaginDual Γ))) :
    (∑' γ : Γ,
        ‖∫ α, f α * star ((dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ :
            PontryaginDual Γ → ℂ) α) ∂TauCeti.haarProb (PontryaginDual Γ)‖ₑ ^ 2) =
      ∫⁻ α, ‖f α‖ₑ ^ 2 ∂TauCeti.haarProb (PontryaginDual Γ) := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  let c : Γ → ℂ := fun γ ↦
    ∫ α, f α * star ((dualEvalLp (μ := μ) γ : PontryaginDual Γ → ℂ) α) ∂μ
  have hc_eq : ∀ γ : Γ, c γ = ∫ α, star (dualEvalChar γ α) * f α ∂μ := fun γ ↦ by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dualEvalLp (μ := μ) γ] with α hα
    rw [hα, mul_comm]
  by_cases hL2 : ∫⁻ α, ‖f α‖ₑ ^ 2 ∂μ = ∞
  · rw [hL2]
    by_contra hsum_ne
    have hsum_lt : (∑' γ : Γ, ‖c γ‖ₑ ^ 2) < ∞ := lt_top_iff_ne_top.mpr hsum_ne
    have hc_mem : Memℓp c 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hne : (∑' γ : Γ, ENNReal.ofReal (‖c γ‖ ^ 2)) ≠ ∞ := by
        convert hsum_lt.ne with γ
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      convert ENNReal.summable_toReal hne using 1
      ext γ
      rw [ENNReal.toReal_ofReal (sq_nonneg _)]
      norm_num
    let F₂ : Lp ℂ 2 μ := (dualEvalHilbertBasis Γ).repr.symm ⟨c, hc_mem⟩
    have hF₂_int : Integrable (F₂ : PontryaginDual Γ → ℂ) μ :=
      (Lp.memLp F₂).integrable one_le_two
    have hF₂_coeff : ∀ γ : Γ, ∫ α, star (dualEvalChar γ α) * F₂ α ∂μ = c γ := fun γ ↦ by
      have hinner : ⟪dualEvalHilbertBasis Γ γ, F₂⟫_ℂ = c γ := by
        rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
      rw [← hinner, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_dualEvalHilbertBasis γ] with α hα
      rw [hα, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
    have hzero : ∀ γ : Γ, ∫ α, dualEvalChar γ α * (f α - F₂ α) ∂μ = 0 := fun γ ↦ by
      have h1 : ∀ α, dualEvalChar γ α = star (dualEvalChar γ⁻¹ α) := fun α ↦ by
        simp [dualEvalChar_inv]
      have hcont_star : Continuous fun α : PontryaginDual Γ ↦ star (dualEvalChar γ⁻¹ α) :=
        continuous_star.comp (dualEvalChar γ⁻¹).continuous
      have hint1 : Integrable (fun α ↦ star (dualEvalChar γ⁻¹ α) * f α) μ :=
        hf.bdd_mul (c := 1) hcont_star.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by simp)
      have hint2 : Integrable (fun α ↦ star (dualEvalChar γ⁻¹ α) * F₂ α) μ :=
        hF₂_int.bdd_mul (c := 1) hcont_star.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by simp)
      simp_rw [h1, mul_sub]
      rw [integral_sub hint1 hint2, ← hc_eq γ⁻¹, hF₂_coeff γ⁻¹, sub_self]
    have hae : f =ᵐ[μ] F₂ := by
      filter_upwards [ae_eq_zero_of_forall_integral_dualEvalChar_eq_zero (hf.sub hF₂_int) hzero]
        with α hα
      exact sub_eq_zero.mp hα
    have hlt : ∫⁻ α, ‖f α‖ₑ ^ 2 ∂μ < ∞ := by
      rw [lintegral_congr_ae (hae.mono fun α hα ↦ by rw [hα])]
      have hmem := Lp.eLpNorm_lt_top F₂
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable F₂),
        eLpNorm'_eq_lintegral_eNorm] at hmem
      simpa using (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hmem
    exact hlt.ne hL2
  · have heLp_lt : eLpNorm f 2 μ < ∞ := by
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
      simp only [ENNReal.toReal_ofNat, one_div]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simpa using hL2)
    have hf_mem : MemLp f 2 μ := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr heLp_lt
    let F : Lp ℂ 2 μ := hf_mem.toLp f
    have hc_inner : ∀ γ : Γ, c γ = ⟪dualEvalHilbertBasis Γ γ, F⟫_ℂ := fun γ ↦ by
      rw [hc_eq γ, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_dualEvalHilbertBasis γ, hf_mem.coeFn_toLp] with α h₁ h₂
      rw [h₁, h₂, RCLike.inner_apply, ← RCLike.star_def, mul_comm]
    have hhasSum : HasSum (fun γ : Γ ↦ ‖c γ‖ ^ 2) (‖F‖ ^ 2) := by
      have hinner := lp.hasSum_inner (𝕜 := ℂ) ((dualEvalHilbertBasis Γ).repr F)
        ((dualEvalHilbertBasis Γ).repr F)
      have hre := Complex.reCLM.hasSum hinner
      convert hre using 1
      · ext γ
        rw [HilbertBasis.repr_apply_apply, ← hc_inner γ, inner_self_eq_norm_sq_to_K]
        change ‖c γ‖ ^ 2 = (((‖c γ‖ : ℂ) ^ 2)).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      · rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map]
        change ‖F‖ ^ 2 = (((‖F‖ : ℂ) ^ 2)).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hnormF : ENNReal.ofReal (‖F‖ ^ 2) = ∫⁻ α, ‖f α‖ₑ ^ 2 ∂μ := by
      rw [Lp.norm_def, ← ENNReal.toReal_pow]
      have heLp : eLpNorm F 2 μ ^ 2 = ∫⁻ α, ‖f α‖ₑ ^ 2 ∂μ := by
        rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable F),
          eLpNorm'_eq_lintegral_eNorm]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, Nat.cast_ofNat,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
        refine lintegral_congr_ae (hf_mem.coeFn_toLp.mono fun α hα ↦ ?_)
        change ‖(hf_mem.toLp f : PontryaginDual Γ → ℂ) α‖ₑ ^ (2 : ℝ) = ‖f α‖ₑ ^ 2
        rw [ENNReal.rpow_ofNat, hα]
      rw [heLp, ENNReal.ofReal_toReal hL2]
    calc (∑' γ : Γ, ‖c γ‖ₑ ^ 2)
        = ∑' γ : Γ, ENNReal.ofReal (‖c γ‖ ^ 2) := by
          congr 1; ext γ; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ENNReal.ofReal (∑' γ : Γ, ‖c γ‖ ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhasSum.summable).symm
      _ = ENNReal.ofReal (‖F‖ ^ 2) := congrArg ENNReal.ofReal hhasSum.tsum_eq
      _ = ∫⁻ α, ‖f α‖ₑ ^ 2 ∂μ := hnormF

/-- Counting-measure integral form of `tsum_enorm_integral_mul_star_dualEvalLp_sq` on a countable
discrete group `Γ`. -/
theorem lintegral_count_enorm_integral_mul_star_dualEvalLp_sq [Countable Γ] [MeasurableSpace Γ]
    [DiscreteMeasurableSpace Γ] {f : PontryaginDual Γ → ℂ}
    (hf : Integrable f (TauCeti.haarProb (PontryaginDual Γ))) :
    (∫⁻ γ : Γ,
        ‖∫ α, f α * star ((dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ :
            PontryaginDual Γ → ℂ) α) ∂TauCeti.haarProb (PontryaginDual Γ)‖ₑ ^ 2 ∂Measure.count) =
      ∫⁻ α, ‖f α‖ₑ ^ 2 ∂TauCeti.haarProb (PontryaginDual Γ) := by
  rw [lintegral_count]
  exact tsum_enorm_integral_mul_star_dualEvalLp_sq hf

end HilbertBasisAndParseval

/-! ### Section 3: Vector-Valued Discrete Pontryagin Plancherel Isomorphism -/

section VectorValuedPlancherel

/-- Isometric embedding of a Hilbert space `H` into `L²(PontryaginDual Γ)` as the `γ`-th vector
Fourier mode `α ↦ dualEvalChar γ α • v`. -/
def fourierModeₗᵢ {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (γ : Γ) :
    H →ₗᵢ[ℂ] Lp H 2 (TauCeti.haarProb (PontryaginDual Γ)) where
  toFun v :=
    Lp.multiplicationOperator (dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)
      (Lp.const 2 (TauCeti.haarProb (PontryaginDual Γ)) v)
  map_add' u v := by
    rw [(Lp.const 2 (TauCeti.haarProb (PontryaginDual Γ))).map_add, map_add]
  map_smul' c v := by
    set μ := TauCeti.haarProb (PontryaginDual Γ)
    apply Lp.ext
    filter_upwards [Lp.multiplicationOperator_ae (dualEvalLp (μ := μ) γ) (Lp.const 2 μ (c • v)),
      Lp.coeFn_const 2 μ (c • v),
      Lp.coeFn_smul c (Lp.multiplicationOperator (dualEvalLp (μ := μ) γ) (Lp.const 2 μ v)),
      Lp.multiplicationOperator_ae (dualEvalLp (μ := μ) γ) (Lp.const 2 μ v),
      Lp.coeFn_const 2 μ v] with α h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, RingHom.id_apply, h₃, Pi.smul_apply, h₄, h₅]
    exact smul_comm _ _ _
  norm_map' v := by
    set μ := TauCeti.haarProb (PontryaginDual Γ)
    change ‖Lp.multiplicationOperator (dualEvalLp (μ := μ) γ) (Lp.const 2 μ v)‖ = ‖v‖
    rw [Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one (ae_norm_dualEvalLp_eq_one γ),
      Lp.norm_const 2 μ v two_ne_zero]
    simp [μ]

@[simp, grind =]
theorem fourierModeₗᵢ_apply {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (γ : Γ) (v : H) :
    fourierModeₗᵢ H γ v =
      Lp.multiplicationOperator (dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)
        (Lp.const 2 (TauCeti.haarProb (PontryaginDual Γ)) v) := by rfl

/-- Almost-everywhere evaluation of `fourierModeₗᵢ H γ v`. -/
theorem coeFn_fourierModeₗᵢ {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (γ : Γ) (v : H) :
    (fourierModeₗᵢ H γ v : PontryaginDual Γ → H) =ᵐ[TauCeti.haarProb (PontryaginDual Γ)]
      fun α ↦ dualEvalChar γ α • v := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  filter_upwards [Lp.multiplicationOperator_ae (dualEvalLp (μ := μ) γ) (Lp.const 2 μ v),
    coeFn_dualEvalLp (μ := μ) γ, Lp.coeFn_const 2 μ v] with α h₁ h₂ h₃
  rw [fourierModeₗᵢ_apply, h₁, h₂, h₃, Function.const_apply]

/-- Product law for `fourierModeₗᵢ`: mode `γ₁ * γ₂` is multiplication by `dualEvalLp γ₁` applied to
mode `γ₂`. -/
theorem fourierModeₗᵢ_mul {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (γ₁ γ₂ : Γ) (v : H) :
    fourierModeₗᵢ H (γ₁ * γ₂) v =
      Lp.multiplicationOperator (dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ₁)
        (fourierModeₗᵢ H γ₂ v) := by
  rw [fourierModeₗᵢ_apply, fourierModeₗᵢ_apply, dualEvalLp_mul,
    ← Lp.multiplicationOperator_comp_multiplicationOperator, ContinuousLinearMap.comp_apply]

variable {Γ : Type*} [Group Γ] [IsMulCommutative Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma orthogonalFamily_fourierModeₗᵢ :
    OrthogonalFamily ℂ (fun _ : Γ ↦ H) (fourierModeₗᵢ H) := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  intro γ₁ γ₂ hne u v
  rw [L2.inner_def]
  have hae : (fun α ↦ ⟪fourierModeₗᵢ H γ₁ u α, fourierModeₗᵢ H γ₂ v α⟫_ℂ) =ᵐ[μ]
      fun α ↦ ⟪ContinuousMap.toLp 2 μ ℂ (dualEvalChar γ₁) α,
        ContinuousMap.toLp 2 μ ℂ (dualEvalChar γ₂) α⟫_ℂ * ⟪u, v⟫_ℂ := by
    filter_upwards [coeFn_fourierModeₗᵢ H γ₁ u, coeFn_fourierModeₗᵢ H γ₂ v,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (dualEvalChar γ₁),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (dualEvalChar γ₂)] with α h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, inner_smul_left, inner_smul_right, RCLike.inner_apply, ← RCLike.star_def]
    ring
  rw [integral_congr_ae hae, integral_mul_const, ← L2.inner_def,
    orthonormal_dualEvalChar_toLp.2 hne, zero_mul]

variable (Γ H) in
/-- **Vector-valued discrete Pontryagin Plancherel isomorphism**: for any discrete commutative
group `Γ` and complex Hilbert space `H`, summing vector Fourier modes identifies `ℓ²(Γ; H)`
unitarily with `L²(PontryaginDual Γ; H)`. -/
def discreteFourierVecEquiv [CompleteSpace H] :
    lp (fun _ : Γ ↦ H) 2 ≃ₗᵢ[ℂ] Lp H 2 (TauCeti.haarProb (PontryaginDual Γ)) := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  let Φ := (orthogonalFamily_fourierModeₗᵢ (Γ := Γ) (H := H)).linearIsometry
  have hclosed : IsClosed (Φ.range : Set (Lp H 2 μ)) :=
    Φ.isometry.isUniformInducing.isComplete_range.isClosed
  refine LinearIsometryEquiv.ofSurjective Φ fun F ↦ ?_
  change F ∈ Φ.range
  refine @Lp.induction _ _ _ _ 2 μ _ ENNReal.ofNat_ne_top (fun G ↦ G ∈ Φ.range) ?_ ?_ hclosed F
  · intro v s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    let L : ℂ →L[ℂ] H := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    let Tv : Lp ℂ 2 μ →L[ℂ] Lp H 2 μ := L.compLpL 2 μ
    let φ : Lp ℂ 2 μ := indicatorConstLp 2 hs hμs.ne (1 : ℂ)
    have hTv_eq : Tv φ = indicatorConstLp 2 hs hμs.ne v := by
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) L φ,
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs.ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hs) (hμs := hμs.ne) (c := v)]
        with α h₁ h₂ h₃
      rw [h₁, h₂, h₃]
      by_cases hα : α ∈ s <;> simp [L, hα]
    rw [← hTv_eq]
    have hsum := Tv.hasSum ((dualEvalHilbertBasis Γ).hasSum_repr φ)
    have hterm : ∀ γ : Γ,
        Tv (((dualEvalHilbertBasis Γ).repr φ γ) • dualEvalHilbertBasis Γ γ) =
          fourierModeₗᵢ H γ (((dualEvalHilbertBasis Γ).repr φ γ) • v) := fun γ ↦ by
      set c := (dualEvalHilbertBasis Γ).repr φ γ
      apply Lp.ext
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) L
          (c • dualEvalHilbertBasis Γ γ),
        Lp.coeFn_smul c (dualEvalHilbertBasis Γ γ), coeFn_dualEvalHilbertBasis γ,
        coeFn_fourierModeₗᵢ H γ (c • v)] with α h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.smul_apply, h₃, h₄]
      simp [L, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm c, mul_smul]
    refine hclosed.mem_of_tendsto hsum (Eventually.of_forall fun s' ↦ ?_)
    refine sum_mem fun γ _ ↦ ?_
    rw [hterm γ]
    classical
    exact ⟨lp.single 2 γ (((dualEvalHilbertBasis Γ).repr φ γ) • v),
      (orthogonalFamily_fourierModeₗᵢ (Γ := Γ) (H := H)).linearIsometry_apply_single _⟩
  · intro f g _ _ _ hf hg
    exact add_mem hf hg

/-- Unconditional `L²` Fourier series expansion of `discreteFourierVecEquiv Γ H c`. -/
theorem hasSum_discreteFourierVecEquiv [CompleteSpace H] (c : lp (fun _ : Γ ↦ H) 2) :
    HasSum (fun γ : Γ ↦ fourierModeₗᵢ H γ (c γ)) (discreteFourierVecEquiv Γ H c) :=
  (orthogonalFamily_fourierModeₗᵢ (Γ := Γ) (H := H)).hasSum_linearIsometry c

/-- Action of `discreteFourierVecEquiv` on a single basis vector `lp.single 2 γ v`. -/
@[simp, grind =]
theorem discreteFourierVecEquiv_single [CompleteSpace H] [DecidableEq Γ] (γ : Γ) (v : H) :
    discreteFourierVecEquiv Γ H (lp.single 2 γ v) = fourierModeₗᵢ H γ v :=
  (orthogonalFamily_fourierModeₗᵢ (Γ := Γ) (H := H)).linearIsometry_apply_single v

/-- Left-translating `c ∈ ℓ²(Γ; H)` by `γ₀` intertwines under `discreteFourierVecEquiv` with
multiplication by `dualEvalLp γ₀`. -/
theorem discreteFourierVecEquiv_leftTranslation [CompleteSpace H] (γ₀ : Γ)
    (c : lp (fun _ : Γ ↦ H) 2) :
    discreteFourierVecEquiv Γ H (lp.leftTranslation 2 ℂ γ₀ c) =
      Lp.multiplicationOperator (dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ₀)
        (discreteFourierVecEquiv Γ H c) := by
  set μ := TauCeti.haarProb (PontryaginDual Γ)
  have h1 : HasSum (fun γ : Γ ↦ fourierModeₗᵢ H (γ₀ * γ) (c γ))
      (discreteFourierVecEquiv Γ H (lp.leftTranslation 2 ℂ γ₀ c)) := by
    refine ((Equiv.mulLeft γ₀).hasSum_iff.mpr
      (hasSum_discreteFourierVecEquiv (lp.leftTranslation 2 ℂ γ₀ c))).congr_fun fun γ ↦ ?_
    simp [lp.leftTranslation_apply]
  have h2 : HasSum (fun γ : Γ ↦ fourierModeₗᵢ H (γ₀ * γ) (c γ))
      (Lp.multiplicationOperator (dualEvalLp (μ := μ) γ₀) (discreteFourierVecEquiv Γ H c)) :=
    ((Lp.multiplicationOperator (dualEvalLp (μ := μ) γ₀)).hasSum
      (hasSum_discreteFourierVecEquiv c)).congr_fun fun γ ↦ fourierModeₗᵢ_mul H γ₀ γ (c γ)
  exact h1.unique h2

end VectorValuedPlancherel

end PontryaginDual

namespace MeasureTheory

/-! ### Section 4: Coset `L²` Decomposition and Unitary Group Zak Transform -/

section GroupZakTransform

private lemma quasiMeasurePreserving_prodMk_left {I Q : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Q] (ν : Measure Q) [SFinite ν] (i : I) :
    QuasiMeasurePreserving (Prod.mk i) ν ((Measure.count : Measure I).prod ν) := by
  have hm : Measurable (Prod.mk i : Q → I × Q) := measurable_const.prodMk measurable_id
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hπs ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  rw [Measure.prod_apply hs, lintegral_count, tsum_eq_zero_iff] at hπs
  exact hπs i

private lemma ae_count_prod_iff {I Q : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Q] (ν : Measure Q) [SFinite ν]
    {P : I × Q → Prop} :
    (∀ᵐ p ∂(Measure.count : Measure I).prod ν, P p) ↔ ∀ i : I, ∀ᵐ q ∂ν, P (i, q) := by
  refine ⟨fun h i ↦ (quasiMeasurePreserving_prodMk_left ν i).ae h, fun h ↦ ?_⟩
  rw [ae_iff]
  let N : I → Set Q := fun i ↦ toMeasurable ν {q | ¬ P (i, q)}
  have hN0 : ∀ i : I, ν (N i) = 0 := fun i ↦ by
    rw [measure_toMeasurable]; exact ae_iff.mp (h i)
  have hsub : {p : I × Q | ¬ P p} ⊆ ⋃ i : I, ({i} ×ˢ N i) := by
    rintro ⟨i, q⟩ hnq
    exact mem_iUnion.mpr ⟨i, rfl, subset_toMeasurable ν {q' | ¬ P (i, q')} hnq⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [Measure.prod_prod, hN0 i, mul_zero]

private lemma l2_ofReal_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ‖(f : X → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hlt : eLpNorm f 2 μ < ∞ := Lp.eLpNorm_lt_top f
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    eLpNorm'_eq_lintegral_eNorm] at hlt
  simp only [ENNReal.toReal_ofNat, one_div] at hlt
  have hfin : (∫⁻ x, ‖(f : X → ℂ) x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ∞ :=
    ((ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 2⁻¹)).mp hlt).ne
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f),
    eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.ofReal_toReal hfin]

private lemma slice_memLp {I Q : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Q] (ν : Measure Q) [SFinite ν]
    (F : Lp ℂ 2 ((Measure.count : Measure I).prod ν)) (i : I) :
    MemLp (fun q ↦ (F : I × Q → ℂ) (i, q)) 2 ν := by
  have haesm : AEStronglyMeasurable (fun q ↦ (F : I × Q → ℂ) (i, q)) ν :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving (quasiMeasurePreserving_prodMk_left ν i)
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top haesm, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hlt : ∫⁻ q, ‖(F : I × Q → ℂ) (i, q)‖ₑ ^ (2 : ℝ) ∂ν < ∞ :=
    calc ∫⁻ q, ‖(F : I × Q → ℂ) (i, q)‖ₑ ^ (2 : ℝ) ∂ν
        ≤ ∑' j : I, ∫⁻ q, ‖(F : I × Q → ℂ) (j, q)‖ₑ ^ (2 : ℝ) ∂ν :=
          le_tsum (fun j : I ↦ ∫⁻ q, ‖(F : I × Q → ℂ) (j, q)‖ₑ ^ (2 : ℝ) ∂ν) i
      _ = ∫⁻ p, ‖(F : I × Q → ℂ) p‖ₑ ^ (2 : ℝ) ∂(Measure.count : Measure I).prod ν := by
        rw [← lintegral_count,
          ← lintegral_prod _ ((Lp.aestronglyMeasurable F).eNorm.pow_const _)]
      _ = ENNReal.ofReal (‖F‖ ^ 2) := (l2_ofReal_norm_sq F).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private lemma memℓp_slice {I Q : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Q] (ν : Measure Q) [SFinite ν]
    (F : Lp ℂ 2 ((Measure.count : Measure I).prod ν)) :
    Memℓp (fun i : I ↦ (slice_memLp ν F i).toLp (fun q ↦ (F : I × Q → ℂ) (i, q))) 2 := by
  let s : I → Lp ℂ 2 ν := fun i ↦ (slice_memLp ν F i).toLp (fun q ↦ (F : I × Q → ℂ) (i, q))
  have hs_norm : ∀ i : I,
      ENNReal.ofReal (‖s i‖ ^ 2) = ∫⁻ q, ‖(F : I × Q → ℂ) (i, q)‖ₑ ^ (2 : ℝ) ∂ν := fun i ↦ by
    rw [l2_ofReal_norm_sq (s i)]
    refine lintegral_congr_ae ((slice_memLp ν F i).coeFn_toLp.mono fun q hq ↦ ?_)
    change ‖(s i : Q → ℂ) q‖ₑ ^ (2 : ℝ) = ‖(F : I × Q → ℂ) (i, q)‖ₑ ^ (2 : ℝ)
    rw [hq]
  have htsum : (∑' i : I, ENNReal.ofReal (‖s i‖ ^ 2)) = ENNReal.ofReal (‖F‖ ^ 2) := by
    simp_rw [hs_norm]
    rw [← lintegral_count,
      ← lintegral_prod _ ((Lp.aestronglyMeasurable F).eNorm.pow_const _),
      l2_ofReal_norm_sq F]
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hsum := ENNReal.summable_toReal (htsum.trans_lt ENNReal.ofReal_lt_top).ne
  convert hsum using 1
  ext i
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofNat, Real.rpow_ofNat]

private def lpCountProdEquiv {I Q : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Q] (ν : Measure Q) [SFinite ν] :
    Lp ℂ 2 ((Measure.count : Measure I).prod ν) ≃ₗᵢ[ℂ] lp (fun _ : I ↦ Lp ℂ 2 ν) 2 := by
  set π : Measure (I × Q) := (Measure.count : Measure I).prod ν
  let Φ : Lp ℂ 2 π →ₗᵢ[ℂ] lp (fun _ : I ↦ Lp ℂ 2 ν) 2 :=
    { toFun := fun F ↦
        ⟨fun i ↦ (slice_memLp ν F i).toLp (fun q ↦ (F : I × Q → ℂ) (i, q)), memℓp_slice ν F⟩
      map_add' := fun F₁ F₂ ↦ by
        refine lp.ext (funext fun i ↦ Lp.ext ?_)
        filter_upwards [(slice_memLp ν (F₁ + F₂) i).coeFn_toLp,
          Lp.coeFn_add ((slice_memLp ν F₁ i).toLp _) ((slice_memLp ν F₂ i).toLp _),
          (slice_memLp ν F₁ i).coeFn_toLp, (slice_memLp ν F₂ i).coeFn_toLp,
          (ae_count_prod_iff ν).mp (Lp.coeFn_add F₁ F₂) i] with q h₁ h₂ h₃ h₄ h₅
        change ((slice_memLp ν (F₁ + F₂) i).toLp _ : Q → ℂ) q =
          (((slice_memLp ν F₁ i).toLp _ + (slice_memLp ν F₂ i).toLp _ : Lp ℂ 2 ν) : Q → ℂ) q
        rw [h₁, h₅, Pi.add_apply, h₂, Pi.add_apply, h₃, h₄]
      map_smul' := fun c F ↦ by
        refine lp.ext (funext fun i ↦ Lp.ext ?_)
        filter_upwards [(slice_memLp ν (c • F) i).coeFn_toLp,
          Lp.coeFn_smul c ((slice_memLp ν F i).toLp _),
          (slice_memLp ν F i).coeFn_toLp,
          (ae_count_prod_iff ν).mp (Lp.coeFn_smul c F) i] with q h₁ h₂ h₃ h₄
        change ((slice_memLp ν (c • F) i).toLp _ : Q → ℂ) q =
          ((c • (slice_memLp ν F i).toLp _ : Lp ℂ 2 ν) : Q → ℂ) q
        rw [h₁, h₄, Pi.smul_apply, h₂, Pi.smul_apply, h₃]
      norm_map' := fun F ↦ by
        let s : I → Lp ℂ 2 ν := fun i ↦ (slice_memLp ν F i).toLp (fun q ↦ (F : I × Q → ℂ) (i, q))
        change ‖(⟨s, memℓp_slice ν F⟩ : lp (fun _ : I ↦ Lp ℂ 2 ν) 2)‖ = ‖F‖
        have hs_norm : ∀ i : I,
            ENNReal.ofReal (‖s i‖ ^ 2) = ∫⁻ q, ‖(F : I × Q → ℂ) (i, q)‖ₑ ^ (2 : ℝ) ∂ν := fun i ↦ by
          rw [l2_ofReal_norm_sq (s i)]
          refine lintegral_congr_ae ((slice_memLp ν F i).coeFn_toLp.mono fun q hq ↦ ?_)
          change ‖(s i : Q → ℂ) q‖ₑ ^ (2 : ℝ) = ‖(F : I × Q → ℂ) (i, q)‖ₑ ^ (2 : ℝ)
          rw [hq]
        have hsum_real : Summable fun i : I ↦ ‖s i‖ ^ 2 := by
          have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
            (memℓp_slice ν F)
          convert hs with i
          rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
        have htsum : ENNReal.ofReal (∑' i : I, ‖s i‖ ^ 2) = ENNReal.ofReal (‖F‖ ^ 2) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_real]
          simp_rw [hs_norm]
          rw [← lintegral_count,
            ← lintegral_prod _ ((Lp.aestronglyMeasurable F).eNorm.pow_const _),
            l2_ofReal_norm_sq F]
        have hsq : ∑' i : I, ‖s i‖ ^ 2 = ‖F‖ ^ 2 := by
          have h := congrArg ENNReal.toReal htsum
          rwa [ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
            ENNReal.toReal_ofReal (sq_nonneg _)] at h
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simp only [lp.coe_mk, ENNReal.toReal_ofNat, one_div]
        have hconv : (∑' i : I, ‖s i‖ ^ (2 : ℝ)) = ‖F‖ ^ 2 := by
          simpa using hsq
        rw [hconv, ← Real.rpow_natCast ‖F‖ 2, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ two_ne_zero, Real.rpow_one] }
  refine LinearIsometryEquiv.ofSurjective Φ fun c ↦ ?_
  let g : I → Q → ℂ := fun i ↦ (Lp.aestronglyMeasurable (c i)).mk (c i)
  have hg_meas : ∀ i : I, Measurable (g i) :=
    fun i ↦ (Lp.aestronglyMeasurable (c i)).stronglyMeasurable_mk.measurable
  have hg_ae : ∀ i : I, g i =ᵐ[ν] c i := fun i ↦ (Lp.aestronglyMeasurable (c i)).ae_eq_mk.symm
  let G : I × Q → ℂ := fun p ↦ g p.1 p.2
  have hG_meas : Measurable G := fun s hs ↦ by
    have hpre : G ⁻¹' s = ⋃ i : I, ({i} ×ˢ (g i ⁻¹' s)) := by
      ext ⟨i, q⟩; simp [G]
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.of_discrete.prod (hg_meas i hs)
  have hsum_c : Summable fun i : I ↦ ‖c i‖ ^ 2 := by
    have hs := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.memℓp
    convert hs with i
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  have hG_lt : eLpNorm G 2 π < ∞ := by
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hG_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    rw [lintegral_prod _ (hG_meas.eNorm.pow_const _).aemeasurable, lintegral_count]
    have hterm : ∀ i : I, ∫⁻ q, ‖G (i, q)‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (‖c i‖ ^ 2) := fun i ↦ by
      rw [l2_ofReal_norm_sq (c i)]
      exact lintegral_congr_ae ((hg_ae i).mono fun q hq ↦ by simp [G, hq])
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_c]
    exact ENNReal.ofReal_ne_top
  have hG_mem : MemLp G 2 π := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr hG_lt
  refine ⟨hG_mem.toLp G, lp.ext (funext fun i ↦ Lp.ext ?_)⟩
  filter_upwards [(slice_memLp ν (hG_mem.toLp G) i).coeFn_toLp,
    (ae_count_prod_iff ν).mp hG_mem.coeFn_toLp i, hg_ae i] with q h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃

private lemma coeFn_lpCountProdEquiv_apply {I Q : Type*} [Countable I] [MeasurableSpace I]
    [DiscreteMeasurableSpace I] [MeasurableSpace Q] (ν : Measure Q) [SFinite ν]
    (F : Lp ℂ 2 ((Measure.count : Measure I).prod ν)) (i : I) :
    ((lpCountProdEquiv ν F i : Lp ℂ 2 ν) : Q → ℂ) =ᵐ[ν]
      fun q ↦ (F : I × Q → ℂ) (i, q) :=
  (slice_memLp ν F i).coeFn_toLp

private lemma countable_discrete_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    Countable Γ := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense Γ
  have hsu : s = univ := by
    rw [← (isClosed_discrete s).closure_eq, hsd.closure_eq]
  rw [hsu] at hsc
  exact countable_univ_iff.mp hsc

private lemma discreteMeasurableSpace_discrete_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    DiscreteMeasurableSpace Γ := by
  have _ : Countable Γ := countable_discrete_subgroup Γ
  have _ : BorelSpace Γ := Subtype.borelSpace _
  infer_instance

section AmbientGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The right-coset quotient `Γ \ G` of a second-countable Borel topological group `G` by a
discrete subgroup `Γ` has a countably generated `σ`-algebra, making `L²(Γ \ G, rightCosetMeasure)`
automatically second-countable and separable when `μG` is `σ`-finite. -/
instance instCountablyGeneratedRightCosetQuotient (Γ : Subgroup G) [DiscreteTopology Γ] :
    MeasurableSpace.CountablyGenerated (RightCosetQuotient Γ) where
  isCountablyGenerated := by
    obtain ⟨b, hbc, hb⟩ :=
      (inferInstance : MeasurableSpace.CountablyGenerated G).isCountablyGenerated
    refine ⟨(fun t ↦ borelRightCosetSection Γ ⁻¹' t) '' b, hbc.image _, ?_⟩
    rw [← MeasurableSpace.comap_generateFrom, ← hb]
    ext s
    constructor
    · intro hs
      refine ⟨rightCosetMk Γ ⁻¹' s, hs.preimage (measurable_rightCosetMk Γ), ?_⟩
      ext q
      simp [rightCosetMk_borelRightCosetSection]
    · rintro ⟨t, ht, rfl⟩
      exact ht.preimage (measurable_borelRightCosetSection Γ)

/-- **Fubini coset `L²` unitary decomposition**: for any discrete subgroup `Γ ≤ G` and `σ`-finite
left `Γ`-invariant Borel measure `μG`, disintegrating along `borelRightCosetSection Γ` identifies
`L²(G, μG)` unitarily with `ℓ²(Γ; L²(Γ \ G, rightCosetMeasure Γ μG))`. -/
def l2CosetDecompEquiv (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G) [SigmaFinite μG]
    [SMulInvariantMeasure Γ G μG] :
    Lp ℂ 2 μG ≃ₗᵢ[ℂ] lp (fun _ : Γ ↦ Lp ℂ 2 (rightCosetMeasure Γ μG)) 2 :=
  let _ : Countable Γ := countable_discrete_subgroup Γ
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  (Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_borelRightCosetMeasurableEquiv_symm Γ μG)
    (measurePreserving_borelRightCosetMeasurableEquiv Γ μG)
    (Eventually.of_forall (borelRightCosetMeasurableEquiv Γ).symm_apply_apply)).trans
    (lpCountProdEquiv (rightCosetMeasure Γ μG))

/-- Almost-everywhere coset-slice formula for `l2CosetDecompEquiv`: at `γ : Γ`, the slice
`l2CosetDecompEquiv Γ μG f γ` agrees `rightCosetMeasure`-almost everywhere with
`q ↦ f (γ * borelRightCosetSection Γ q)`. -/
theorem coeFn_l2CosetDecompEquiv_apply (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G)
    [SigmaFinite μG] [SMulInvariantMeasure Γ G μG] (f : Lp ℂ 2 μG) (γ : Γ) :
    ((l2CosetDecompEquiv Γ μG f γ : Lp ℂ 2 (rightCosetMeasure Γ μG)) :
        RightCosetQuotient Γ → ℂ) =ᵐ[rightCosetMeasure Γ μG]
      fun q ↦ (f : G → ℂ) ((γ : G) * borelRightCosetSection Γ q) := by
  let _ : Countable Γ := countable_discrete_subgroup Γ
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  set ν := rightCosetMeasure Γ μG
  let F := Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_borelRightCosetMeasurableEquiv_symm Γ μG)
    (measurePreserving_borelRightCosetMeasurableEquiv Γ μG)
    (Eventually.of_forall (borelRightCosetMeasurableEquiv Γ).symm_apply_apply) f
  have hF_ae : (F : Γ × RightCosetQuotient Γ → ℂ) =ᵐ[(Measure.count : Measure Γ).prod ν]
      (f : G → ℂ) ∘ (borelRightCosetMeasurableEquiv Γ).symm :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_borelRightCosetMeasurableEquiv_symm Γ μG)
      (measurePreserving_borelRightCosetMeasurableEquiv Γ μG)
      (Eventually.of_forall (borelRightCosetMeasurableEquiv Γ).symm_apply_apply) f
  filter_upwards [coeFn_lpCountProdEquiv_apply ν F γ, (ae_count_prod_iff ν).mp hF_ae γ]
    with q h₁ h₂
  simp only [Function.comp_apply, borelRightCosetMeasurableEquiv_symm_apply] at h₂
  exact h₁.trans h₂

/-- Intertwining of `l2CosetDecompEquiv` with `Lp.leftTranslation`: left-translating `f` by
`γ₀ ∈ Γ` shifts its coset slice sequence by `lp.leftTranslation 2 ℂ γ₀`. -/
theorem l2CosetDecompEquiv_leftTranslation (Γ : Subgroup G) [DiscreteTopology Γ] (μG : Measure G)
    [SigmaFinite μG] [μG.IsMulLeftInvariant] (γ₀ : Γ) (f : Lp ℂ 2 μG) :
    let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
    l2CosetDecompEquiv Γ μG (Lp.leftTranslation μG 2 ℂ (γ₀ : G) f) =
      lp.leftTranslation 2 ℂ γ₀ (l2CosetDecompEquiv Γ μG f) := by
  let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
  let _ : Countable Γ := countable_discrete_subgroup Γ
  let _ : DiscreteMeasurableSpace Γ := discreteMeasurableSpace_discrete_subgroup Γ
  set ν := rightCosetMeasure Γ μG
  have hpull :
      (Lp.leftTranslation μG 2 ℂ (γ₀ : G) f : G → ℂ) ∘ (borelRightCosetMeasurableEquiv Γ).symm =ᵐ[
        (Measure.count : Measure Γ).prod ν]
      (fun x ↦ (f : G → ℂ) ((γ₀ : G)⁻¹ * x)) ∘ (borelRightCosetMeasurableEquiv Γ).symm :=
    (measurePreserving_borelRightCosetMeasurableEquiv_symm Γ μG).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_leftTranslation (μ := μG) (p := 2) (𝕜 := ℂ) (γ₀ : G) f)
  refine lp.ext (funext fun γ ↦ Lp.ext ?_)
  filter_upwards
    [coeFn_l2CosetDecompEquiv_apply Γ μG (Lp.leftTranslation μG 2 ℂ (γ₀ : G) f) γ,
    (ae_count_prod_iff ν).mp hpull γ,
    coeFn_l2CosetDecompEquiv_apply Γ μG f (γ₀⁻¹ * γ)] with q h₁ h₂ h₃
  simp only [Function.comp_apply, borelRightCosetMeasurableEquiv_symm_apply] at h₂
  rw [lp.leftTranslation_apply, smul_eq_mul, h₁, h₂, ← mul_assoc, ← Subgroup.coe_inv,
    ← Subgroup.coe_mul]
  exact h₃.symm

/-- **Unitary group Zak transform** `𝒵 : L²(G, μG) ≃ₗᵢ[ℂ] L²(PontryaginDual Γ; L²(Γ \ G))` for a
discrete commutative subgroup `Γ` of a second-countable Borel topological group `G` equipped with a
`σ`-finite left-invariant Borel measure `μG`. -/
def groupZakTransform (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant] :
    Lp ℂ 2 μG ≃ₗᵢ[ℂ]
      Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2 (TauCeti.haarProb (PontryaginDual Γ)) :=
  let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
  (l2CosetDecompEquiv Γ μG).trans
    (PontryaginDual.discreteFourierVecEquiv Γ (Lp ℂ 2 (rightCosetMeasure Γ μG)))

/-- Factorized definition of `groupZakTransform` through `l2CosetDecompEquiv` and
`PontryaginDual.discreteFourierVecEquiv`. -/
theorem groupZakTransform_apply (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant] (f : Lp ℂ 2 μG) :
    let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
    groupZakTransform Γ μG f =
      PontryaginDual.discreteFourierVecEquiv Γ (Lp ℂ 2 (rightCosetMeasure Γ μG))
        (l2CosetDecompEquiv Γ μG f) := by rfl

/-- Unconditional `L²` Fourier-coset expansion of `groupZakTransform Γ μG f`. -/
theorem hasSum_groupZakTransform (Γ : Subgroup G) [DiscreteTopology Γ] [IsMulCommutative Γ]
    [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant] (f : Lp ℂ 2 μG) :
    let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
    HasSum
      (fun γ : Γ ↦
        PontryaginDual.fourierModeₗᵢ (Lp ℂ 2 (rightCosetMeasure Γ μG)) γ
          (l2CosetDecompEquiv Γ μG f γ))
      (groupZakTransform Γ μG f) :=
  let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
  PontryaginDual.hasSum_discreteFourierVecEquiv (l2CosetDecompEquiv Γ μG f)

/-- **Zak left-translation intertwining theorem**: for every `γ ∈ Γ` and `f ∈ L²(G, μG)`, the group
Zak transform converts left translation `L_γ f` into multiplication by the evaluation character
`PontryaginDual.dualEvalLp γ`. -/
@[simp, grind =]
theorem groupZakTransform_leftTranslation (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant] (γ : Γ) (f : Lp ℂ 2 μG) :
    groupZakTransform Γ μG (Lp.leftTranslation μG 2 ℂ (γ : G) f) =
      Lp.multiplicationOperator
        (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ)
        (groupZakTransform Γ μG f) := by
  let _ : SMulInvariantMeasure Γ G μG := ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : G) s⟩
  rw [groupZakTransform_apply, l2CosetDecompEquiv_leftTranslation,
    PontryaginDual.discreteFourierVecEquiv_leftTranslation, ← groupZakTransform_apply]

/-- Inverse intertwining formula for `(groupZakTransform Γ μG).symm` and multiplication by
`PontryaginDual.dualEvalLp γ`. -/
@[simp, grind =]
theorem groupZakTransform_symm_multiplicationOperator (Γ : Subgroup G) [DiscreteTopology Γ]
    [IsMulCommutative Γ] [MeasurableSpace (PontryaginDual Γ)] [BorelSpace (PontryaginDual Γ)]
    (μG : Measure G) [SigmaFinite μG] [μG.IsMulLeftInvariant] (γ : Γ)
    (F : Lp (Lp ℂ 2 (rightCosetMeasure Γ μG)) 2 (TauCeti.haarProb (PontryaginDual Γ))) :
    (groupZakTransform Γ μG).symm
        (Lp.multiplicationOperator
          (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ) F) =
      Lp.leftTranslation μG 2 ℂ (γ : G) ((groupZakTransform Γ μG).symm F) := by
  apply (groupZakTransform Γ μG).injective
  rw [LinearIsometryEquiv.apply_symm_apply, groupZakTransform_leftTranslation,
    LinearIsometryEquiv.apply_symm_apply]

end AmbientGroup

end GroupZakTransform

/-! ### Section 5: Concrete Non-Degenerate Euclidean Lattice Witness -/

section Witness

private lemma discreteTopology_int_multiplicativeReal :
    DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))) := by
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff]
  refine ⟨Multiplicative.toAdd ⁻¹' Ioo (-1 : ℝ) 1,
    isOpen_Ioo.preimage Homeomorph.ofAdd.symm.continuous, ?_⟩
  ext ⟨g, hg⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  simp only [mem_preimage, mem_Ioo, mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one,
    ← ofAdd_zsmul, zsmul_eq_mul, mul_one, toAdd_ofAdd, ofAdd_eq_one, Int.cast_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hk ↦ by simp [hk]⟩
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < 1 := by exact_mod_cast h2
  omega

/-- Concrete non-degeneracy and shift-orthogonality witness for `groupZakTransform` on the group
`G = Multiplicative ℝ` with Haar measure and discrete lattice `Γ = ℤ`: the indicator of `[0, 1)`
maps to a unit vector in `L²(Γ̂; L²(ℤ \ ℝ))` that is orthogonal to its modulation by the generator
character `PontryaginDual.dualEvalLp γ₁`. -/
theorem groupZakTransform_indicator_multiplicativeReal_witness :
    ∃ (_ : DiscreteTopology (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))))
      (μG : Measure (Multiplicative ℝ)) (_ : SigmaFinite μG) (_ : μG.IsMulLeftInvariant),
      let Γ : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
      let _ : MeasurableSpace (PontryaginDual Γ) := borel (PontryaginDual Γ)
      let _ : BorelSpace (PontryaginDual Γ) := ⟨rfl⟩
      μG (Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1) = 1 ∧
        ∃ (f : Lp ℂ 2 μG) (γ₁ : Γ),
          ‖groupZakTransform Γ μG f‖ = 1 ∧
            ⟪Lp.multiplicationOperator
                (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ₁)
                (groupZakTransform Γ μG f),
              groupZakTransform Γ μG f⟫_ℂ = 0 := by
  let Γ : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))
  let _ : DiscreteTopology Γ := discreteTopology_int_multiplicativeReal
  let μG : Measure (Multiplicative ℝ) := ((volume : Measure ℝ) : Measure (Multiplicative ℝ))
  let hsf : SigmaFinite μG := inferInstance
  let hinv : μG.IsMulLeftInvariant := inferInstance
  let _ : MeasurableSpace (PontryaginDual Γ) := borel (PontryaginDual Γ)
  have _ : BorelSpace (PontryaginDual Γ) := ⟨rfl⟩
  let _ : SMulInvariantMeasure Γ (Multiplicative ℝ) μG :=
    ⟨fun γ s _ ↦ measure_preimage_mul μG (γ : Multiplicative ℝ) s⟩
  let s : Set (Multiplicative ℝ) := Multiplicative.toAdd ⁻¹' Ico (0 : ℝ) 1
  have hs : MeasurableSet s :=
    measurableSet_Ico.preimage Homeomorph.ofAdd.symm.continuous.measurable
  have hμs_eq : μG s = 1 := by
    change volume (Ico (0 : ℝ) 1) = 1
    simp [Real.volume_Ico]
  have hμs : μG s ≠ ∞ := by simp [hμs_eq]
  let f : Lp ℂ 2 μG := indicatorConstLp 2 hs hμs (1 : ℂ)
  let γ₁ : Γ := ⟨Multiplicative.ofAdd (1 : ℝ), Subgroup.mem_zpowers _⟩
  have hnorm : ‖groupZakTransform Γ μG f‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp [Measure.real, hμs_eq]
  have horth :
      ⟪Lp.multiplicationOperator
          (PontryaginDual.dualEvalLp (μ := TauCeti.haarProb (PontryaginDual Γ)) γ₁)
          (groupZakTransform Γ μG f),
        groupZakTransform Γ μG f⟫_ℂ = 0 := by
    rw [← groupZakTransform_leftTranslation, LinearIsometryEquiv.inner_map_map, L2.inner_def]
    have hae : (fun x ↦
        ⟪(Lp.leftTranslation μG 2 ℂ (γ₁ : Multiplicative ℝ) f : Multiplicative ℝ → ℂ) x,
          (f : Multiplicative ℝ → ℂ) x⟫_ℂ) =ᵐ[μG] 0 := by
      filter_upwards
        [Lp.coeFn_leftTranslation (μ := μG) (p := 2) (𝕜 := ℂ) (γ₁ : Multiplicative ℝ) f,
        indicatorConstLp_coeFn (p := 2) (μ := μG) (hs := hs) (hμs := hμs) (c := (1 : ℂ)),
        (measurePreserving_mul_left μG (γ₁ : Multiplicative ℝ)⁻¹).quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (μ := μG) (hs := hs) (hμs := hμs) (c := (1 : ℂ)))]
        with x h₁ h₂ h₃
      rw [h₁, h₂, show (f : Multiplicative ℝ → ℂ) ((γ₁ : Multiplicative ℝ)⁻¹ * x) =
          s.indicator (fun _ ↦ (1 : ℂ)) ((γ₁ : Multiplicative ℝ)⁻¹ * x) from h₃]
      by_cases hx : x ∈ s
      · have hx' : (γ₁ : Multiplicative ℝ)⁻¹ * x ∉ s := by
          change -1 + Multiplicative.toAdd x ∉ Ico (0 : ℝ) 1
          change Multiplicative.toAdd x ∈ Ico (0 : ℝ) 1 at hx
          intro hmem
          linarith [hx.2, hmem.1]
        simp [hx, hx']
      · simp [hx]
    rw [integral_congr_ae hae]
    simp
  exact ⟨discreteTopology_int_multiplicativeReal, μG, hsf, hinv, hμs_eq, f, γ₁, hnorm, horth⟩

end Witness

end MeasureTheory

end
