module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Metrizable.Urysohn

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.ConditionalProbability

/-!
# Multivariate Regular Variation: Punctured Space, Tail Measures, and Portmanteau Scaling

This module sets up the foundational geometry and Portmanteau theory for multivariate regular
variation $Z \in \mathrm{RV}(\nu, \alpha)$ on `EuclideanSpace ℝ (Fin d)`. It is imported by
`PaperLib.Probability.RegularVariation.Multivariate` for linear equivariance, conditional weak
convergence, and separation witnesses.

## Main declarations

* `ProbabilityTheory.PuncturedERealSpace`, `ProbabilityTheory.ofEuclideanNE`,
  `ProbabilityTheory.infiniteLocus`, `ProbabilityTheory.preimageEuclidean`,
  `ProbabilityTheory.imageEuclidean`, `ProbabilityTheory.posScale`,
  `ProbabilityTheory.isCompact_closure_imageEuclidean`: LCSC metrizable Borel structure on
  $[-\infty, \infty]^d \setminus \{0\}$, open Euclidean embedding, positive scaling
  homeomorphisms, and compactness characterization away from `0`.
* `ProbabilityTheory.rescaledTailMeasure`, `ProbabilityTheory.IsHomogeneousTailMeasure`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying`: rescaled empirical tail Radon measures,
  $(-\alpha)$-homogeneous tail measures, and multivariate regular variation.
* `ProbabilityTheory.infiniteLocus_measure_zero`, `ProbabilityTheory.tailMeasureEuclidean`,
  `ProbabilityTheory.isRegularlyVarying_norm_tail`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.integrable_norm_rpow`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.le_liminf_tail_ratio`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.limsup_tail_ratio_le`,
  `ProbabilityTheory.IsVaguelyRegularlyVarying.tendsto_tail_ratio`: nullity of the infinite
  locus, induced Borel tail measure on $\mathbb{R}^d$, Portmanteau tail-scaling bounds, norm tail
  regular variation, fractional norm moments ($0 \le r < \alpha$), and coordinate tail domination.

## References

* Jiaqi Wang, Gennady Samorodnitsky, *Clustering of large deviations events in heavy-tailed
  moving average processes: The catastrophe principle in the short-memory case*,
  arXiv:2506.10256 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Punctured compactified Euclidean space and positive scaling -/

/-- The punctured compactified $d$-dimensional space $[-\infty, \infty]^d \setminus \{0\}$,
modeled as nonzero coordinate tuples in `Fin d → EReal`. -/
@[expose] def PuncturedERealSpace (d : ℕ) : Type := {x : Fin d → EReal // x ≠ 0}

namespace PuncturedERealSpace

/-- Underlying coordinate tuple in `Fin d → EReal`. -/
@[expose] def val {d : ℕ} (y : PuncturedERealSpace d) : Fin d → EReal := Subtype.val y

theorem prop {d : ℕ} (y : PuncturedERealSpace d) : y.val ≠ 0 := Subtype.prop y

@[simp]
theorem mk_val {d : ℕ} (x : Fin d → EReal) (hx : x ≠ 0) :
    (⟨x, hx⟩ : PuncturedERealSpace d).val = x := rfl

@[ext]
theorem ext {d : ℕ} {y z : PuncturedERealSpace d} (h : ∀ i, y.val i = z.val i) : y = z :=
  Subtype.ext (funext h)

instance instTopologicalSpace (d : ℕ) : TopologicalSpace (PuncturedERealSpace d) :=
  inferInstanceAs (TopologicalSpace {x : Fin d → EReal // x ≠ 0})

instance instT2Space (d : ℕ) : T2Space (PuncturedERealSpace d) :=
  inferInstanceAs (T2Space {x : Fin d → EReal // x ≠ 0})

instance instSecondCountableTopology (d : ℕ) : SecondCountableTopology (PuncturedERealSpace d) :=
  secondCountableTopology_induced (PuncturedERealSpace d) (Fin d → EReal) val

instance instLocallyCompactSpace (d : ℕ) : LocallyCompactSpace (PuncturedERealSpace d) :=
  (isClosed_singleton (x := (0 : Fin d → EReal))).isOpen_compl.locallyCompactSpace

instance instMetrizableSpace (d : ℕ) : MetrizableSpace (PuncturedERealSpace d) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (PuncturedERealSpace d)

instance instMeasurableSpace (d : ℕ) : MeasurableSpace (PuncturedERealSpace d) :=
  inferInstanceAs (MeasurableSpace {x : Fin d → EReal // x ≠ 0})

instance instBorelSpace (d : ℕ) : BorelSpace (PuncturedERealSpace d) :=
  inferInstanceAs (BorelSpace {x : Fin d → EReal // x ≠ 0})

instance instNontrivial (d : ℕ) [NeZero d] : Nontrivial (PuncturedERealSpace d) := by
  refine ⟨⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h 0)⟩,
    ⟨fun _ ↦ 2, fun h ↦ (by norm_num : (2 : EReal) ≠ 0) (congr_fun h 0)⟩, fun h ↦ ?_⟩
  have h12 : (1 : EReal) = 2 := congr_fun (congr_arg val h) 0; norm_num at h12

instance instIsEmptyZero : IsEmpty (PuncturedERealSpace 0) :=
  ⟨fun y ↦ y.prop (Subsingleton.elim y.val 0)⟩

end PuncturedERealSpace

section SpaceAPI

variable {d : ℕ}

lemma isOpenEmbedding_puncturedVal :
    IsOpenEmbedding (PuncturedERealSpace.val (d := d)) :=
  (isClosed_singleton (x := (0 : Fin d → EReal))).isOpen_compl.isOpenEmbedding_subtypeVal

lemma isOpenEmbedding_euclideanNEVal :
    IsOpenEmbedding
      (Subtype.val : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} → EuclideanSpace ℝ (Fin d)) :=
  (isClosed_singleton (x := (0 : EuclideanSpace ℝ (Fin d)))).isOpen_compl.isOpenEmbedding_subtypeVal

private lemma isOpenEmbedding_euclideanToEReal :
    IsOpenEmbedding (fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) ↦ (x.ofLp i : EReal)) :=
  (IsOpenEmbedding.piMap fun _ : Fin d ↦ EReal.isOpenEmbedding_coe).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isOpenEmbedding

/-- Canonical embedding of $\mathbb{R}^d \setminus \{0\}$ into `PuncturedERealSpace d`. -/
@[expose] def ofEuclideanNE (x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0}) :
    PuncturedERealSpace d :=
  ⟨fun i ↦ (x.val.ofLp i : EReal), fun h ↦ x.prop <| by
    ext i; exact EReal.coe_eq_zero.mp (congr_fun h i)⟩

theorem ofEuclideanNE_def (x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0}) :
    (ofEuclideanNE x).val = fun i ↦ (x.val.ofLp i : EReal) := rfl

@[simp, grind =]
theorem ofEuclideanNE_val_apply (x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0}) (i : Fin d) :
    (ofEuclideanNE x).val i = (x.val.ofLp i : EReal) := rfl

theorem isOpenEmbedding_ofEuclideanNE : IsOpenEmbedding (ofEuclideanNE (d := d)) :=
  (isOpenEmbedding_puncturedVal.of_comp_iff _).mp <|
    isOpenEmbedding_euclideanToEReal.comp isOpenEmbedding_euclideanNEVal

/-- Locus of points in `PuncturedERealSpace d` with at least one infinite coordinate. -/
@[expose] def infiniteLocus : Set (PuncturedERealSpace d) :=
  {y : PuncturedERealSpace d | ∃ i, y.val i = ⊥ ∨ y.val i = ⊤}

theorem infiniteLocus_def :
    infiniteLocus (d := d) = {y : PuncturedERealSpace d | ∃ i, y.val i = ⊥ ∨ y.val i = ⊤} := rfl

@[simp, grind =]
theorem mem_infiniteLocus {y : PuncturedERealSpace d} :
    y ∈ infiniteLocus ↔ ∃ i, y.val i = ⊥ ∨ y.val i = ⊤ := Iff.rfl

theorem range_ofEuclideanNE : Set.range (ofEuclideanNE (d := d)) = (infiniteLocus (d := d))ᶜ := by
  ext y; simp only [Set.mem_range, Set.mem_compl_iff, mem_infiniteLocus, not_exists, not_or]
  refine ⟨fun ⟨x, hx⟩ i ↦ hx ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun h ↦ ?_⟩
  have hx_ne : WithLp.toLp 2 (fun i : Fin d ↦ (y.val i).toReal) ≠ 0 := fun h0 ↦
    y.prop <| funext fun i ↦ by
      have hi0 : (y.val i).toReal = 0 := congr_fun (congr_arg WithLp.ofLp h0) i
      rw [← EReal.coe_toReal (h i).2 (h i).1, hi0, EReal.coe_zero, Pi.zero_apply]
  exact ⟨⟨WithLp.toLp 2 (fun i ↦ (y.val i).toReal), hx_ne⟩,
    PuncturedERealSpace.ext fun i ↦ EReal.coe_toReal (h i).2 (h i).1⟩

theorem isCompact_infiniteLocus : IsCompact (infiniteLocus (d := d)) := by
  let S : Set (Fin d → EReal) := ⋃ i : Fin d, {z | z i = ⊥ ∨ z i = ⊤}
  have hS_closed : IsClosed S := isClosed_iUnion_of_finite fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)
  have hS_range : S ⊆ Set.range (PuncturedERealSpace.val (d := d)) := fun z hz ↦ by
    simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq] at hz
    obtain ⟨i, hi⟩ := hz
    refine ⟨⟨z, fun h0 ↦ ?_⟩, rfl⟩
    rw [h0, Pi.zero_apply] at hi; exact hi.elim EReal.zero_ne_bot EReal.zero_ne_top
  have hpre : PuncturedERealSpace.val ⁻¹' S = infiniteLocus (d := d) := by ext y; simp [S]
  exact hpre ▸ isOpenEmbedding_puncturedVal.isInducing.isCompact_preimage'
    hS_closed.isCompact hS_range

/-- Preimage of `Φ ⊆ PuncturedERealSpace d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def preimageEuclidean (Φ : Set (PuncturedERealSpace d)) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ∃ hx : x ≠ 0, ofEuclideanNE ⟨x, hx⟩ ∈ Φ}

/-- Forward image of `Γ ⊆ EuclideanSpace ℝ (Fin d)` in `PuncturedERealSpace d`. -/
@[expose] def imageEuclidean (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    Set (PuncturedERealSpace d) := {y | ∃ x ∈ Γ, ∃ hx : x ≠ 0, ofEuclideanNE ⟨x, hx⟩ = y}

theorem preimageEuclidean_def (Φ : Set (PuncturedERealSpace d)) :
    preimageEuclidean Φ = {x | ∃ hx : x ≠ 0, ofEuclideanNE ⟨x, hx⟩ ∈ Φ} := rfl

theorem imageEuclidean_def (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    imageEuclidean Γ = {y | ∃ x ∈ Γ, ∃ hx : x ≠ 0, ofEuclideanNE ⟨x, hx⟩ = y} := rfl

@[simp, grind =]
theorem mem_preimageEuclidean {Φ : Set (PuncturedERealSpace d)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ preimageEuclidean Φ ↔ ∃ hx : x ≠ 0, ofEuclideanNE ⟨x, hx⟩ ∈ Φ := Iff.rfl

@[simp, grind =]
theorem mem_imageEuclidean {Γ : Set (EuclideanSpace ℝ (Fin d))} {y : PuncturedERealSpace d} :
    y ∈ imageEuclidean Γ ↔ ∃ x ∈ Γ, ∃ hx : x ≠ 0, ofEuclideanNE ⟨x, hx⟩ = y := Iff.rfl

lemma imageEuclidean_eq_image (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    imageEuclidean Γ = ofEuclideanNE '' (Subtype.val ⁻¹' Γ) := by
  ext y; simp only [mem_imageEuclidean, Set.mem_image, Set.mem_preimage, Subtype.exists]; tauto

lemma preimageEuclidean_eq_image (Φ : Set (PuncturedERealSpace d)) :
    preimageEuclidean Φ = Subtype.val '' (ofEuclideanNE ⁻¹' Φ) := by
  ext x; simp only [mem_preimageEuclidean, Set.mem_image, Set.mem_preimage, Subtype.exists,
    exists_and_right, exists_eq_right]

@[simp]
theorem preimageEuclidean_imageEuclidean (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    preimageEuclidean (imageEuclidean Γ) = Γ \ {0} := by
  ext x; simp only [mem_preimageEuclidean, mem_imageEuclidean, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, x', hx'Γ, _, heq⟩ ↦ ?_, fun ⟨hxΓ, hx0⟩ ↦ ⟨hx0, x, hxΓ, hx0, rfl⟩⟩
  have hxx' : x = x' := congr_arg Subtype.val (isOpenEmbedding_ofEuclideanNE.injective heq.symm)
  exact ⟨hxx' ▸ hx'Γ, hx0⟩

@[simp]
theorem imageEuclidean_preimageEuclidean (Φ : Set (PuncturedERealSpace d)) :
    imageEuclidean (preimageEuclidean Φ) = Φ \ infiniteLocus := by
  ext y; rw [Set.mem_sdiff, ← Set.mem_compl_iff, ← range_ofEuclideanNE]
  simp only [mem_imageEuclidean, mem_preimageEuclidean, Set.mem_range, Subtype.exists]
  exact ⟨fun ⟨x, ⟨hx0, hxΦ⟩, _, hy⟩ ↦ hy ▸ ⟨hxΦ, x, hx0, rfl⟩,
    fun ⟨hyΦ, x, hx0, hy⟩ ↦ hy ▸ ⟨x, ⟨hx0, hy.symm ▸ hyΦ⟩, hx0, rfl⟩⟩

theorem measurableSet_preimageEuclidean {Φ : Set (PuncturedERealSpace d)}
    (hΦ : MeasurableSet Φ) : MeasurableSet (preimageEuclidean Φ) := by
  rw [preimageEuclidean_eq_image]
  exact isOpenEmbedding_euclideanNEVal.measurableEmbedding.measurableSet_image.mpr
    (isOpenEmbedding_ofEuclideanNE.continuous.measurable hΦ)

theorem measurableSet_imageEuclidean {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : MeasurableSet Γ) : MeasurableSet (imageEuclidean Γ) := by
  rw [imageEuclidean_eq_image]
  exact isOpenEmbedding_ofEuclideanNE.measurableEmbedding.measurableSet_image.mpr
    (measurable_subtypeVal hΓ)

/-- Frontier bridge: `frontier (imageEuclidean Γ) ⊆ imageEuclidean (frontier Γ) ∪ infiniteLocus`. -/
theorem frontier_imageEuclidean_subset (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    frontier (imageEuclidean Γ) ⊆ imageEuclidean (frontier Γ) ∪ infiniteLocus := by
  rintro y ⟨hy_cl, hy_int⟩
  by_cases hy_inf : y ∈ infiniteLocus
  · exact Or.inr hy_inf
  · obtain ⟨x, rfl⟩ : y ∈ Set.range (ofEuclideanNE (d := d)) := by
      rwa [range_ofEuclideanNE, Set.mem_compl_iff]
    refine Or.inl ⟨x.val, ⟨?_, fun hx_int ↦ hy_int ?_⟩, x.prop, rfl⟩
    · rw [imageEuclidean_eq_image] at hy_cl
      have hx_cl : x ∈ closure (Subtype.val ⁻¹' Γ) := by
        rwa [isOpenEmbedding_ofEuclideanNE.isEmbedding.closure_eq_preimage_closure_image,
          Set.mem_preimage]
      exact closure_mono (Set.image_preimage_subset Subtype.val Γ)
        (image_closure_subset_closure_image continuous_subtypeVal (Set.mem_image_of_mem _ hx_cl))
    · rw [imageEuclidean_eq_image]
      exact interior_maximal (Set.image_mono (Set.preimage_mono interior_subset))
        (isOpenEmbedding_ofEuclideanNE.isOpenMap _
          (isOpen_interior.preimage continuous_subtypeVal)) (Set.mem_image_of_mem _ hx_int)

private lemma ereal_inv_mul_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * z) = z := by
  induction z with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)]
  | coe r => norm_cast; exact inv_mul_cancel_left₀ hc.ne' r
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]

private lemma continuous_ereal_posMul {c : ℝ} (hc : 0 < c) :
    Continuous fun z : EReal ↦ (c : EReal) * z := by
  let e : EReal ≃o EReal :=
    { toFun := fun z ↦ (c : EReal) * z
      invFun := fun z ↦ ((c⁻¹ : ℝ) : EReal) * z
      left_inv := ereal_inv_mul_cancel hc
      right_inv := fun z ↦ by simpa using ereal_inv_mul_cancel (inv_pos.mpr hc) z
      map_rel_iff' := fun {a b} ↦ EReal.coe_mul_le_coe_mul_iff hc a b }
  exact e.toHomeomorph.continuous

/-- Positive scalar multiplication by `c > 0` on `PuncturedERealSpace d` as a homeomorphism. -/
@[expose] def posScale (c : ℝ) (hc : 0 < c) : PuncturedERealSpace d ≃ₜ PuncturedERealSpace d where
  toFun y := ⟨fun i ↦ (c : EReal) * y.val i, fun h ↦ y.prop <| funext fun i ↦ by
    have hi : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * y.val i) = ((c⁻¹ : ℝ) : EReal) * 0 :=
      congr_arg (((c⁻¹ : ℝ) : EReal) * ·) (congr_fun h i)
    rwa [ereal_inv_mul_cancel hc, mul_zero] at hi⟩
  invFun y := ⟨fun i ↦ ((c⁻¹ : ℝ) : EReal) * y.val i, fun h ↦ y.prop <| funext fun i ↦ by
    have hi : (c : EReal) * (((c⁻¹ : ℝ) : EReal) * y.val i) = (c : EReal) * 0 :=
      congr_arg ((c : EReal) * ·) (congr_fun h i)
    have hcan := ereal_inv_mul_cancel (inv_pos.mpr hc) (y.val i)
    rw [inv_inv] at hcan; rwa [hcan, mul_zero] at hi⟩
  left_inv := by intro y; ext i; exact ereal_inv_mul_cancel hc (y.val i)
  right_inv := by
    intro y; ext i; have h := ereal_inv_mul_cancel (inv_pos.mpr hc) (y.val i); rwa [inv_inv] at h
  continuous_toFun := by
    exact Continuous.subtype_mk (continuous_pi fun i ↦
      (continuous_ereal_posMul hc).comp
        ((continuous_apply i).comp isOpenEmbedding_puncturedVal.continuous)) _
  continuous_invFun := by
    exact Continuous.subtype_mk (continuous_pi fun i ↦
      (continuous_ereal_posMul (inv_pos.mpr hc)).comp
        ((continuous_apply i).comp isOpenEmbedding_puncturedVal.continuous)) _

theorem posScale_def (c : ℝ) (hc : 0 < c) (y : PuncturedERealSpace d) :
    (posScale c hc y).val = fun i ↦ (c : EReal) * y.val i := rfl

@[simp, grind =]
theorem posScale_val_apply (c : ℝ) (hc : 0 < c) (y : PuncturedERealSpace d) (i : Fin d) :
    (posScale c hc y).val i = (c : EReal) * y.val i := rfl

@[simp]
theorem posScale_ofEuclideanNE (c : ℝ) (hc : 0 < c) (x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0}) :
    posScale c hc (ofEuclideanNE x) =
      ofEuclideanNE ⟨c • x.val, smul_ne_zero hc.ne' x.prop⟩ := by ext i; simp [EReal.coe_mul]

@[simp]
theorem preimageEuclidean_image_posScale (c : ℝ) (hc : 0 < c) (Φ : Set (PuncturedERealSpace d)) :
    preimageEuclidean (posScale c hc '' Φ) = c • preimageEuclidean Φ := by
  ext x; simp only [mem_preimageEuclidean, Set.mem_image, Set.mem_smul_set]
  refine ⟨fun ⟨hx, y, hyΦ, hyx⟩ ↦ ?_, ?_⟩
  · have hy_eq : y = ofEuclideanNE ⟨c⁻¹ • x, smul_ne_zero (inv_ne_zero hc.ne') hx⟩ := by
      apply (posScale c hc).injective; rw [hyx, posScale_ofEuclideanNE]
      exact congr_arg ofEuclideanNE (Subtype.ext (smul_inv_smul₀ hc.ne' x).symm)
    exact ⟨c⁻¹ • x, ⟨smul_ne_zero (inv_ne_zero hc.ne') hx, hy_eq ▸ hyΦ⟩, smul_inv_smul₀ hc.ne' x⟩
  · rintro ⟨w, ⟨hw, hwΦ⟩, rfl⟩
    exact ⟨smul_ne_zero hc.ne' hw, ofEuclideanNE ⟨w, hw⟩, hwΦ, posScale_ofEuclideanNE c hc ⟨w, hw⟩⟩

@[simp]
theorem imageEuclidean_smul (c : ℝ) (hc : 0 < c) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    imageEuclidean (c • Γ) = posScale c hc '' imageEuclidean Γ := by
  ext y; simp only [mem_imageEuclidean, Set.mem_smul_set, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hxΓ, rfl⟩, hcx, rfl⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hcx (by simp [h0])
    exact ⟨ofEuclideanNE ⟨x, hx0⟩, ⟨x, hxΓ, hx0, rfl⟩, posScale_ofEuclideanNE c hc ⟨x, hx0⟩⟩
  · rintro ⟨_, ⟨x, hxΓ, hx0, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hxΓ, rfl⟩, smul_ne_zero hc.ne' hx0,
      (posScale_ofEuclideanNE c hc ⟨x, hx0⟩).symm⟩

@[simp]
theorem posScale_image_infiniteLocus (c : ℝ) (hc : 0 < c) :
    posScale (d := d) c hc '' infiniteLocus = infiniteLocus := by
  ext y; simp only [Set.mem_image, mem_infiniteLocus]
  refine ⟨fun ⟨z, ⟨i, hi⟩, hzy⟩ ↦ ⟨i, hzy ▸ hi.imp
    (fun hb ↦ by simp [hb, EReal.coe_mul_bot_of_pos hc])
    (fun ht ↦ by simp [ht, EReal.coe_mul_top_of_pos hc])⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  refine ⟨posScale c⁻¹ (inv_pos.mpr hc) y, ⟨i, hi.imp
    (fun hb ↦ by simp [hb, EReal.coe_mul_bot_of_pos (inv_pos.mpr hc)])
    (fun ht ↦ by simp [ht, EReal.coe_mul_top_of_pos (inv_pos.mpr hc)])⟩, ?_⟩
  ext j; have h := ereal_inv_mul_cancel (inv_pos.mpr hc) (y.val j); rwa [inv_inv] at h

lemma isCompact_closure_imageEuclidean_of_subset_compl_ball
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r) (hΓ : Γ ⊆ (Metric.ball 0 r)ᶜ) :
    IsCompact (closure (imageEuclidean Γ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hΓ_empty : Γ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hΓ hx (by simp [Subsingleton.elim x 0, hr])
    simp [hΓ_empty, imageEuclidean_def]
  · let η : ℝ := r / d
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hη : 0 < η := div_pos hr hd_pos
    let U : Set (Fin d → EReal) :=
      Set.univ.pi fun _ : Fin d ↦ Set.Ioo ((-η : ℝ) : EReal) (η : EReal)
    have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have h0_mem : (0 : Fin d → EReal) ∈ U := fun _ _ ↦ by
      simp only [Pi.zero_apply, Set.mem_Ioo, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact ⟨neg_lt_zero.mpr hη, hη⟩
    have hUc_range : Uᶜ ⊆ Set.range (PuncturedERealSpace.val (d := d)) :=
      fun z hz ↦ ⟨⟨z, fun h0 ↦ hz (h0 ▸ h0_mem)⟩, rfl⟩
    let K : Set (PuncturedERealSpace d) := PuncturedERealSpace.val ⁻¹' Uᶜ
    have hsub : imageEuclidean Γ ⊆ K := by
      rintro _ ⟨x, hxΓ, _, rfl⟩ hxU
      have hnorm : r ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hΓ hxΓ
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
      have hsq_lt : ∑ i : Fin d, (x i) ^ 2 < r ^ 2 := calc
        ∑ i : Fin d, (x i) ^ 2 < ∑ _i : Fin d, η ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ by
            have hi := hxU i (Set.mem_univ i)
            simp only [ofEuclideanNE_val_apply, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hi
            exact sq_lt_sq.mpr (by rw [abs_of_pos hη]; exact abs_lt.mpr hi)
        _ = d * (r / d) ^ 2 := by simp [η]
        _ = r ^ 2 / d := by field_simp [hd_pos.ne']
        _ ≤ r ^ 2 := div_le_self (sq_nonneg r) (Nat.one_le_cast.mpr hd)
      exact hsq_lt.not_ge (EuclideanSpace.real_norm_sq_eq x ▸
        (sq_le_sq₀ hr.le (norm_nonneg x)).mpr hnorm)
    exact (isOpenEmbedding_puncturedVal.isInducing.isCompact_preimage'
      hU_open.isClosed_compl.isCompact hUc_range).of_isClosed_subset isClosed_closure
      (closure_minimal hsub
        (hU_open.isClosed_compl.preimage isOpenEmbedding_puncturedVal.continuous))

/-- Compactness characterization for sets bounded away from `0`. -/
theorem isCompact_closure_imageEuclidean {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    IsCompact (closure (imageEuclidean Γ)) := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hΓ
  exact isCompact_closure_imageEuclidean_of_subset_compl_ball hδ₀
    (hsub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))

/-- Converse compactness characterization: any compact `K ⊆ PuncturedERealSpace d` has closed
Euclidean preimage bounded away from `0`. -/
theorem exists_pos_preimageEuclidean_subset_compl_closedBall
    {K : Set (PuncturedERealSpace d)} (hK : IsCompact K) :
    IsClosed (preimageEuclidean K) ∧ ∃ δ₀ > 0, preimageEuclidean K ⊆ (Metric.closedBall 0 δ₀)ᶜ := by
  let emb : EuclideanSpace ℝ (Fin d) → (Fin d → EReal) := fun x i ↦ (x.ofLp i : EReal)
  have hK_closed : IsClosed (PuncturedERealSpace.val '' K) :=
    (hK.image isOpenEmbedding_puncturedVal.continuous).isClosed
  have hpre_eq : preimageEuclidean K = emb ⁻¹' (PuncturedERealSpace.val '' K) := by
    ext x; simp only [mem_preimageEuclidean, Set.mem_preimage, Set.mem_image]
    refine ⟨fun ⟨hx0, hxK⟩ ↦ ⟨ofEuclideanNE ⟨x, hx0⟩, hxK, rfl⟩, fun ⟨y, hyK, hyx⟩ ↦ ?_⟩
    have hx0 : x ≠ 0 := fun h0 ↦ y.prop (hyx.trans (funext fun i ↦ by simp [emb, h0]))
    have hy_eq : ofEuclideanNE ⟨x, hx0⟩ = y := PuncturedERealSpace.ext fun i ↦ congr_fun hyx.symm i
    exact ⟨hx0, hy_eq ▸ hyK⟩
  have hcl : IsClosed (preimageEuclidean K) :=
    hpre_eq ▸ hK_closed.preimage isOpenEmbedding_euclideanToEReal.continuous
  have hnhds : (preimageEuclidean K)ᶜ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    hcl.isOpen_compl.mem_nhds fun ⟨hx0, _⟩ ↦ hx0 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  exact ⟨hcl, δ / 2, half_pos hδ, fun x hx hx_cb ↦
    hball (Metric.closedBall_subset_ball (half_lt_self hδ) hx_cb) hx⟩

end SpaceAPI

/-! ### Rescaled empirical tail Radon measure and multivariate regular variation -/

section Defs

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma rescaledMap_apply (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) {u : ℝ}
    (hu : 0 < u) {Φ : Set (PuncturedERealSpace d)} (hΦ : MeasurableSet Φ) :
    (((P.map Z).comap Subtype.val).map fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
      ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero hu.ne') x.prop⟩) Φ =
        (P.map Z) (u • preimageEuclidean Φ) := by
  have hg : Continuous fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
      ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero hu.ne') x.prop⟩ :=
    isOpenEmbedding_ofEuclideanNE.continuous.comp
      (((continuous_const_smul u⁻¹).comp continuous_subtypeVal).subtype_mk _)
  rw [Measure.map_apply hg.measurable hΦ,
    isOpenEmbedding_euclideanNEVal.measurableEmbedding.comap_apply]
  congr 1; ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists,
    mem_preimageEuclidean, Set.mem_smul_set]
  refine ⟨fun ⟨w, hw0, hwΦ, hwx⟩ ↦ hwx ▸
    ⟨u⁻¹ • w, ⟨smul_ne_zero (inv_ne_zero hu.ne') hw0, hwΦ⟩, smul_inv_smul₀ hu.ne' w⟩, ?_⟩
  rintro ⟨w, ⟨hw0, hwΦ⟩, rfl⟩
  refine ⟨u • w, smul_ne_zero hu.ne' hw0, ?_, rfl⟩
  convert hwΦ using 2; exact Subtype.ext (inv_smul_smul₀ hu.ne' w)

private lemma isLocallyFiniteMeasure_rescaled (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    {u : ℝ} (hu : 0 < u) (hfin : ∀ r > 0, (P.map Z) (Metric.ball 0 r)ᶜ < ⊤) :
    IsLocallyFiniteMeasure
      (((P.real {ω | u < ‖Z ω‖})⁻¹.toNNReal) •
        (((P.map Z).comap Subtype.val).map fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
          ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero hu.ne') x.prop⟩)) := by
  have hbase : IsLocallyFiniteMeasure
      (((P.map Z).comap Subtype.val).map fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
        ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero hu.ne') x.prop⟩) := ⟨fun y ↦ by
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds y
    obtain ⟨_, δ₀, hδ₀, hK_sub⟩ :=
      exists_pos_preimageEuclidean_subset_compl_closedBall hK_comp
    refine ⟨K, hK_nhds, ?_⟩
    rw [rescaledMap_apply Z P hu hK_comp.isClosed.measurableSet]
    refine (measure_mono ?_).trans_lt (hfin (u * δ₀) (mul_pos hu hδ₀))
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : δ₀ < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hx
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, norm_smul,
      Real.norm_of_nonneg hu.le]
    exact mul_le_mul_of_nonneg_left hx_norm.le hu.le⟩
  infer_instance

/-- Rescaled empirical tail Radon measure on `PuncturedERealSpace d`. -/
@[expose] def rescaledTailMeasure (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (u : ℝ) :
    LocallyFiniteMeasure (PuncturedERealSpace d) :=
  ⟨@dite (Measure (PuncturedERealSpace d))
      (0 < u ∧ 0 < P.real {ω | u < ‖Z ω‖} ∧ ∀ r > 0, (P.map Z) (Metric.ball 0 r)ᶜ < ⊤)
      (Classical.propDecidable _)
      (fun h ↦ ((P.real {ω | u < ‖Z ω‖})⁻¹.toNNReal) •
        (((P.map Z).comap Subtype.val).map fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
          ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero h.1.ne') x.prop⟩))
      (fun _ ↦ 0),
    by classical split_ifs with h; exacts [isLocallyFiniteMeasure_rescaled Z P h.1 h.2.2,
      inferInstance]⟩

theorem rescaledTailMeasure_def (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) (u : ℝ) :
    (rescaledTailMeasure Z P u : Measure (PuncturedERealSpace d)) =
      @dite (Measure (PuncturedERealSpace d))
        (0 < u ∧ 0 < P.real {ω | u < ‖Z ω‖} ∧ ∀ r > 0, (P.map Z) (Metric.ball 0 r)ᶜ < ⊤)
        (Classical.propDecidable _)
        (fun h ↦ ((P.real {ω | u < ‖Z ω‖})⁻¹.toNNReal) •
          (((P.map Z).comap Subtype.val).map fun x : {x : EuclideanSpace ℝ (Fin d) // x ≠ 0} ↦
            ofEuclideanNE ⟨u⁻¹ • x.val, smul_ne_zero (inv_ne_zero h.1.ne') x.prop⟩))
        (fun _ ↦ 0) := rfl

theorem rescaledTailMeasure_apply {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    [IsFiniteMeasure P] (hZ : AEMeasurable Z P) {u : ℝ} (hu : 0 < u)
    (hpos : 0 < P.real {ω | u < ‖Z ω‖}) {Φ : Set (PuncturedERealSpace d)} (hΦ : MeasurableSet Φ) :
    (rescaledTailMeasure Z P u : Measure (PuncturedERealSpace d)) Φ =
      ENNReal.ofReal (P.real {ω | Z ω ∈ u • preimageEuclidean Φ} / P.real {ω | u < ‖Z ω‖}) := by
  have hcond : 0 < u ∧ 0 < P.real {ω | u < ‖Z ω‖} ∧ ∀ r > 0, (P.map Z) (Metric.ball 0 r)ᶜ < ⊤ :=
    ⟨hu, hpos, fun _ _ ↦ measure_lt_top _ _⟩
  rw [rescaledTailMeasure_def, dite_eq_left_of_eq_true (eq_true hcond), smul_apply,
    ENNReal.smul_def, smul_eq_mul, rescaledMap_apply Z P hu hΦ]
  have hsmul_meas : MeasurableSet (u • preimageEuclidean Φ) :=
    ((Homeomorph.smulOfNeZero u
      hu.ne').isOpenEmbedding.measurableEmbedding.measurableSet_image).mpr
        (measurableSet_preimageEuclidean hΦ)
  rw [Measure.map_apply_of_aemeasurable hZ hsmul_meas, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  simp_rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]; rfl

theorem rescaledTailMeasure_real_apply {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    [IsFiniteMeasure P] (hZ : AEMeasurable Z P) {u : ℝ} (hu : 0 < u)
    (hpos : 0 < P.real {ω | u < ‖Z ω‖}) {Φ : Set (PuncturedERealSpace d)} (hΦ : MeasurableSet Φ) :
    (rescaledTailMeasure Z P u : Measure (PuncturedERealSpace d)).real Φ =
      P.real {ω | Z ω ∈ u • preimageEuclidean Φ} / P.real {ω | u < ‖Z ω‖} := by
  rw [measureReal_def, rescaledTailMeasure_apply hZ hu hpos hΦ,
    ENNReal.toReal_ofReal (div_nonneg measureReal_nonneg hpos.le)]

/-- A locally finite measure $\nu$ on `PuncturedERealSpace d` is $(-\alpha)$-homogeneous if
$\nu(c \Phi) = c^{-\alpha} \nu(\Phi)$ for all $c > 0$ and Borel $\Phi$. -/
@[expose] def IsHomogeneousTailMeasure (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    (α : ℝ) : Prop :=
  0 < α ∧ ∀ c : ℝ, (hc : 0 < c) → ∀ Φ : Set (PuncturedERealSpace d), MeasurableSet Φ →
    (ν : Measure (PuncturedERealSpace d)) (posScale c hc '' Φ) =
      ENNReal.ofReal (c ^ (-α)) * (ν : Measure (PuncturedERealSpace d)) Φ

theorem isHomogeneousTailMeasure_def (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) (α : ℝ) :
    IsHomogeneousTailMeasure ν α =
      (0 < α ∧ ∀ c : ℝ, (hc : 0 < c) → ∀ Φ : Set (PuncturedERealSpace d), MeasurableSet Φ →
        (ν : Measure (PuncturedERealSpace d)) (posScale c hc '' Φ) =
          ENNReal.ofReal (c ^ (-α)) * (ν : Measure (PuncturedERealSpace d)) Φ) := rfl

@[simp, grind =]
theorem isHomogeneousTailMeasure_iff {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ} :
    IsHomogeneousTailMeasure ν α ↔
      0 < α ∧ ∀ c : ℝ, (hc : 0 < c) → ∀ Φ : Set (PuncturedERealSpace d), MeasurableSet Φ →
        (ν : Measure (PuncturedERealSpace d)) (posScale c hc '' Φ) =
          ENNReal.ofReal (c ^ (-α)) * (ν : Measure (PuncturedERealSpace d)) Φ := Iff.rfl

/-- Multivariate regular variation $Z \in \mathrm{RV}(\nu, \alpha)$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsVaguelyRegularlyVarying (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) (α : ℝ) : Prop :=
  IsHomogeneousTailMeasure ν α ∧
    (∀ᶠ u in Filter.atTop, 0 < P.real {ω | u < ‖Z ω‖}) ∧
    Filter.Tendsto (rescaledTailMeasure Z P) Filter.atTop (𝓝 ν)

theorem isVaguelyRegularlyVarying_def (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) (α : ℝ) :
    IsVaguelyRegularlyVarying Z P ν α =
      (IsHomogeneousTailMeasure ν α ∧
        (∀ᶠ u in Filter.atTop, 0 < P.real {ω | u < ‖Z ω‖}) ∧
        Filter.Tendsto (rescaledTailMeasure Z P) Filter.atTop (𝓝 ν)) := rfl

@[simp, grind =]
theorem isVaguelyRegularlyVarying_iff {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ} :
    IsVaguelyRegularlyVarying Z P ν α ↔
      IsHomogeneousTailMeasure ν α ∧
        (∀ᶠ u in Filter.atTop, 0 < P.real {ω | u < ‖Z ω‖}) ∧
        Filter.Tendsto (rescaledTailMeasure Z P) Filter.atTop (𝓝 ν) := Iff.rfl

end Defs

/-! ### 2. Homogeneous tail measure properties, Portmanteau scaling, and moments -/

section TailProperties

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Under a $(-\alpha)$-homogeneous tail measure $\nu$, `infiniteLocus` has $\nu$-measure `0`. -/
theorem infiniteLocus_measure_zero {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hν : IsHomogeneousTailMeasure ν α) :
    (ν : Measure (PuncturedERealSpace d)) infiniteLocus = 0 := by
  have hfin : (ν : Measure (PuncturedERealSpace d)) infiniteLocus ≠ ⊤ :=
    isCompact_infiniteLocus.measure_lt_top.ne
  have hscale : (ν : Measure (PuncturedERealSpace d)).real
      (posScale 2 zero_lt_two '' infiniteLocus) =
      (2 : ℝ) ^ (-α) * (ν : Measure (PuncturedERealSpace d)).real infiniteLocus := by
    rw [measureReal_def,
      hν.2 2 zero_lt_two infiniteLocus isCompact_infiniteLocus.isClosed.measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  rw [posScale_image_infiniteLocus] at hscale
  have h2lt : (2 : ℝ) ^ (-α) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hν.1)
  have hnn : 0 ≤ (ν : Measure (PuncturedERealSpace d)).real infiniteLocus := measureReal_nonneg
  have hreal0 : (ν : Measure (PuncturedERealSpace d)).real infiniteLocus = 0 := by nlinarith
  exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right hfin

/-- Induced Borel tail measure on `EuclideanSpace ℝ (Fin d)` with mass `0` at `0`. -/
@[expose] def tailMeasureEuclidean (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (((ν : Measure (PuncturedERealSpace d)).comap ofEuclideanNE).map Subtype.val)

theorem tailMeasureEuclidean_def (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) :
    tailMeasureEuclidean ν =
      (((ν : Measure (PuncturedERealSpace d)).comap ofEuclideanNE).map Subtype.val) := rfl

@[simp, grind =]
theorem tailMeasureEuclidean_apply (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : MeasurableSet Γ) :
    tailMeasureEuclidean ν Γ = (ν : Measure (PuncturedERealSpace d)) (imageEuclidean Γ) := by
  rw [tailMeasureEuclidean_def, Measure.map_apply measurable_subtypeVal hΓ,
    isOpenEmbedding_ofEuclideanNE.measurableEmbedding.comap_apply, imageEuclidean_eq_image]

theorem tailMeasureEuclidean_singleton_zero (ν : LocallyFiniteMeasure (PuncturedERealSpace d)) :
    tailMeasureEuclidean ν {0} = 0 := by
  rw [tailMeasureEuclidean_apply ν (measurableSet_singleton 0)]
  have hempty : imageEuclidean ({0} : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by ext; simp
  simp [hempty]

/-- Positive $(-\alpha)$-homogeneity of `tailMeasureEuclidean ν`. -/
theorem tailMeasureEuclidean_smul {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hν : IsHomogeneousTailMeasure ν α) {c : ℝ} (hc : 0 < c)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    tailMeasureEuclidean ν (c • Γ) = ENNReal.ofReal (c ^ (-α)) * tailMeasureEuclidean ν Γ := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    (Homeomorph.smulOfNeZero c hc.ne').toMeasurableEquiv
  have he_pre : ∀ S : Set (EuclideanSpace ℝ (Fin d)), e.symm ⁻¹' S = c • S := fun S ↦ by
    ext y; simp only [Set.mem_preimage, Set.mem_smul_set, e, Homeomorph.toMeasurableEquiv_symm_coe,
      Homeomorph.smulOfNeZero_symm_apply]
    refine ⟨fun hy ↦ ⟨c⁻¹ • y, hy, smul_inv_smul₀ hc.ne' y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    change (Units.mk0 c hc.ne')⁻¹ • y ∈ S
    rwa [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, ← hxy, inv_smul_smul₀ hc.ne' x]
  have hmap : (tailMeasureEuclidean ν).map e.symm =
      ENNReal.ofReal (c ^ (-α)) • tailMeasureEuclidean ν := by
    ext A hA
    rw [e.symm.map_apply, he_pre A, tailMeasureEuclidean_apply ν (he_pre A ▸ e.symm.measurable hA),
      imageEuclidean_smul c hc A, hν.2 c hc _ (measurableSet_imageEuclidean hA),
      ← tailMeasureEuclidean_apply ν hA, smul_apply, smul_eq_mul]
  rw [← he_pre Γ, ← e.symm.map_apply, hmap, smul_apply, smul_eq_mul]

theorem tailMeasureEuclidean_real_smul {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hν : IsHomogeneousTailMeasure ν α) {c : ℝ} (hc : 0 < c)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    (tailMeasureEuclidean ν).real (c • Γ) = c ^ (-α) * (tailMeasureEuclidean ν).real Γ := by
  rw [measureReal_def, tailMeasureEuclidean_smul hν hc Γ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _), ← measureReal_def]

theorem tailMeasureEuclidean_compl_ball_lt_top (ν : LocallyFiniteMeasure (PuncturedERealSpace d))
    {r : ℝ} (hr : 0 < r) : tailMeasureEuclidean ν (Metric.ball 0 r)ᶜ < ∞ := by
  rw [tailMeasureEuclidean_apply ν measurableSet_ball.compl]
  exact (measure_mono subset_closure).trans_lt
    (isCompact_closure_imageEuclidean_of_subset_compl_ball hr Subset.rfl).measure_lt_top

/-! ### 3. Portmanteau tail-scaling bounds, norm regular variation, and moments -/

private lemma measureReal_le_integral_of_eqOn (μ : Measure (PuncturedERealSpace d))
    [IsLocallyFiniteMeasure μ] {K : Set (PuncturedERealSpace d)} (hK : IsCompact K)
    {χ : C_c(PuncturedERealSpace d, ℝ)} (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : Set.EqOn χ 1 K) :
    μ.real K ≤ ∫ y, χ y ∂μ := by
  have hind : μ.real K = ∫ y, K.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
    rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind]; refine integral_mono
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator
      hK.isClosed.measurableSet) χ.integrable fun y ↦ ?_
  by_cases hy : y ∈ K
  · simp [hy, hχ1 hy]
  · simp [hy, hχ0 y]

private lemma integral_le_measureReal_of_tsupport_subset (μ : Measure (PuncturedERealSpace d))
    [IsLocallyFiniteMeasure μ] {V : Set (PuncturedERealSpace d)} (hVm : MeasurableSet V)
    (hVfin : μ V ≠ ∞) {χ : C_c(PuncturedERealSpace d, ℝ)} (hχ1 : ∀ y, χ y ≤ 1)
    (hsupp : tsupport χ ⊆ V) : ∫ y, χ y ∂μ ≤ μ.real V := by
  have hind : μ.real V = ∫ y, V.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
    rw [integral_indicator hVm, setIntegral_const, smul_eq_mul, mul_one]
  rw [hind]; refine integral_mono χ.integrable
    ((integrableOn_const (hs := hVfin)).integrable_indicator hVm) fun y ↦ ?_
  by_cases hy : y ∈ V
  · simp [hy, hχ1 y]
  · simp [hy, image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hsupp hm)]

lemma eventually_tail_ratio_le_closure_add {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in atTop, P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖} ≤
      (tailMeasureEuclidean ν).real (closure Γ) + ε := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := hΓ_bdd
  have hcl_ball : closure Γ ⊆ (Metric.ball 0 δ₀)ᶜ :=
    closure_minimal (hsub.trans (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))
      Metric.isOpen_ball.isClosed_compl
  let K : Set (PuncturedERealSpace d) := closure (imageEuclidean (closure Γ))
  have hK : IsCompact K := isCompact_closure_imageEuclidean_of_subset_compl_ball hδ₀ hcl_ball
  have hK_eq : (ν : Measure (PuncturedERealSpace d)) K = tailMeasureEuclidean ν (closure Γ) := by
    rw [tailMeasureEuclidean_apply ν isClosed_closure.measurableSet]
    refine le_antisymm ?_ (measure_mono subset_closure)
    have hdiff : K \ imageEuclidean (closure Γ) ⊆ infiniteLocus := by
      rintro y ⟨hyK, hy_not⟩; by_contra hy_inf
      obtain ⟨x, rfl⟩ : y ∈ Set.range (ofEuclideanNE (d := d)) := by
        rwa [range_ofEuclideanNE, Set.mem_compl_iff]
      apply hy_not; dsimp only [K] at hyK; rw [imageEuclidean_eq_image] at hyK
      have hx_cl : x ∈ closure (Subtype.val ⁻¹' closure Γ) := by
        rwa [isOpenEmbedding_ofEuclideanNE.isEmbedding.closure_eq_preimage_closure_image,
          Set.mem_preimage]
      have hx_mem : x.val ∈ closure Γ := by
        simpa only [closure_closure] using closure_mono
          (Set.image_preimage_subset Subtype.val (closure Γ))
          (image_closure_subset_closure_image continuous_subtypeVal (Set.mem_image_of_mem _ hx_cl))
      exact ⟨x.val, hx_mem, x.prop, rfl⟩
    calc (ν : Measure _) K
        ≤ (ν : Measure _) (imageEuclidean (closure Γ)) +
            (ν : Measure _) (K \ imageEuclidean (closure Γ)) :=
          (measure_mono fun y hy ↦ by
            by_cases h : y ∈ imageEuclidean (closure Γ) <;> simp [hy, h]).trans
            (measure_union_le _ _)
      _ = (ν : Measure _) (imageEuclidean (closure Γ)) := by
          rw [measure_mono_null hdiff (infiniteLocus_measure_zero hRV.1), add_zero]
  obtain ⟨V, hKV, hVo, hVlt⟩ := hK.exists_isOpen_lt_add (μ := (ν : Measure _))
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hVfin : (ν : Measure _) V ≠ ∞ :=
    (hVlt.trans (ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  obtain ⟨χ₀, hχ1, hχcomp, hχsupp, hχIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hVo hKV
  let χ : C_c(PuncturedERealSpace d, ℝ) := ⟨χ₀, hχcomp⟩
  have hint_le : ∫ y, χ y ∂(ν : Measure _) ≤
      (tailMeasureEuclidean ν).real (closure Γ) + ε / 2 := calc
    ∫ y, χ y ∂(ν : Measure _) ≤ (ν : Measure _).real V :=
      integral_le_measureReal_of_tsupport_subset _ hVo.measurableSet hVfin (fun y ↦ (hχIcc y).2)
        hχsupp
    _ ≤ ((ν : Measure _) K + ENNReal.ofReal (ε / 2)).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩)
        hVlt.le
    _ = (tailMeasureEuclidean ν).real (closure Γ) + ε / 2 := by
      rw [ENNReal.toReal_add hK.measure_lt_top.ne ENNReal.ofReal_ne_top, hK_eq,
        ENNReal.toReal_ofReal (half_pos hε).le, measureReal_def]
  have hvague := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hRV.2.2) χ
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRV.2.1,
    hvague.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))] with u hu hpos hχu
  have hΓ_sub : Γ ⊆ preimageEuclidean K := fun x hx ↦
    ⟨fun h0 ↦ hsub hx (by simp [h0, hδ₀.le]), subset_closure ⟨x, subset_closure hx, _, rfl⟩⟩
  calc P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}
      ≤ P.real {ω | Z ω ∈ u • preimageEuclidean K} / P.real {ω | u < ‖Z ω‖} :=
        div_le_div_of_nonneg_right
          (measureReal_mono fun ω hω ↦ Set.smul_set_mono hΓ_sub hω) hpos.le
    _ = (rescaledTailMeasure Z P u : Measure _).real K :=
        (rescaledTailMeasure_real_apply hZ hu hpos hK.isClosed.measurableSet).symm
    _ ≤ ∫ y, χ y ∂(rescaledTailMeasure Z P u : Measure _) :=
        measureReal_le_integral_of_eqOn _ hK (fun y ↦ (hχIcc y).1) (show Set.EqOn χ 1 K from hχ1)
    _ ≤ (tailMeasureEuclidean ν).real (closure Γ) + ε := by linarith

/-- Portmanteau upper bound on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsVaguelyRegularlyVarying.limsup_tail_ratio_le {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    Filter.limsup (fun u ↦ P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) atTop ≤
      (tailMeasureEuclidean ν).real (closure Γ) :=
  le_of_forall_pos_le_add fun _ hε ↦ limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg))
    (eventually_tail_ratio_le_closure_add hZ hRV hΓ_bdd hε)

/-- Portmanteau lower bound on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsVaguelyRegularlyVarying.le_liminf_tail_ratio {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ) :
    (tailMeasureEuclidean ν).real (interior Γ) ≤
      Filter.liminf (fun u ↦ P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [← sub_le_iff_le_add]
  let U : Set (PuncturedERealSpace d) := imageEuclidean (interior Γ)
  have hUo : IsOpen U := by
    dsimp only [U]; rw [imageEuclidean_eq_image]
    exact isOpenEmbedding_ofEuclideanNE.isOpenMap _
      (isOpen_interior.preimage continuous_subtypeVal)
  have hU_eq : (ν : Measure _) U = tailMeasureEuclidean ν (interior Γ) :=
    (tailMeasureEuclidean_apply ν isOpen_interior.measurableSet).symm
  have hΓ_fin : tailMeasureEuclidean ν Γ < ∞ := by
    obtain ⟨δ₀, hδ₀, hsub⟩ := hΓ_bdd
    exact (measure_mono (hsub.trans
      (Set.compl_subset_compl.mpr Metric.ball_subset_closedBall))).trans_lt
      (tailMeasureEuclidean_compl_ball_lt_top ν hδ₀)
  have hU_fin : (ν : Measure _) U ≠ ∞ :=
    ((hU_eq.trans_le (measure_mono interior_subset)).trans_lt hΓ_fin).ne
  obtain ⟨K, hKU, hK, hKlt⟩ := hUo.measurableSet.exists_isCompact_lt_add hU_fin
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨χ₀, hχ1, hχcomp, hχsupp, hχIcc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hUo hKU
  let χ : C_c(PuncturedERealSpace d, ℝ) := ⟨χ₀, hχcomp⟩
  have hK_ge : (tailMeasureEuclidean ν).real (interior Γ) - ε / 2 ≤ ∫ y, χ y ∂(ν : Measure _) := by
    have hKfin : (ν : Measure _) K ≠ ∞ := ((measure_mono hKU).trans_lt hU_fin.lt_top).ne
    have h1 : (ν : Measure _).real U ≤ (ν : Measure _).real K + ε / 2 := by
      have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKfin, ENNReal.ofReal_ne_top⟩)
        hKlt.le
      rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (half_pos hε).le, ← measureReal_def, ← measureReal_def] at hle
    have h2 := measureReal_le_integral_of_eqOn (ν : Measure (PuncturedERealSpace d)) hK
      (fun y ↦ (hχIcc y).1) (show Set.EqOn χ 1 K from hχ1)
    have hU_real : (ν : Measure _).real U = (tailMeasureEuclidean ν).real (interior Γ) := by
      rw [measureReal_def, hU_eq, ← measureReal_def]
    linarith
  have hvague := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hRV.2.2) χ
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun u ↦ P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) :=
    ⟨(tailMeasureEuclidean ν).real (closure Γ) + 1,
      eventually_tail_ratio_le_closure_add hZ hRV hΓ_bdd zero_lt_one⟩
  refine le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRV.2.1,
    hvague.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))] with u hu hpos hχu
  have hU_sub_cl : U ⊆ closure (imageEuclidean Γ) := by
    refine (?_ : U ⊆ imageEuclidean Γ).trans subset_closure
    dsimp only [U]; rw [imageEuclidean_eq_image, imageEuclidean_eq_image]
    exact Set.image_mono (Set.preimage_mono interior_subset)
  have hU_u_fin : (rescaledTailMeasure Z P u : Measure _) U ≠ ∞ :=
    ((measure_mono hU_sub_cl).trans_lt
      (isCompact_closure_imageEuclidean hΓ_bdd).measure_lt_top).ne
  have hpre_sub : preimageEuclidean U ⊆ Γ := by
    rw [preimageEuclidean_imageEuclidean]; exact sdiff_subset.trans interior_subset
  have hint_u : ∫ y, χ y ∂(rescaledTailMeasure Z P u : Measure _) ≤
      P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖} := calc
    ∫ y, χ y ∂(rescaledTailMeasure Z P u : Measure _)
        ≤ (rescaledTailMeasure Z P u : Measure _).real U :=
      integral_le_measureReal_of_tsupport_subset _ hUo.measurableSet hU_u_fin
        (fun y ↦ (hχIcc y).2) hχsupp
    _ = P.real {ω | Z ω ∈ u • preimageEuclidean U} / P.real {ω | u < ‖Z ω‖} :=
      rescaledTailMeasure_real_apply hZ hu hpos hUo.measurableSet
    _ ≤ P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖} :=
      div_le_div_of_nonneg_right
        (measureReal_mono fun ω hω ↦ Set.smul_set_mono hpre_sub hω) hpos.le
  linarith

/-- Continuity-set tail scaling limit on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsVaguelyRegularlyVarying.tendsto_tail_ratio {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsFiniteMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ_meas : MeasurableSet Γ) (hΓ_bdd : ∃ δ₀ > 0, Γ ⊆ (Metric.closedBall 0 δ₀)ᶜ)
    (hΓ_front : tailMeasureEuclidean ν (frontier Γ) = 0) :
    Filter.Tendsto (fun u ↦ P.real {ω | Z ω ∈ u • Γ} / P.real {ω | u < ‖Z ω‖}) atTop
      (𝓝 ((tailMeasureEuclidean ν).real Γ)) := by
  let Φ : Set (PuncturedERealSpace d) := imageEuclidean Γ
  have hboundary : (ν : Measure _) (frontier Φ) = 0 :=
    measure_mono_null (frontier_imageEuclidean_subset Γ)
      (measure_union_null (by rwa [← tailMeasureEuclidean_apply ν isClosed_frontier.measurableSet])
        (infiniteLocus_measure_zero hRV.1))
  have hlim := LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier
    hRV.2.2 (measurableSet_imageEuclidean hΓ_meas) (isCompact_closure_imageEuclidean hΓ_bdd)
    hboundary
  have hreal_eq : (ν : Measure (PuncturedERealSpace d)).real Φ =
      (tailMeasureEuclidean ν).real Γ := by
    rw [measureReal_def, ← tailMeasureEuclidean_apply ν hΓ_meas, ← measureReal_def]
  rw [hreal_eq] at hlim
  obtain ⟨δ₀, hδ₀, hsub⟩ := hΓ_bdd
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ Γ := fun h0 ↦ hsub h0 (by simp [hδ₀.le])
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hRV.2.1] with u hu hpos
  rw [rescaledTailMeasure_real_apply hZ hu hpos (measurableSet_imageEuclidean hΓ_meas),
    preimageEuclidean_imageEuclidean, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr h0)]

lemma null_level_of_posHomogeneous {ν : LocallyFiniteMeasure (PuncturedERealSpace d)}
    {α : ℝ} (hν : IsHomogeneousTailMeasure ν α) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) (hφ_hom : ∀ c > 0, ∀ x, φ (c • x) = c * φ x)
    (hφ_bdd : ∀ r > 0, ∃ δ > 0, {x | r < φ x} ⊆ (Metric.ball 0 δ)ᶜ) {r : ℝ} (hr : 0 < r) :
    tailMeasureEuclidean ν {x | φ x = r} = 0 := by
  have hsmul_φ : ∀ {t : ℝ}, 0 < t → {x | t < φ x} = t • {x | 1 < φ x} := fun {t} ht ↦ by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
    refine ⟨fun hx ↦ ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by rw [hφ_hom t ht]; nlinarith⟩
    rw [hφ_hom _ (inv_pos.mpr ht)]
    exact (lt_inv_mul_iff₀ ht).mpr (by linarith)
  let s : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {x | r * ((n + 1 : ℝ) / (n + 2 : ℝ)) < φ x}
  have hs_anti : Antitone s := fun m n hmn x hx ↦ by
    have hfrac : ((m + 1 : ℝ) / (m + 2 : ℝ)) ≤ (n + 1 : ℝ) / (n + 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; nlinarith
    exact (mul_le_mul_of_nonneg_left hfrac hr.le).trans_lt hx
  obtain ⟨δ, hδ, hsub0⟩ := hφ_bdd (r / 2) (half_pos hr)
  have hs0_fin : tailMeasureEuclidean ν (s 0) ≠ ∞ := by
    have hs0_eq : s 0 = {x | r / 2 < φ x} := by
      ext x; simp only [s, Nat.cast_zero, zero_add]; ring_nf
    exact hs0_eq ▸ ((measure_mono hsub0).trans_lt (tailMeasureEuclidean_compl_ball_lt_top ν hδ)).ne
  have hratio : Tendsto (fun n : ℕ ↦ r * ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 r) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact (show Tendsto (fun n : ℕ ↦ r * (1 - 1 / (n + 2 : ℝ))) atTop (𝓝 r) by
      simpa using h1.const_mul r).congr fun n ↦ by
        field_simp [show (n + 2 : ℝ) ≠ 0 by positivity]; ring
  have hInter : (⋂ n, s n) = {x | r ≤ φ x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    exact ⟨fun h ↦ le_of_tendsto hratio (Eventually.of_forall fun n ↦ (h n).le),
      fun hx n ↦ (mul_lt_of_lt_one_right hr
        ((div_lt_one (by positivity)).mpr (by linarith))).trans_le hx⟩
  have hmeas_lim := hInter ▸ tendsto_measure_iInter_atTop
    (fun n ↦ (isOpen_lt continuous_const hφ_cont).measurableSet.nullMeasurableSet)
    hs_anti ⟨0, hs0_fin⟩
  have hsub_lt_le : {x : EuclideanSpace ℝ (Fin d) | r < φ x} ⊆ {x | r ≤ φ x} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢; exact hx.le
  have hle_fin : tailMeasureEuclidean ν {x | r ≤ φ x} ≠ ∞ :=
    ((measure_mono (hInter ▸ Set.iInter_subset s 0)).trans_lt hs0_fin.lt_top).ne
  have hreal_lim2 : Tendsto (fun n ↦ (tailMeasureEuclidean ν).real (s n)) atTop
      (𝓝 ((tailMeasureEuclidean ν).real {x | r < φ x})) := by
    have hrn : ∀ n : ℕ, 0 < r * ((n + 1 : ℝ) / (n + 2 : ℝ)) := fun _ ↦ by positivity
    have heq : ∀ n : ℕ, (tailMeasureEuclidean ν).real (s n) =
        (r * ((n + 1 : ℝ) / (n + 2 : ℝ))) ^ (-α) *
          (tailMeasureEuclidean ν).real {x | 1 < φ x} := fun n ↦ by
      change (tailMeasureEuclidean ν).real {x | r * ((n + 1 : ℝ) / (n + 2 : ℝ)) < φ x} = _
      rw [hsmul_φ (hrn n), tailMeasureEuclidean_real_smul hν (hrn n)]
    rw [hsmul_φ hr, tailMeasureEuclidean_real_smul hν hr]; simp_rw [heq]
    exact (hratio.rpow_const (Or.inl hr.ne')).mul_const _
  have hreal_eq := tendsto_nhds_unique ((ENNReal.tendsto_toReal hle_fin).comp hmeas_lim) hreal_lim2
  have hlt_fin : tailMeasureEuclidean ν {x | r < φ x} ≠ ∞ :=
    ((measure_mono hsub_lt_le).trans_lt hle_fin.lt_top).ne
  have hsphere : {x : EuclideanSpace ℝ (Fin d) | φ x = r} = {x | r ≤ φ x} \ {x | r < φ x} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  rw [hsphere, measure_sdiff hsub_lt_le
    (isOpen_lt continuous_const hφ_cont).measurableSet.nullMeasurableSet hlt_fin,
    (ENNReal.toReal_eq_toReal_iff' hle_fin hlt_fin).mp hreal_eq, tsub_self]

lemma setOf_norm_gt_eq_smul {r : ℝ} (hr : 0 < r) :
    {y : EuclideanSpace ℝ (Fin d) | r < ‖y‖} = r • {y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  refine ⟨fun hx ↦ ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩,
    fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by rw [norm_smul, Real.norm_of_nonneg hr.le]; nlinarith⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact (lt_inv_mul_iff₀ hr).mpr (by linarith)

/-- Under any $(-\alpha)$-homogeneous tail measure $\nu$, every sphere $\{y : \|y\| = r\}$ ($r > 0$)
has `tailMeasureEuclidean ν`-measure zero. -/
theorem IsHomogeneousTailMeasure.tailMeasureEuclidean_sphere_eq_zero
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hν : IsHomogeneousTailMeasure ν α) {r : ℝ} (hr : 0 < r) :
    tailMeasureEuclidean ν {y : EuclideanSpace ℝ (Fin d) | ‖y‖ = r} = 0 :=
  null_level_of_posHomogeneous hν continuous_norm
    (fun c hc x ↦ by rw [norm_smul, Real.norm_of_nonneg hc.le])
    (fun t ht ↦ ⟨t, ht, fun x (hx : x ∈ {x : EuclideanSpace ℝ (Fin d) | t < ‖x‖}) hxb ↦ by
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Metric.mem_ball, dist_zero_right] at hxb; linarith⟩) hr

private lemma tendsto_norm_gt_ratio_raw {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u ↦ P.real {ω | c * u < ‖Z ω‖} / P.real {ω | u < ‖Z ω‖}) atTop
      (𝓝 ((tailMeasureEuclidean ν).real {y : EuclideanSpace ℝ (Fin d) | c < ‖y‖})) := by
  have hc_front : tailMeasureEuclidean ν
      (frontier {y : EuclideanSpace ℝ (Fin d) | c < ‖y‖}) = 0 := by
    refine measure_mono_null ?_ (hRV.1.tailMeasureEuclidean_sphere_eq_zero hc)
    intro y ⟨hy_cl, hy_int⟩
    have hsub : {z : EuclideanSpace ℝ (Fin d) | c < ‖z‖} ⊆ {z | c ≤ ‖z‖} := fun _ hz ↦ by
      simp only [Set.mem_ofPred_eq] at hz ⊢; exact hz.le
    have hge : c ≤ ‖y‖ := closure_minimal hsub (isClosed_le continuous_const continuous_norm) hy_cl
    have hle : ‖y‖ ≤ c := not_lt.mp fun hgt ↦ hy_int <| by
      have ho : IsOpen {z : EuclideanSpace ℝ (Fin d) | c < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      rwa [ho.interior_eq]
    exact le_antisymm hle hge
  have hc_bdd : ∃ δ₀ > 0,
      {y : EuclideanSpace ℝ (Fin d) | c < ‖y‖} ⊆ (Metric.closedBall 0 δ₀)ᶜ :=
    ⟨c / 2, half_pos hc, fun y (hy : y ∈ {y : EuclideanSpace ℝ (Fin d) | c < ‖y‖}) hyb ↦ by
      simp only [Set.mem_ofPred_eq] at hy
      simp only [Metric.mem_closedBall, dist_zero_right] at hyb; linarith⟩
  refine (hRV.tendsto_tail_ratio hZ (isOpen_lt continuous_const continuous_norm).measurableSet
    hc_bdd hc_front).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hset : u • {y : EuclideanSpace ℝ (Fin d) | c < ‖y‖} = {y | c * u < ‖y‖} := by
    rw [setOf_norm_gt_eq_smul hc, smul_smul, mul_comm u c, ← setOf_norm_gt_eq_smul (mul_pos hc hu)]
  rw [hset]; rfl

/-- For $Z \in \mathrm{RV}(\nu, \alpha)$ on a probability space,
$\nu_{\mathbb{R}^d}(\{y : \|y\| > r\}) = r^{-\alpha}$ for all $r > 0$. -/
theorem IsVaguelyRegularlyVarying.tailMeasureEuclidean_real_norm_gt
    {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {r : ℝ} (hr : 0 < r) :
    (tailMeasureEuclidean ν).real {y : EuclideanSpace ℝ (Fin d) | r < ‖y‖} = r ^ (-α) := by
  have hev1 : (fun u : ℝ ↦ P.real {ω | 1 * u < ‖Z ω‖} / P.real {ω | u < ‖Z ω‖})
      =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hRV.2.1] with u hpos; simpa only [one_mul] using div_self hpos.ne'
  have hC1 : (tailMeasureEuclidean ν).real {y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖} = 1 :=
    tendsto_nhds_unique (tendsto_norm_gt_ratio_raw hZ hRV zero_lt_one)
      (tendsto_const_nhds.congr' hev1.symm)
  rw [setOf_norm_gt_eq_smul hr, tailMeasureEuclidean_real_smul hRV.1 hr, hC1, mul_one]

/-- Norm tail regular variation: $u \mapsto \mathbb{P}(\|Z\| > u)$ is regularly varying of index
$-\alpha$. -/
theorem isRegularlyVarying_norm_tail {Z : Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) :
    Asymptotics.IsRegularlyVarying (fun u ↦ P.real {ω | u < ‖Z ω‖}) (-α) := by
  rw [Asymptotics.isRegularlyVarying_iff]
  refine ⟨hRV.2.1, fun c hc ↦ ?_⟩
  simpa only [hRV.tailMeasureEuclidean_real_norm_gt hZ hc] using tendsto_norm_gt_ratio_raw hZ hRV hc

/-- Finite fractional norm moments: $\mathbb{E}[\|Z\|^r] < \infty$ for $0 \le r < \alpha$. -/
theorem IsVaguelyRegularlyVarying.integrable_norm_rpow {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) {r : ℝ} (hr0 : 0 ≤ r) (hrα : r < α) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ r) P := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  · have hmeas_f : AEMeasurable (fun ω ↦ ‖Z ω‖ ^ r) P := hZ.norm.pow_const r
    refine ⟨hmeas_f.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) r),
      lintegral_eq_lintegral_meas_lt P
        (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) r) hmeas_f]
    let f : ℝ → ℝ := fun u ↦ P.real {ω | u < ‖Z ω‖}
    have hf_anti : Antitone f := fun u₁ u₂ hu ↦
      measureReal_mono fun ω (hω : ω ∈ {ω | u₂ < ‖Z ω‖}) ↦ lt_of_le_of_lt hu hω
    let L : ℝ → ℝ := fun u ↦ u ^ α * f u
    have hL : IsSlowlyVarying L := by
      simpa only [neg_neg] using
        isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp (isRegularlyVarying_norm_tail hZ hRV)
    let p : ℝ := (α / r + 1) / 2
    have hp1 : 1 < p := by have := (one_lt_div hr_pos).mpr hrα; dsimp only [p]; linarith
    have hε : 0 < α - r * p := by
      have : r * p = (α + r) / 2 := by dsimp only [p]; field_simp [hr_pos.ne']
      linarith
    have hdecay := hL.tendsto_rpow_neg_mul_nhds_zero
      ((measurable_id.pow_const α).mul hf_anti.measurable) hε
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (1 : ℝ)).and (hdecay.eventually (gt_mem_nhds zero_lt_one)))
    let T : ℝ := max 1 (U₀ ^ r)
    have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
    rw [(Ioc_union_Ioi_eq_Ioi hT_pos.le).symm]
    refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
    · exact (lintegral_mono fun _ ↦ prob_le_one).trans_lt (by simp)
    · refine (setLIntegral_mono' measurableSet_Ioi fun t (ht : T < t) ↦ ?_).trans_lt
        (integrableOn_Ioi_rpow_of_lt (a := -p) (by linarith) hT_pos).lintegral_lt_top
      have ht0 : 0 < t := hT_pos.trans ht
      let u : ℝ := t ^ (1 / r)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos ht0 _
      have hu_ge : U₀ ≤ u := by
        by_cases hU0 : U₀ ≤ 0
        · exact hU0.trans hu_pos.le
        · push Not at hU0
          calc U₀ = (U₀ ^ r) ^ (1 / r) := by
                rw [← Real.rpow_mul hU0.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
            _ ≤ t ^ (1 / r) := Real.rpow_le_rpow (Real.rpow_nonneg hU0.le r)
                ((le_max_right 1 (U₀ ^ r)).trans ht.le) (by positivity)
      have hset : {ω | t < ‖Z ω‖ ^ r} = {ω | u < ‖Z ω‖} := by
        ext ω; simp only [Set.mem_ofPred_eq, u]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hzw : 0 < ‖Z ω‖ := by
            by_contra hle; push Not at hle
            rw [le_antisymm hle (norm_nonneg _), Real.zero_rpow hr_pos.ne'] at h; linarith
          calc t ^ (1 / r) < (‖Z ω‖ ^ r) ^ (1 / r) := Real.rpow_lt_rpow ht0.le h (by positivity)
            _ = ‖Z ω‖ := by
              rw [← Real.rpow_mul hzw.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one]
        · calc t = (t ^ (1 / r)) ^ r := by
                rw [← Real.rpow_mul ht0.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
            _ < ‖Z ω‖ ^ r := Real.rpow_lt_rpow hu_pos.le h hr_pos
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      refine ENNReal.ofReal_le_ofReal ?_
      have hstep := (hU₀ u hu_ge).2.le
      have hid : u ^ (-(α - r * p)) * L u = t ^ p * f u := by
        dsimp only [L, u]
        rw [← mul_assoc, ← Real.rpow_add hu_pos, show -(α - r * p) + α = r * p by ring,
          ← Real.rpow_mul ht0.le, show 1 / r * (r * p) = p by field_simp [hr_pos.ne']]
      rw [hid] at hstep; rw [Real.rpow_neg ht0.le]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht0 p)).mpr
        (by simpa [mul_one] using hstep) |>.trans_eq (mul_one _)

/-- First-moment integrability when $\alpha > 1$. -/
theorem IsVaguelyRegularlyVarying.integrable {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) (hα : 1 < α) : Integrable Z P := by
  rw [← integrable_norm_iff hZ.aestronglyMeasurable]
  simpa only [Real.rpow_one] using hRV.integrable_norm_rpow hZ zero_le_one hα

/-- Square-integrability ($Z \in \mathcal{L}^2(P)$) when $\alpha > 2$. -/
theorem IsVaguelyRegularlyVarying.memLp_two {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {P : Measure Ω} [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    {ν : LocallyFiniteMeasure (PuncturedERealSpace d)} {α : ℝ}
    (hRV : IsVaguelyRegularlyVarying Z P ν α) (hα : 2 < α) : MemLp Z 2 P := by
  rw [memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable]
  simpa only [Real.rpow_two] using hRV.integrable_norm_rpow hZ (by positivity) hα

/-- Coordinate tail domination: $\mathbb{P}(|Z_k| > u) \le \mathbb{P}(\|Z\| > u)$. -/
theorem measureReal_abs_coord_gt_le_norm_gt (Z : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω)
    [IsFiniteMeasure P] (k : Fin d) (u : ℝ) :
    P.real {ω | u < |(Z ω).ofLp k|} ≤ P.real {ω | u < ‖Z ω‖} := by
  refine measureReal_mono fun ω (hω : ω ∈ {ω | u < |(Z ω).ofLp k|}) ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans_le (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) k)

end TailProperties

end ProbabilityTheory
