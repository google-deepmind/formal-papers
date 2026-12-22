module

public import PaperLib.Probability.VariationalSPDE.CylindricalWiener
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import TauCeti.Analysis.LocallyConvex.Mazur
public import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex

import PaperLib.Probability.VariationalSPDE.CylindricalBdg
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import TauCeti.Analysis.Normed.Module.Dual.Separable
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Progressive Measures, Pettis Measurability, and Hilbert–Schmidt Weak Compactness

Measure-theoretic and Hilbert-space weak-compactness infrastructure for Krylov–Rozovskii
variational SPDE existence:

1. **Separability of reflexive duals**: `separableSpace_strongDual_of_reflexive`.
2. **Progressive σ-algebra and measure on `[0, T] × Ω`**: `progMeasurableSpace`, `timeMeasure`,
   `prodAmbMeasure`, `progMeasure`, equivalence with `IsStronglyProgressiveOn`, and Fubini /
   `eLpNorm` integration bridges.
3. **Weak sequential compactness in uniformly convex `Lp` spaces**:
   `norm_le_of_tendsto_weak`, `exists_subseq_tendsto_weak_lp_of_uniformConvex`, and
   `exists_subseq_tendsto_weak_hilbert_prog`.
4. **Hilbert–Schmidt `ℓ²(κ, H)` correspondence and weak continuity of cylindrical Wiener
   integrals**: `hsToColumns`, `IsStronglyProgressiveOn.comp_hsToColumns`, and
   `exists_subseq_tendsto_weak_hs`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace lp

namespace ProbabilityTheory

/-! ### Separability of reflexive duals -/

section SeparabilityAndPettis

/-- If `E` is separable and reflexive, then `StrongDual ℝ E` is separable. -/
theorem separableSpace_strongDual_of_reflexive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ E) := by
  have _ : TopologicalSpace.SeparableSpace (StrongDual ℝ (StrongDual ℝ E)) :=
    hrefl.denseRange.separableSpace (NormedSpace.inclusionInDoubleDual ℝ E).continuous
  exact TauCeti.separableSpace_of_separableSpace_strongDual ℝ (StrongDual ℝ E)

end SeparabilityAndPettis

/-! ### Progressive σ-algebra and measure on `[0, T] × Ω` -/

section ProgressiveMeasure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **progressive σ-algebra** on `Set.Iic T × Ω` relative to a filtration `ℱ`: a subset
`S ⊆ Set.Iic T × Ω` is progressively measurable iff its restriction to `Set.Iic t × Ω` is
measurable in `Subtype.instMeasurableSpace.prod (ℱ t)` for every `t ≤ T`. -/
@[instance_reducible]
def progMeasurableSpace (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSpace (Set.Iic T × Ω) where
  MeasurableSet' S := ∀ t (ht : t ≤ T),
    MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
      ((fun p : Set.Iic t × Ω ↦ ((⟨p.1.val, p.1.property.trans ht⟩ : Set.Iic T), p.2)) ⁻¹' S)
  measurableSet_empty := fun t _ ↦ @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (ℱ t))
  measurableSet_compl _ h t ht := (h t ht).compl
  measurableSet_iUnion _ h t ht := by
    rw [Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun i ↦ h i t ht

/-- Every progressively measurable set is measurable in the ambient product σ-algebra
`Subtype.instMeasurableSpace.prod mΩ`. -/
theorem progMeasurableSpace_le (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    progMeasurableSpace ℱ T ≤ Subtype.instMeasurableSpace.prod mΩ := by
  intro S hS
  exact (MeasurableSpace.prod_mono le_rfl (ℱ.le T)) _ (hS T le_rfl)

/-- The clamping projection `ℝ → Set.Iic T` mapping `r ↦ min r.toNNReal T`. -/
noncomputable def toIic (T : ℝ≥0) (r : ℝ) : Set.Iic T :=
  ⟨min r.toNNReal T, min_le_right _ _⟩

theorem measurable_toIic (T : ℝ≥0) : Measurable (toIic T) :=
  (continuous_real_toNNReal.min continuous_const).measurable.subtype_mk

theorem toIic_coe_of_mem {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    ((toIic T r).val : ℝ) = r := by
  have hle : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
  simp [toIic, min_eq_left hle, Real.coe_toNNReal r hr.1]

theorem toIic_val_of_mem {T : ℝ≥0} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) :
    (toIic T r).val = r.toNNReal := by
  simp [toIic, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

/-- Finite Lebesgue time measure pushed forward onto `Set.Iic T`. -/
noncomputable def timeMeasure (T : ℝ≥0) : Measure (Set.Iic T) :=
  (volume.restrict (Icc (0 : ℝ) T)).map (toIic T)

instance isFiniteMeasure_timeMeasure (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) := by
  unfold timeMeasure
  have _ : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact Measure.isFiniteMeasure_map (volume.restrict (Icc (0 : ℝ) T)) (toIic T)

/-- Ambient product measure on `Set.Iic T × Ω`. -/
noncomputable def prodAmbMeasure (P : Measure Ω) (T : ℝ≥0) : Measure (Set.Iic T × Ω) :=
  (timeMeasure T).prod P

instance isFiniteMeasure_prodAmbMeasure (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) :
    IsFiniteMeasure (prodAmbMeasure P T) := by
  unfold prodAmbMeasure
  infer_instance

/-- The **progressive measure** on `(Set.Iic T × Ω, progMeasurableSpace ℱ T)` obtained by trimming
`prodAmbMeasure P T` to `progMeasurableSpace ℱ T`. -/
noncomputable def progMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    @Measure (Set.Iic T × Ω) (progMeasurableSpace ℱ T) :=
  (prodAmbMeasure P T).trim (progMeasurableSpace_le ℱ T)

theorem isFiniteMeasure_progMeasure (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P]
    (T : ℝ≥0) : @IsFiniteMeasure _ (progMeasurableSpace ℱ T) (progMeasure ℱ P T) := by
  refine ⟨?_⟩
  rw [progMeasure, MeasureTheory.trim_measurableSet_eq (progMeasurableSpace_le ℱ T)
    (@MeasurableSet.univ _ (progMeasurableSpace ℱ T))]
  exact measure_lt_top _ _

/-- A strongly progressive process on `[0, T]` into a normed space is strongly measurable for
`progMeasurableSpace ℱ T`. -/
theorem IsStronglyProgressiveOn.stronglyMeasurable_prog {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u) :
    StronglyMeasurable[progMeasurableSpace ℱ T] (fun p : Set.Iic T × Ω ↦ u p.1.val p.2) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let _ : MeasurableSpace (Set.Iic T × Ω) := progMeasurableSpace ℱ T
  rw [stronglyMeasurable_iff_measurable_separable]
  refine ⟨?_, (hu T le_rfl).isSeparable_range⟩
  intro B hB t ht
  exact (hu t ht).measurable hB

/-- Any `progMeasurableSpace ℱ T`-strongly measurable function extends by zero to a strongly
progressive process on `[0, T]`. -/
theorem isStronglyProgressiveOn_of_stronglyMeasurable_prog {E : Type*} [Zero E]
    [TopologicalSpace E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {f : Set.Iic T × Ω → E}
    (hf : StronglyMeasurable[progMeasurableSpace ℱ T] f) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ if h : t ≤ T then f (⟨t, h⟩, ω) else 0) := by
  intro t ht
  have hincl : @Measurable (Set.Iic t × Ω) (Set.Iic T × Ω)
      (Subtype.instMeasurableSpace.prod (ℱ t)) (progMeasurableSpace ℱ T)
      (fun p ↦ (⟨p.1.val, p.1.property.trans ht⟩, p.2)) := fun _ hS ↦ hS t ht
  have heq : (fun p : Set.Iic t × Ω ↦ if h : p.1.val ≤ T then f (⟨p.1.val, h⟩, p.2) else 0) =
      fun p : Set.Iic t × Ω ↦ f (⟨p.1.val, p.1.property.trans ht⟩, p.2) := by
    ext p; exact dite_eq_left (p.1.property.trans ht)
  rw [heq]
  exact hf.comp_measurable hincl

/-- The ambient product measure `prodAmbMeasure P T` is the pushforward of
`(volume.restrict (Icc 0 T)).prod P` under `Prod.map (toIic T) id`. -/
theorem prodAmbMeasure_eq_map (P : Measure Ω) [SFinite P] (T : ℝ≥0) :
    prodAmbMeasure P T =
      ((volume.restrict (Icc (0 : ℝ) T)).prod P).map (Prod.map (toIic T) id) := by
  unfold prodAmbMeasure timeMeasure
  have h := Measure.map_prod_map (volume.restrict (Icc (0 : ℝ) T)) P
    (measurable_toIic T) measurable_id
  simpa only [Measure.map_id] using h

/-- Bochner integral over `prodAmbMeasure P T` equals the integral over
`(volume.restrict (Icc 0 T)).prod P`. -/
theorem integral_prodAmbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {g : Set.Iic T × Ω → E}
    (hg : AEStronglyMeasurable g (prodAmbMeasure P T)) :
    ∫ p, g p ∂(prodAmbMeasure P T) =
      ∫ q : ℝ × Ω, g (toIic T q.1, q.2) ∂((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
  rw [prodAmbMeasure_eq_map P T] at hg ⊢
  exact integral_map ((measurable_toIic T).prodMap measurable_id).aemeasurable hg

/-- Bochner integral of a `progMeasurableSpace ℱ T`-strongly measurable function against
`progMeasure ℱ P T` equals the iterated `P`-expectation of the `[0, T]` time integral. -/
theorem integral_progMeasure_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {f : Set.Iic T × Ω → E}
    (hf_sm : StronglyMeasurable[progMeasurableSpace ℱ T] f)
    (hf_int : Integrable[progMeasurableSpace ℱ T] f (progMeasure ℱ P T)) :
    ∫ p, f p ∂(progMeasure ℱ P T) =
      ∫ ω, (∫ s in Icc (0 : ℝ) T, f (toIic T s, ω)) ∂P := by
  unfold progMeasure
  refine (integral_trim (progMeasurableSpace_le ℱ T) hf_sm).symm.trans ?_
  have hf_amb_sm : StronglyMeasurable f := hf_sm.mono (progMeasurableSpace_le ℱ T)
  have hf_amb_int : Integrable f (prodAmbMeasure P T) :=
    ⟨hf_amb_sm.aestronglyMeasurable, by
      rw [HasFiniteIntegral, ← lintegral_trim (progMeasurableSpace_le ℱ T) hf_sm.eNorm]
      exact hf_int.2⟩
  rw [integral_prodAmbMeasure hf_amb_sm.aestronglyMeasurable]
  have hf_prod_int : Integrable (fun q : ℝ × Ω ↦ f (toIic T q.1, q.2))
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) := by
    rw [prodAmbMeasure_eq_map P T] at hf_amb_int
    exact (integrable_map_measure hf_amb_sm.aestronglyMeasurable
      ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hf_amb_int
  exact integral_prod_symm _ hf_prod_int

/-- Lebesgue integral over `prodAmbMeasure P T` equals the iterated `P`-lintegral over
`Icc (0 : ℝ) T`. -/
theorem lintegral_prodAmbMeasure {P : Measure Ω} [SFinite P] {T : ℝ≥0}
    {f : Set.Iic T × Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(prodAmbMeasure P T) =
      ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) T, f (toIic T s, ω)) ∂P := by
  rw [prodAmbMeasure_eq_map P T,
    lintegral_map hf ((measurable_toIic T).prodMap measurable_id)]
  exact lintegral_prod_symm _ (hf.comp ((measurable_toIic T).prodMap measurable_id)).aemeasurable

/-- `eLpNorm` bridge for a strongly progressive process between `progMeasure ℱ P T` and the
iterated `P`-expectation of the `[0, T]` integral of `‖u‖ ^ p`. -/
theorem eLpNorm_progMeasure_rpow {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {p : ℝ} (hp : 0 < p) {u : ℝ≥0 → Ω → E} (hu : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P) :
    @eLpNorm _ E _ _ (progMeasurableSpace ℱ T) (fun q : Set.Iic T × Ω ↦ u q.1.val q.2)
        (ENNReal.ofReal p) (progMeasure ℱ P T) =
      ENNReal.ofReal ((∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) ^ p⁻¹) := by
  have hsm := hu.stronglyMeasurable_prog
  rw [progMeasure, eLpNorm_trim (progMeasurableSpace_le ℱ T) hsm]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (hsm.mono (progMeasurableSpace_le ℱ T)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div]
  have hmeas_int : Measurable (fun q : Set.Iic T × Ω ↦ ‖u q.1.val q.2‖ₑ ^ p) :=
    ((hsm.mono (progMeasurableSpace_le ℱ T)).eNorm).pow_const p
  rw [lintegral_prodAmbMeasure hmeas_int]
  have hinner : ∀ᵐ ω ∂P,
      (∫⁻ s in Icc (0 : ℝ) T, ‖u (toIic T s).val ω‖ₑ ^ p) =
        ENNReal.ofReal (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) := by
    filter_upwards [hu_ae] with ω hω
    have hcongr : (∫⁻ s in Icc (0 : ℝ) T, ‖u (toIic T s).val ω‖ₑ ^ p) =
        ∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal (‖u s.toNNReal ω‖ ^ p) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      rw [toIic_val_of_mem hs, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    rw [hcongr, ofReal_integral_eq_lintegral_ofReal hω
      (Eventually.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  rw [lintegral_congr_ae hinner,
    ← ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall fun ω ↦
      setIntegral_nonneg measurableSet_Icc fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω ↦
      setIntegral_nonneg measurableSet_Icc fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (inv_nonneg.mpr hp.le)]

/-- Membership in `MemLp` under `progMeasure ℱ P T` gives pathwise and `P`-integrated
`p`-th moment integrability on `[0, T]`. -/
theorem integrable_of_memLp_progMeasure {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {p : ℝ} (hp : 0 < p) {f : Set.Iic T × Ω → E}
    (hf_sm : StronglyMeasurable[progMeasurableSpace ℱ T] f)
    (hf_lp : @MemLp _ E (progMeasurableSpace ℱ T) _ _ f (ENNReal.ofReal p)
      (progMeasure ℱ P T)) :
    let u : ℝ≥0 → Ω → E := fun t ω ↦ if h : t ≤ T then f (⟨t, h⟩, ω) else 0
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P := by
  intro u
  have hf_amb : MemLp f (ENNReal.ofReal p) (prodAmbMeasure P T) :=
    memLp_of_memLp_trim (progMeasurableSpace_le ℱ T) hf_lp
  have hnorm_int : Integrable (fun q : Set.Iic T × Ω ↦ ‖f q‖ ^ p) (prodAmbMeasure P T) := by
    have hsm_amb : StronglyMeasurable f := hf_sm.mono (progMeasurableSpace_le ℱ T)
    refine ⟨(hsm_amb.norm.measurable.pow_const p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlt := hf_amb.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hsm_amb.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, one_div,
      ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp)] at hlt
    refine lt_of_eq_of_lt (lintegral_congr fun q ↦ ?_) hlt
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm]
  rw [prodAmbMeasure_eq_map P T] at hnorm_int
  have hprod : Integrable (fun q : ℝ × Ω ↦ ‖f (toIic T q.1, q.2)‖ ^ p)
      ((volume.restrict (Icc (0 : ℝ) T)).prod P) :=
    (integrable_map_measure hnorm_int.aestronglyMeasurable
      ((measurable_toIic T).prodMap measurable_id).aemeasurable).mp hnorm_int
  have hprod_swap := hprod.swap
  have hprod_iff := (integrable_prod_iff hprod_swap.aestronglyMeasurable).mp hprod_swap
  have heq_s : ∀ ω, ∀ s ∈ Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p = ‖f (toIic T s, ω)‖ ^ p := by
    intro ω s hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hto : toIic T s = ⟨s.toNNReal, hsT⟩ := Subtype.ext (toIic_val_of_mem hs)
    simp [u, hsT, hto]
  refine ⟨hprod_iff.1.mono fun ω hω ↦ hω.congr (ae_restrict_of_forall_mem measurableSet_Icc
    fun s hs ↦ (heq_s ω s hs).symm), ?_⟩
  refine hprod_iff.2.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), heq_s ω s hs]

/-- Almost-everywhere equality under `progMeasure ℱ P T` transfers to `P`-a.e. `ω` and
`volume.restrict (Icc 0 T)`-a.e. `s` equality on `s.toNNReal`. -/
theorem ae_ae_of_ae_progMeasure {α : Type*} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {f g : Set.Iic T × Ω → α}
    (hae : f =ᵐ[progMeasure ℱ P T] g) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      ∀ h : s.toNNReal ≤ T, f (⟨s.toNNReal, h⟩, ω) = g (⟨s.toNNReal, h⟩, ω) := by
  have hae_amb : f =ᵐ[prodAmbMeasure P T] g :=
    ae_of_ae_trim (progMeasurableSpace_le ℱ T) hae
  rw [prodAmbMeasure_eq_map P T] at hae_amb
  have hmap := ae_of_ae_map ((measurable_toIic T).prodMap measurable_id).aemeasurable hae_amb
  have hmem : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Icc (0 : ℝ) T)).prod P), q.1 ∈ Icc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hboth : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Icc (0 : ℝ) T)).prod P),
      ∀ h : q.1.toNNReal ≤ T, f (⟨q.1.toNNReal, h⟩, q.2) = g (⟨q.1.toNNReal, h⟩, q.2) := by
    filter_upwards [hmap, hmem] with q hq hqI hqT
    have hto : toIic T q.1 = ⟨q.1.toNNReal, hqT⟩ := Subtype.ext (toIic_val_of_mem hqI)
    change f (toIic T q.1, q.2) = g (toIic T q.1, q.2) at hq
    rwa [hto] at hq
  have hswap : ∀ᵐ q : Ω × ℝ ∂(P.prod (volume.restrict (Icc (0 : ℝ) T))),
      ∀ h : q.2.toNNReal ≤ T, f (⟨q.2.toNNReal, h⟩, q.1) = g (⟨q.2.toNNReal, h⟩, q.1) := by
    rw [← Measure.prod_swap] at hboth
    exact ae_of_ae_map measurable_swap.aemeasurable hboth
  exact Measure.ae_ae_of_ae_prod hswap

end ProgressiveMeasure

/-! ### Weak sequential compactness in uniformly convex `Lp` spaces -/

section UniformConvexWeak

/-- Weak lower semicontinuity of the norm: if `u n ⇀ x` weakly and `‖u n‖ ≤ M` for all `n`, then
`‖x‖ ≤ M`. -/
theorem norm_le_of_tendsto_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {x : E} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M)
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    ‖x‖ ≤ M := by
  have hmem : x ∈ Metric.closedBall (0 : E) M :=
    (convex_closedBall (0 : E) M).mem_of_tendsto_weak Metric.isClosed_closedBall
      (fun n ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hM n) hlim
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- Weak sequential compactness of norm-bounded sequences in `Lp E p μ` for complete uniformly
convex `E` (such as `ℝ`, any real Hilbert space `H`, or `ℓ²(κ, H)`) and `1 < p < ∞`. -/
theorem exists_subseq_tendsto_weak_lp_of_uniformConvex {α E : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {u : ℕ → Lp E p μ} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (x : Lp E p μ), StrictMono φ ∧ ‖x‖ ≤ M ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp E p μ) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp E p μ) x)) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E p μ)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := E) hp hp_top
  have hcomp : IsCompact (toWeakSpace ℝ (Lp E p μ) '' Metric.closedBall (0 : Lp E p μ) M) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 M
  have hseq : IsSeqCompact (toWeakSpace ℝ (Lp E p μ) '' Metric.closedBall (0 : Lp E p μ) M) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  obtain ⟨_, ⟨x, hx, rfl⟩, φ, hφ, hlim⟩ :=
    hseq fun n ↦ mem_image_of_mem (toWeakSpace ℝ (Lp E p μ))
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM n)
  exact ⟨φ, x, hφ, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, hlim⟩

/-- Weak sequential compactness in `L²(prog; H)` for a real Hilbert space `H`. -/
theorem exists_subseq_tendsto_weak_hilbert_prog {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {T : ℝ≥0}
    {M : ℝ} (hM_nn : 0 ≤ M) {u : ℕ → ℝ≥0 → Ω → H}
    (hu_prog : ∀ n, IsStronglyProgressiveOn ℱ T (u n))
    (hu_ae : ∀ n, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u n s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T))
    (hu_int : ∀ n, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u n s.toNNReal ω‖ ^ 2) P)
    (hu_bd : ∀ n, ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u n s.toNNReal ω‖ ^ 2) ∂P ≤ M ^ 2) :
    ∃ (φ : ℕ → ℕ) (z : ℝ≥0 → Ω → H), StrictMono φ ∧
      IsStronglyProgressiveOn ℱ T z ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖z s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ ^ 2) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ ^ 2) ∂P ≤ M ^ 2) ∧
      (∀ (w : ℝ≥0 → Ω → H), IsStronglyProgressiveOn ℱ T w →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) P →
        Tendsto (fun n ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪u (φ n) s.toNNReal ω, w s.toNNReal ω⟫_ℝ) ∂P)
          atTop (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪z s.toNNReal ω, w s.toNNReal ω⟫_ℝ) ∂P))) := by
  let _ : MeasurableSpace (Set.Iic T × Ω) := progMeasurableSpace ℱ T
  let μp : Measure (Set.Iic T × Ω) := progMeasure ℱ P T
  let _ : IsFiniteMeasure μp := isFiniteMeasure_progMeasure ℱ P T
  have hlp : ∀ (w : ℝ≥0 → Ω → H), IsStronglyProgressiveOn ℱ T w →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) P →
      MemLp (fun q : Set.Iic T × Ω ↦ w q.1.val q.2) 2 μp ∧
        eLpNorm (fun q : Set.Iic T × Ω ↦ w q.1.val q.2) 2 μp =
          ENNReal.ofReal (Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) ∂P)) := by
    intro w hwp hwae hwint
    have hwae' : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ (2 : ℝ)) (Icc 0 T) :=
      hwae.mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ (Real.rpow_two _).symm) measurableSet_Icc
    have hwint' : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ (2 : ℝ)) P :=
      hwint.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s _ ↦ (Real.rpow_two _).symm)
    have he := eLpNorm_progMeasure_rpow (ℱ := ℱ) (P := P) (T := T) two_pos hwp hwae' hwint'
    have heq2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [heq2, ← one_div, ← Real.sqrt_eq_rpow] at he
    have hint_eq : (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ (2 : ℝ)) ∂P) =
        ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s _ ↦ Real.rpow_two _)
    rw [hint_eq] at he
    exact ⟨(memLp_iff_eLpNorm_of_pos two_pos).mpr (he ▸ ENNReal.ofReal_lt_top), he⟩
  let uLp : ℕ → Lp H 2 μp := fun n ↦
    (hlp (u n) (hu_prog n) (hu_ae n) (hu_int n)).1.toLp (fun q : Set.Iic T × Ω ↦ u n q.1.val q.2)
  have hu_norm : ∀ n, ‖uLp n‖ ≤ M := fun n ↦ by
    rw [Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp (hlp (u n) (hu_prog n) (hu_ae n) (hu_int n)).1),
      (hlp (u n) (hu_prog n) (hu_ae n) (hu_int n)).2, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (hu_bd n)).trans_eq (Real.sqrt_sq hM_nn)
  obtain ⟨φ, f_lim, hφ_strict, hf_norm, hf_weak⟩ :=
    exists_subseq_tendsto_weak_lp_of_uniformConvex (p := 2) (by norm_num)
      ENNReal.ofNat_ne_top hu_norm
  let f_rep : Set.Iic T × Ω → H := (Lp.aestronglyMeasurable f_lim).mk f_lim
  have hf_rep_sm : StronglyMeasurable f_rep := (Lp.aestronglyMeasurable f_lim).stronglyMeasurable_mk
  have hf_rep_ae : (f_lim : Set.Iic T × Ω → H) =ᵐ[μp] f_rep :=
    (Lp.aestronglyMeasurable f_lim).ae_eq_mk
  let z : ℝ≥0 → Ω → H := fun t ω ↦ if h : t ≤ T then f_rep (⟨t, h⟩, ω) else 0
  have hz_prog : IsStronglyProgressiveOn ℱ T z :=
    isStronglyProgressiveOn_of_stronglyMeasurable_prog hf_rep_sm
  have hz_pair := integrable_of_memLp_progMeasure (ℱ := ℱ) (P := P) (T := T) two_pos
    hf_rep_sm ((show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num) ▸ (Lp.memLp f_lim).ae_eq hf_rep_ae)
  have hz_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖z s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
    hz_pair.1.mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ Real.rpow_two _) measurableSet_Icc
  have hz_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ ^ 2) P :=
    hz_pair.2.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s _ ↦ Real.rpow_two _)
  have hz_eq : (fun q : Set.Iic T × Ω ↦ z q.1.val q.2) = f_rep := by
    ext q; exact dite_eq_left (Set.mem_Iic.mp q.1.property)
  have hz_bd : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ ^ 2) ∂P ≤ M ^ 2 := by
    have he := (hlp z hz_prog hz_ae hz_int).2
    rw [hz_eq, eLpNorm_congr_ae hf_rep_ae.symm] at he
    have h1 : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ ^ 2) ∂P) ≤ M := by
      rw [← ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← he, ← Lp.norm_def]
      exact hf_norm
    have hnn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖z s.toNNReal ω‖ ^ 2) ∂P :=
      integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  refine ⟨φ, z, hφ_strict, hz_prog, hz_ae, hz_int, hz_bd, ?_⟩
  intro w hwp hwae hwint
  let wLp : Lp H 2 μp := (hlp w hwp hwae hwint).1.toLp (fun q : Set.Iic T × Ω ↦ w q.1.val q.2)
  have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf_weak) (innerSL ℝ wLp)
  have hrew : ∀ (g : Lp H 2 μp) (v : ℝ≥0 → Ω → H), IsStronglyProgressiveOn ℱ T v →
      (g : Set.Iic T × Ω → H) =ᵐ[μp] (fun q ↦ v q.1.val q.2) →
      innerSL ℝ wLp g = ∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪v s.toNNReal ω, w s.toNNReal ω⟫_ℝ) ∂P := by
    intro g v hvp hg_ae
    rw [innerSL_apply_apply, L2.inner_def]
    have hsm_ip : StronglyMeasurable (fun q : Set.Iic T × Ω ↦ ⟪v q.1.val q.2, w q.1.val q.2⟫_ℝ) :=
      hvp.stronglyMeasurable_prog.inner hwp.stronglyMeasurable_prog
    have hcongr : (fun q : Set.Iic T × Ω ↦ ⟪wLp q, g q⟫_ℝ) =ᵐ[μp]
        fun q ↦ ⟪v q.1.val q.2, w q.1.val q.2⟫_ℝ := by
      filter_upwards [MemLp.coeFn_toLp (hlp w hwp hwae hwint).1, hg_ae] with q h1 h2
      rw [h1, h2, real_inner_comm]
    rw [integral_congr_ae hcongr,
      integral_progMeasure_eq_iterated hsm_ip ((L2.integrable_inner wLp g).congr hcongr)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
    rw [toIic_val_of_mem hs]
  have hz_ae_f : (f_lim : Set.Iic T × Ω → H) =ᵐ[μp] fun q ↦ z q.1.val q.2 := by rwa [hz_eq]
  have hlim_n : (fun n ↦ innerSL ℝ wLp (uLp (φ n))) =
      fun n ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪u (φ n) s.toNNReal ω, w s.toNNReal ω⟫_ℝ) ∂P := by
    ext n
    exact hrew (uLp (φ n)) (u (φ n)) (hu_prog (φ n))
      (MemLp.coeFn_toLp (hlp (u (φ n)) (hu_prog (φ n)) (hu_ae (φ n)) (hu_int (φ n))).1)
  rwa [hlim_n, hrew f_lim z hz_prog hz_ae_f] at hlim

end UniformConvexWeak

/-! ### Hilbert–Schmidt `ℓ²(κ, H)` bridge and weak continuity of cylindrical Wiener integrals -/

section HilbertSchmidtBridge

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extract the `ℓ²(κ, H)` column family of a Hilbert–Schmidt operator `T : U →L[ℝ] H` relative to
a Hilbert basis `e : HilbertBasis κ ℝ U` (returning `0` if `T` is not Hilbert–Schmidt). -/
noncomputable def hsToColumns (e : HilbertBasis κ ℝ U) (T : U →L[ℝ] H) : ℓ²(κ, H) :=
  @dite _ T.IsHilbertSchmidt (Classical.propDecidable _)
    (fun h ↦ ⟨fun k ↦ T (e k),
      (T.hilbertSchmidtEnergy_ne_top_iff_memℓp e).mp (h.hilbertSchmidtEnergy_ne_top e)⟩)
    (fun _ ↦ 0)

theorem columnOperator_hsToColumns (e : HilbertBasis κ ℝ U) {T : U →L[ℝ] H}
    (hT : T.IsHilbertSchmidt) : e.columnOperator (hsToColumns e T) = T := by
  unfold hsToColumns
  rw [dite_eq_left hT]
  exact e.columnOperator_mk T _

theorem norm_hsToColumns (e : HilbertBasis κ ℝ U) {T : U →L[ℝ] H} (hT : T.IsHilbertSchmidt) :
    ‖hsToColumns e T‖ = T.hilbertSchmidtNorm := by
  rw [← e.hilbertSchmidtNorm_columnOperator (hsToColumns e T), columnOperator_hsToColumns e hT]

theorem isHilbertSchmidt_columnOperator (e : HilbertBasis κ ℝ U) (f : ℓ²(κ, H)) :
    (e.columnOperator f).IsHilbertSchmidt :=
  ((e.columnOperator f).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e).mpr (by simp)

@[simp]
theorem hsToColumns_columnOperator (e : HilbertBasis κ ℝ U) (f : ℓ²(κ, H)) :
    hsToColumns e (e.columnOperator f) = f :=
  e.columnOperator_injective (columnOperator_hsToColumns e (isHilbertSchmidt_columnOperator e f))

omit [CompleteSpace H] in
/-- If `Φ` is strongly progressive on `[0, T]` and pointwise Hilbert–Schmidt, then its column
process `hsToColumns e (Φ · ·)` is strongly progressive into `ℓ²(κ, H)`. -/
theorem IsStronglyProgressiveOn.comp_hsToColumns [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (e : HilbertBasis κ ℝ U) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ : IsStronglyProgressiveOn ℱ T Φ) (hHS : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ hsToColumns e (Φ t ω)) := by
  let _ : DecidableEq κ := Classical.decEq κ
  let _ : Countable κ := countable_of_hBasis e
  by_cases hκ : Nonempty κ
  · obtain ⟨enum, henum⟩ := exists_surjective_nat κ
    let finPart : ℕ → Finset κ := fun N ↦ (Finset.range N).image enum
    intro t ht
    let approx : ℕ → Set.Iic t × Ω → ℓ²(κ, H) := fun N p ↦
      ∑ k ∈ finPart N, lp.single 2 k (Φ p.1.val p.2 (e k))
    have happrox_sm :
        ∀ N, StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)] (approx N) := by
      intro N
      have heq : approx N = ∑ k ∈ finPart N, fun p : Set.Iic t × Ω ↦
          lp.single (E := fun _ : κ ↦ H) 2 k (Φ p.1.val p.2 (e k)) := by
        ext p; simp [approx, Finset.sum_apply]
      rw [heq]
      refine Finset.stronglyMeasurable_sum (finPart N) fun k _ ↦ ?_
      have hsingle : Continuous (fun v : H ↦ lp.single (E := fun _ : κ ↦ H) 2 k v) :=
        (lp.singleContinuousLinearMap (𝕜 := ℝ) (E := fun _ : κ ↦ H) 2 k).continuous
      have heval : Continuous (fun L : U →L[ℝ] H ↦ L (e k)) :=
        (ContinuousLinearMap.apply ℝ H (e k)).continuous
      exact (hsingle.comp heval).comp_stronglyMeasurable (hΦ t ht)
    refine stronglyMeasurable_of_tendsto atTop happrox_sm (tendsto_pi_nhds.mpr fun p ↦ ?_)
    have hsum : Tendsto (fun s : Finset κ ↦ ∑ k ∈ s, lp.single (E := fun _ : κ ↦ H) 2 k
        (hsToColumns e (Φ p.1.val p.2) k)) atTop (𝓝 (hsToColumns e (Φ p.1.val p.2))) :=
      lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (hsToColumns e (Φ p.1.val p.2))
    rw [Metric.tendsto_atTop] at hsum ⊢
    intro ε hε
    obtain ⟨F, hF⟩ := hsum ε hε
    have hexN : ∃ N, F ⊆ finPart N := by
      choose m hm using fun k : F ↦ henum k.val
      refine ⟨F.attach.sup m + 1, fun k hk ↦ ?_⟩
      exact Finset.mem_image.mpr ⟨m ⟨k, hk⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_attach F ⟨k, hk⟩))),
        hm ⟨k, hk⟩⟩
    obtain ⟨N, hN⟩ := hexN
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub : F ⊆ finPart n := hN.trans (Finset.image_subset_image (Finset.range_mono hn))
    have hval : ∀ k, hsToColumns e (Φ p.1.val p.2) k = Φ p.1.val p.2 (e k) := fun k ↦ by
      unfold hsToColumns
      rw [dite_eq_left (hHS p.1.val (p.1.property.trans ht) p.2)]
      rfl
    simpa only [approx, hval] using hF (finPart n) hsub
  · rw [not_nonempty_iff] at hκ
    have h0 : (fun t ω ↦ hsToColumns e (Φ t ω)) = fun _ _ ↦ (0 : ℓ²(κ, H)) := by
      ext t ω k; exact isEmptyElim k
    rw [h0]
    exact isStronglyProgressiveOn_const ℱ T 0

/-- **Weak sequential compactness in `L^2(prog; HS)` and weak continuity of cylindrical Wiener
integrals**: given strongly progressive HS processes `Φ n` uniformly bounded in `L^2(prog; HS)`
by `M ≥ 0`, there exist a subsequence `φ` and a strongly progressive HS process `Z` with
`L^2(prog; HS)` norm at most `M` such that:
1. the column processes `hsToColumns e (Φ (φ n))` converge weakly to `hsToColumns e Z` in
   `Lp (ℓ²(κ, H)) 2 (progMeasure ℱ P T)`, and
2. for every `t ≤ T` and `Y ∈ L^2(P; H)`, the cylindrical HS Wiener integrals satisfy
   `∫ ⟪I (φ n) t ω, Y ω⟫ ∂P → ∫ ⟪I_Z t ω, Y ω⟫ ∂P`. -/
theorem exists_subseq_tendsto_weak_hs [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {M : ℝ} (hM_nn : 0 ≤ M)
    {Φ : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : ∀ n, IsStronglyProgressiveOn ℱ T (Φ n))
    (hΦ_hs : ∀ n, ∀ t ≤ T, ∀ ω, (Φ n t ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ n, ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ n s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T))
    (hΦ_int : ∀ n, Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ n s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    (hΦ_bd : ∀ n,
      ∫ ω, (∫ s in Icc (0 : ℝ) T, (Φ n s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤ M ^ 2) :
    ∃ (φ : ℕ → ℕ) (Z : ℝ≥0 → Ω → (U →L[ℝ] H)), StrictMono φ ∧
      IsStronglyProgressiveOn ℱ T Z ∧
      (∀ t ≤ T, ∀ ω, (Z t ω).IsHilbertSchmidt) ∧
      (∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤ M ^ 2) ∧
      (∀ (Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)), IsStronglyProgressiveOn ℱ T Ψ →
        (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
        (∀ᵐ ω ∂P,
          IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
        Tendsto (fun n ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
            ⟪hsToColumns e (Φ (φ n) s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P)
          atTop (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) T,
            ⟪hsToColumns e (Z s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P))) ∧
      (∀ (I : ℕ → ℝ≥0 → Ω → H) (I_Z : ℝ≥0 → Ω → H),
        (∀ n, IsCylindricalHSWienerIntegral ℱ P β e T (Φ n) (I n)) →
        IsCylindricalHSWienerIntegral ℱ P β e T Z I_Z →
        ∀ t ≤ T, ∀ Y : Ω → H, MemLp Y 2 P →
          Tendsto (fun n ↦ ∫ ω, ⟪I (φ n) t ω, Y ω⟫_ℝ ∂P) atTop
            (𝓝 (∫ ω, ⟪I_Z t ω, Y ω⟫_ℝ ∂P))) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let _ : MeasurableSpace (Set.Iic T × Ω) := progMeasurableSpace ℱ T
  let μp : Measure (Set.Iic T × Ω) := progMeasure ℱ P T
  let _ : IsFiniteMeasure μp := isFiniteMeasure_progMeasure ℱ P T
  have hcol_lp : ∀ (Ψ : ℝ≥0 → Ω → (U →L[ℝ] H)), IsStronglyProgressiveOn ℱ T Ψ →
      (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
      (∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
      MemLp (fun q : Set.Iic T × Ω ↦ hsToColumns e (Ψ q.1.val q.2)) 2 μp ∧
        eLpNorm (fun q : Set.Iic T × Ω ↦ hsToColumns e (Ψ q.1.val q.2)) 2 μp =
          ENNReal.ofReal (Real.sqrt (∫ ω,
            (∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
    intro Ψ hΨp hΨhs hΨae hΨint
    have hcp := hΨp.comp_hsToColumns e hΨhs
    have hrew : ∀ ω, ∀ s ∈ Icc (0 : ℝ) T,
        ‖hsToColumns e (Ψ s.toNNReal ω)‖ ^ (2 : ℝ) =
          (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun ω s hs ↦ by
      rw [Real.rpow_two, norm_hsToColumns e (hΨhs _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
    have hcae : ∀ᵐ ω ∂P,
        IntegrableOn (fun s : ℝ ↦ ‖hsToColumns e (Ψ s.toNNReal ω)‖ ^ (2 : ℝ)) (Icc (0 : ℝ) T) :=
      hΨae.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ (hrew ω s hs).symm) measurableSet_Icc
    have hcint : Integrable (fun ω ↦
        ∫ s in Icc (0 : ℝ) T, ‖hsToColumns e (Ψ s.toNNReal ω)‖ ^ (2 : ℝ)) P :=
      hΨint.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ (hrew ω s hs).symm)
    have he := eLpNorm_progMeasure_rpow (ℱ := ℱ) (P := P) (T := T) two_pos hcp hcae hcint
    have heq2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [heq2, ← one_div, ← Real.sqrt_eq_rpow] at he
    have hint_eq : (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖hsToColumns e (Ψ s.toNNReal ω)‖ ^ (2 : ℝ)) ∂P) =
        ∫ ω, (∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ hrew ω s hs)
    rw [hint_eq] at he
    exact ⟨(memLp_iff_eLpNorm_of_pos two_pos).mpr (he ▸ ENNReal.ofReal_lt_top), he⟩
  let colLp : ℕ → Lp (ℓ²(κ, H)) 2 μp := fun n ↦
    (hcol_lp (Φ n) (hΦ_prog n) (hΦ_hs n) (hΦ_ae n) (hΦ_int n)).1.toLp
      (fun q : Set.Iic T × Ω ↦ hsToColumns e (Φ n q.1.val q.2))
  have hcol_bd : ∀ n, ‖colLp n‖ ≤ M := fun n ↦ by
    rw [Lp.norm_def,
      eLpNorm_congr_ae (MemLp.coeFn_toLp
        (hcol_lp (Φ n) (hΦ_prog n) (hΦ_hs n) (hΦ_ae n) (hΦ_int n)).1),
      (hcol_lp (Φ n) (hΦ_prog n) (hΦ_hs n) (hΦ_ae n) (hΦ_int n)).2,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (hΦ_bd n)).trans_eq (Real.sqrt_sq hM_nn)
  obtain ⟨φ, f_lim, hφ_strict, hf_norm, hf_weak⟩ :=
    exists_subseq_tendsto_weak_lp_of_uniformConvex (p := 2) (by norm_num) ENNReal.ofNat_ne_top
      hcol_bd
  let f_rep : Set.Iic T × Ω → ℓ²(κ, H) := (Lp.aestronglyMeasurable f_lim).mk f_lim
  have hf_rep_sm : StronglyMeasurable f_rep := (Lp.aestronglyMeasurable f_lim).stronglyMeasurable_mk
  have hf_rep_ae : (f_lim : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp] f_rep :=
    (Lp.aestronglyMeasurable f_lim).ae_eq_mk
  let Z_col : ℝ≥0 → Ω → ℓ²(κ, H) := fun t ω ↦ if h : t ≤ T then f_rep (⟨t, h⟩, ω) else 0
  let Z : ℝ≥0 → Ω → (U →L[ℝ] H) := fun t ω ↦ e.columnOperator (Z_col t ω)
  have hZ_col_prog : IsStronglyProgressiveOn ℱ T Z_col :=
    isStronglyProgressiveOn_of_stronglyMeasurable_prog hf_rep_sm
  have hZ_prog : IsStronglyProgressiveOn ℱ T Z :=
    hZ_col_prog.comp_continuous e.columnOperator.continuous
  have hZ_hs : ∀ t ≤ T, ∀ ω, (Z t ω).IsHilbertSchmidt := fun t _ ω ↦
    isHilbertSchmidt_columnOperator e (Z_col t ω)
  have hZ_int_pair := integrable_of_memLp_progMeasure (ℱ := ℱ) (P := P) (T := T) two_pos
    hf_rep_sm ((show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num) ▸ (Lp.memLp f_lim).ae_eq hf_rep_ae)
  have hZ_norm_eq : ∀ s ω, (Z s ω).hilbertSchmidtNorm ^ 2 = ‖Z_col s ω‖ ^ (2 : ℝ) := fun s ω ↦ by
    rw [Real.rpow_two, e.hilbertSchmidtNorm_columnOperator]
  have hZ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
    hZ_int_pair.1.mono fun ω hω ↦
      hω.congr_fun (fun s _ ↦ (hZ_norm_eq _ _).symm) measurableSet_Icc
  have hZ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    hZ_int_pair.2.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s _ ↦ (hZ_norm_eq _ _).symm)
  have hZ_col_eq : (fun q : Set.Iic T × Ω ↦ hsToColumns e (Z q.1.val q.2)) = f_rep := by
    ext q; simp only [Z, Z_col, dite_eq_left
        (Set.mem_Iic.mp q.1.property), hsToColumns_columnOperator]
  have hZ_bd :
      ∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤ M ^ 2 := by
    have he := (hcol_lp Z hZ_prog hZ_hs hZ_ae hZ_int).2
    rw [hZ_col_eq, eLpNorm_congr_ae hf_rep_ae.symm] at he
    have h1 : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
        (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) ≤ M := by
      rw [← ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← he, ← Lp.norm_def]
      exact hf_norm
    have hnn : 0 ≤
        ∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    simpa only [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  refine ⟨φ, Z, hφ_strict, hZ_prog, hZ_hs, hZ_ae, hZ_int, hZ_bd, ?_, ?_⟩
  · intro Ψ hΨp hΨhs hΨae hΨint
    let ψLp : Lp (ℓ²(κ, H)) 2 μp := (hcol_lp Ψ hΨp hΨhs hΨae hΨint).1.toLp
      (fun q : Set.Iic T × Ω ↦ hsToColumns e (Ψ q.1.val q.2))
    have hlim_ip := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf_weak) (innerSL ℝ ψLp)
    have hrew : ∀ (g : Lp (ℓ²(κ, H)) 2 μp) (Φ' : ℝ≥0 → Ω → (U →L[ℝ] H)),
        IsStronglyProgressiveOn ℱ T Φ' → (∀ t ≤ T, ∀ ω, (Φ' t ω).IsHilbertSchmidt) →
        (g : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp] (fun q ↦ hsToColumns e (Φ' q.1.val q.2)) →
        innerSL ℝ ψLp g = ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (Φ' s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P := by
      intro g Φ' hΦ'p hΦ'hs hg_ae
      rw [innerSL_apply_apply, L2.inner_def]
      have hsm_ip : StronglyMeasurable
          (fun q : Set.Iic T × Ω ↦ ⟪hsToColumns e (Φ' q.1.val q.2),
            hsToColumns e (Ψ q.1.val q.2)⟫_ℝ) :=
        ((hΦ'p.comp_hsToColumns e hΦ'hs).stronglyMeasurable_prog).inner
          ((hΨp.comp_hsToColumns e hΨhs).stronglyMeasurable_prog)
      have hcongr : (fun q : Set.Iic T × Ω ↦ ⟪ψLp q, g q⟫_ℝ) =ᵐ[μp]
          fun q ↦ ⟪hsToColumns e (Φ' q.1.val q.2), hsToColumns e (Ψ q.1.val q.2)⟫_ℝ := by
        filter_upwards [MemLp.coeFn_toLp (hcol_lp Ψ hΨp hΨhs hΨae hΨint).1, hg_ae] with q h1 h2
        rw [h1, h2, real_inner_comm]
      have hint_ip : Integrable (fun q : Set.Iic T × Ω ↦
          ⟪hsToColumns e (Φ' q.1.val q.2), hsToColumns e (Ψ q.1.val q.2)⟫_ℝ) μp :=
        (L2.integrable_inner ψLp g).congr hcongr
      rw [integral_congr_ae hcongr, integral_progMeasure_eq_iterated hsm_ip hint_ip]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
      rw [toIic_val_of_mem hs]
    have hZ_ae_f : (f_lim : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp]
        fun q : Set.Iic T × Ω ↦ hsToColumns e (Z q.1.val q.2) := by
      rwa [hZ_col_eq]
    have hlim_rew : (fun n ↦ innerSL ℝ ψLp (colLp (φ n))) =
        fun n ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪hsToColumns e (Φ (φ n) s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P := by
      ext n
      exact hrew (colLp (φ n)) (Φ (φ n)) (hΦ_prog (φ n)) (hΦ_hs (φ n))
        (MemLp.coeFn_toLp (hcol_lp (Φ (φ n)) (hΦ_prog (φ n)) (hΦ_hs (φ n))
          (hΦ_ae (φ n)) (hΦ_int (φ n))).1)
    rw [hlim_rew, hrew f_lim Z hZ_prog hZ_hs hZ_ae_f] at hlim_ip
    exact hlim_ip
  · intro I I_Z hI hIZ t ht Y hY
    have hwiener_ex : ∀ g : Lp (ℓ²(κ, H)) 2 μp, ∃ Ig : ℝ≥0 → Ω → H,
        IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ if h : s ≤ T then e.columnOperator ((Lp.aestronglyMeasurable g).mk g
            (⟨s, h⟩, ω)) else 0) Ig := by
      intro g
      let gr := (Lp.aestronglyMeasurable g).mk g
      have hgr_sm : StronglyMeasurable gr := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
      have hgr_ae : (g : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp] gr :=
        (Lp.aestronglyMeasurable g).ae_eq_mk
      let Φg : ℝ≥0 → Ω → (U →L[ℝ] H) :=
        fun s ω ↦ if h : s ≤ T then e.columnOperator (gr (⟨s, h⟩, ω)) else 0
      have hΦg_prog : IsStronglyProgressiveOn ℱ T Φg := by
        have h1 := (isStronglyProgressiveOn_of_stronglyMeasurable_prog hgr_sm).comp_continuous
          e.columnOperator.continuous
        intro r hr
        have heq : (fun p : Set.Iic r × Ω ↦ Φg p.1.val p.2) =
            fun p : Set.Iic r × Ω ↦ e.columnOperator
              (if h : p.1.val ≤ T then gr (⟨p.1.val, h⟩, p.2) else 0) := by
          funext p
          have hpT : p.1.val ≤ T := (Set.mem_Iic.mp p.1.property).trans hr
          simp only [Φg, hpT, ↓reduceDIte]
        rw [heq]; exact h1 r hr
      have hΦg_hs : ∀ s ≤ T, ∀ ω, (Φg s ω).IsHilbertSchmidt := fun s hs ω ↦ by
        simp only [Φg, hs, ↓reduceDIte]
        exact isHilbertSchmidt_columnOperator e _
      have hpair := integrable_of_memLp_progMeasure (ℱ := ℱ) (P := P) (T := T) two_pos
        hgr_sm ((show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num) ▸ (Lp.memLp g).ae_eq hgr_ae)
      have hrew : ∀ s ω, (Φg s ω).hilbertSchmidtNorm ^ 2 =
          ‖(if h : s ≤ T then gr (⟨s, h⟩, ω) else 0)‖ ^ (2 : ℝ) := fun s ω ↦ by
        by_cases hs : s ≤ T <;> simp [Φg, hs, e.hilbertSchmidtNorm_columnOperator]
      obtain ⟨Ig, hIg, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral e T hΦg_prog hΦg_hs
        (hpair.1.mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ (hrew _ _).symm) measurableSet_Icc)
        (hpair.2.congr (Eventually.of_forall fun ω ↦
          setIntegral_congr_fun measurableSet_Icc fun s _ ↦ (hrew _ _).symm))
      exact ⟨Ig, hIg⟩
    choose W hW using hwiener_ex
    have hW_memLp : ∀ g : Lp (ℓ²(κ, H)) 2 μp, MemLp (W g t) 2 P := fun g ↦
      (hW g).hasContinuousSupMoment.memLp_eval ht
    have hW_norm_le : ∀ g : Lp (ℓ²(κ, H)) 2 μp, ‖(hW_memLp g).toLp (W g t)‖ ≤ ‖g‖ := by
      intro g
      have hiso := (hW g).2.2.2.2.2.2.2.1 t ht
      have hsub : ∫ ω, (∫ s in Icc (0 : ℝ) t,
            (if h : s.toNNReal ≤ T then e.columnOperator ((Lp.aestronglyMeasurable g).mk g
              (⟨s.toNNReal, h⟩, ω)) else 0).hilbertSchmidtNorm ^ 2) ∂P ≤
          ∫ ω, (∫ s in Icc (0 : ℝ) T,
            (if h : s.toNNReal ≤ T then e.columnOperator ((Lp.aestronglyMeasurable g).mk g
              (⟨s.toNNReal, h⟩, ω)) else 0).hilbertSchmidtNorm ^ 2) ∂P := by
        refine integral_mono_ae ?_ (hW g).integrable_integral_hilbertSchmidtNorm_sq ?_
        · have hsm_t := ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq e
            (hW g).isStronglyProgressiveOn (fun r hr ω ↦ (hW g).isHilbertSchmidt hr ω)
            ).stronglyMeasurable_setIntegral_Icc ht).mono (ℱ.le t)
          refine (hW g).integrable_integral_hilbertSchmidtNorm_sq.mono'
            hsm_t.aestronglyMeasurable ?_
          filter_upwards [(hW g).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
          rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
          exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_right (by exact_mod_cast ht)))
        · filter_upwards [(hW g).ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
          exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_right (by exact_mod_cast ht)))
      have hg_sq : ∫ ω, (∫ s in Icc (0 : ℝ) T,
            (if h : s.toNNReal ≤ T then e.columnOperator ((Lp.aestronglyMeasurable g).mk g
              (⟨s.toNNReal, h⟩, ω)) else 0).hilbertSchmidtNorm ^ 2) ∂P = ‖g‖ ^ 2 := by
        let Φg : ℝ≥0 → Ω → (U →L[ℝ] H) :=
          fun s ω ↦ if h : s ≤ T then e.columnOperator ((Lp.aestronglyMeasurable g).mk g
            (⟨s, h⟩, ω)) else 0
        have he := (hcol_lp Φg (hW g).isStronglyProgressiveOn
          (fun r hr ω ↦ (hW g).isHilbertSchmidt hr ω)
          (hW g).ae_integrableOn_hilbertSchmidtNorm_sq
          (hW g).integrable_integral_hilbertSchmidtNorm_sq).2
        have hcol_g : (fun q : Set.Iic T × Ω ↦ hsToColumns e (Φg q.1.val q.2)) =
            (Lp.aestronglyMeasurable g).mk g := by
          ext q; simp only [Φg, dite_eq_left
              (Set.mem_Iic.mp q.1.property), hsToColumns_columnOperator]
        rw [hcol_g, eLpNorm_congr_ae (Lp.aestronglyMeasurable g).ae_eq_mk.symm] at he
        have hsqrt : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
            (Φg s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) = ‖g‖ := by
          rw [Lp.norm_def, he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
        have hnn : 0 ≤
            ∫ ω, (∫ s in Icc (0 : ℝ) T, (Φg s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
          integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
        have h2 := congrArg (· ^ 2) hsqrt
        dsimp only [Φg] at h2 hnn
        rw [Real.sq_sqrt hnn] at h2
        exact h2
      have hW_sq : ‖(hW_memLp g).toLp (W g t)‖ ^ 2 = ∫ ω, ‖W g t ω‖ ^ 2 ∂P := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ((MemLp.coeFn_toLp (hW_memLp g)).mono fun ω hω ↦ ?_)
        dsimp only
        rw [hω, real_inner_self_eq_norm_sq]
      have hsq_le : ‖(hW_memLp g).toLp (W g t)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [hW_sq, hiso, ← hg_sq]; exact hsub
      exact le_of_sq_le_sq hsq_le (norm_nonneg g)
    have hW_congr :
        ∀ (g : Lp (ℓ²(κ, H)) 2 μp) (Φ' : ℝ≥0 → Ω → (U →L[ℝ] H)) (I' : ℝ≥0 → Ω → H)
          (hI' : IsCylindricalHSWienerIntegral ℱ P β e T Φ' I'),
        (g : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp] (fun q ↦ hsToColumns e (Φ' q.1.val q.2)) →
        (hW_memLp g).toLp (W g t) = (hI'.hasContinuousSupMoment.memLp_eval ht).toLp (I' t) := by
      intro g Φ' I' hI' hg_ae
      have hae_ae := ae_ae_of_ae_progMeasure
        ((Lp.aestronglyMeasurable g).ae_eq_mk.symm.trans hg_ae)
      have hae_op : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
          (if h : s.toNNReal ≤ T then e.columnOperator ((Lp.aestronglyMeasurable g).mk g
            (⟨s.toNNReal, h⟩, ω)) else 0) = Φ' s.toNNReal ω := by
        filter_upwards [hae_ae] with ω hω
        filter_upwards [hω, ae_restrict_mem measurableSet_Icc] with s hs hsI
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hsI.2
        rw [dite_eq_left hsT, hs hsT]
        exact columnOperator_hsToColumns e (hI'.isHilbertSchmidt hsT ω)
      have hae_eq := (hW g).ae_forall_eq_of_ae_eq hβ hI' hae_op
      exact MemLp.toLp_congr _ _ (hae_eq.mono fun ω hω ↦ hω t ht)
    let L : Lp (ℓ²(κ, H)) 2 μp →ₗ[ℝ] Lp H 2 P :=
      { toFun := fun g ↦ (hW_memLp g).toLp (W g t)
        map_add' := fun g₁ g₂ ↦ by
          have hsum := (hW g₁).wAdd hβ (hW g₂)
          refine (hW_congr (g₁ + g₂) _ _ hsum ?_).trans ?_
          · filter_upwards [Lp.coeFn_add g₁ g₂, (Lp.aestronglyMeasurable g₁).ae_eq_mk,
              (Lp.aestronglyMeasurable g₂).ae_eq_mk] with q h1 h2 h3
            have hqT : q.1.val ≤ T := Set.mem_Iic.mp q.1.property
            rw [h1, Pi.add_apply, h2, h3]
            simp only [hqT, ↓reduceDIte, ← map_add, hsToColumns_columnOperator]
          · exact MemLp.toLp_add (hW_memLp g₁) (hW_memLp g₂)
        map_smul' := fun c g ↦ by
          have hsm := (hW g).wSmul hβ c
          refine (hW_congr (c • g) _ _ hsm ?_).trans ?_
          · filter_upwards [Lp.coeFn_smul c g, (Lp.aestronglyMeasurable g).ae_eq_mk] with q h1 h2
            have hqT : q.1.val ≤ T := Set.mem_Iic.mp q.1.property
            rw [h1, Pi.smul_apply, h2]
            simp only [hqT, ↓reduceDIte, ← map_smul, hsToColumns_columnOperator]
          · apply Lp.ext
            filter_upwards [MemLp.coeFn_toLp (hsm.hasContinuousSupMoment.memLp_eval ht),
              Lp.coeFn_smul c ((hW_memLp g).toLp (W g t)), MemLp.coeFn_toLp (hW_memLp g)] with
              ω h1 h2 h3
            simp only [RingHom.id_apply, Pi.smul_apply] at h1 h2 ⊢
            rw [h1, h2, h3] }
    let L_clm : Lp (ℓ²(κ, H)) 2 μp →L[ℝ] Lp H 2 P := L.mkContinuous 1 fun g ↦ by
      rw [one_mul]; exact hW_norm_le g
    let Y_lp : Lp H 2 P := hY.toLp Y
    let Λ : StrongDual ℝ (Lp (ℓ²(κ, H)) 2 μp) := (innerSL ℝ Y_lp).comp L_clm
    have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf_weak) Λ
    have hΛ_eq :
        ∀ (g : Lp (ℓ²(κ, H)) 2 μp) (Φ' : ℝ≥0 → Ω → (U →L[ℝ] H)) (I' : ℝ≥0 → Ω → H)
          (hI' : IsCylindricalHSWienerIntegral ℱ P β e T Φ' I'),
        (g : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp] (fun q ↦ hsToColumns e (Φ' q.1.val q.2)) →
        Λ g = ∫ ω, ⟪I' t ω, Y ω⟫_ℝ ∂P := fun g Φ' I' hI' hg_ae ↦ by
      change ⟪Y_lp, L g⟫_ℝ = _
      rw [show L g = (hI'.hasContinuousSupMoment.memLp_eval ht).toLp (I' t) from
        hW_congr g Φ' I' hI' hg_ae, L2.inner_def]
      refine integral_congr_ae ((MemLp.coeFn_toLp hY).and
        (MemLp.coeFn_toLp (hI'.hasContinuousSupMoment.memLp_eval ht))
        |>.mono fun ω ⟨h1, h2⟩ ↦ ?_)
      dsimp only
      rw [h1, h2, real_inner_comm]
    have hZ_ae_f : (f_lim : Set.Iic T × Ω → ℓ²(κ, H)) =ᵐ[μp]
        fun q : Set.Iic T × Ω ↦ hsToColumns e (Z q.1.val q.2) := by rwa [hZ_col_eq]
    have hlim_n : (fun n ↦ Λ (colLp (φ n))) = fun n ↦ ∫ ω, ⟪I (φ n) t ω, Y ω⟫_ℝ ∂P := by
      ext n
      exact hΛ_eq (colLp (φ n)) (Φ (φ n)) (I (φ n)) (hI (φ n))
        (MemLp.coeFn_toLp (hcol_lp (Φ (φ n)) (hΦ_prog (φ n)) (hΦ_hs (φ n))
          (hΦ_ae (φ n)) (hΦ_int (φ n))).1)
    rw [hlim_n, hΛ_eq f_lim Z I_Z hIZ hZ_ae_f] at hlim
    exact hlim

end HilbertSchmidtBridge

end ProbabilityTheory
