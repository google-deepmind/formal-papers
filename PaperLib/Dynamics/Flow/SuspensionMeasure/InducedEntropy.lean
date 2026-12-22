module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.Dynamics.Flow.SuspensionMeasure.UnboundedSkyscraper
public import Mathlib.Probability.ConditionalProbability

/-!
# Kac's Return-Time Expectation and Abramov's Induced-Transformation Entropy Formula

Establishes the real-valued integrability and expectation form of Kac's lemma on conditional
probability spaces `μ[|A]`, together with Abramov's entropy formula for Kakutani's induced
transformation `MeasureTheory.inducedMap`:
$$h_{\mu[\cdot \mid A]}(T_A) = \frac{h_\mu(T)}{\mu(A)}$$
in `[0, ∞]` for every ergodic probability-preserving measurable equivalence `e : X ≃ᵐ X` and
measurable subset `A ⊆ X` with `μ A ≠ 0`.

The proof embeds the Kac–Abramov skyscraper over `(X, μ[|A], inducedMap e A)` with height
`m x = max 1 (firstReturnTime e A x).toNat` into `(X, μ, e)` via `(x, j) ↦ e^[j] x` on the
full-measure recurrent skyscraper domain, applies
`Dynamics.kolmogorovSinaiEntropy_skyscraperMap_of_integrable`, and transports metric entropy along
`Dynamics.kolmogorovSinaiEntropy_restrict_subtype` and
`MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_congr_equiv`.

## Main declarations

- `MeasureTheory.integrable_firstReturnTime_toNat_cond`: `μ[|A]`-integrability of
  `fun x ↦ ((firstReturnTime T A x).toNat : ℝ)` for any ergodic probability-preserving map `T`.
- `MeasureTheory.ofReal_integral_firstReturnTime_toNat_cond`,
  `MeasureTheory.integral_firstReturnTime_toNat_cond`: Kac's expectation identity
  `∫ x, ((firstReturnTime T A x).toNat : ℝ) ∂(μ[|A]) = (μ.real A)⁻¹` and its `ENNReal` form.
- `MeasureTheory.MeasurePreserving.inducedMap_cond`, `Ergodic.inducedMap_cond`: measure
  preservation and ergodicity of `inducedMap e A` under `μ[|A]`.
- `MeasureTheory.kolmogorovSinaiEntropy_inducedMap_cond`: Abramov's formula
  `kolmogorovSinaiEntropy (inducedMap e A) (μ[|A]) = kolmogorovSinaiEntropy e μ / μ A`.
- `MeasureTheory.kolmogorovSinaiEntropy_inducedMap_cond_toReal`,
  `MeasureTheory.kolmogorovSinaiEntropy_inducedMap_cond_eq_zero_iff`,
  `MeasureTheory.kolmogorovSinaiEntropy_inducedMap_subtype`: real-valued `toReal`, zero-entropy
  equivalence, and subtype-restriction corollaries.
- `MeasureTheory.finThreeUniformMeasure`, `MeasureTheory.finThreeShiftEquiv`,
  `MeasureTheory.ergodic_finThreeShiftEquiv`, `MeasureTheory.finThreeShift_induced_witness`:
  non-constant return-time zero-entropy `Fin 3` cyclic-shift witness.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

/-! ### 1. Kac's Integrability and Conditional Expectation of First Return Times -/

section KacIntegrability

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} {A : Set X}

private lemma measurable_firstReturnTime_toNat (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable (fun x ↦ (firstReturnTime T A x).toNat) := by
  have hret := measurable_firstReturnTime hT hA
  refine measurable_to_countable' fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have hpre : (fun x ↦ (firstReturnTime T A x).toNat) ⁻¹' {0} =
        firstReturnTime T A ⁻¹' {0} ∪ firstReturnTime T A ⁻¹' {⊤} := by
      ext x
      cases h : firstReturnTime T A x using ENat.recTopCoe <;> simp
    rw [hpre]
    exact (hret (measurableSet_singleton 0)).union (hret (measurableSet_singleton ⊤))
  · have hpre : (fun x ↦ (firstReturnTime T A x).toNat) ⁻¹' {n} =
        firstReturnTime T A ⁻¹' {(n : ℕ∞)} := by
      ext x
      cases h : firstReturnTime T A x using ENat.recTopCoe with
      | top => simp [h, hn.symm]
      | coe k => simp [h]
    rw [hpre]
    exact hret (measurableSet_singleton (n : ℕ∞))

private lemma ae_firstReturnTime_ne_top_cond [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) :
    ∀ᵐ x ∂(μ[|A]), firstReturnTime T A x ≠ ⊤ := by
  have hae1 : ∀ᵐ x ∂(μ[|A]), x ∈ A := ProbabilityTheory.ae_cond_mem hA
  have hae2 : ∀ᵐ x ∂(μ[|A]), x ∈ A → firstReturnTime T A x ≠ ⊤ :=
    ae_iff.mpr <| ProbabilityTheory.cond_absolutelyContinuous <|
      ae_iff.mp (hT.toMeasurePreserving.ae_firstReturnTime_ne_top hA.nullMeasurableSet)
  exact (hae1.and hae2).mono fun _ ⟨hxA, hx⟩ ↦ hx hxA

omit [MeasurableSpace X] in
private lemma enorm_firstReturnTime_toNat_le (x : X) :
    ‖((firstReturnTime T A x).toNat : ℝ)‖ₑ ≤ (firstReturnTime T A x : ℝ≥0∞) := by
  rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  cases firstReturnTime T A x using ENat.recTopCoe with
  | top => simp
  | coe n => simp

private lemma lintegral_firstReturnTime_cond [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x, (firstReturnTime T A x : ℝ≥0∞) ∂(μ[|A]) = (μ A)⁻¹ := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure,
    hT.setLIntegral_firstReturnTime_eq_one hA hμA, smul_eq_mul, mul_one]

/-- **Kac's integrability theorem on `μ[|A]`**: for an ergodic probability-preserving map
`T : X → X` and a measurable set `A` with `μ A ≠ 0`, the real-valued first return time
`fun x ↦ ((firstReturnTime T A x).toNat : ℝ)` is integrable with respect to `μ[|A]`. -/
theorem integrable_firstReturnTime_toNat_cond [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    Integrable (fun x ↦ ((firstReturnTime T A x).toNat : ℝ)) (μ[|A]) := by
  have hmeas : Measurable (fun x ↦ ((firstReturnTime T A x).toNat : ℝ)) :=
    measurable_from_nat.comp (measurable_firstReturnTime_toNat hT.measurable hA)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc
    ∫⁻ x, ‖((firstReturnTime T A x).toNat : ℝ)‖ₑ ∂(μ[|A])
      ≤ ∫⁻ x, (firstReturnTime T A x : ℝ≥0∞) ∂(μ[|A]) :=
        lintegral_mono enorm_firstReturnTime_toNat_le
    _ = (μ A)⁻¹ := lintegral_firstReturnTime_cond hT hA hμA
    _ < ⊤ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hμA)

/-- Extended-real Kac expectation identity: `ENNReal.ofReal` of the `μ[|A]`-expectation of
`(firstReturnTime T A ·).toNat` equals `(μ A)⁻¹`. -/
theorem ofReal_integral_firstReturnTime_toNat_cond [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ENNReal.ofReal (∫ x, ((firstReturnTime T A x).toNat : ℝ) ∂(μ[|A])) = (μ A)⁻¹ := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_firstReturnTime_toNat_cond hT hA hμA)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  have hae : (fun x ↦ ENNReal.ofReal ((firstReturnTime T A x).toNat : ℝ)) =ᵐ[μ[|A]]
      fun x ↦ (firstReturnTime T A x : ℝ≥0∞) := by
    filter_upwards [ae_firstReturnTime_ne_top_cond hT hA] with x hx
    cases h : firstReturnTime T A x using ENat.recTopCoe with
    | top => exact absurd h hx
    | coe n => simp [ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae hae, lintegral_firstReturnTime_cond hT hA hμA]

/-- **Kac's expectation formula on `μ[|A]`**: for an ergodic probability-preserving map
`T : X → X` and a measurable set `A` with `μ A ≠ 0`, the conditional expectation of the first
return time equals `(μ.real A)⁻¹`. -/
theorem integral_firstReturnTime_toNat_cond [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫ x, ((firstReturnTime T A x).toNat : ℝ) ∂(μ[|A]) = (μ.real A)⁻¹ := by
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have h_lhs_nn : 0 ≤ ∫ x, ((firstReturnTime T A x).toNat : ℝ) ∂(μ[|A]) :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have h_rhs_nn : 0 ≤ (μ.real A)⁻¹ := inv_nonneg.mpr hreal_pos.le
  rw [← ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn,
    ofReal_integral_firstReturnTime_toNat_cond hT hA hμA,
    ENNReal.ofReal_inv_of_pos hreal_pos, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ A)]

end KacIntegrability

/-! ### 2. Measure Preservation and Ergodicity of Induced Maps on `μ[|A]` -/

section InducedCond

variable {X : Type*} [MeasurableSpace X]

/-- For an invertible measure-preserving map `e : X ≃ᵐ X` on a finite measure space `(X, μ)` and a
measurable subset `A`, Kakutani's induced transformation `inducedMap e A` preserves `μ[|A]`. -/
theorem MeasurePreserving.inducedMap_cond {e : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ]
    (he : MeasurePreserving e μ μ) {A : Set X} (hA : MeasurableSet A) :
    MeasurePreserving (inducedMap e A) (μ[|A]) (μ[|A]) :=
  (he.inducedMap_restrict hA).smul_measure (μ A)⁻¹

end InducedCond

end MeasureTheory

namespace Ergodic

/-- Kakutani's ergodicity theorem for conditional probability: for an ergodic measurable
equivalence `e : X ≃ᵐ X` on a finite measure space and a measurable subset `A`, the induced
transformation `inducedMap e A` is ergodic with respect to `μ[|A]`. -/
theorem inducedMap_cond {X : Type*} [MeasurableSpace X] {e : X ≃ᵐ X} {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure μ] (he : Ergodic e μ) {A : Set X} (hA : MeasurableSet A) :
    Ergodic (MeasureTheory.inducedMap e A) (μ[|A]) :=
  (he.inducedMap_restrict hA).smul_measure (μ A)⁻¹

end Ergodic

namespace MeasureTheory

/-! ### 3. Abramov's Induced-Transformation Entropy Formula -/

section AbramovInduced

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) : ∀ n : ℕ, MeasurableEmbedding f^[n]
  | 0 => MeasurableEmbedding.id
  | n + 1 => by simpa only [Function.iterate_succ] using (measurableEmbedding_iterate hf n).comp hf

private lemma measurePreserving_restrict_subtype {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (hS : MeasurableSet S) (hS_full : μ Sᶜ = 0)
    {T : X → X} (hT : MeasurePreserving T μ μ) (hTS : ∀ x ∈ S, T x ∈ S) :
    MeasurePreserving (fun p : S ↦ (⟨T p.val, hTS p.val p.property⟩ : S))
      (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  classical
  let T_S : S → S := fun p ↦ ⟨T p.val, hTS p.val p.property⟩
  have hemb : MeasurableEmbedding (Subtype.val : S → X) := MeasurableEmbedding.subtypeVal hS
  have hT_S_meas : Measurable T_S := (hT.measurable.comp measurable_subtypeVal).subtype_mk
  refine ⟨hT_S_meas, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hT_S_meas hE, hemb.comap_apply, hemb.comap_apply]
  have hE_img : MeasurableSet (Subtype.val '' E) := hemb.measurableSet_image.mpr hE
  have himg_eq : Subtype.val '' (T_S ⁻¹' E) = S ∩ T ⁻¹' (Subtype.val '' E) := by
    ext x
    refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ ⟨p.property, T_S p, hp, rfl⟩,
      fun ⟨hxS, q, hq, hqx⟩ ↦ ⟨⟨x, hxS⟩, ?_, rfl⟩⟩
    rwa [Set.mem_preimage, show T_S ⟨x, hxS⟩ = q from Subtype.ext hqx.symm]
  rw [himg_eq, ← hT.measure_preimage hE_img.nullMeasurableSet]
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  calc
    μ (T ⁻¹' (Subtype.val '' E))
      ≤ μ (S ∩ T ⁻¹' (Subtype.val '' E) ∪ Sᶜ) := measure_mono fun x hx ↦
        if hxS : x ∈ S then Or.inl ⟨hxS, hx⟩ else Or.inr hxS
    _ ≤ μ (S ∩ T ⁻¹' (Subtype.val '' E)) + μ Sᶜ := measure_union_le _ _
    _ = μ (S ∩ T ⁻¹' (Subtype.val '' E)) := by rw [hS_full, add_zero]

private lemma injOn_skyscraperOrbit_aux {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (A : Set X)
    (m : X → ℕ) {x₁ x₂ : X} (hx₁ : x₁ ∈ A) (hm₂ : firstReturnTime e A x₂ = (m x₂ : ℕ∞))
    {j₁ j₂ : ℕ} (hj₂ : j₂ < m x₂) (hle : j₁ ≤ j₂)
    (heq : (e : X → X)^[j₁] x₁ = (e : X → X)^[j₂] x₂) :
    (x₁, j₁) = (x₂, j₂) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Function.iterate_add_apply] at heq
  have hx_eq : x₁ = (e : X → X)^[d] x₂ := (e.injective.iterate j₁) heq
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp [hx_eq]
  · exfalso
    have hspec := firstReturnTime_eq_nat_iff.mp hm₂
    exact hspec.2.2 d hd_pos (by omega) (hx_eq ▸ hx₁)

private lemma skyscraperOrbit_image_eq {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    (E : Set (X × ℕ)) :
    (fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) '' E =
      ⋃ j : ℕ, (e : X → X)^[j] '' {x : X | (x, j) ∈ E} := by
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨x, j⟩, hE, hy⟩ ↦ ⟨j, x, hE, hy⟩, fun ⟨j, x, hE, hy⟩ ↦ ⟨(x, j), hE, hy⟩⟩

private lemma skyscraperOrbit_image_measurableSet {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {E : Set (X × ℕ)} (hE : MeasurableSet E) :
    MeasurableSet ((fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) '' E) := by
  rw [skyscraperOrbit_image_eq]
  refine MeasurableSet.iUnion fun j ↦
    (measurableEmbedding_iterate e.measurableEmbedding j).measurableSet_image.mpr ?_
  change MeasurableSet ((fun x : X ↦ (x, j)) ⁻¹' E)
  exact (measurable_id.prodMk measurable_const) hE

private lemma skyscraperOrbit_measure_eq {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} [IsFiniteMeasure μ] (he : MeasurePreserving e μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) {m : X → ℕ}
    (hm_int : ENNReal.ofReal (∫ x, (m x : ℝ) ∂(μ[|A])) = (μ A)⁻¹)
    {S_good : Set (X × ℕ)} (hSgood_sub : S_good ⊆ Dynamics.skyscraperSpace m)
    (hSgood_A : ∀ p ∈ S_good, p.1 ∈ A)
    (hψ_inj : Set.InjOn (fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) S_good)
    {E : Set (X × ℕ)} (hE : MeasurableSet E) (hE_sub : E ⊆ S_good) :
    μ ((fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) '' E) =
      Dynamics.skyscraperMeasure (μ[|A]) m E := by
  let Ej : ℕ → Set X := fun j ↦ {x : X | (x, j) ∈ E}
  have hEj_meas (j : ℕ) : MeasurableSet (Ej j) :=
    (measurable_id.prodMk (measurable_const (a := j))) hE
  have hEj_sub (j : ℕ) : Ej j ⊆ A := fun x hx ↦ hSgood_A (x, j) (hE_sub hx)
  have hEmb := measurableEmbedding_iterate e.measurableEmbedding
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ (e : X → X)^[j] '' Ej j) := by
    intro j₁ j₂ hj
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩
    exact hj (congrArg Prod.snd (hψ_inj (hE_sub hx₁) (hE_sub hx₂) (hy₁.trans hy₂.symm)))
  have hμ_lhs : μ ((fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) '' E) = ∑' j : ℕ, μ (Ej j) := by
    rw [skyscraperOrbit_image_eq,
      measure_iUnion hdisj fun j ↦ (hEmb j).measurableSet_image.mpr (hEj_meas j)]
    refine tsum_congr fun j ↦ ?_
    have hpre : (e : X → X)^[j] ⁻¹' ((e : X → X)^[j] '' Ej j) = Ej j :=
      Set.preimage_image_eq (Ej j) (e.injective.iterate j)
    rw [← (he.iterate j).measure_preimage_emb (hEmb j), hpre]
  have hμ_rhs : Dynamics.skyscraperMeasure (μ[|A]) m E = ∑' j : ℕ, μ (Ej j) := by
    rw [Dynamics.skyscraperMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply hE,
      Set.inter_eq_left.mpr (hE_sub.trans hSgood_sub), hm_int, inv_inv,
      Measure.prod_apply_symm hE, lintegral_count, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [ProbabilityTheory.cond_apply hA,
      show A ∩ (fun x ↦ (x, j)) ⁻¹' E = Ej j from Set.inter_eq_right.mpr (hEj_sub j),
      ← mul_assoc, ENNReal.mul_inv_cancel hμA (measure_ne_top μ A), one_mul]
  exact hμ_lhs.trans hμ_rhs.symm

private noncomputable def skyscraperOrbitEquiv {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {S_good : Set (X × ℕ)} (hSgood_meas : MeasurableSet S_good)
    (hψ_inj : Set.InjOn (fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) S_good) :
    S_good ≃ᵐ ((fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) '' S_good) :=
  let ψ : X × ℕ → X := fun p ↦ (e : X → X)^[p.2] p.1
  let f : S_good → (ψ '' S_good) := fun p ↦ ⟨ψ p.val, Set.mem_image_of_mem ψ p.property⟩
  have hbij : Function.Bijective f :=
    ⟨fun p₁ p₂ h ↦ Subtype.ext (hψ_inj p₁.property p₂.property (congrArg Subtype.val h)),
      fun ⟨_, p, hp, rfl⟩ ↦ ⟨⟨p, hp⟩, rfl⟩⟩
  let eqv : S_good ≃ (ψ '' S_good) := Equiv.ofBijective f hbij
  have hmeas : Measurable f := by
    refine Measurable.subtype_mk ?_
    have hψ_meas : Measurable ψ := fun U hU ↦ by
      rw [show ψ ⁻¹' U = ⋃ j : ℕ, ((e : X → X)^[j] ⁻¹' U) ×ˢ {j} by
        ext ⟨x, j⟩; simp [ψ]]
      exact MeasurableSet.iUnion fun j ↦
        ((e.measurable.iterate j) hU).prod (measurableSet_singleton j)
    exact hψ_meas.comp measurable_subtypeVal
  have hsymm_meas : Measurable eqv.symm := fun E hE ↦ by
    have hpre_eq : eqv.symm ⁻¹' E = Subtype.val ⁻¹' (ψ '' (Subtype.val '' E)) := by
      ext y
      simp only [Set.mem_preimage]
      refine ⟨fun hy ↦ ⟨(eqv.symm y).val, ⟨eqv.symm y, hy, rfl⟩,
          congrArg Subtype.val (eqv.apply_symm_apply y)⟩,
        fun ⟨p, ⟨q, hqE, hpq⟩, hpy⟩ ↦ ?_⟩
      have hq_eq : eqv q = y := Subtype.ext (by simp [eqv, f, hpq, hpy])
      rwa [← hq_eq, Equiv.symm_apply_apply]
    rw [hpre_eq]
    exact measurable_subtypeVal (skyscraperOrbit_image_measurableSet e
      ((MeasurableEmbedding.subtypeVal hSgood_meas).measurableSet_image.mpr hE))
  ⟨eqv, hmeas, hsymm_meas⟩

private lemma skyscraperOrbitEquiv_measurePreserving {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) {μ : Measure X} [IsFiniteMeasure μ] (he : MeasurePreserving e μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) {m : X → ℕ}
    (hm_int : ENNReal.ofReal (∫ x, (m x : ℝ) ∂(μ[|A])) = (μ A)⁻¹)
    {S_good : Set (X × ℕ)} (hSgood_meas : MeasurableSet S_good)
    (hSgood_sub : S_good ⊆ Dynamics.skyscraperSpace m) (hSgood_A : ∀ p ∈ S_good, p.1 ∈ A)
    (hψ_inj : Set.InjOn (fun p : X × ℕ ↦ (e : X → X)^[p.2] p.1) S_good) :
    MeasurePreserving (skyscraperOrbitEquiv e hSgood_meas hψ_inj)
      ((Dynamics.skyscraperMeasure (μ[|A]) m).comap Subtype.val) (μ.comap Subtype.val) := by
  let ψ : X × ℕ → X := fun p ↦ (e : X → X)^[p.2] p.1
  let Φ := skyscraperOrbitEquiv e hSgood_meas hψ_inj
  have hembS : MeasurableEmbedding (Subtype.val : S_good → X × ℕ) :=
    MeasurableEmbedding.subtypeVal hSgood_meas
  have hembY : MeasurableEmbedding (Subtype.val : (ψ '' S_good) → X) :=
    MeasurableEmbedding.subtypeVal (skyscraperOrbit_image_measurableSet e hSgood_meas)
  refine ⟨Φ.measurable, Measure.ext fun U hU ↦ ?_⟩
  rw [Measure.map_apply Φ.measurable hU, hembS.comap_apply, hembY.comap_apply]
  have himg : Subtype.val '' U = ψ '' (Subtype.val '' (Φ ⁻¹' U)) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    refine ⟨fun ⟨y', hy'U, hy'⟩ ↦ ⟨(Φ.symm y').val, ⟨Φ.symm y', by simpa using hy'U, rfl⟩,
        hy' ▸ congrArg Subtype.val (Φ.apply_symm_apply y')⟩,
      fun ⟨p, ⟨q, hqU, hqp⟩, hpy⟩ ↦ ⟨Φ q, hqU, ?_⟩⟩
    have : (Φ q).val = ψ p := by rw [← hqp]; rfl
    exact this.trans hpy
  rw [himg]
  exact (skyscraperOrbit_measure_eq he hA hμA hm_int hSgood_sub hSgood_A hψ_inj
    (hembS.measurableSet_image.mpr (Φ.measurable hU)) (fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.property)).symm

/-- **Abramov's induced-transformation entropy formula**: for an ergodic measurable equivalence
`e : X ≃ᵐ X` preserving a probability measure `μ` and any measurable subset `A ⊆ X` with
`μ A ≠ 0`, Kakutani's induced transformation satisfies
`kolmogorovSinaiEntropy (inducedMap e A) (μ[|A]) = kolmogorovSinaiEntropy e μ / μ A` in `[0, ∞]`.
-/
theorem kolmogorovSinaiEntropy_inducedMap_cond {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    kolmogorovSinaiEntropy (inducedMap e A) (μ[|A]) = kolmogorovSinaiEntropy e μ / μ A := by
  let R : X → X := inducedMap e A
  let ν : Measure X := μ[|A]
  let m : X → ℕ := fun x ↦ max 1 (firstReturnTime e A x).toNat
  have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hμA
  have hR_mp : MeasurePreserving R ν ν := he.toMeasurePreserving.inducedMap_cond hA
  have hm_meas : Measurable m :=
    measurable_const.max (measurable_firstReturnTime_toNat e.measurable hA)
  have hm_pos : ∀ x, 1 ≤ m x := fun _ ↦ le_max_left 1 _
  have hm_eq_of_ne_top : ∀ x, firstReturnTime e A x ≠ ⊤ →
      m x = (firstReturnTime e A x).toNat ∧ firstReturnTime e A x = (m x : ℕ∞) := fun x hx ↦ by
    cases h : firstReturnTime e A x using ENat.recTopCoe with
    | top => exact absurd h hx
    | coe n =>
      have hn1 : 1 ≤ n := by simpa [h] using one_le_firstReturnTime (e : X → X) A x
      have hm_n : m x = n := by simp [m, h, hn1]
      exact ⟨hm_n, by simp [hm_n]⟩
  have hm_ae_eq : (fun x ↦ (m x : ℝ)) =ᵐ[ν] fun x ↦ ((firstReturnTime e A x).toNat : ℝ) := by
    filter_upwards [ae_firstReturnTime_ne_top_cond he hA] with x hx
    rw [(hm_eq_of_ne_top x hx).1]
  have hm_int : Integrable (fun x ↦ (m x : ℝ)) ν :=
    (integrable_firstReturnTime_toNat_cond he hA hμA).congr hm_ae_eq.symm
  have hm_integral : ENNReal.ofReal (∫ x, (m x : ℝ) ∂ν) = (μ A)⁻¹ := by
    rw [integral_congr_ae hm_ae_eq, ofReal_integral_firstReturnTime_toNat_cond he hA hμA]
  have hF_prob : IsProbabilityMeasure (Dynamics.skyscraperMeasure ν m) :=
    Dynamics.isProbabilityMeasure_skyscraperMeasure_of_integrable hm_meas hm_pos hm_int
  have hF_mp : MeasurePreserving (Dynamics.skyscraperMap R m)
      (Dynamics.skyscraperMeasure ν m) (Dynamics.skyscraperMeasure ν m) :=
    Dynamics.measurePreserving_skyscraperMap_of_integrable hR_mp hm_meas hm_pos
  let A_rec : Set X := {x ∈ A | ∀ k : ℕ, firstReturnTime e A (R^[k] x) ≠ ⊤}
  have hArec_meas : MeasurableSet A_rec := by
    have hEq : A_rec = A ∩ ⋂ k : ℕ, R^[k] ⁻¹' (firstReturnTime e A ⁻¹' {⊤}ᶜ) := by
      ext x; simp [A_rec]
    rw [hEq]
    exact hA.inter (MeasurableSet.iInter fun k ↦ ((measurable_inducedMap e.measurable hA).iterate k)
      ((measurable_firstReturnTime e.measurable hA) (measurableSet_singleton ⊤).compl))
  have hArec_maps : ∀ x ∈ A_rec, R x ∈ A_rec := fun x hx ↦
    ⟨mapsTo_inducedMap (e : X → X) A hx.1,
      fun k ↦ by simpa only [Function.iterate_succ_apply] using hx.2 (k + 1)⟩
  have hArec_full_cond : ν A_recᶜ = 0 := by
    have hcomp : A ∩ A_recᶜ = ⋃ k : ℕ, A ∩ R^[k] ⁻¹' (firstReturnTime e A ⁻¹' {⊤}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, A_rec, Set.mem_ofPred_eq, not_and,
        not_forall, not_not, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨hxA, h⟩ ↦ let ⟨k, hk⟩ := h hxA; ⟨k, hxA, hk⟩,
        fun ⟨k, hxA, hk⟩ ↦ ⟨hxA, fun _ ↦ ⟨k, hk⟩⟩⟩
    have hnull_k (k : ℕ) : μ (A ∩ R^[k] ⁻¹' (firstReturnTime e A ⁻¹' {⊤})) = 0 := by
      have hmp_k := (he.toMeasurePreserving.inducedMap_restrict hA).iterate k
      have hm_top : MeasurableSet (firstReturnTime e A ⁻¹' {⊤}) :=
        (measurable_firstReturnTime e.measurable hA) (measurableSet_singleton ⊤)
      rw [Set.inter_comm A _, ← Measure.restrict_apply ((hmp_k.measurable) hm_top),
        hmp_k.measure_preimage hm_top.nullMeasurableSet, Measure.restrict_apply hm_top,
        Set.inter_comm _ A, measure_eq_zero_iff_ae_notMem]
      filter_upwards [he.toMeasurePreserving.ae_firstReturnTime_ne_top hA.nullMeasurableSet] with
        x hx ⟨hxA, hxtop⟩
      exact hx hxA hxtop
    rw [ProbabilityTheory.cond_apply hA, hcomp, measure_iUnion_null hnull_k, mul_zero]
  let S_good : Set (X × ℕ) := {p : X × ℕ | p.1 ∈ A_rec ∧ p.2 < m p.1}
  have hSgood_sub : S_good ⊆ Dynamics.skyscraperSpace m := fun _ hp ↦
    (Dynamics.mem_skyscraperSpace_iff m _).mpr hp.2
  have hSgood_meas : MeasurableSet S_good :=
    (measurable_fst hArec_meas).inter
      (measurableSet_lt measurable_snd (hm_meas.comp measurable_fst))
  have hSgood_inv : ∀ p ∈ S_good, Dynamics.skyscraperMap R m p ∈ S_good := fun p hp ↦ by
    rw [Dynamics.skyscraperMap_apply]
    split_ifs with hlt
    · exact ⟨hp.1, hlt⟩
    · exact ⟨hArec_maps p.1 hp.1, hm_pos (R p.1)⟩
  have hSgood_full : Dynamics.skyscraperMeasure ν m S_goodᶜ = 0 := by
    have hsub : S_goodᶜ ∩ Dynamics.skyscraperSpace m ⊆ A_recᶜ ×ˢ Set.univ := by
      rintro ⟨x, j⟩ ⟨hnot, hsky⟩
      rw [Dynamics.mem_skyscraperSpace_iff] at hsky
      exact ⟨fun hxrec ↦ hnot ⟨hxrec, hsky⟩, Set.mem_univ j⟩
    rw [Dynamics.skyscraperMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply hSgood_meas.compl]
    have hzero : (ν.prod Measure.count) (S_goodᶜ ∩ Dynamics.skyscraperSpace m) = 0 :=
      measure_mono_null hsub (by rw [Measure.prod_prod, hArec_full_cond, zero_mul])
    rw [hzero, mul_zero]
  let ψ : X × ℕ → X := fun p ↦ (e : X → X)^[p.2] p.1
  have hψ_inj : Set.InjOn ψ S_good := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have hm_rec : ∀ x ∈ A_rec, firstReturnTime e A x = (m x : ℕ∞) := fun x hx ↦
      (hm_eq_of_ne_top x (hx.2 0)).2
    rcases le_total p₁.2 p₂.2 with hle | hle
    · exact injOn_skyscraperOrbit_aux e A m hp₁.1.1 (hm_rec _ hp₂.1) hp₂.2 hle heq
    · exact (injOn_skyscraperOrbit_aux e A m hp₂.1.1 (hm_rec _ hp₁.1) hp₁.2 hle
        heq.symm).symm
  have hψ_measure := fun {E : Set (X × ℕ)} (hE : MeasurableSet E) (hE_sub : E ⊆ S_good) ↦
    skyscraperOrbit_measure_eq he.toMeasurePreserving hA hμA hm_integral hSgood_sub
      (fun _ hp ↦ hp.1.1) hψ_inj hE hE_sub
  let Y_good : Set X := ψ '' S_good
  have hYgood_meas : MeasurableSet Y_good := skyscraperOrbit_image_measurableSet e hSgood_meas
  have hYgood_full : μ Y_goodᶜ = 0 := by
    have hμY1 : μ Y_good = 1 := by
      rw [hψ_measure hSgood_meas Subset.rfl]
      have hsplit := measure_add_measure_compl (μ := Dynamics.skyscraperMeasure ν m) hSgood_meas
      rwa [hSgood_full, add_zero, measure_univ] at hsplit
    have hsplit := measure_add_measure_compl (μ := μ) hYgood_meas
    rw [hμY1, measure_univ, add_comm] at hsplit
    simpa using ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hsplit
  have hψ_step : ∀ p ∈ S_good, e (ψ p) = ψ (Dynamics.skyscraperMap R m p) := fun ⟨x, j⟩ hp ↦ by
    rw [Dynamics.skyscraperMap_apply]
    split_ifs with hlt
    · simp only [ψ, Function.iterate_succ_apply']
    · have hj_eq : j + 1 = m x := Nat.le_antisymm hp.2 (not_lt.mp hlt)
      have hret_eq : firstReturnTime e A x = (m x : ℕ∞) := (hm_eq_of_ne_top x (hp.1.2 0)).2
      have hRx : R x = (e : X → X)^[m x] x := inducedMap_of_firstReturnTime_eq_nat hret_eq
      dsimp only [ψ]
      rw [Function.iterate_zero_apply, hRx, ← hj_eq, Function.iterate_succ_apply']
  have hYgood_inv : ∀ y ∈ Y_good, e y ∈ Y_good := by
    rintro y ⟨p, hp, rfl⟩
    exact ⟨Dynamics.skyscraperMap R m p, hSgood_inv p hp, (hψ_step p hp).symm⟩
  let Φ := skyscraperOrbitEquiv e hSgood_meas hψ_inj
  have hΦ_mp := skyscraperOrbitEquiv_measurePreserving e he.toMeasurePreserving hA hμA
    hm_integral hSgood_meas hSgood_sub (fun _ hp ↦ hp.1.1) hψ_inj
  have h_sky := Dynamics.kolmogorovSinaiEntropy_skyscraperMap_of_integrable
    hR_mp hm_meas hm_pos hm_int
  rw [hm_integral, ENNReal.div_eq_inv_mul, inv_inv, mul_comm] at h_sky
  have h_sub1 := Dynamics.kolmogorovSinaiEntropy_restrict_subtype
    hSgood_meas hSgood_full hF_mp hSgood_inv
  have h_conj := (measurePreserving_restrict_subtype hSgood_meas hSgood_full hF_mp
    hSgood_inv).kolmogorovSinaiEntropy_congr_equiv
    (measurePreserving_restrict_subtype hYgood_meas hYgood_full he.toMeasurePreserving
      hYgood_inv) hΦ_mp (fun p ↦ Subtype.ext (hψ_step p.val p.property).symm)
  have h_sub2 := Dynamics.kolmogorovSinaiEntropy_restrict_subtype
    hYgood_meas hYgood_full he.toMeasurePreserving hYgood_inv
  exact (ENNReal.eq_div_iff hμA (measure_ne_top μ A)).mpr
    ((mul_comm _ _).trans (h_sky.symm.trans (h_sub1.symm.trans (h_conj.trans h_sub2))))

/-- Real-valued form of Abramov's induced-transformation entropy formula. -/
theorem kolmogorovSinaiEntropy_inducedMap_cond_toReal {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    (kolmogorovSinaiEntropy (inducedMap e A) (μ[|A])).toReal =
      (kolmogorovSinaiEntropy e μ).toReal / μ.real A := by
  rw [kolmogorovSinaiEntropy_inducedMap_cond he hA hμA, ENNReal.toReal_div, Measure.real]

/-- Zero-entropy equivalence for Kakutani's induced transformation: `h(T_A, μ[|A]) = 0` if and
only if `h(T, μ) = 0`. -/
theorem kolmogorovSinaiEntropy_inducedMap_cond_eq_zero_iff {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    kolmogorovSinaiEntropy (inducedMap e A) (μ[|A]) = 0 ↔ kolmogorovSinaiEntropy e μ = 0 := by
  rw [kolmogorovSinaiEntropy_inducedMap_cond he hA hμA, ENNReal.div_eq_zero_iff]
  exact or_iff_left (measure_ne_top μ A)

/-- Subtype restriction form of Abramov's induced-transformation entropy formula on `A` equipped
with the conditional subtype measure `(μ[|A]).comap Subtype.val`. -/
theorem kolmogorovSinaiEntropy_inducedMap_subtype {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] (he : Ergodic e μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    kolmogorovSinaiEntropy
      (fun x : A ↦ (⟨inducedMap e A x.val, mapsTo_inducedMap (e : X → X) A x.property⟩ : A))
      ((μ[|A]).comap Subtype.val) =
      kolmogorovSinaiEntropy e μ / μ A := by
  have hfull : (μ[|A]) Aᶜ = 0 := by
    rw [ProbabilityTheory.cond_apply hA, Set.inter_compl_self, measure_empty, mul_zero]
  rw [Dynamics.kolmogorovSinaiEntropy_restrict_subtype hA hfull
    (he.toMeasurePreserving.inducedMap_cond hA) (mapsTo_inducedMap (e : X → X) A)]
  exact kolmogorovSinaiEntropy_inducedMap_cond he hA hμA

end AbramovInduced

/-! ### 4. Cyclic Shift Non-Vacuity Witness -/

section FinThreeWitness

/-- The uniform probability measure on `Fin 3` assigning mass `1 / 3` to each element. -/
noncomputable def finThreeUniformMeasure : Measure (Fin 3) := (3⁻¹ : ℝ≥0∞) • Measure.count

/-- Definitional formula for `MeasureTheory.finThreeUniformMeasure`. -/
lemma finThreeUniformMeasure_def :
    finThreeUniformMeasure = (3⁻¹ : ℝ≥0∞) • Measure.count := rfl

/-- Singleton mass of `MeasureTheory.finThreeUniformMeasure`. -/
@[simp, grind =] lemma finThreeUniformMeasure_singleton (x : Fin 3) :
    finThreeUniformMeasure {x} = 3⁻¹ := by
  rw [finThreeUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- `finThreeUniformMeasure` is a probability measure on `Fin 3`. -/
lemma isProbabilityMeasure_finThreeUniformMeasure :
    IsProbabilityMeasure finThreeUniformMeasure := by
  constructor
  rw [finThreeUniformMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    show (ENat.card (Fin 3) : ℝ≥0∞) = 3 by simp, ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- Cyclic right-shift `x ↦ x + 1` on `Fin 3` bundled as a `MeasurableEquiv`. -/
def finThreeShiftEquiv : Fin 3 ≃ᵐ Fin 3 where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := add_sub_cancel_right x 1
  right_inv x := sub_add_cancel x 1
  measurable_toFun := measurable_from_top
  measurable_invFun := measurable_from_top

/-- Definitional formula for `MeasureTheory.finThreeShiftEquiv`. -/
lemma finThreeShiftEquiv_def :
    (finThreeShiftEquiv : Fin 3 → Fin 3) = fun x ↦ x + 1 := rfl

/-- Evaluation of `MeasureTheory.finThreeShiftEquiv`. -/
@[simp, grind =] lemma finThreeShiftEquiv_apply (x : Fin 3) :
    finThreeShiftEquiv x = x + 1 := rfl

/-- Inverse evaluation of `MeasureTheory.finThreeShiftEquiv`. -/
@[simp, grind =] lemma finThreeShiftEquiv_symm_apply (x : Fin 3) :
    finThreeShiftEquiv.symm x = x - 1 := rfl

/-- The cyclic shift `finThreeShiftEquiv` is ergodic for `finThreeUniformMeasure`. -/
theorem ergodic_finThreeShiftEquiv :
    Ergodic finThreeShiftEquiv finThreeUniformMeasure := by
  have hmp : MeasurePreserving finThreeShiftEquiv
      finThreeUniformMeasure finThreeUniformMeasure := by
    refine ⟨measurable_from_top, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply measurable_from_top .of_discrete, finThreeUniformMeasure_def,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [← lintegral_indicator_one .of_discrete, ← lintegral_indicator_one .of_discrete,
      lintegral_count, lintegral_count, tsum_fintype, tsum_fintype]
    exact Fintype.sum_equiv (Equiv.addRight (1 : Fin 3)) _ _ fun x ↦ by
      simp only [Set.indicator, finThreeShiftEquiv_def]
      rfl
  refine Ergodic.of_preimage_eq hmp fun s _ hs ↦ ?_
  have hstep (x : Fin 3) : x ∈ s ↔ x + 1 ∈ s :=
    ⟨fun hx ↦ Set.ext_iff.mp hs x |>.mpr hx, fun hx ↦ Set.ext_iff.mp hs x |>.mp hx⟩
  rw [eventuallyEmptyOrUniv_iff']
  by_cases h0 : (0 : Fin 3) ∈ s
  · refine Or.inr (ae_eq_univ.mpr ?_)
    have h1 : (1 : Fin 3) ∈ s := (hstep 0).mp h0
    have h2 : (2 : Fin 3) ∈ s := (hstep 1).mp h1
    rw [show s = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦ by
      fin_cases x <;> assumption, Set.compl_univ, measure_empty]
  · refine Or.inl (ae_eq_empty.mpr ?_)
    have h2 : (2 : Fin 3) ∉ s := fun hx ↦ h0 ((hstep 2).mp hx)
    have h1 : (1 : Fin 3) ∉ s := fun hx ↦ h2 ((hstep 1).mp hx)
    rw [show s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      fin_cases x <;> contradiction, measure_empty]

/-- **Non-constant return-time `Fin 3` witness**: on `Fin 3` with `A = {0, 1}`,
`firstReturnTime` takes distinct values `1` and `2`, its conditional expectation is `3 / 2`, and
both the base and induced transformations have zero Kolmogorov–Sinai entropy. -/
theorem finThreeShift_induced_witness :
    Nontrivial (Fin 3) ∧
    firstReturnTime finThreeShiftEquiv ({0, 1} : Set (Fin 3)) 0 = 1 ∧
    firstReturnTime finThreeShiftEquiv ({0, 1} : Set (Fin 3)) 1 = 2 ∧
    ∫ x, ((firstReturnTime finThreeShiftEquiv ({0, 1} : Set (Fin 3)) x).toNat : ℝ)
      ∂(finThreeUniformMeasure[|({0, 1} : Set (Fin 3))]) = (3 : ℝ) / 2 ∧
    kolmogorovSinaiEntropy (inducedMap finThreeShiftEquiv ({0, 1} : Set (Fin 3)))
      (finThreeUniformMeasure[|({0, 1} : Set (Fin 3))]) = 0 := by
  have hprob : IsProbabilityMeasure finThreeUniformMeasure :=
    isProbabilityMeasure_finThreeUniformMeasure
  let A : Set (Fin 3) := {0, 1}
  have hA : MeasurableSet A := .of_discrete
  have hμA_eq : finThreeUniformMeasure A = 2 / 3 := by
    have h01 : Disjoint ({0} : Set (Fin 3)) {1} := by simp
    rw [show A = ({0} : Set (Fin 3)) ∪ {1} by ext x; fin_cases x <;> simp [A],
      measure_union h01 .of_discrete, finThreeUniformMeasure_singleton,
      finThreeUniformMeasure_singleton, ← two_mul, ENNReal.div_eq_inv_mul, mul_comm]
  have hμA_ne : finThreeUniformMeasure A ≠ 0 := by rw [hμA_eq]; norm_num
  have hret0 : firstReturnTime finThreeShiftEquiv A 0 = ((1 : ℕ) : ℕ∞) :=
    firstReturnTime_eq_nat_iff.mpr ⟨le_rfl, by simp [A], fun _ hm1 hmlt ↦ by omega⟩
  have hret1 : firstReturnTime finThreeShiftEquiv A 1 = ((2 : ℕ) : ℕ∞) := by
    refine firstReturnTime_eq_nat_iff.mpr ⟨by norm_num, ?_, fun m hm1 hmlt ↦ ?_⟩
    · simp [A, Function.iterate_succ_apply]
    · have hm : m = 1 := by omega
      subst hm
      simp [A]
  have hint : ∫ x, ((firstReturnTime finThreeShiftEquiv A x).toNat : ℝ)
      ∂(finThreeUniformMeasure[|A]) = (3 : ℝ) / 2 := by
    rw [integral_firstReturnTime_toNat_cond ergodic_finThreeShiftEquiv hA hμA_ne,
      Measure.real, hμA_eq, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
      inv_div]
  have hent0 : kolmogorovSinaiEntropy finThreeShiftEquiv finThreeUniformMeasure = 0 :=
    ergodic_finThreeShiftEquiv.toMeasurePreserving.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id
      (p := 3) (by norm_num) (funext fun x ↦ by fin_cases x <;> rfl)
  have hind_ent : kolmogorovSinaiEntropy (inducedMap finThreeShiftEquiv A)
      (finThreeUniformMeasure[|A]) = 0 := by
    rw [kolmogorovSinaiEntropy_inducedMap_cond ergodic_finThreeShiftEquiv hA hμA_ne, hent0,
      ENNReal.zero_div]
  exact ⟨inferInstance, hret0, hret1, hint, hind_ent⟩

end FinThreeWitness

end MeasureTheory
