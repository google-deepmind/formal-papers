module

public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Defs
public import Mathlib.MeasureTheory.Measure.Prokhorov

import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.MeasureTheory.Function.ContinuousApproximation
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Compactness, Moment Characterization, and Weak-$*$ Stability of Replica Overlap Laws

Positivity of expected off-diagonal overlap on `unitPsdOverlapCone`, ultrametric cone
characterizations, compact Polish structure and moment characterization of weak-$*$ convergence on
`ProbabilityMeasure OverlapArray`, and weak-$*$ stability of weak exchangeability, overlap cones,
ultrametric support, and Ghirlanda–Guerra identities.

## Main declarations

* `ProbabilityTheory.integral_overlapCoord_zero_one_nonneg`,
  `ProbabilityTheory.ultrametricSet012_measure_eq_one_iff_ultrametricCone`,
  `ProbabilityTheory.mem_ultrametricCone_iff_sqrt_on_unitPsdOverlapCone`.
* `ProbabilityTheory.borel_overlapArray_eq_pi`, `ProbabilityTheory.compactSpace_overlapArray`,
  `ProbabilityTheory.polishSpace_overlapArray`,
  `ProbabilityTheory.compactSpace_probabilityMeasure_overlapArray`,
  `ProbabilityTheory.borelSpace_probabilityMeasure_overlapArray`,
  `ProbabilityTheory.polishSpace_probabilityMeasure_overlapArray`,
  `ProbabilityTheory.exists_subseq_tendsto_probabilityMeasure_overlapArray`,
  `ProbabilityTheory.tfae_tendsto_probabilityMeasure_overlapArray`.
* `ProbabilityTheory.isWeaklyExchangeable_of_tendsto`,
  `ProbabilityTheory.limsup_measure_closed_le_of_tendsto_overlapArray`,
  `ProbabilityTheory.measure_closed_eq_one_of_tendsto_overlapArray`,
  `ProbabilityTheory.psdOverlapCone_measure_eq_one_of_tendsto`,
  `ProbabilityTheory.unitPsdOverlapCone_measure_eq_one_of_tendsto`,
  `ProbabilityTheory.hasUltrametricSupport_of_tendsto`,
  `ProbabilityTheory.isReplicaOverlapLaw_of_tendsto`,
  `ProbabilityTheory.satisfiesGhirlandaGuerra_iff_continuous`,
  `ProbabilityTheory.satisfiesGhirlandaGuerra_of_tendsto_asymptotic`,
  `ProbabilityTheory.satisfiesGhirlandaGuerra_of_tendsto`.
-/

public section

open MeasureTheory BoundedContinuousFunction TopologicalSpace Filter Set
open scoped Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-- Every weakly exchangeable probability measure `μ` supported on `unitPsdOverlapCone` has
nonnegative expected off-diagonal overlap `0 ≤ ∫ Q, overlapCoord 0 1 Q ∂μ`. -/
theorem integral_overlapCoord_zero_one_nonneg {μ : ProbabilityMeasure OverlapArray}
    (hμ : IsWeaklyExchangeable μ) (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1) :
    0 ≤ ∫ Q, overlapCoord 0 1 Q ∂(μ : Measure OverlapArray) := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  have hae_unit : ∀ᵐ Q ∂μ0, Q ∈ unitPsdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_unitPsdOverlapCone.measurableSet).mpr hunit
  have hint_coord (i j : ℕ) : Integrable (overlapCoord i j) μ0 :=
    Integrable.of_bound (measurable_overlapCoord i j).aestronglyMeasurable 1
      (.of_forall fun Q ↦ by
        rw [Real.norm_eq_abs, abs_le, overlapCoord_apply]
        exact (Q (i, j)).property)
  have hoff (i j : ℕ) (hij : i ≠ j) :
      ∫ Q, overlapCoord i j Q ∂μ0 = ∫ Q, overlapCoord 0 1 Q ∂μ0 := by
    let f : Fin 2 ↪ ℕ :=
      ⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
    let g : Fin 2 ↪ ℕ := ⟨![i, j], by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hij hab).elim
      · exact (hij hab.symm).elim
      · rfl⟩
    obtain ⟨τ, hτfin, hτ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq f g
    have hτfin' : {k | τ k ≠ k}.Finite :=
      hτfin.subset fun k hk ↦ by simpa [MulAction.mem_fixedBy, Equiv.Perm.smul_def] using hk
    simpa only [overlapCoord_apply, permOverlap_apply, show τ 0 = i from hτ 0,
      show τ 1 = j from hτ 1] using integral_permOverlap_eq hμ hτfin' (measurable_overlapCoord 0 1)
  have hdiag (i : ℕ) : ∫ Q, overlapCoord i i Q ∂μ0 = 1 := by
    rw [integral_congr_ae (hae_unit.mono fun _ hQ ↦ (mem_unitPsdOverlapCone_iff.mp hQ).2 i),
      integral_const, probReal_univ, one_smul]
  have hbound (m : ℕ) : -(1 / ((m : ℝ) + 1)) ≤ ∫ Q, overlapCoord 0 1 Q ∂μ0 := by
    set n := m + 2
    have hsum_nonneg : 0 ≤ ∫ Q, (∑ ℓ : Fin n, ∑ ℓ' : Fin n, overlapCoord ℓ ℓ' Q) ∂μ0 :=
      integral_nonneg_of_ae (hae_unit.mono fun Q hQ ↦ by
        simpa using
          (mem_psdOverlapCone_iff.mp (mem_unitPsdOverlapCone_iff.mp hQ).1).2 n (fun _ ↦ 1))
    rw [integral_finsetSum (Finset.univ : Finset (Fin n))
      (f := fun (ℓ : Fin n) (Q : OverlapArray) ↦ ∑ ℓ' : Fin n, overlapCoord ℓ ℓ' Q)
      (fun ℓ _ ↦ integrable_finsetSum (Finset.univ : Finset (Fin n))
        (f := fun (ℓ' : Fin n) ↦ overlapCoord ℓ ℓ') fun ℓ' _ ↦ hint_coord ℓ ℓ')] at hsum_nonneg
    have hinner (ℓ : Fin n) : ∫ Q, (∑ ℓ' : Fin n, overlapCoord ℓ ℓ' Q) ∂μ0 =
        1 + ((m : ℝ) + 1) * ∫ Q, overlapCoord 0 1 Q ∂μ0 := by
      rw [integral_finsetSum (Finset.univ : Finset (Fin n))
        (f := fun (ℓ' : Fin n) ↦ overlapCoord ℓ ℓ') (fun ℓ' _ ↦ hint_coord ℓ ℓ'),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ), hdiag ℓ]
      have herase : ∀ ℓ' ∈ Finset.univ.erase ℓ,
          ∫ Q, overlapCoord ℓ ℓ' Q ∂μ0 = ∫ Q, overlapCoord 0 1 Q ∂μ0 :=
        fun ℓ' hℓ' ↦ hoff ℓ ℓ' (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hℓ').symm)
      have hcard : (Finset.univ.erase ℓ).card = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]; omega
      rw [Finset.sum_congr rfl herase, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
    simp_rw [hinner] at hsum_nonneg
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_nonneg
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiv : 0 ≤ (1 + ((m : ℝ) + 1) * ∫ Q, overlapCoord 0 1 Q ∂μ0) / ((m : ℝ) + 1) :=
      div_nonneg (nonneg_of_mul_nonneg_right hsum_nonneg (by positivity)) hm_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv; linarith
  exact le_of_tendsto (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
    (.of_forall hbound)

/-- For any weakly exchangeable `μ` supported on `psdOverlapCone`, three-replica ultrametric
support `μ(𝓤_{0, 1, 2}) = 1` is equivalent to full ultrametric cone support `μ(𝓤_∞) = 1`. -/
theorem ultrametricSet012_measure_eq_one_iff_ultrametricCone {μ : ProbabilityMeasure OverlapArray}
    (hμ : IsWeaklyExchangeable μ) (hpsd : (μ : Measure OverlapArray) psdOverlapCone = 1) :
    (μ : Measure OverlapArray) ultrametricSet012 = 1 ↔
      (μ : Measure OverlapArray) ultrametricCone = 1 := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  rw [← mem_ae_iff_prob_eq_one isClosed_ultrametricSet012.measurableSet,
    ← mem_ae_iff_prob_eq_one isClosed_ultrametricCone.measurableSet]
  have hae_psd : ∀ᵐ Q ∂μ0, Q ∈ psdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_psdOverlapCone.measurableSet).mpr hpsd
  refine ⟨fun h012 ↦ ?_, fun hU ↦ ?_⟩
  · have hall : ∀ᵐ Q ∂μ0, ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ, ℓ₁ ≠ ℓ₂ → ℓ₁ ≠ ℓ₃ → ℓ₂ ≠ ℓ₃ →
        min (Q (ℓ₁, ℓ₃)) (Q (ℓ₂, ℓ₃)) ≤ Q (ℓ₁, ℓ₂) := by
      rw [ae_all_iff]; intro ℓ₁; rw [ae_all_iff]; intro ℓ₂; rw [ae_all_iff]; intro ℓ₃
      by_cases hdist : ℓ₁ ≠ ℓ₂ ∧ ℓ₁ ≠ ℓ₃ ∧ ℓ₂ ≠ ℓ₃
      · rcases hdist with ⟨h12, h13, h23⟩
        let f : Fin 3 ↪ ℕ :=
          ⟨![0, 1, 2], by intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
        let g : Fin 3 ↪ ℕ := ⟨![ℓ₁, ℓ₂, ℓ₃], by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact (h12 hab).elim
          · exact (h13 hab).elim
          · exact (h12 hab.symm).elim
          · rfl
          · exact (h23 hab).elim
          · exact (h13 hab.symm).elim
          · exact (h23 hab.symm).elim
          · rfl⟩
        obtain ⟨τ, hτfin, hτ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq f g
        have hτfin' : {k | τ k ≠ k}.Finite :=
          hτfin.subset fun k hk ↦ by simpa [MulAction.mem_fixedBy, Equiv.Perm.smul_def] using hk
        have hmap : μ0.map (permOverlap τ) = μ0 := by
          simpa only [ProbabilityMeasure.toMeasure_map] using
            congrArg ProbabilityMeasure.toMeasure (isWeaklyExchangeable_iff.mp hμ τ hτfin')
        have hpre : permOverlap τ ⁻¹' ultrametricSet012 ∈ ae μ0 := by
          rw [mem_ae_iff, ← Set.preimage_compl, ← Measure.map_apply (measurable_permOverlap τ)
            isClosed_ultrametricSet012.measurableSet.compl, hmap]
          exact mem_ae_iff.mp h012
        filter_upwards [hpre] with Q hQ _ _ _
        simpa only [Set.mem_preimage, mem_ultrametricSet012_iff, permOverlap_apply,
          show τ 0 = ℓ₁ from hτ 0, show τ 1 = ℓ₂ from hτ 1, show τ 2 = ℓ₃ from hτ 2] using hQ
      · exact .of_forall fun _ h12 h13 h23 ↦ False.elim (hdist ⟨h12, h13, h23⟩)
    filter_upwards [hae_psd, hall] with Q hQ1 hQ2 using mem_ultrametricCone_iff.mpr ⟨hQ1, hQ2⟩
  · filter_upwards [hU] with Q hQ
    exact mem_ultrametricSet012_iff.mpr
      ((mem_ultrametricCone_iff.mp hQ).2 0 1 2 (by decide) (by decide) (by decide))

/-- On `unitPsdOverlapCone`, membership in `ultrametricCone` is equivalent to the chordal
ultrametric triangle inequality
`√(2(1 - Q_{ℓ₁, ℓ₂})) ≤ max(√(2(1 - Q_{ℓ₁, ℓ₃})), √(2(1 - Q_{ℓ₂, ℓ₃})))`
for all (not necessarily distinct) `ℓ₁, ℓ₂, ℓ₃ : ℕ`. -/
theorem mem_ultrametricCone_iff_sqrt_on_unitPsdOverlapCone {Q : OverlapArray}
    (hQ : Q ∈ unitPsdOverlapCone) : Q ∈ ultrametricCone ↔ ∀ ℓ₁ ℓ₂ ℓ₃ : ℕ,
      Real.sqrt (2 * (1 - overlapCoord ℓ₁ ℓ₂ Q)) ≤
        max (Real.sqrt (2 * (1 - overlapCoord ℓ₁ ℓ₃ Q)))
            (Real.sqrt (2 * (1 - overlapCoord ℓ₂ ℓ₃ Q))) := by
  rcases mem_unitPsdOverlapCone_iff.mp hQ with ⟨hQpsd, hQdiag⟩
  have hiff (a b c : Set.Icc (-1 : ℝ) 1) : min b c ≤ a ↔
      Real.sqrt (2 * (1 - (a : ℝ))) ≤
        max (Real.sqrt (2 * (1 - (b : ℝ)))) (Real.sqrt (2 * (1 - (c : ℝ)))) := by
    have hmono (x y : Set.Icc (-1 : ℝ) 1) :
        y ≤ x ↔ Real.sqrt (2 * (1 - (x : ℝ))) ≤ Real.sqrt (2 * (1 - (y : ℝ))) := by
      rw [Real.sqrt_le_sqrt_iff (by linarith [y.property.2])]
      exact ⟨fun h ↦ by have : (y : ℝ) ≤ (x : ℝ) := h; linarith,
             fun h ↦ Subtype.mk_le_mk.mpr (by linarith)⟩
    rw [min_le_iff, le_max_iff, hmono a b, hmono a c]
  refine ⟨fun hU ℓ₁ ℓ₂ ℓ₃ ↦ ?_, fun hsqrt ↦ mem_ultrametricCone_iff.mpr ⟨hQpsd,
    fun ℓ₁ ℓ₂ ℓ₃ _ _ _ ↦ (hiff _ _ _).mpr <| by
      simpa only [overlapCoord_apply] using hsqrt ℓ₁ ℓ₂ ℓ₃⟩⟩
  simp only [overlapCoord_apply]; rw [← hiff (Q (ℓ₁, ℓ₂)) (Q (ℓ₁, ℓ₃)) (Q (ℓ₂, ℓ₃))]
  by_cases h12 : ℓ₁ = ℓ₂
  · subst h12
    have h1 : Q (ℓ₁, ℓ₁) = ⟨1, by norm_num⟩ := Subtype.ext (by simpa using hQdiag ℓ₁)
    exact h1 ▸ (min_le_left _ _).trans (Subtype.mk_le_mk.mpr (Q (ℓ₁, ℓ₃)).property.2)
  · by_cases h13 : ℓ₁ = ℓ₃
    · subst h13; rw [(mem_psdOverlapCone_iff.mp hQpsd).1 ℓ₂ ℓ₁]; exact min_le_right _ _
    · by_cases h23 : ℓ₂ = ℓ₃
      · subst h23; exact min_le_left _ _
      · exact (mem_ultrametricCone_iff.mp hU).2 ℓ₁ ℓ₂ ℓ₃ h12 h13 h23

/-- The Borel `σ`-algebra of the Tychonoff product topology on `OverlapArray` coincides with the
product Borel `σ`-algebra. -/
theorem borel_overlapArray_eq_pi :
    borel OverlapArray = (inferInstance : MeasurableSpace OverlapArray) :=
  BorelSpace.measurable_eq.symm

/-- `OverlapArray = [-1, 1]^(ℕ × ℕ)` is a compact topological space. -/
theorem compactSpace_overlapArray : CompactSpace OverlapArray := inferInstance

/-- `OverlapArray = [-1, 1]^(ℕ × ℕ)` is a Polish space. -/
theorem polishSpace_overlapArray : PolishSpace OverlapArray := inferInstance

/-- `ProbabilityMeasure OverlapArray` is compact in the weak-$*$ topology. -/
theorem compactSpace_probabilityMeasure_overlapArray :
    CompactSpace (ProbabilityMeasure OverlapArray) := inferInstance

/-- The Giry `σ`-algebra on `ProbabilityMeasure OverlapArray` coincides with the Borel `σ`-algebra
of the weak-$*$ topology. -/
scoped instance borelSpace_probabilityMeasure_overlapArray :
    BorelSpace (ProbabilityMeasure OverlapArray) :=
  TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

/-- `ProbabilityMeasure OverlapArray` is a compact metrizable Polish space under the weak-$*$
topology. -/
scoped instance polishSpace_probabilityMeasure_overlapArray :
    PolishSpace (ProbabilityMeasure OverlapArray) := by
  let _ : MetricSpace (ProbabilityMeasure OverlapArray) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure OverlapArray)
  have : CompleteSpace (ProbabilityMeasure OverlapArray) := inferInstance
  have : IsCompletelyMetrizableSpace (ProbabilityMeasure OverlapArray) := inferInstance
  infer_instance

/-- Every sequence in `ProbabilityMeasure OverlapArray` admits a weak-$*$ convergent subsequence. -/
theorem exists_subseq_tendsto_probabilityMeasure_overlapArray
    (μs : ℕ → ProbabilityMeasure OverlapArray) :
    ∃ (μ : ProbabilityMeasure OverlapArray) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨μ, -, φ, hφ, hlim⟩ := IsCompact.tendsto_subseq isCompact_univ (fun k ↦ mem_univ (μs k))
  exact ⟨μ, φ, hφ, hlim⟩

private noncomputable def coordBCF (p : ℕ × ℕ) : OverlapArray →ᵇ ℝ :=
  mkOfCompact ⟨overlapCoord p.1 p.2, continuous_overlapCoord p.1 p.2⟩

private noncomputable def overlapMonomialSubmonoid : Submonoid (OverlapArray →ᵇ ℝ) :=
  Submonoid.closure (Set.range coordBCF)

private lemma exists_fin_prod_of_list :
    ∀ (L : List (OverlapArray →ᵇ ℝ)), (∀ f ∈ L, f ∈ Set.range coordBCF) →
      ∃ (m : ℕ) (idx : Fin m → ℕ × ℕ), ∀ Q : OverlapArray,
        L.prod Q = ∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q
  | [], _ => ⟨0, Fin.elim0, fun _ ↦ by simp⟩
  | hd :: tl, hL => by
    obtain ⟨p, rfl⟩ := hL hd List.mem_cons_self
    obtain ⟨m, idx, ih⟩ :=
      exists_fin_prod_of_list tl (fun f hf ↦ hL f (List.mem_cons_of_mem _ hf))
    refine ⟨m + 1, Fin.cons p idx, fun Q ↦ ?_⟩
    simp only [List.prod_cons, mul_apply, ih Q, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rfl

private lemma eq_of_moments_eq (μ ν : ProbabilityMeasure OverlapArray)
    (hmom : ∀ (m : ℕ) (idx : Fin m → ℕ × ℕ),
      ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q) ∂(μ : Measure OverlapArray) =
      ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q) ∂(ν : Measure OverlapArray)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine TauCeti.MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish
    (S := overlapMonomialSubmonoid) (fun Q₁ Q₂ hne ↦ ?_) (fun g hg ↦ ?_)
  · obtain ⟨p, hp⟩ : ∃ p, Q₁ p ≠ Q₂ p := Function.ne_iff.mp hne
    exact ⟨coordBCF p, Submonoid.subset_closure ⟨p, rfl⟩,
      fun heq ↦ hp (Subtype.ext (by simpa [coordBCF] using heq))⟩
  · obtain ⟨L, hLmem, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    obtain ⟨m, idx, hprod⟩ := exists_fin_prod_of_list L hLmem
    simp_rw [hprod]; exact hmom m idx

/-- Three-way characterization of weak-$*$ convergence in `ProbabilityMeasure OverlapArray`:
(a) weak-$*$ convergence `μs k → μ`;
(b) weak-$*$ convergence of all `n × n` principal submatrix marginals (`n ≥ 1`);
(c) convergence of all finite coordinate monomial moments. -/
theorem tfae_tendsto_probabilityMeasure_overlapArray
    (μs : ℕ → ProbabilityMeasure OverlapArray) (μ : ProbabilityMeasure OverlapArray) :
    List.TFAE
      [Tendsto μs atTop (𝓝 μ),
       ∀ n ≥ 1, Tendsto (fun k ↦ (μs k).map (overlapPrincipal n))
         atTop (𝓝 (μ.map (overlapPrincipal n))),
       ∀ (m : ℕ) (idx : Fin m → ℕ × ℕ),
         Tendsto (fun k ↦ ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
           ∂(μs k : Measure OverlapArray))
           atTop (𝓝 (∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
             ∂(μ : Measure OverlapArray)))] := by
  tfae_have 1 → 2 := fun hlim n _ ↦
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hlim
      (continuous_overlapPrincipal n)
  tfae_have 2 → 3 := by
    intro hprin m idx
    let N : ℕ := (Finset.univ.sup fun j : Fin m ↦ max (idx j).1 (idx j).2) + 1
    have hlt1 (j : Fin m) : (idx j).1 < N := Nat.lt_succ_of_le <|
      (le_max_left _ _).trans (Finset.le_sup (f := fun i : Fin m ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    have hlt2 (j : Fin m) : (idx j).2 < N := Nat.lt_succ_of_le <|
      (le_max_right _ _).trans (Finset.le_sup (f := fun i : Fin m ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    let G : (Fin N × Fin N → Set.Icc (-1 : ℝ) 1) →ᵇ ℝ := mkOfCompact
      ⟨fun A ↦ ∏ j : Fin m, (A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ), by fun_prop⟩
    have heval (ν : ProbabilityMeasure OverlapArray) :
        ∫ A, G A ∂((ν.map (overlapPrincipal N) : ProbabilityMeasure _) : Measure _) =
          ∫ Q, (∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q)
            ∂(ν : Measure OverlapArray) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map (measurable_overlapPrincipal N).aemeasurable G.continuous.aestronglyMeasurable]
      simp only [G, mkOfCompact_apply, ContinuousMap.coe_mk, overlapPrincipal_apply,
        overlapCoord_apply]
    simpa only [heval] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hprin N (Nat.le_add_left 1 _))) G
  tfae_have 3 → 1 := by
    intro hmom; by_contra hnot
    rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
    obtain ⟨U, hU, hfreq⟩ := hnot
    obtain ⟨σ, hσmono, hσmem⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨ν, -, φ, hφmono, hlim⟩ :=
      IsCompact.tendsto_subseq isCompact_univ (fun n ↦ mem_univ (μs (σ n)))
    have hνeq : ν = μ := eq_of_moments_eq ν μ fun m idx ↦ by
      let f : OverlapArray →ᵇ ℝ :=
        mkOfCompact ⟨fun Q ↦ ∏ j : Fin m, overlapCoord (idx j).1 (idx j).2 Q, by fun_prop⟩
      exact tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f)
        ((hmom m idx).comp (hσmono.tendsto_atTop.comp hφmono.tendsto_atTop))
    subst hνeq; obtain ⟨n, hn⟩ := (hlim.eventually hU).exists; exact hσmem (φ n) hn
  tfae_finish

/-- Weak exchangeability is preserved under weak-$*$ limits in `ProbabilityMeasure OverlapArray`. -/
theorem isWeaklyExchangeable_of_tendsto {μs : ℕ → ProbabilityMeasure OverlapArray}
    {μ : ProbabilityMeasure OverlapArray} (hlim : Tendsto μs atTop (𝓝 μ))
    (hexch : ∀ k, IsWeaklyExchangeable (μs k)) : IsWeaklyExchangeable μ :=
  isWeaklyExchangeable_iff.mpr fun τ hτ ↦
    tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hlim (continuous_permOverlap τ))
      (hlim.congr fun k ↦ (isWeaklyExchangeable_iff.mp (hexch k) τ hτ).symm)

/-- Portmanteau upper semicontinuity `limsup_{k → ∞} μ_k(K) ≤ μ(K)` for closed subsets
`K ⊆ OverlapArray` along weak-$*$ convergent sequences. -/
theorem limsup_measure_closed_le_of_tendsto_overlapArray
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ)) {K : Set OverlapArray} (hK : IsClosed K) :
    limsup (fun k ↦ (μs k : Measure OverlapArray) K) atTop ≤ (μ : Measure OverlapArray) K :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hK

/-- If `K ⊆ OverlapArray` is closed and `μs k K = 1` for all `k`, then any weak-$*$ limit `μ`
satisfies `μ K = 1`. -/
theorem measure_closed_eq_one_of_tendsto_overlapArray
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ)) {K : Set OverlapArray} (hK : IsClosed K)
    (hone : ∀ k, (μs k : Measure OverlapArray) K = 1) : (μ : Measure OverlapArray) K = 1 :=
  le_antisymm prob_le_one <| by
    simpa only [hone, limsup_const] using limsup_measure_closed_le_of_tendsto_overlapArray hlim hK

/-- Full support on `psdOverlapCone` is preserved under weak-$*$ convergence. -/
theorem psdOverlapCone_measure_eq_one_of_tendsto
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hone : ∀ k, (μs k : Measure OverlapArray) psdOverlapCone = 1) :
    (μ : Measure OverlapArray) psdOverlapCone = 1 :=
  measure_closed_eq_one_of_tendsto_overlapArray hlim isClosed_psdOverlapCone hone

/-- Full support on `unitPsdOverlapCone` is preserved under weak-$*$ convergence. -/
theorem unitPsdOverlapCone_measure_eq_one_of_tendsto
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hone : ∀ k, (μs k : Measure OverlapArray) unitPsdOverlapCone = 1) :
    (μ : Measure OverlapArray) unitPsdOverlapCone = 1 :=
  measure_closed_eq_one_of_tendsto_overlapArray hlim isClosed_unitPsdOverlapCone hone

/-- Ultrametric overlap support (`HasUltrametricSupport`) is preserved under weak-$*$
convergence. -/
theorem hasUltrametricSupport_of_tendsto
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hultra : ∀ k, HasUltrametricSupport (μs k)) :
    HasUltrametricSupport μ :=
  hasUltrametricSupport_iff.mpr <|
    measure_closed_eq_one_of_tendsto_overlapArray hlim isClosed_ultrametricSet012
      (fun k ↦ hasUltrametricSupport_iff.mp (hultra k))

/-- Being an exchangeable replica overlap law (`IsReplicaOverlapLaw`) is preserved under weak-$*$
convergence. -/
theorem isReplicaOverlapLaw_of_tendsto
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hrep : ∀ k, IsReplicaOverlapLaw (μs k)) :
    IsReplicaOverlapLaw μ :=
  isReplicaOverlapLaw_iff.mpr
    ⟨isWeaklyExchangeable_of_tendsto hlim (fun k ↦ (isReplicaOverlapLaw_iff.mp (hrep k)).1),
      psdOverlapCone_measure_eq_one_of_tendsto hlim
        (fun k ↦ (isReplicaOverlapLaw_iff.mp (hrep k)).2)⟩

private lemma tendsto_integral_mul_comp_of_l1 {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {π₁ : α → β} (hπ₁ : Measurable π₁) {g : α → ℝ} (hg : Measurable g)
    {Mg : ℝ} (hMg : ∀ x, |g x| ≤ Mg) (hMg0 : 0 ≤ Mg)
    {h : β → ℝ} (hh : Measurable h) {Mh : ℝ} (hMh : ∀ y, |h y| ≤ Mh)
    {hn : ℕ → β → ℝ} (hhn : ∀ j, Measurable (hn j)) (hMhn : ∀ j y, |hn j y| ≤ Mh)
    (hlim : Tendsto (fun j ↦ ∫ y, ‖h y - hn j y‖ ∂(μ.map π₁)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, g x * hn j (π₁ x) ∂μ) atTop (𝓝 (∫ x, g x * h (π₁ x) ∂μ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by simpa using hlim.const_mul Mg)
  have hint1 : Integrable (fun x ↦ g x * hn j (π₁ x)) μ :=
    Integrable.of_bound (hg.aestronglyMeasurable.mul ((hhn j).comp hπ₁).aestronglyMeasurable)
      (Mg * Mh) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMg x) (hMhn j (π₁ x)) (abs_nonneg _) hMg0)
  have hint2 : Integrable (fun x ↦ g x * h (π₁ x)) μ :=
    Integrable.of_bound (hg.aestronglyMeasurable.mul (hh.comp hπ₁).aestronglyMeasurable)
      (Mg * Mh) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMg x) (hMh (π₁ x)) (abs_nonneg _) hMg0)
  calc ‖∫ x, g x * hn j (π₁ x) ∂μ - ∫ x, g x * h (π₁ x) ∂μ‖
      = ‖∫ x, g x * (hn j (π₁ x) - h (π₁ x)) ∂μ‖ := by
        rw [← integral_sub hint1 hint2]
        exact congrArg norm (integral_congr_ae (.of_forall fun _ ↦ by ring))
    _ ≤ ∫ x, ‖g x * (hn j (π₁ x) - h (π₁ x))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, Mg * ‖h (π₁ x) - hn j (π₁ x)‖ ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ?_
          (.of_forall fun x ↦ ?_)
        · exact Integrable.const_mul (Integrable.of_bound
            ((hh.sub (hhn j)).comp hπ₁).norm.aestronglyMeasurable (Mh + Mh)
            (.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
              exact (abs_sub _ _).trans (add_le_add (hMh _) (hMhn j _)))) _
        · dsimp only; rw [norm_mul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (hMg x) (norm_nonneg _)
    _ = Mg * ∫ y, ‖h y - hn j y‖ ∂(μ.map π₁) := by
        rw [integral_const_mul, integral_map hπ₁.aemeasurable (f := fun y ↦ ‖h y - hn j y‖)
          (hh.sub (hhn j)).norm.aestronglyMeasurable]

/-- A probability measure `ν` on `OverlapArray` satisfies the exact Ghirlanda–Guerra identities
for all bounded Borel `(ψ, f)` if and only if `Δ_n(ν; ψ, f) = 0` for all `n ≥ 2` and all
continuous `ψ` and `f`. -/
theorem satisfiesGhirlandaGuerra_iff_continuous {ν : ProbabilityMeasure OverlapArray} :
    SatisfiesGhirlandaGuerra ν ↔
      ∀ n ≥ 2, ∀ (ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
        (f : C(Set.Icc (-1 : ℝ) 1, ℝ)), ghirlandaGuerraDefect n ν ψ f = 0 := by
  rw [satisfiesGhirlandaGuerra_iff]
  let μ0 : Measure OverlapArray := (ν : Measure OverlapArray)
  refine ⟨fun h n hn ψ f ↦ ?_, fun hcont n hn ψ f hψ ⟨Mψ, hMψ⟩ hf ⟨Mf, hMf⟩ ↦ ?_⟩
  · obtain ⟨Cψ, hCψ⟩ := (isCompact_univ.image ψ.continuous.norm).bddAbove
    obtain ⟨Cf, hCf⟩ := (isCompact_univ.image f.continuous.norm).bddAbove
    exact h n hn ψ f ψ.continuous.measurable ⟨Cψ, fun x ↦ hCψ ⟨x, mem_univ x, rfl⟩⟩
      f.continuous.measurable ⟨Cf, fun x ↦ hCf ⟨x, mem_univ x, rfl⟩⟩
  · have hψB : ∀ x, |ψ x| ≤ max Mψ 0 := fun x ↦ (hMψ x).trans (le_max_left _ _)
    have hfB : ∀ x, |f x| ≤ max Mf 0 := fun x ↦ (hMf x).trans (le_max_left _ _)
    have step1 (ψ₀ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) :
        ghirlandaGuerraDefect n ν ψ₀ f = 0 := by
      let μ_idx : Fin (n + 1) → Measure (Set.Icc (-1 : ℝ) 1) :=
        fun k ↦ μ0.map (fun Q ↦ Q (0, k.val))
      have : ∀ k, IsFiniteMeasure (μ_idx k) := fun _ ↦ inferInstance
      obtain ⟨fn, hfnB, -, hfn_lim⟩ := exists_seq_continuous_norm_le_tendsto_integral_norm_sub
        (μ := μ_idx)
        (fun _ ↦ Integrable.of_bound hf.aestronglyMeasurable (max Mf 0) (.of_forall hfB)) hfB
      obtain ⟨Cψ, hCψ⟩ := (isCompact_univ.image ψ₀.continuous.norm).bddAbove
      have hterm (k : Fin (n + 1)) :
          Tendsto (fun j ↦ ∫ Q, ψ₀ (overlapPrincipal n Q) * fn j (Q (0, k.val)) ∂μ0)
            atTop (𝓝 (∫ Q, ψ₀ (overlapPrincipal n Q) * f (Q (0, k.val)) ∂μ0)) :=
        tendsto_integral_mul_comp_of_l1 (measurable_pi_apply (0, k.val))
          (ψ₀.continuous.measurable.comp (measurable_overlapPrincipal n))
          (fun _ ↦ (hCψ ⟨_, mem_univ _, rfl⟩).trans (le_max_left Cψ 0)) (le_max_right Cψ 0) hf hfB
          (fun j ↦ (fn j).continuous.measurable) hfnB (hfn_lim k)
      have hsingle :
          Tendsto (fun j ↦ ∫ Q, fn j (Q (0, 1)) ∂μ0) atTop (𝓝 (∫ Q, f (Q (0, 1)) ∂μ0)) := by
        simpa using tendsto_integral_mul_comp_of_l1 (μ := μ0) (measurable_pi_apply (0, 1))
          (g := fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num) zero_le_one
          hf hfB (fun j ↦ (fn j).continuous.measurable) hfnB (hfn_lim ⟨1, by omega⟩)
      rw [ghirlandaGuerraDefect_def]
      exact tendsto_nhds_unique
        (((hterm ⟨n, Nat.lt_succ_self n⟩).sub (tendsto_const_nhds.mul hsingle)).sub
          (tendsto_const_nhds.mul (tendsto_finsetSum _ fun ℓ hℓ ↦
            hterm ⟨ℓ, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hℓ).2⟩)))
        (Tendsto.congr (fun j ↦ by
          simpa only [ghirlandaGuerraDefect_def] using (hcont n hn ψ₀ (fn j)).symm)
          tendsto_const_nhds)
    let μ_prin : Unit → Measure (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) :=
      fun _ ↦ μ0.map (overlapPrincipal n)
    have : ∀ u, IsFiniteMeasure (μ_prin u) := fun _ ↦ inferInstance
    obtain ⟨ψn, hψnB, -, hψn_lim⟩ := exists_seq_continuous_norm_le_tendsto_integral_norm_sub
      (μ := μ_prin)
      (fun _ ↦ Integrable.of_bound hψ.aestronglyMeasurable (max Mψ 0) (.of_forall hψB)) hψB
    have htermψ (k : ℕ) :
        Tendsto (fun j ↦ ∫ Q, ψn j (overlapPrincipal n Q) * f (Q (0, k)) ∂μ0)
          atTop (𝓝 (∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, k)) ∂μ0)) := by
      simpa [mul_comm] using
        tendsto_integral_mul_comp_of_l1 (μ := μ0) (measurable_overlapPrincipal n)
          (hf.comp (measurable_pi_apply (0, k))) (fun _ ↦ hfB _) (le_max_right Mf 0) hψ hψB
          (fun j ↦ (ψn j).continuous.measurable) hψnB (hψn_lim ())
    have hsingleψ : Tendsto (fun j ↦ ∫ Q, ψn j (overlapPrincipal n Q) ∂μ0)
        atTop (𝓝 (∫ Q, ψ (overlapPrincipal n Q) ∂μ0)) := by
      simpa using tendsto_integral_mul_comp_of_l1 (μ := μ0) (measurable_overlapPrincipal n)
        (g := fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num) zero_le_one
        hψ hψB (fun j ↦ (ψn j).continuous.measurable) hψnB (hψn_lim ())
    rw [ghirlandaGuerraDefect_def]
    exact tendsto_nhds_unique
      (((htermψ n).sub ((tendsto_const_nhds.mul hsingleψ).mul tendsto_const_nhds)).sub
        (tendsto_const_nhds.mul (tendsto_finsetSum _ fun ℓ _ ↦ htermψ ℓ)))
      (Tendsto.congr (fun j ↦ by
        simpa only [ghirlandaGuerraDefect_def] using (step1 (ψn j)).symm)
        tendsto_const_nhds)

/-- If `μs` converges weak-$*$ to `μ` and satisfies the asymptotic Ghirlanda–Guerra identities,
then `μ` satisfies the exact Ghirlanda–Guerra identities for all `n ≥ 2` and all bounded Borel
`(ψ, f)`. -/
theorem satisfiesGhirlandaGuerra_of_tendsto_asymptotic
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hasymp : SatisfiesAsymptoticGhirlandaGuerra μs) :
    SatisfiesGhirlandaGuerra μ := by
  rw [satisfiesGhirlandaGuerra_iff_continuous]; intro n hn ψ f
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
  let g_prod (k : ℕ) : OverlapArray →ᵇ ℝ :=
    mkOfCompact ⟨fun Q ↦ ψ (overlapPrincipal n Q) * f (Q (0, k)), by fun_prop⟩
  let g_psi : OverlapArray →ᵇ ℝ := mkOfCompact ⟨fun Q ↦ ψ (overlapPrincipal n Q), by fun_prop⟩
  let g_f : OverlapArray →ᵇ ℝ := mkOfCompact ⟨fun Q ↦ f (Q (0, 1)), by fun_prop⟩
  rw [ghirlandaGuerraDefect_def]
  exact tendsto_nhds_unique
    (by
      simpa only [g_prod, g_psi, g_f, mkOfCompact_apply, ContinuousMap.coe_mk] using
        (((hint (g_prod n)).sub
          (((tendsto_const_nhds (x := (1 / (n : ℝ)))).mul (hint g_psi)).mul (hint g_f))).sub
          ((tendsto_const_nhds (x := (1 / (n : ℝ)))).mul
            (tendsto_finsetSum (Finset.Ico 1 n) fun ℓ _ ↦ hint (g_prod ℓ)))))
    (by
      simpa only [ghirlandaGuerraDefect_def] using
        satisfiesAsymptoticGhirlandaGuerra_iff.mp hasymp n hn ψ f)

/-- If every `μs k` satisfies the exact Ghirlanda–Guerra identities and `μs k → μ` weak-$*$,
then `μ` satisfies the exact Ghirlanda–Guerra identities. -/
theorem satisfiesGhirlandaGuerra_of_tendsto
    {μs : ℕ → ProbabilityMeasure OverlapArray} {μ : ProbabilityMeasure OverlapArray}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hGG : ∀ k, SatisfiesGhirlandaGuerra (μs k)) :
    SatisfiesGhirlandaGuerra μ :=
  satisfiesGhirlandaGuerra_of_tendsto_asymptotic hlim <|
    satisfiesAsymptoticGhirlandaGuerra_iff.mpr fun n hn ψ f ↦ by
      simpa only [fun k ↦ (satisfiesGhirlandaGuerra_iff_continuous.mp (hGG k)) n hn ψ f] using
        tendsto_const_nhds

end ProbabilityTheory
