module

public import PaperLib.LinearAlgebra.Projectivization.RealLineTopology
public import PaperLib.Probability.Ergodic.LyapunovExponent
public import Mathlib.Dynamics.Ergodic.Conservative

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SL2Oseledets
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Planar Linear Cocycles, Projective Borel Geometry, and Forward-Null Recurrence

This module develops reusable ergodic and two-dimensional linear-cocycle infrastructure underlying
planar Oseledets splitting:

1. **Forward-null-preserving recurrence sweep-out**: for a conservative transformation `T : X → X`
   (in particular any finite-measure-preserving transformation) that maps `μ`-null sets to `μ`-null
   sets (`∀ N, μ N = 0 → μ (T '' N) = 0`), any null-measurable backward-invariant set `A`
   (`T ⁻¹' A ⊆ A`) satisfies `μ ((⋃ n, T^[n] '' A) \ A) = 0` and `μ (⋃ n, T^[n] '' A) = μ A`; on a
   probability space, full measure of `⋃ n, T^[n] '' A` upgrades `μ A = 1` and `μ Aᶜ = 0`, whereas
   dropping forward null-set preservation fails on `(Bool, Measure.dirac true)`.
2. **Projective Borel structure, planar Euclidean SVD, Veronese embedding, and max-norm transfer**:
   quotient and Borel measurable structures on `ℙ K V`, homeomorphisms
   `ℙ ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₜ ℙ ℝ (Fin 2 → ℝ) ≃ₜ OnePoint ℝ`, continuous Rayleigh norm
   ratios, explicit Borel-measurable planar singular-value decomposition yielding
   `‖(L.symm : _ →L[ℝ] _)‖ = ‖(L : _ →L[ℝ] _)‖ / |LinearMap.det (L : _ →ₗ[ℝ] _)|`, the closed
   Veronese embedding `ℙ ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ` with measurable retraction, and
   equivalence-invariant vector/operator logarithmic growth rates between `EuclideanSpace ℝ (Fin 2)`
   and `Fin 2 → ℝ`.
3. **Extremal planar Lyapunov exponents and time-reversal symmetry**: top and bottom Lyapunov
   exponents `MeasureTheory.chiTop` and `MeasureTheory.chiBot` via `MeasureTheory.invCocycle`,
   almost-sure forward norm and conorm convergence, `chiBot ≤ chiTop` a.e., determinant expectation
   identity `∫ (chiTop + chiBot) ∂μ = ∫ log |det A| ∂μ`, and exact time-reversal symmetry.

## Main declarations

- `MeasureTheory.Conservative.measure_iUnion_image_iterate_diff_eq_zero`,
  `MeasureTheory.Conservative.measure_iUnion_image_iterate_eq`,
  `MeasureTheory.MeasurePreserving.prob_eq_one_of_preimage_subset_of_image_null`,
  `MeasureTheory.MeasurePreserving.prob_eq_one_of_preimage_subset_of_image_null_of_compl_eq_zero`,
  `MeasureTheory.not_prob_eq_one_bool_const_without_image_null`: sharp forward-null-preserving
  recurrence sweep-out and `Bool` counterexample.
- `Projectivization.instMeasurableSpace`, `Projectivization.instBorelSpace`,
  `Projectivization.euclideanTwoHomeomorphRealLine`,
  `Projectivization.euclideanTwoHomeomorphOnePoint`, `Projectivization.rayleighNorm`,
  `Projectivization.e2Rot90`, `Projectivization.planarMinUnitVec`,
  `Projectivization.planarMinSingDir`, `Projectivization.aemeasurable_planarMinSingDir`,
  `Projectivization.planarVeronese`, `Projectivization.veroneseRetract`,
  `Projectivization.isClosedEmbedding_planarVeronese`,
  `ContinuousLinearEquiv.norm_symm_euclidean_fin_two`,
  `ContinuousLinearEquiv.log_abs_det_euclidean_fin_two`,
  `ContinuousLinearEquiv.planar_svd`,
  `ContinuousLinearEquiv.tendsto_log_norm_div_iff`,
  `ContinuousLinearEquiv.tendsto_log_opNorm_conj_div_iff`,
  `MeasureTheory.euclideanFinTwoEquivPi`, `MeasureTheory.tendsto_log_norm_ofLp_div_iff`,
  `MeasureTheory.tendsto_log_opNorm_pi_fin_two_div_iff`: projective Borel structure, planar SVD,
  Veronese geometry, inverse norm identity, and max-norm log-growth transfer.
- `MeasureTheory.invCocycle`, `MeasureTheory.chiTop`, `MeasureTheory.chiBot`,
  `MeasureTheory.ae_tendsto_log_norm_cocycle_div`,
  `MeasureTheory.ae_tendsto_log_conorm_cocycle_div`, `MeasureTheory.chiBot_le_chiTop_ae`,
  `MeasureTheory.integral_chiTop_add_chiBot`, `MeasureTheory.chiTop_invCocycle`,
  `MeasureTheory.chiBot_invCocycle`, `MeasureTheory.chiTop_invCocycle_ae`,
  `MeasureTheory.chiBot_invCocycle_ae`: extremal Lyapunov exponents and time-reversal symmetry.

## References

* Martin Andersson, Pablo D. Carrasco, Radu Saghin, *Non-uniformly hyperbolic endomorphisms*,
  arXiv:2206.08295 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace LinearAlgebra.Projectivization Matrix

/-! ### 1. Forward-null-preserving recurrence sweep-out and sharpness -/

namespace MeasureTheory

section ForwardNullRecurrence

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

omit [MeasurableSpace X] in
private lemma iterate_preimage_subset (hpre : T ⁻¹' A ⊆ A) (k : ℕ) : (T^[k]) ⁻¹' A ⊆ A := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    intro x hx
    rw [Set.mem_preimage, Function.iterate_succ_apply] at hx
    exact hpre (ih hx)

private lemma measure_image_iterate_eq_zero (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0)
    {N : Set X} (hN : μ N = 0) (n : ℕ) : μ (T^[n] '' N) = 0 := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
    rw [Function.iterate_succ', Set.image_comp]
    exact hnull _ ih

/-- Under a `μ`-conservative map `T` that preserves `μ`-null sets in the forward direction, the
excess `(⋃ n, T^[n] '' A) \ A` of the forward sweep-out of any backward-invariant
`μ`-null-measurable set `A` has measure zero. -/
theorem Conservative.measure_iUnion_image_iterate_diff_eq_zero (hf : Conservative T μ)
    (hA : NullMeasurableSet A μ) (hpre : T ⁻¹' A ⊆ A)
    (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0) :
    μ ((⋃ n : ℕ, T^[n] '' A) \ A) = 0 := by
  let B : Set X := {x ∈ A | ∃ᶠ m in atTop, T^[m] x ∈ A}
  have hAB : μ (A \ B) = 0 := by
    have hae := hf.ae_mem_imp_frequently_image_mem hA
    rw [ae_iff] at hae
    refine measure_mono_null (fun x hx ↦ ?_) hae
    exact fun himp ↦ hx.2 ⟨hx.1, himp hx.1⟩
  have hB_sub : (⋃ n : ℕ, T^[n] '' B) ⊆ A := by
    rintro x ⟨_, ⟨n, rfl⟩, b, hb, rfl⟩
    obtain ⟨m, hmn, hmA⟩ := (Filter.frequently_atTop.mp hb.2) n
    have hiter : T^[m - n] (T^[n] b) ∈ A := by
      rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hmn]
    exact iterate_preimage_subset hpre (m - n) hiter
  have hdiff_sub : (⋃ n : ℕ, T^[n] '' A) \ A ⊆ ⋃ n : ℕ, T^[n] '' (A \ B) := by
    rintro x ⟨⟨_, ⟨n, rfl⟩, a, haA, rfl⟩, hxA⟩
    refine Set.mem_iUnion.mpr ⟨n, a, ⟨haA, fun haB ↦ hxA ?_⟩, rfl⟩
    exact hB_sub (Set.mem_iUnion.mpr ⟨n, a, haB, rfl⟩)
  refine measure_mono_null hdiff_sub ?_
  rw [measure_iUnion_null_iff]
  exact fun n ↦ measure_image_iterate_eq_zero hnull hAB n

/-- Under a `μ`-conservative map `T` with forward null-set preservation, the forward sweep-out
`⋃ n, T^[n] '' A` of a backward-invariant `μ`-null-measurable set `A` has the same outer measure as
`A` (without requiring measurability of `T^[n] '' A`). -/
theorem Conservative.measure_iUnion_image_iterate_eq (hf : Conservative T μ)
    (hA : NullMeasurableSet A μ) (hpre : T ⁻¹' A ⊆ A)
    (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0) :
    μ (⋃ n : ℕ, T^[n] '' A) = μ A := by
  refine le_antisymm ?_ (measure_mono fun x hx ↦ Set.mem_iUnion.mpr ⟨0, x, hx, rfl⟩)
  have hsub : (⋃ n : ℕ, T^[n] '' A) ⊆ A ∪ ((⋃ n : ℕ, T^[n] '' A) \ A) := fun x hx ↦ by
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  calc μ (⋃ n : ℕ, T^[n] '' A)
      ≤ μ (A ∪ ((⋃ n : ℕ, T^[n] '' A) \ A)) := measure_mono hsub
    _ ≤ μ A + μ ((⋃ n : ℕ, T^[n] '' A) \ A) := measure_union_le _ _
    _ = μ A := by rw [hf.measure_iUnion_image_iterate_diff_eq_zero hA hpre hnull, add_zero]

/-- Under a `μ`-conservative map `T` with forward null-set preservation, the complement measure of
a backward-invariant `μ`-null-measurable set `A` is bounded by the complement measure of its
forward sweep-out `⋃ n, T^[n] '' A`. -/
theorem Conservative.measure_compl_le_measure_compl_iUnion_image_iterate (hf : Conservative T μ)
    (hA : NullMeasurableSet A μ) (hpre : T ⁻¹' A ⊆ A)
    (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0) :
    μ Aᶜ ≤ μ (⋃ n : ℕ, T^[n] '' A)ᶜ := by
  calc μ Aᶜ
      ≤ μ ((⋃ n : ℕ, T^[n] '' A)ᶜ ∪ ((⋃ n : ℕ, T^[n] '' A) \ A)) :=
        measure_mono fun x hx ↦ by
          by_cases h : x ∈ ⋃ n : ℕ, T^[n] '' A
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl h
    _ ≤ μ (⋃ n : ℕ, T^[n] '' A)ᶜ + μ ((⋃ n : ℕ, T^[n] '' A) \ A) := measure_union_le _ _
    _ = μ (⋃ n : ℕ, T^[n] '' A)ᶜ := by
        rw [hf.measure_iUnion_image_iterate_diff_eq_zero hA hpre hnull, add_zero]

/-- On a finite measure space, if `T` preserves `μ`, preserves null sets forward, `A` is measurable
with `T ⁻¹' A ⊆ A`, and `(⋃ n, T^[n] '' A)ᶜ` is `μ`-null, then `Aᶜ` is `μ`-null. -/
theorem MeasurePreserving.measure_compl_eq_zero_of_preimage_subset_of_image_null
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hpre : T ⁻¹' A ⊆ A) (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0)
    (hfull : μ (⋃ n : ℕ, T^[n] '' A)ᶜ = 0) :
    μ Aᶜ = 0 :=
  nonpos_iff_eq_zero.mp
    ((hT.conservative.measure_compl_le_measure_compl_iUnion_image_iterate hA.nullMeasurableSet
      hpre hnull).trans_eq hfull)

/-- **Sharp recurrence full-measure lemma (complement-null form).** On a probability space, if `T`
preserves `μ`, maps `μ`-null sets to `μ`-null sets, `A` is measurable with `T ⁻¹' A ⊆ A`, and
`μ (⋃ n, T^[n] '' A)ᶜ = 0`, then `μ A = 1` and `μ Aᶜ = 0`. -/
theorem MeasurePreserving.prob_eq_one_of_preimage_subset_of_image_null_of_compl_eq_zero
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hpre : T ⁻¹' A ⊆ A) (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0)
    (hfull : μ (⋃ n : ℕ, T^[n] '' A)ᶜ = 0) :
    μ A = 1 ∧ μ Aᶜ = 0 := by
  have hc : μ Aᶜ = 0 :=
    hT.measure_compl_eq_zero_of_preimage_subset_of_image_null hA hpre hnull hfull
  exact ⟨(prob_compl_eq_zero_iff hA).mp hc, hc⟩

/-- **Sharp recurrence full-measure lemma (full-outer-measure form).** On a probability space, if
`T` preserves `μ`, maps `μ`-null sets to `μ`-null sets, `A` is measurable with `T ⁻¹' A ⊆ A`, and
`μ (⋃ n, T^[n] '' A) = 1`, then `μ A = 1` and `μ Aᶜ = 0`. -/
theorem MeasurePreserving.prob_eq_one_of_preimage_subset_of_image_null
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hpre : T ⁻¹' A ⊆ A) (hnull : ∀ N : Set X, μ N = 0 → μ (T '' N) = 0)
    (hfull : μ (⋃ n : ℕ, T^[n] '' A) = 1) :
    μ A = 1 ∧ μ Aᶜ = 0 := by
  have hμA : μ A = 1 := by
    rw [← hT.conservative.measure_iUnion_image_iterate_eq hA.nullMeasurableSet hpre hnull]
    exact hfull
  exact ⟨hμA, (prob_compl_eq_zero_iff hA).mpr hμA⟩

/-- **Sharpness counterexample without forward null-set preservation.** On `Bool` equipped with
`Measure.dirac true`, the constant map `fun _ ↦ true` preserves the probability measure, the
measurable set `{false}` satisfies `(fun _ ↦ true) ⁻¹' {false} ⊆ {false}`, and the forward sweep-out
`⋃ n, (fun _ ↦ true)^[n] '' {false}` equals `Set.univ` (hence has measure `1` and complement measure
`0`), yet `(Measure.dirac true) {false} = 0 ≠ 1`. -/
theorem not_prob_eq_one_bool_const_without_image_null :
    let μ : Measure Bool := Measure.dirac true
    let T : Bool → Bool := fun _ ↦ true
    let A : Set Bool := {false}
    IsProbabilityMeasure μ ∧ MeasurableSet A ∧ MeasurePreserving T μ μ ∧ T ⁻¹' A ⊆ A ∧
      μ (⋃ n : ℕ, T^[n] '' A) = 1 ∧ μ (⋃ n : ℕ, T^[n] '' A)ᶜ = 0 ∧ μ A = 0 ∧ μ A ≠ 1 := by
  intro μ T A
  have hcov : (⋃ n : ℕ, T^[n] '' A) = Set.univ := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    cases b
    · exact ⟨0, false, rfl, rfl⟩
    · exact ⟨1, false, rfl, rfl⟩
  refine ⟨inferInstance, MeasurableSet.of_discrete, ⟨measurable_const, by simp [μ, T]⟩,
    by intro b hb; simp [T, A] at hb, ?_, ?_, by simp [μ, A], by simp [μ, A]⟩
  · rw [hcov, measure_univ]
  · rw [hcov, Set.compl_univ, measure_empty]

end ForwardNullRecurrence

end MeasureTheory

/-! ### 2. Projective Borel structure, planar SVD, Veronese embedding, and max-norm transfer -/

namespace Projectivization

section BorelAndHomeomorph

/-- Canonical quotient measurable structure on `ℙ K V` coinduced from `{v : V // v ≠ 0}`. -/
instance instMeasurableSpace {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [MeasurableSpace V] : MeasurableSpace (ℙ K V) :=
  inferInstanceAs (MeasurableSpace (Quotient (projectivizationSetoid K V)))

/-- When `V` is a Polish space with Borel measurable structure and `ℙ K V` is `T₀` and
second-countable, the quotient measurable structure on `ℙ K V` is its Borel `σ`-algebra. -/
instance instBorelSpace {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [TopologicalSpace V] [PolishSpace V] [T1Space V] [MeasurableSpace V] [BorelSpace V]
    [T0Space (ℙ K V)] [SecondCountableTopology (ℙ K V)] : BorelSpace (ℙ K V) := by
  have : PolishSpace {v : V // v ≠ 0} := (isOpen_compl_singleton (x := (0 : V))).polishSpace
  exact ⟨continuous_mk'.map_eq_borel Quotient.mk''_surjective⟩

/-- The real projective line `ℙ ℝ (EuclideanSpace ℝ (Fin 2))` carries its Borel `σ`-algebra. -/
instance instBorelSpaceEuclideanFinTwo : BorelSpace (ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :=
  instBorelSpace

/-- Canonical homeomorphism `ℙ ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₜ ℙ ℝ (Fin 2 → ℝ)` induced by
`WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)`. -/
@[expose] noncomputable def euclideanTwoHomeomorphRealLine :
    ℙ ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₜ ℙ ℝ (Fin 2 → ℝ) where
  toFun := map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).injective
  invFun := map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.injective
  left_inv p := by
    induction p using ind with
    | h v hv => simp [map_mk]
  right_inv q := by
    induction q using ind with
    | h v hv => simp [map_mk]
  continuous_toFun := continuous_map _ (PiLp.continuous_ofLp 2 _)
  continuous_invFun := continuous_map _ (PiLp.continuous_toLp 2 _)

/-- Action of `euclideanTwoHomeomorphRealLine` on `mk ℝ v hv`. -/
@[simp, grind =]
theorem euclideanTwoHomeomorphRealLine_mk {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    euclideanTwoHomeomorphRealLine (mk ℝ v hv) =
      mk ℝ v.ofLp ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).map_ne_zero_iff.mpr hv) := rfl

/-- Action of `euclideanTwoHomeomorphRealLine.symm` on `mk ℝ v hv`. -/
@[simp, grind =]
theorem euclideanTwoHomeomorphRealLine_symm_mk {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    euclideanTwoHomeomorphRealLine.symm (mk ℝ v hv) =
      mk ℝ (WithLp.toLp 2 v)
        ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.map_ne_zero_iff.mpr hv) := rfl

/-- Canonical homeomorphism `ℙ ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint ℝ` composing
`euclideanTwoHomeomorphRealLine` with `Projectivization.onePointHomeomorph.symm`. -/
@[expose] noncomputable def euclideanTwoHomeomorphOnePoint :
    ℙ ℝ (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint ℝ :=
  euclideanTwoHomeomorphRealLine.trans onePointHomeomorph.symm

/-- Definitional expansion of `euclideanTwoHomeomorphOnePoint`. -/
theorem euclideanTwoHomeomorphOnePoint_def :
    euclideanTwoHomeomorphOnePoint =
      euclideanTwoHomeomorphRealLine.trans onePointHomeomorph.symm := rfl

/-- Scale-invariant Rayleigh norm ratio `Φ(B, [v]) = ‖B v‖ / ‖v‖` on `(V →L[ℝ] V) × ℙ ℝ V`. -/
@[expose] noncomputable def rayleighNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V) (p : ℙ ℝ V) : ℝ :=
  Projectivization.lift (fun v : {w : V // w ≠ 0} ↦ ‖B v.val‖ / ‖v.val‖)
    (fun a b t hab ↦ by
      have ht : t ≠ 0 := fun h0 ↦ a.property (by simp [hab, h0])
      rw [hab, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
        mul_div_mul_left _ _ (abs_ne_zero.mpr ht)]) p

/-- Evaluation of `rayleighNorm B` on a nonzero representative `mk ℝ v hv`. -/
@[simp, grind =]
theorem rayleighNorm_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V) {v : V} (hv : v ≠ 0) :
    rayleighNorm B (mk ℝ v hv) = ‖B v‖ / ‖v‖ := rfl

/-- Joint continuity of `(B, p) ↦ rayleighNorm B p` on `(V →L[ℝ] V) × ℙ ℝ V`. -/
theorem continuous_rayleighNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Continuous (fun q : (V →L[ℝ] V) × ℙ ℝ V ↦ rayleighNorm q.1 q.2) := by
  have hq : Topology.IsQuotientMap (Prod.map (id : (V →L[ℝ] V) → (V →L[ℝ] V))
      (mk' ℝ : {w : V // w ≠ 0} → ℙ ℝ V)) :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk').isQuotientMap
  rw [hq.continuous_iff]
  have hnum : Continuous (fun x : (V →L[ℝ] V) × {w : V // w ≠ 0} ↦ ‖x.1 x.2.val‖) :=
    (isBoundedBilinearMap_apply.continuous.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).norm
  have hden : Continuous (fun x : (V →L[ℝ] V) × {w : V // w ≠ 0} ↦ ‖x.2.val‖) :=
    (continuous_subtypeVal.comp continuous_snd).norm
  exact hnum.div hden fun x ↦ norm_ne_zero_iff.mpr x.2.property

/-- Counterclockwise quarter-turn rotation `(w₀, w₁) ↦ (-w₁, w₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def e2Rot90 (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-w 1, w 0]

/-- Definitional expansion of `e2Rot90`. -/
theorem e2Rot90_def (w : EuclideanSpace ℝ (Fin 2)) :
    e2Rot90 w = WithLp.toLp 2 ![-w 1, w 0] := rfl

/-- First coordinate of `e2Rot90 w`. -/
@[simp, grind =]
theorem e2Rot90_apply_zero (w : EuclideanSpace ℝ (Fin 2)) : e2Rot90 w 0 = -w 1 := rfl

/-- Second coordinate of `e2Rot90 w`. -/
@[simp, grind =]
theorem e2Rot90_apply_one (w : EuclideanSpace ℝ (Fin 2)) : e2Rot90 w 1 = w 0 := rfl

end BorelAndHomeomorph

end Projectivization

section PlanarEuclideanSVD

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private def e2Basis0 : E2 := WithLp.toLp 2 ![1, 0]

private def e2Basis1 : E2 := WithLp.toLp 2 ![0, 1]

private lemma e2Basis0_ne_zero : e2Basis0 ≠ 0 := fun h ↦ by
  have := congrArg (fun x : E2 ↦ x 0) h; simp [e2Basis0] at this

private lemma e2Basis1_ne_zero : e2Basis1 ≠ 0 := fun h ↦ by
  have := congrArg (fun x : E2 ↦ x 1) h; simp [e2Basis1] at this

private lemma e2_inner_eq (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma e2_norm_sq (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Dynamics.norm_sq_vec2 w

/-- The quarter-turn rotation `Projectivization.e2Rot90` is an isometry of
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem Projectivization.norm_e2Rot90 (w : EuclideanSpace ℝ (Fin 2)) :
    ‖Projectivization.e2Rot90 w‖ = ‖w‖ := by
  have hsq : ‖Projectivization.e2Rot90 w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [e2_norm_sq, e2_norm_sq]
    simp only [Projectivization.e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  nlinarith [norm_nonneg (Projectivization.e2Rot90 w), norm_nonneg w]

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` is orthogonal to its quarter-turn
`Projectivization.e2Rot90 w`. -/
@[simp, grind =]
theorem Projectivization.inner_self_e2Rot90 (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, Projectivization.e2Rot90 w⟫_ℝ = 0 := by
  rw [e2_inner_eq]; simp only [Projectivization.e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma e2_orthonormal_expand {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    x = ⟪x, u⟫_ℝ • u + ⟪x, Projectivization.e2Rot90 u⟫_ℝ • Projectivization.e2Rot90 u := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← e2_norm_sq, hu, one_pow]
  ext i; fin_cases i
  · simp only [e2_inner_eq, Projectivization.e2Rot90, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta]
    linear_combination -(x 0) * hu2
  · simp only [e2_inner_eq, Projectivization.e2Rot90, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one]
    linear_combination -(x 1) * hu2

private lemma clm_apply_eq_basis (B : E2 →L[ℝ] E2) (x : E2) :
    B x = x 0 • B e2Basis0 + x 1 • B e2Basis1 := by
  have hx : x = x 0 • e2Basis0 + x 1 • e2Basis1 := by
    ext i; fin_cases i <;> simp [e2Basis0, e2Basis1]
  conv_lhs => rw [hx, map_add, map_smul, map_smul]

private noncomputable def gramA (B : E2 →L[ℝ] E2) : ℝ := ‖B e2Basis0‖ ^ 2

private noncomputable def gramB (B : E2 →L[ℝ] E2) : ℝ := ⟪B e2Basis0, B e2Basis1⟫_ℝ

private noncomputable def gramC (B : E2 →L[ℝ] E2) : ℝ := ‖B e2Basis1‖ ^ 2

private noncomputable def gramDisc (B : E2 →L[ℝ] E2) : ℝ :=
  Real.sqrt ((gramA B - gramC B) ^ 2 + 4 * gramB B ^ 2)

private lemma gramDisc_sq (B : E2 →L[ℝ] E2) :
    gramDisc B ^ 2 = (gramA B - gramC B) ^ 2 + 4 * gramB B ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma gram_det_sq (B : E2 →L[ℝ] E2) :
    gramA B * gramC B - gramB B ^ 2 = LinearMap.det (B : E2 →ₗ[ℝ] E2) ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm B
  have hB : B = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M :=
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).apply_symm_apply B).symm
  have hdet : LinearMap.det (B : E2 →ₗ[ℝ] E2) = M.det := by
    rw [hB]; exact Matrix.det_toEuclideanCLM M
  rw [hdet, gramA, gramC, gramB, hB, e2_norm_sq, e2_norm_sq, e2_inner_eq]
  simp only [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.det_fin_two,
    e2Basis0, e2Basis1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue, mul_one, mul_zero, add_zero, zero_add]
  ring

private noncomputable def planarMinSingVec (B : E2 →L[ℝ] E2) : E2 :=
  if gramDisc B = 0 then e2Basis0
  else if gramC B ≤ gramA B then
    WithLp.toLp 2 ![-2 * gramB B, gramA B - gramC B + gramDisc B]
  else
    WithLp.toLp 2 ![gramC B - gramA B + gramDisc B, -2 * gramB B]

private lemma planarMinSingVec_ne_zero (B : E2 →L[ℝ] E2) : planarMinSingVec B ≠ 0 := by
  unfold planarMinSingVec
  split_ifs with h0 hca
  · exact e2Basis0_ne_zero
  · have hpos : 0 < gramDisc B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    intro hz
    have h1 := congrArg (fun x : E2 ↦ x 1) hz
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply] at h1
    linarith
  · push Not at hca
    have hnn : 0 ≤ gramDisc B := Real.sqrt_nonneg _
    intro hz
    have h0' := congrArg (fun x : E2 ↦ x 0) hz
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0'
    linarith

namespace Projectivization

/-- Canonical unit eigenvector of `Bᵀ B` for its smaller singular value on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarMinUnitVec
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ‖planarMinSingVec B‖⁻¹ • planarMinSingVec B

/-- `planarMinUnitVec B` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_planarMinUnitVec
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖planarMinUnitVec B‖ = 1 := by
  have hv : 0 < ‖planarMinSingVec B‖ := norm_pos_iff.mpr (planarMinSingVec_ne_zero B)
  rw [planarMinUnitVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    inv_mul_cancel₀ hv.ne']

/-- `planarMinUnitVec B` is nonzero. -/
theorem planarMinUnitVec_ne_zero
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    planarMinUnitVec B ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_planarMinUnitVec]; exact one_ne_zero)

/-- Canonical Borel-measurable minimum singular projective direction in
`ℙ ℝ (EuclideanSpace ℝ (Fin 2))` associated with a continuous linear endomorphism `B`. -/
@[expose] noncomputable def planarMinSingDir
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mk ℝ (planarMinUnitVec B) (planarMinUnitVec_ne_zero B)

/-- The projective class of `planarMinUnitVec B` equals `planarMinSingDir B`. -/
@[simp, grind =]
theorem mk_planarMinUnitVec
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    mk ℝ (planarMinUnitVec B) (planarMinUnitVec_ne_zero B) = planarMinSingDir B := rfl

end Projectivization

private lemma planarMinSingDir_eq_mk_singVec (B : E2 →L[ℝ] E2) :
    Projectivization.planarMinSingDir B =
      Projectivization.mk ℝ (planarMinSingVec B) (planarMinSingVec_ne_zero B) :=
  (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖planarMinSingVec B‖⁻¹, rfl⟩

private lemma measurable_planarMinSingDir_matrix :
    Measurable (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      Projectivization.planarMinSingDir (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M)) := by
  let fCLM : Matrix (Fin 2) (Fin 2) ℝ → (E2 →L[ℝ] E2) :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
  have hfCLM : Continuous fCLM := Matrix.continuous_toEuclideanCLM
  have heval0 : Continuous (fun M ↦ fCLM M e2Basis0) :=
    isBoundedBilinearMap_apply.continuous.comp (hfCLM.prodMk continuous_const)
  have heval1 : Continuous (fun M ↦ fCLM M e2Basis1) :=
    isBoundedBilinearMap_apply.continuous.comp (hfCLM.prodMk continuous_const)
  have ha : Continuous (fun M ↦ gramA (fCLM M)) := heval0.norm.pow 2
  have hb : Continuous (fun M ↦ gramB (fCLM M)) := continuous_inner.comp (heval0.prodMk heval1)
  have hc : Continuous (fun M ↦ gramC (fCLM M)) := heval1.norm.pow 2
  have hdisc : Continuous (fun M ↦ gramDisc (fCLM M)) :=
    Real.continuous_sqrt.comp (((ha.sub hc).pow 2).add (continuous_const.mul (hb.pow 2)))
  have hm0 : MeasurableSet {M : Matrix (Fin 2) (Fin 2) ℝ | gramDisc (fCLM M) = 0} :=
    (isClosed_eq hdisc continuous_const).measurableSet
  have hmca : MeasurableSet {M : Matrix (Fin 2) (Fin 2) ℝ | gramC (fCLM M) ≤ gramA (fCLM M)} :=
    (isClosed_le hc ha).measurableSet
  have hv1 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      (WithLp.toLp 2 ![-2 * gramB (fCLM M),
        gramA (fCLM M) - gramC (fCLM M) + gramDisc (fCLM M)] : E2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.mul hb
      · exact (ha.sub hc).add hdisc)
  have hv2 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦
      (WithLp.toLp 2 ![gramC (fCLM M) - gramA (fCLM M) + gramDisc (fCLM M),
        -2 * gramB (fCLM M)] : E2)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (hc.sub ha).add hdisc
      · exact continuous_const.mul hb)
  have hvec : Measurable (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ planarMinSingVec (fCLM M)) :=
    Measurable.piecewise hm0 measurable_const
      (Measurable.piecewise hmca hv1.measurable hv2.measurable)
  have heq : (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ Projectivization.planarMinSingDir (fCLM M)) =
      fun M ↦ Projectivization.mk' ℝ ⟨planarMinSingVec (fCLM M),
        planarMinSingVec_ne_zero (fCLM M)⟩ :=
    funext fun M ↦ planarMinSingDir_eq_mk_singVec (fCLM M)
  rw [heq]
  exact Projectivization.continuous_mk'.measurable.comp hvec.subtype_mk

private lemma continuous_toMatrix_e2 :
    Continuous (fun B : E2 →L[ℝ] E2 ↦ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm B) := by
  have heval : ∀ (B : E2 →L[ℝ] E2) (i j : Fin 2),
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm B) i j =
        (B (EuclideanSpace.single j 1)) i := by
    intro B i j
    set M := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm B
    have hB : B = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M :=
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).apply_symm_apply B).symm
    rw [hB, Matrix.toEuclideanCLM_apply_apply]
    simp [EuclideanSpace.single, PiLp.single_apply]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [heval _ i j]
  exact (PiLp.continuous_apply 2 _ i).comp
    (isBoundedBilinearMap_apply.continuous.comp (continuous_id.prodMk continuous_const))

/-- Composing `Projectivization.planarMinSingDir` with an `AEStronglyMeasurable` family of planar
endomorphisms produces an `AEMeasurable` map into `ℙ ℝ (EuclideanSpace ℝ (Fin 2))`. -/
theorem Projectivization.aemeasurable_planarMinSingDir {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun ω ↦ Projectivization.planarMinSingDir (f ω)) μ := by
  have hM : AEMeasurable
      (fun ω ↦ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm (f ω)) μ :=
    (continuous_toMatrix_e2.comp_aestronglyMeasurable hf).aemeasurable
  refine (measurable_planarMinSingDir_matrix.comp_aemeasurable hM).congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).apply_symm_apply]

private lemma norm_sq_clm_vec (B : E2 →L[ℝ] E2) (v : E2) :
    ‖B v‖ ^ 2 = gramA B * v 0 ^ 2 + 2 * gramB B * v 0 * v 1 + gramC B * v 1 ^ 2 := by
  rw [clm_apply_eq_basis B v, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
    conj_trivial, gramA, gramB, gramC]
  ring

private lemma inner_clm_vec (B : E2 →L[ℝ] E2) (u v : E2) :
    ⟪B u, B v⟫_ℝ =
      gramA B * u 0 * v 0 + gramB B * (u 0 * v 1 + u 1 * v 0) + gramC B * u 1 * v 1 := by
  rw [clm_apply_eq_basis B u, clm_apply_eq_basis B v, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, conj_trivial,
    conj_trivial, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (B e2Basis0) (B e2Basis1), gramA, gramB, gramC]
  ring

private lemma planarMinSingVec_eigen (B : E2 →L[ℝ] E2) :
    let v := planarMinSingVec B
    ‖B v‖ ^ 2 = ((gramA B + gramC B - gramDisc B) / 2) * ‖v‖ ^ 2 ∧
      ‖B (Projectivization.e2Rot90 v)‖ ^ 2 = ((gramA B + gramC B + gramDisc B) / 2) * ‖v‖ ^ 2 ∧
      ⟪B v, B (Projectivization.e2Rot90 v)⟫_ℝ = 0 := by
  intro v
  have hdsq := gramDisc_sq B
  dsimp only [v]
  unfold planarMinSingVec
  split_ifs with h0 hca
  · rw [h0] at hdsq ⊢
    have hac : gramA B = gramC B := by nlinarith [sq_nonneg (gramB B)]
    have hb0 : gramB B = 0 := by nlinarith [sq_nonneg (gramA B - gramC B)]
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_sq_clm_vec, e2_norm_sq, hac, hb0]; simp [e2Basis0]
    · rw [norm_sq_clm_vec, e2_norm_sq, hac, hb0]; simp [e2Basis0, Projectivization.e2Rot90]
    · rw [inner_clm_vec, hac, hb0]; simp [e2Basis0, Projectivization.e2Rot90]
  · refine ⟨?_, ?_, ?_⟩
    · rw [norm_sq_clm_vec, e2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((gramA B - gramC B + gramDisc B) / 2) * hdsq
    · rw [norm_sq_clm_vec, e2_norm_sq]
      simp only [Projectivization.e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -((gramA B - gramC B + gramDisc B) / 2) * hdsq
    · rw [inner_clm_vec]
      simp only [Projectivization.e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -gramB B * hdsq
  · refine ⟨?_, ?_, ?_⟩
    · rw [norm_sq_clm_vec, e2_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((gramC B - gramA B + gramDisc B) / 2) * hdsq
    · rw [norm_sq_clm_vec, e2_norm_sq]
      simp only [Projectivization.e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -((gramC B - gramA B + gramDisc B) / 2) * hdsq
    · rw [inner_clm_vec]
      simp only [Projectivization.e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination gramB B * hdsq

private lemma e2_norm_sq_expand {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    ‖x‖ ^ 2 = ⟪x, u⟫_ℝ ^ 2 + ⟪x, Projectivization.e2Rot90 u⟫_ℝ ^ 2 := by
  have hx := e2_orthonormal_expand hu x
  conv_lhs => rw [hx]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, Projectivization.norm_e2Rot90 u, hu, inner_smul_left, inner_smul_right,
    conj_trivial, Projectivization.inner_self_e2Rot90 u]
  ring

private lemma planar_pythagorean_svd (B : E2 →L[ℝ] E2) :
    let u := Projectivization.planarMinUnitVec B
    let lamMin := (gramA B + gramC B - gramDisc B) / 2
    let lamMax := (gramA B + gramC B + gramDisc B) / 2
    0 ≤ lamMin ∧ lamMin ≤ lamMax ∧ lamMax = ‖B‖ ^ 2 ∧
      lamMin * lamMax = LinearMap.det (B : E2 →ₗ[ℝ] E2) ^ 2 ∧
      ∀ x : E2, ‖B x‖ ^ 2 =
        lamMin * ⟪x, u⟫_ℝ ^ 2 + lamMax * ⟪x, Projectivization.e2Rot90 u⟫_ℝ ^ 2 := by
  intro u lamMin lamMax
  obtain ⟨hmin_v, hmax_v, horth_v⟩ := planarMinSingVec_eigen B
  set v := planarMinSingVec B
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (planarMinSingVec_ne_zero B)
  have hv2_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
  have hprod : lamMin * lamMax = LinearMap.det (B : E2 →ₗ[ℝ] E2) ^ 2 := by
    dsimp only [lamMin, lamMax]; linear_combination -((1 : ℝ) / 4) * gramDisc_sq B + gram_det_sq B
  have hle : lamMin ≤ lamMax := by
    have hnn : 0 ≤ gramDisc B := Real.sqrt_nonneg _; dsimp only [lamMin, lamMax]; linarith
  have hmin_nn : 0 ≤ lamMin := by
    have hnn : 0 ≤ ‖B v‖ ^ 2 := sq_nonneg _; rw [hmin_v] at hnn
    exact nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos hv_pos)
  have hmax_nn : 0 ≤ lamMax := hmin_nn.trans hle
  have hu_eq : u = ‖v‖⁻¹ • v := rfl
  have hBu : ‖B u‖ ^ 2 = lamMin := by
    rw [hu_eq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), mul_pow,
      inv_pow, hmin_v]
    change (‖v‖ ^ 2)⁻¹ * (lamMin * ‖v‖ ^ 2) = lamMin; field_simp [hv2_ne]
  have hBRu_eq : Projectivization.e2Rot90 u = ‖v‖⁻¹ • Projectivization.e2Rot90 v := by
    ext i; fin_cases i <;> simp [hu_eq, Projectivization.e2Rot90, mul_neg]
  have hBRu : ‖B (Projectivization.e2Rot90 u)‖ ^ 2 = lamMax := by
    rw [hBRu_eq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), mul_pow,
      inv_pow, hmax_v]
    change (‖v‖ ^ 2)⁻¹ * (lamMax * ‖v‖ ^ 2) = lamMax; field_simp [hv2_ne]
  have horth_u : ⟪B u, B (Projectivization.e2Rot90 u)⟫_ℝ = 0 := by
    rw [hBRu_eq, hu_eq, map_smul, map_smul, inner_smul_left, inner_smul_right, conj_trivial,
      horth_v, mul_zero, mul_zero]
  have hpyth : ∀ x : E2, ‖B x‖ ^ 2 =
      lamMin * ⟪x, u⟫_ℝ ^ 2 + lamMax * ⟪x, Projectivization.e2Rot90 u⟫_ℝ ^ 2 := fun x ↦ by
    have hx := e2_orthonormal_expand (Projectivization.norm_planarMinUnitVec B) x
    conv_lhs => rw [hx, map_add, map_smul, map_smul]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, hBu, hBRu, inner_smul_left, inner_smul_right, conj_trivial,
      horth_u]
    ring
  have hnorm_sq : lamMax = ‖B‖ ^ 2 := by
    have hop_le : ‖B‖ ≤ Real.sqrt lamMax := by
      refine ContinuousLinearMap.opNorm_le_bound B (Real.sqrt_nonneg _) fun x ↦ ?_
      have hbx : ‖B x‖ ^ 2 ≤ (Real.sqrt lamMax * ‖x‖) ^ 2 := by
        rw [hpyth x, mul_pow, Real.sq_sqrt hmax_nn,
          e2_norm_sq_expand (Projectivization.norm_planarMinUnitVec B) x]
        nlinarith [sq_nonneg ⟪x, u⟫_ℝ]
      have h := Real.sqrt_le_sqrt hbx
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h
    have hop_ge : Real.sqrt lamMax ≤ ‖B‖ := by
      have h1 := B.le_opNorm (Projectivization.e2Rot90 u)
      rw [Projectivization.norm_e2Rot90, Projectivization.norm_planarMinUnitVec, mul_one] at h1
      exact (by rw [← hBRu, Real.sqrt_sq (norm_nonneg _)] : Real.sqrt lamMax = _).trans_le h1
    rw [le_antisymm hop_le hop_ge, Real.sq_sqrt hmax_nn]
  exact ⟨hmin_nn, hle, hnorm_sq, hprod, hpyth⟩

/-- **Exact two-dimensional Euclidean inverse operator norm identity.** For every continuous linear
automorphism `L` of `EuclideanSpace ℝ (Fin 2)`,
`‖(L.symm : _ →L[ℝ] _)‖ = ‖(L : _ →L[ℝ] _)‖ / |LinearMap.det (L : _ →ₗ[ℝ] _)|`. -/
theorem ContinuousLinearEquiv.norm_symm_euclidean_fin_two
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    ‖(L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ =
      ‖(L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ /
        |LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| := by
  set B : E2 →L[ℝ] E2 := (L : E2 →L[ℝ] E2)
  obtain ⟨-, -, hmax_eq, hprod, hpyth⟩ := planar_pythagorean_svd B
  set u := Projectivization.planarMinUnitVec B
  set lamMin := (gramA B + gramC B - gramDisc B) / 2
  have hB_pos : 0 < ‖B‖ := L.norm_pos
  have hadet_pos : 0 < |LinearMap.det (L : E2 →ₗ[ℝ] E2)| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  have hmin_eq : lamMin = (|LinearMap.det (L : E2 →ₗ[ℝ] E2)| / ‖B‖) ^ 2 := by
    rw [div_pow, sq_abs, eq_div_iff (pow_ne_zero 2 hB_pos.ne'), ← hmax_eq]; exact hprod
  have hsmin_pos : 0 < |LinearMap.det (L : E2 →ₗ[ℝ] E2)| / ‖B‖ := div_pos hadet_pos hB_pos
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound (L.symm : E2 →L[ℝ] E2) (by positivity) fun y ↦ ?_
    set x := L.symm y
    have hlow : lamMin * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      have hle : lamMin ≤ ‖B‖ ^ 2 := hmax_eq ▸ (planar_pythagorean_svd B).2.1
      rw [← L.apply_symm_apply y, show L x = B x from rfl, hpyth x,
        e2_norm_sq_expand (Projectivization.norm_planarMinUnitVec B) x]
      nlinarith [sq_nonneg ⟪x, Projectivization.e2Rot90 u⟫_ℝ]
    rw [hmin_eq] at hlow
    have hsqrt := Real.sqrt_le_sqrt hlow
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsmin_pos.le, Real.sqrt_sq (norm_nonneg x),
      Real.sqrt_sq (norm_nonneg y)] at hsqrt
    exact (le_div_iff₀' hsmin_pos).mpr hsqrt |>.trans_eq
      (div_div_eq_mul_div _ _ _ |>.trans (by ring))
  · set y := B u
    have hy_norm : ‖y‖ = |LinearMap.det (L : E2 →ₗ[ℝ] E2)| / ‖B‖ := by
      have hsq : ‖y‖ ^ 2 = (|LinearMap.det (L : E2 →ₗ[ℝ] E2)| / ‖B‖) ^ 2 := by
        rw [hpyth u, real_inner_self_eq_norm_sq, Projectivization.norm_planarMinUnitVec B,
          Projectivization.inner_self_e2Rot90 u, hmin_eq]; ring
      have h := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hsmin_pos.le] at h
    have hle := (L.symm : E2 →L[ℝ] E2).le_opNorm y
    rw [show (L.symm : E2 →L[ℝ] E2) y = u from L.symm_apply_apply u,
      Projectivization.norm_planarMinUnitVec B, hy_norm] at hle
    rw [div_le_iff₀ hadet_pos]
    have hmul := mul_le_mul_of_nonneg_right hle hB_pos.le
    rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hB_pos.ne'] at hmul

/-- Logarithmic determinant identity `log |det L| = log ‖L‖ - log ‖L⁻¹‖` for every continuous
linear automorphism `L` of `EuclideanSpace ℝ (Fin 2)`. -/
theorem ContinuousLinearEquiv.log_abs_det_euclidean_fin_two
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Real.log |LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| =
      Real.log ‖(L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ -
        Real.log ‖(L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ := by
  have hB : 0 < ‖(L : E2 →L[ℝ] E2)‖ := L.norm_pos
  have hd : 0 < |LinearMap.det (L : E2 →ₗ[ℝ] E2)| :=
    abs_pos.mpr L.toLinearEquiv.isUnit_det'.ne_zero
  rw [L.norm_symm_euclidean_fin_two, Real.log_div hB.ne' hd.ne']
  ring

/-- **Planar singular-value Pythagorean decomposition.** For every continuous linear automorphism
`L` of `EuclideanSpace ℝ (Fin 2)`, the canonical minimum singular unit vector
`u := Projectivization.planarMinUnitVec (L : _ →L[ℝ] _)` satisfies `‖u‖ = 1`,
`‖L u‖ = ‖L.symm‖⁻¹`, and the orthogonal expansion
`‖L x‖² = ‖L.symm‖⁻² ⟪x, u⟫² + ‖L‖² ⟪x, e2Rot90 u⟫²` for all `x`. -/
theorem ContinuousLinearEquiv.planar_svd
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    let u := Projectivization.planarMinUnitVec
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    ‖u‖ = 1 ∧
      ‖L u‖ = ‖(L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖⁻¹ ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖L x‖ ^ 2 =
        ‖(L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖⁻¹ ^ 2 * ⟪x, u⟫_ℝ ^ 2 +
          ‖(L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ^ 2 *
            ⟪x, Projectivization.e2Rot90 u⟫_ℝ ^ 2 := by
  intro u
  set B : E2 →L[ℝ] E2 := (L : E2 →L[ℝ] E2)
  obtain ⟨-, -, hmax_eq, hprod, hpyth⟩ := planar_pythagorean_svd B
  have hB_pos : 0 < ‖B‖ := L.norm_pos
  have hinv_eq : ‖(L.symm : E2 →L[ℝ] E2)‖⁻¹ = |LinearMap.det (L : E2 →ₗ[ℝ] E2)| / ‖B‖ := by
    rw [L.norm_symm_euclidean_fin_two, inv_div]
  have hmin_eq : (gramA B + gramC B - gramDisc B) / 2 = ‖(L.symm : E2 →L[ℝ] E2)‖⁻¹ ^ 2 := by
    rw [hinv_eq, div_pow, sq_abs, eq_div_iff (pow_ne_zero 2 hB_pos.ne'), ← hmax_eq]
    exact hprod
  have hLu_sq : ‖L u‖ ^ 2 = ‖(L.symm : E2 →L[ℝ] E2)‖⁻¹ ^ 2 := by
    have h := hpyth u
    rw [real_inner_self_eq_norm_sq, Projectivization.norm_planarMinUnitVec B,
      Projectivization.inner_self_e2Rot90 u, hmin_eq] at h
    simpa [B] using h
  have hLu : ‖L u‖ = ‖(L.symm : E2 →L[ℝ] E2)‖⁻¹ := by
    have h := congrArg Real.sqrt hLu_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _))] at h
  refine ⟨Projectivization.norm_planarMinUnitVec B, hLu, fun x ↦ ?_⟩
  have h := hpyth x
  rwa [hmin_eq, hmax_eq] at h

namespace Projectivization

/-- Planar Veronese embedding `[v] ↦ ((v₀² - v₁²) / ‖v‖², (2 v₀ v₁) / ‖v‖²)` of
`ℙ ℝ (EuclideanSpace ℝ (Fin 2))` onto the unit circle in `ℝ × ℝ`. -/
@[expose] noncomputable def planarVeronese (p : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) : ℝ × ℝ :=
  Projectivization.lift
    (fun v : {w : EuclideanSpace ℝ (Fin 2) // w ≠ 0} ↦
      ((v.val 0 ^ 2 - v.val 1 ^ 2) / ‖v.val‖ ^ 2, (2 * v.val 0 * v.val 1) / ‖v.val‖ ^ 2))
    (fun a b t hab ↦ by
      have ht : t ≠ 0 := fun h0 ↦ a.property (by simp [hab, h0])
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      rw [hab, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ext <;> dsimp only
      · rw [show (t * b.val 0) ^ 2 - (t * b.val 1) ^ 2 =
          t ^ 2 * (b.val 0 ^ 2 - b.val 1 ^ 2) by ring,
          mul_div_mul_left _ _ ht2]
      · rw [show 2 * (t * b.val 0) * (t * b.val 1) = t ^ 2 * (2 * b.val 0 * b.val 1) by ring,
          mul_div_mul_left _ _ ht2]) p

/-- Evaluation of `planarVeronese` on a nonzero representative `mk ℝ v hv`. -/
@[simp, grind =]
theorem planarVeronese_mk {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    planarVeronese (mk ℝ v hv) =
      ((v 0 ^ 2 - v 1 ^ 2) / ‖v‖ ^ 2, (2 * v 0 * v 1) / ‖v‖ ^ 2) := rfl

/-- Evaluation of `planarVeronese` on a unit representative `u`. -/
theorem veronese_mk_unit {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hne : u ≠ 0) :
    planarVeronese (mk ℝ u hne) = (u 0 ^ 2 - u 1 ^ 2, 2 * u 0 * u 1) := by
  rw [planarVeronese_mk, hu, one_pow, div_one, div_one]

/-- Squared Euclidean distance between Veronese images of unit vectors equals
`4 ⟪u, e2Rot90 w⟫²`. -/
theorem veronese_sq_dist_unit {u w : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    ((planarVeronese (mk ℝ u hu0)).1 - (planarVeronese (mk ℝ w hw0)).1) ^ 2 +
      ((planarVeronese (mk ℝ u hu0)).2 - (planarVeronese (mk ℝ w hw0)).2) ^ 2 =
      4 * ⟪u, e2Rot90 w⟫_ℝ ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← e2_norm_sq, hu, one_pow]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← e2_norm_sq, hw, one_pow]
  rw [veronese_mk_unit hu hu0, veronese_mk_unit hw hw0, e2_inner_eq]
  simp only [e2Rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (u 0 ^ 2 + u 1 ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) * (hu2.trans hw2.symm)

/-- Continuity of the planar Veronese embedding `Projectivization.planarVeronese`. -/
theorem continuous_planarVeronese : Continuous planarVeronese := by
  rw [isQuotientMap_mk'.continuous_iff]
  have hc0 : Continuous (fun v : {w : E2 // w ≠ 0} ↦ v.val 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
  have hc1 : Continuous (fun v : {w : E2 // w ≠ 0} ↦ v.val 1) :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
  have hden : Continuous (fun v : {w : E2 // w ≠ 0} ↦ ‖v.val‖ ^ 2) :=
    continuous_subtypeVal.norm.pow 2
  have hne : ∀ v : {w : E2 // w ≠ 0}, ‖v.val‖ ^ 2 ≠ 0 :=
    fun v ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr v.property)
  exact (((hc0.pow 2).sub (hc1.pow 2)).div hden hne).prodMk
    (((continuous_const.mul hc0).mul hc1).div hden hne)

/-- Borel-measurable left inverse `ℝ × ℝ → ℙ ℝ (EuclideanSpace ℝ (Fin 2))` of
`Projectivization.planarVeronese`. -/
noncomputable def veroneseRetract (q : ℝ × ℝ) : ℙ ℝ (EuclideanSpace ℝ (Fin 2)) :=
  if h : (WithLp.toLp 2 ![1 + q.1, q.2] : EuclideanSpace ℝ (Fin 2)) = 0 then
    mk ℝ e2Basis1 e2Basis1_ne_zero
  else
    mk ℝ (WithLp.toLp 2 ![1 + q.1, q.2]) h

/-- Borel measurability of `Projectivization.veroneseRetract`. -/
theorem measurable_veroneseRetract : Measurable veroneseRetract := by
  let g : ℝ × ℝ → E2 := fun q ↦ WithLp.toLp 2 ![1 + q.1, q.2]
  have hg : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.add continuous_fst
    · exact continuous_snd
  let g' : ℝ × ℝ → E2 := fun q ↦ if g q = 0 then e2Basis1 else g q
  have hg'_ne : ∀ q, g' q ≠ 0 := fun q ↦ by
    dsimp only [g']; split_ifs with h <;> [exact e2Basis1_ne_zero; exact h]
  have hg'_meas : Measurable g' :=
    Measurable.piecewise (isClosed_eq hg continuous_const).measurableSet
      measurable_const hg.measurable
  have heq : veroneseRetract = fun q ↦ mk' ℝ ⟨g' q, hg'_ne q⟩ := by
    ext q; dsimp only [veroneseRetract, g', g]; split_ifs <;> rfl
  rw [heq]
  exact continuous_mk'.measurable.comp hg'_meas.subtype_mk

/-- `veroneseRetract` is a left inverse to `planarVeronese`. -/
@[simp, grind =]
theorem veroneseRetract_veronese (p : ℙ ℝ (EuclideanSpace ℝ (Fin 2))) :
    veroneseRetract (planarVeronese p) = p := by
  obtain ⟨u, hu_ne, hu, rfl⟩ := exists_norm_eq_one_mk_eq p
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← e2_norm_sq, hu, one_pow]
  rw [veronese_mk_unit hu hu_ne]
  unfold veroneseRetract
  split_ifs with h0
  · have h0_coord := congrArg (fun x : E2 ↦ x 0) h0
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at h0_coord
    have hu0 : u 0 = 0 := by nlinarith
    have hu1 : u 1 ≠ 0 := fun h1 ↦ by rw [hu0, h1] at hu2; norm_num at hu2
    have hsmul : u = u 1 • e2Basis1 := by ext i; fin_cases i <;> simp [e2Basis1, hu0]
    let c : ℝ := (u 1)⁻¹
    refine (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨c, ?_⟩
    rw [hsmul]; exact inv_smul_smul₀ hu1 e2Basis1
  · have hu0 : u 0 ≠ 0 := by
      intro hz; apply h0; ext i; fin_cases i
      · change 1 + (u 0 ^ 2 - u 1 ^ 2) = 0; rw [hz] at hu2 ⊢; linarith
      · change 2 * u 0 * u 1 = 0; rw [hz]; ring
    have hsmul :
        (WithLp.toLp 2 ![1 + (u 0 ^ 2 - u 1 ^ 2), 2 * u 0 * u 1] : E2) = (2 * u 0) • u := by
      ext i; fin_cases i
      · change 1 + (u 0 ^ 2 - u 1 ^ 2) = (2 * u 0) * u 0; linarith
      · change 2 * u 0 * u 1 = (2 * u 0) * u 1; ring
    exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨2 * u 0, by simpa using hsmul.symm⟩

/-- The planar Veronese map `Projectivization.planarVeronese` is a closed topological embedding of
`ℙ ℝ (EuclideanSpace ℝ (Fin 2))` into `ℝ × ℝ`. -/
theorem isClosedEmbedding_planarVeronese : Topology.IsClosedEmbedding planarVeronese :=
  continuous_planarVeronese.isClosedEmbedding
    (Function.LeftInverse.injective veroneseRetract_veronese)

end Projectivization

end PlanarEuclideanSVD

section NormEquivalenceTransfer

private lemma tendsto_log_norm_div_of_cle {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : V ≃L[ℝ] W) {u : ℕ → V} (hu : ∀ n, u n ≠ 0) {L : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ Real.log ‖u n‖ / (n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ Real.log ‖Φ (u n)‖ / (n : ℝ)) atTop (𝓝 L) := by
  have : Nontrivial V := ⟨⟨u 0, 0, hu 0⟩⟩
  have : Nontrivial W := ⟨⟨Φ (u 0), 0, Φ.map_ne_zero_iff.mpr (hu 0)⟩⟩
  have hΦ_pos : 0 < ‖(Φ : V →L[ℝ] W)‖ := Φ.norm_pos
  have hΦs_pos : 0 < ‖(Φ.symm : W →L[ℝ] V)‖ := Φ.symm.norm_pos
  have hlo : Tendsto (fun n : ℕ ↦ Real.log ‖u n‖ / (n : ℝ) -
      Real.log ‖(Φ.symm : W →L[ℝ] V)‖ / (n : ℝ)) atTop (𝓝 (L - 0)) :=
    hlim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hhi : Tendsto (fun n : ℕ ↦ Real.log ‖u n‖ / (n : ℝ) +
      Real.log ‖(Φ : V →L[ℝ] W)‖ / (n : ℝ)) atTop (𝓝 (L + 0)) :=
    hlim.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
  · have hx_pos : 0 < ‖u n‖ := norm_pos_iff.mpr (hu n)
    have hΦx_pos : 0 < ‖Φ (u n)‖ := norm_pos_iff.mpr (Φ.map_ne_zero_iff.mpr (hu n))
    have hlog := Real.log_le_log hx_pos
      (by simpa using (Φ.symm : W →L[ℝ] V).le_opNorm (Φ (u n)) : ‖u n‖ ≤ _)
    rw [Real.log_mul hΦs_pos.ne' hΦx_pos.ne'] at hlog; rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · have hx_pos : 0 < ‖u n‖ := norm_pos_iff.mpr (hu n)
    have hΦx_pos : 0 < ‖Φ (u n)‖ := norm_pos_iff.mpr (Φ.map_ne_zero_iff.mpr (hu n))
    have hlog := Real.log_le_log hΦx_pos ((Φ : V →L[ℝ] W).le_opNorm (u n))
    rw [Real.log_mul hΦ_pos.ne' hx_pos.ne'] at hlog; rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

/-- **Vector log-norm limit invariance under continuous linear equivalence.** -/
theorem ContinuousLinearEquiv.tendsto_log_norm_div_iff {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : V ≃L[ℝ] W) {u : ℕ → V} (hu : ∀ n, u n ≠ 0) {L : ℝ} :
    Tendsto (fun n : ℕ ↦ Real.log ‖Φ (u n)‖ / (n : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ Real.log ‖u n‖ / (n : ℝ)) atTop (𝓝 L) := by
  refine ⟨fun h ↦ ?_, tendsto_log_norm_div_of_cle Φ hu⟩
  simpa using tendsto_log_norm_div_of_cle Φ.symm (fun n ↦ Φ.map_ne_zero_iff.mpr (hu n)) h

/-- **Operator log-norm limit invariance under conjugation by a continuous linear equivalence.** -/
theorem ContinuousLinearEquiv.tendsto_log_opNorm_conj_div_iff {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Φ : V ≃L[ℝ] W) {B : ℕ → V →L[ℝ] V} (hB : ∀ n, B n ≠ 0) {L : ℝ} :
    Tendsto (fun n : ℕ ↦
        Real.log ‖(Φ : V →L[ℝ] W).comp ((B n).comp (Φ.symm : W →L[ℝ] V))‖ / (n : ℝ))
      atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ Real.log ‖B n‖ / (n : ℝ)) atTop (𝓝 L) := by
  let conj : (V →L[ℝ] V) ≃L[ℝ] (W →L[ℝ] W) := Φ.arrowCongr Φ
  have hconj : ∀ n, conj (B n) = (Φ : V →L[ℝ] W).comp ((B n).comp (Φ.symm : W →L[ℝ] V)) :=
    fun _ ↦ rfl
  simpa only [hconj] using conj.tendsto_log_norm_div_iff hB

namespace MeasureTheory

/-- Maximum coordinate norm `‖x.ofLp‖` on `Fin 2 → ℝ` is bounded above by the Euclidean norm `‖x‖`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_ofLp_le_euclidean_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x.ofLp‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  have hsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := (Dynamics.norm_sq_vec2 x).symm
  intro i; fin_cases i
  · dsimp only; rw [Real.norm_eq_abs]
    have h0 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 1)]
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h0
  · dsimp only; rw [Real.norm_eq_abs]
    have h1 : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 0)]
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h1

/-- Euclidean norm `‖x‖` on `EuclideanSpace ℝ (Fin 2)` is bounded above by `√2 * ‖x.ofLp‖`. -/
theorem norm_euclidean_fin_two_le_sqrt_two_mul_ofLp (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ≤ Real.sqrt 2 * ‖x.ofLp‖ := by
  have h0 : |x 0| ≤ ‖x.ofLp‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp 0
  have h1 : |x 1| ≤ ‖x.ofLp‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.ofLp 1
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x.ofLp‖) ^ 2 := by
    rw [Dynamics.norm_sq_vec2 x, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h0sq : x 0 ^ 2 ≤ ‖x.ofLp‖ ^ 2 := sq_abs (x 0) ▸ pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : x 1 ^ 2 ≤ ‖x.ofLp‖ ^ 2 := sq_abs (x 1) ▸ pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))] at h

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ)` between planar
Euclidean space and `(Fin 2 → ℝ)` equipped with the supremum norm. -/
@[expose] noncomputable def euclideanFinTwoEquivPi :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv

/-- Definitional action of `euclideanFinTwoEquivPi`. -/
@[simp, grind =]
theorem euclideanFinTwoEquivPi_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoEquivPi x = x.ofLp := rfl

/-- Definitional inverse action of `euclideanFinTwoEquivPi`. -/
@[simp, grind =]
theorem euclideanFinTwoEquivPi_symm_apply (y : Fin 2 → ℝ) :
    euclideanFinTwoEquivPi.symm y = WithLp.toLp 2 y := rfl

/-- **Max-norm vector log-growth transfer on `ℝ²`.** For any sequence
`u : ℕ → EuclideanSpace ℝ (Fin 2)` of nonzero vectors, logarithmic growth in the supremum norm
`‖(u n).ofLp‖` on `Fin 2 → ℝ` coincides with logarithmic growth in the Euclidean norm `‖u n‖`. -/
theorem tendsto_log_norm_ofLp_div_iff {u : ℕ → EuclideanSpace ℝ (Fin 2)} (hu : ∀ n, u n ≠ 0)
    {L : ℝ} :
    Tendsto (fun n : ℕ ↦ Real.log ‖(u n).ofLp‖ / (n : ℝ)) atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ Real.log ‖u n‖ / (n : ℝ)) atTop (𝓝 L) :=
  euclideanFinTwoEquivPi.tendsto_log_norm_div_iff hu

/-- **Max-norm operator log-growth transfer on `ℝ²`.** Conjugating a sequence of nonzero operators
on `EuclideanSpace ℝ (Fin 2)` to `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` preserves the asymptotic
logarithmic operator-norm growth rate. -/
theorem tendsto_log_opNorm_pi_fin_two_div_iff
    {B : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hB : ∀ n, B n ≠ 0)
    {L : ℝ} :
    Tendsto (fun n : ℕ ↦
        Real.log ‖(euclideanFinTwoEquivPi : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)).comp
          ((B n).comp
            (euclideanFinTwoEquivPi.symm : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)))‖ /
          (n : ℝ))
      atTop (𝓝 L) ↔
      Tendsto (fun n : ℕ ↦ Real.log ‖B n‖ / (n : ℝ)) atTop (𝓝 L) :=
  euclideanFinTwoEquivPi.tendsto_log_opNorm_conj_div_iff hB

end MeasureTheory

end NormEquivalenceTransfer

/-! ### 3. Extremal planar Lyapunov exponents and time-reversal symmetry -/

namespace MeasureTheory

section PlanarLyapunovSymmetry

private lemma symm_eq_toEuclideanCLM_inv (L : E2 ≃L[ℝ] E2) :
    (L.symm : E2 →L[ℝ] E2) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm (L : E2 →L[ℝ] E2))⁻¹) := by
  let g := Matrix.GeneralLinearGroup.ofEuclideanCLE L
  have hg_coe : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm (L : E2 →L[ℝ] E2) :=
    Matrix.GeneralLinearGroup.coe_ofEuclideanCLE L
  have hCLE : (g : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanCLE g.det_ne_zero = L :=
    Matrix.GeneralLinearGroup.toEuclideanCLE_ofEuclideanCLE L
  ext x
  conv_lhs => rw [← hCLE]
  rw [ContinuousLinearEquiv.coe_coe, Matrix.toEuclideanCLE_symm_apply, hg_coe,
    Matrix.toEuclideanCLM_apply]

/-- Pointwise inversion of an `AEStronglyMeasurable` family of planar continuous linear
automorphisms preserves `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_symm_euclidean_fin_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA : AEStronglyMeasurable
      (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ) :
    AEStronglyMeasurable
      (fun ω ↦ ((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ := by
  have hM : AEStronglyMeasurable
      (fun ω ↦ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm (A ω : E2 →L[ℝ] E2)) μ :=
    continuous_toMatrix_e2.comp_aestronglyMeasurable hA
  have hMinv : AEStronglyMeasurable
      (fun ω ↦ ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).symm (A ω : E2 →L[ℝ] E2))⁻¹) μ :=
    (TauCeti.measurable_matrix_inv.comp_aemeasurable hM.aemeasurable).aestronglyMeasurable
  exact (Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable hMinv).congr
    (Eventually.of_forall fun ω ↦ (symm_eq_toEuclideanCLM_inv (A ω)).symm)

/-- Time-reversed continuous linear automorphism cocycle generator
`invCocycle T A ω := (A (T.symm ω)).symm` associated with a measurable equivalence `T : Ω ≃ᵐ Ω`. -/
@[expose] def invCocycle {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) : V ≃L[ℝ] V :=
  (A (T.symm ω)).symm

/-- Definitional expansion of `invCocycle`. -/
theorem invCocycle_def {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (ω : Ω) :
    invCocycle T A ω = (A (T.symm ω)).symm := rfl

/-- Applying `invCocycle` twice along `T` and `T.symm` recovers `A` identically. -/
@[simp, grind =]
theorem invCocycle_invCocycle {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) :
    invCocycle T.symm (invCocycle T A) = A := by
  ext ω v
  simp [invCocycle]

/-- Iterating `(T.symm, invCocycle T A)` for `n` steps from `T^[n] ω` yields the inverse of the
forward `n`-step cocycle `(linearEquivCocycle T A n ω).symm`. -/
theorem linearEquivCocycle_invCocycle_iterate {Ω V : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V)
    (n : ℕ) (ω : Ω) :
    linearEquivCocycle T.symm (invCocycle T A) n ((T : Ω → Ω)^[n] ω) =
      (linearEquivCocycle T A n ω).symm := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    have hiter : ((T.symm : Ω → Ω)^[n]) (((T : Ω → Ω)^[n + 1]) ω) = T ω := by
      rw [Function.iterate_succ_apply]
      exact Function.LeftInverse.iterate T.symm_apply_apply n (T ω)
    rw [linearEquivCocycle_succ, Function.iterate_succ_apply, ih (T ω),
      ← Function.iterate_succ_apply, hiter, invCocycle_def, T.symm_apply_apply,
      linearEquivCocycle_succ_right]
    rfl

/-- Top Lyapunov exponent `χ⁺(ω) := topLyapunovExponent T A μ ω` of a linear cocycle `(T, A)`. -/
@[expose] noncomputable def chiTop {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) : Ω → ℝ :=
  topLyapunovExponent T A μ

/-- Definitional expansion of `chiTop`. -/
theorem chiTop_def {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) :
    chiTop T A μ = topLyapunovExponent T A μ := rfl

/-- Pointwise `T`-invariance of `chiTop`. -/
@[simp]
theorem chiTop_comp_apply {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω → Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) :
    chiTop T A μ (T ω) = chiTop T A μ ω :=
  topLyapunovExponent_comp_apply T A μ ω

/-- Bottom Lyapunov exponent `χ⁻(ω) := -topLyapunovExponent T.symm (invCocycle T A) μ ω` of an
invertible linear cocycle `(T, A)`. -/
@[expose] noncomputable def chiBot {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) : ℝ :=
  -topLyapunovExponent T.symm (invCocycle T A) μ ω

/-- Definitional expansion of `chiBot`. -/
theorem chiBot_def {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) :
    chiBot T A μ ω = -topLyapunovExponent T.symm (invCocycle T A) μ ω := rfl

/-- Pointwise `T.symm`-invariance of `chiBot`. -/
@[simp]
theorem chiBot_comp_symm_apply {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) :
    chiBot T A μ (T.symm ω) = chiBot T A μ ω := by
  simp [chiBot, topLyapunovExponent_comp_apply]

/-- Pointwise `T`-invariance of `chiBot`. -/
@[simp]
theorem chiBot_comp_apply {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) :
    chiBot T A μ (T ω) = chiBot T A μ ω := by
  have h := chiBot_comp_symm_apply T A μ (T ω)
  rw [T.symm_apply_apply] at h
  exact h.symm

/-- **Exact pointwise time-reversal symmetry for `chiTop`.** -/
@[simp, grind =]
theorem chiTop_invCocycle {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) :
    chiTop T.symm (invCocycle T A) μ ω = -chiBot T A μ ω := by
  simp [chiTop, chiBot]

/-- **Exact pointwise time-reversal symmetry for `chiBot`.** -/
@[simp, grind =]
theorem chiBot_invCocycle {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) (ω : Ω) :
    chiBot T.symm (invCocycle T A) μ ω = -chiTop T A μ ω := by
  simp [chiBot, chiTop, invCocycle_invCocycle]

/-- **Almost-everywhere time-reversal symmetry for `chiTop`.** -/
theorem chiTop_invCocycle_ae {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) :
    chiTop T.symm (invCocycle T A) μ =ᵐ[μ] fun ω ↦ -chiBot T A μ ω :=
  Eventually.of_forall (chiTop_invCocycle T A μ)

/-- **Almost-everywhere time-reversal symmetry for `chiBot`.** -/
theorem chiBot_invCocycle_ae {Ω V : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (T : Ω ≃ᵐ Ω) (A : Ω → V ≃L[ℝ] V) (μ : Measure Ω) :
    chiBot T.symm (invCocycle T A) μ =ᵐ[μ] fun ω ↦ -chiTop T A μ ω :=
  Eventually.of_forall (chiBot_invCocycle T A μ)

private lemma integral_comp_iterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ) (f : Ω → ℝ) (n : ℕ) :
    ∫ ω, f ((T : Ω → Ω)^[n] ω) ∂μ = ∫ ω, f ω ∂μ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp_rw [Function.iterate_succ_apply]
    exact (hT.integral_comp' (fun x ↦ f ((T : Ω → Ω)^[n] x))).trans ih

section PlanarMeasurePreserving

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω ≃ᵐ Ω} {A : Ω → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hT : MeasurePreserving T μ μ)
  (hA : AEStronglyMeasurable
    (fun ω ↦ (A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ)
  (hint_A : Integrable
    (fun ω ↦ Real.log ‖(A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)
  (hint_symm : Integrable
    (fun ω ↦
      Real.log ‖((A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ)

include hT hA hint_A hint_symm

/-- Transfer of cocycle measurability and log-integrability hypotheses to the time-reversed cocycle
`(T.symm, invCocycle T A)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem invCocycle_hypotheses :
    MeasurePreserving T.symm μ μ ∧
      AEStronglyMeasurable
        (fun ω ↦ (invCocycle T A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) μ ∧
      Integrable (fun ω ↦ Real.log
        ‖(invCocycle T A ω : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖) μ ∧
      Integrable (fun ω ↦ Real.log
        ‖((invCocycle T A ω).symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖)
        μ := by
  have hTs : MeasurePreserving T.symm μ μ := hT.symm T
  refine ⟨hTs, (aestronglyMeasurable_symm_euclidean_fin_two hA).comp_quasiMeasurePreserving
    hTs.quasiMeasurePreserving, hTs.integrable_comp_of_integrable hint_symm,
    (hTs.integrable_comp_of_integrable hint_A).congr (Eventually.of_forall fun ω ↦ by
      simp [invCocycle])⟩

variable [IsFiniteMeasure μ]

/-- **Forward operator log-norm convergence to `chiTop` on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem ae_tendsto_log_norm_cocycle_div :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Real.log ‖operatorCocycle T A n ω‖ / (n : ℝ))
      atTop (𝓝 (chiTop T A μ ω)) :=
  ae_tendsto_logOperatorCocycle_div_topLyapunovExponent hT hA hint_A hint_symm

/-- **Forward operator log-conorm convergence to `chiBot` on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem ae_tendsto_log_conorm_cocycle_div :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ -Real.log ‖((linearEquivCocycle T A n ω).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ / (n : ℝ))
      atTop (𝓝 (chiBot T A μ ω)) := by
  obtain ⟨hTs, hinvA, hint_inv, hint_inv_s⟩ := invCocycle_hypotheses hT hA hint_A hint_symm
  let G : ℕ → Ω → ℝ := fun n ω ↦ Real.log ‖((linearEquivCocycle T A n ω).symm : E2 →L[ℝ] E2)‖
  have hG_eq : ∀ n ω, G n ω = logOperatorCocycle T.symm (invCocycle T A) n ((T : Ω → Ω)^[n] ω) :=
    fun n ω ↦ by
      rw [logOperatorCocycle_def, operatorCocycle_def, linearEquivCocycle_invCocycle_iterate]
  have hG_int : ∀ n, Integrable (G n) μ := fun n ↦
    ((hT.iterate n).integrable_comp_of_integrable
      (hTs.integrable_logOperatorCocycle hinvA hint_inv hint_inv_s n)).congr
      (Eventually.of_forall fun ω ↦ (hG_eq n ω).symm)
  have hG_sub : IsSubadditiveCocycle T G μ :=
    IsSubadditiveCocycle.of_forall_le (fun n _ ↦ hG_int n) fun m n _ _ ω ↦ by
      have hle := Real.log_le_log (norm_symm_linearEquivCocycle_pos T A (m + n) ω)
        (norm_symm_linearEquivCocycle_add_le T A m n ω)
      rwa [Real.log_mul (norm_symm_linearEquivCocycle_pos T A m ω).ne'
        (norm_symm_linearEquivCocycle_pos T A n ((T : Ω → Ω)^[m] ω)).ne'] at hle
  have hG_int_eq : ∀ n, ∫ ω, G n ω ∂μ = ∫ ω, logOperatorCocycle T.symm (invCocycle T A) n ω ∂μ :=
    fun n ↦ by
      simp_rw [hG_eq n]
      exact integral_comp_iterate hT (logOperatorCocycle T.symm (invCocycle T A) n) n
  have hG_bdd : BddBelow ((fun n : ℕ ↦ (∫ ω, G n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
    have hfun : (fun n : ℕ ↦ (∫ ω, G n ω ∂μ) / (n : ℝ)) =
        fun n : ℕ ↦ (∫ ω, logOperatorCocycle T.symm (invCocycle T A) n ω ∂μ) / (n : ℝ) :=
      funext fun n ↦ by rw [hG_int_eq n]
    rw [hfun]
    exact hTs.bddBelow_integral_logOperatorCocycle_div hinvA hint_inv hint_inv_s
  let L_inv : Ω → ℝ := topLyapunovExponent T.symm (invCocycle T A) μ
  have hL_inv_iter : ∀ n ω, L_inv ((T : Ω → Ω)^[n] ω) = L_inv ω := fun n ω ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := topLyapunovExponent_comp_apply T.symm (invCocycle T A) μ (T ((T : Ω → Ω)^[n] ω))
      rw [T.symm_apply_apply] at h; exact h.symm.trans ih
  have hL1_G := tendsto_integral_abs_sub_subadditiveLimit hT hG_sub hG_bdd
  have hL1_inv : Tendsto (fun n : ℕ ↦ ∫ ω, |G n ω / (n : ℝ) - L_inv ω| ∂μ) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_logOperatorCocycle_div_sub_topLyapunovExponent
      hTs hinvA hint_inv hint_inv_s).congr fun n ↦ ?_
    symm
    calc ∫ ω, |G n ω / (n : ℝ) - L_inv ω| ∂μ
        = ∫ ω, |logOperatorCocycle T.symm (invCocycle T A) n ((T : Ω → Ω)^[n] ω) / (n : ℝ) -
            L_inv ((T : Ω → Ω)^[n] ω)| ∂μ := by simp_rw [hG_eq n, hL_inv_iter n]
      _ = ∫ y, |logOperatorCocycle T.symm (invCocycle T A) n y / (n : ℝ) - L_inv y| ∂μ :=
          integral_comp_iterate hT
            (fun y ↦ |logOperatorCocycle T.symm (invCocycle T A) n y / (n : ℝ) - L_inv y|) n
  have hint_diff : Integrable (fun ω ↦ |subadditiveLimit T G μ ω - L_inv ω|) μ :=
    ((integrable_subadditiveLimit hT hG_sub hG_bdd).sub
      (integrable_topLyapunovExponent hTs hinvA hint_inv hint_inv_s)).norm
  have hint_zero : ∫ ω, |subadditiveLimit T G μ ω - L_inv ω| ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ abs_nonneg _)
    have hsum : Tendsto (fun n : ℕ ↦ (∫ ω, |G n ω / (n : ℝ) - subadditiveLimit T G μ ω| ∂μ) +
        (∫ ω, |G n ω / (n : ℝ) - L_inv ω| ∂μ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hL1_G.add hL1_inv
    refine ge_of_tendsto hsum (Eventually.of_forall fun n ↦ ?_)
    have hi1 : Integrable (fun ω ↦ |G n ω / (n : ℝ) - subadditiveLimit T G μ ω|) μ :=
      (((hG_int n).div_const (n : ℝ)).sub (integrable_subadditiveLimit hT hG_sub hG_bdd)).norm
    have hi2 : Integrable (fun ω ↦ |G n ω / (n : ℝ) - L_inv ω|) μ :=
      (((hG_int n).div_const (n : ℝ)).sub
        (integrable_topLyapunovExponent hTs hinvA hint_inv hint_inv_s)).norm
    rw [← integral_add hi1 hi2]
    refine integral_mono hint_diff (hi1.add hi2) fun ω ↦ ?_
    dsimp only [Pi.add_apply]
    calc |subadditiveLimit T G μ ω - L_inv ω|
        = |(subadditiveLimit T G μ ω - G n ω / (n : ℝ)) + (G n ω / (n : ℝ) - L_inv ω)| := by
          ring_nf
      _ ≤ |subadditiveLimit T G μ ω - G n ω / (n : ℝ)| + |G n ω / (n : ℝ) - L_inv ω| :=
          abs_add_le _ _
      _ = |G n ω / (n : ℝ) - subadditiveLimit T G μ ω| + |G n ω / (n : ℝ) - L_inv ω| := by
          rw [abs_sub_comm]
  have hae_eq : (fun ω ↦ |subadditiveLimit T G μ ω - L_inv ω|) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hint_diff).mp hint_zero
  filter_upwards [ae_tendsto_subadditiveLimit hT hG_sub hG_bdd, hae_eq] with ω hlim h0
  have heq : subadditiveLimit T G μ ω = L_inv ω := sub_eq_zero.mp (abs_eq_zero.mp h0)
  rw [chiBot_def]; simpa only [neg_div, heq] using hlim.neg

/-- **Almost-everywhere ordering `chiBot ≤ chiTop`.** -/
theorem chiBot_le_chiTop_ae :
    ∀ᵐ ω ∂μ, chiBot T A μ ω ≤ chiTop T A μ ω := by
  filter_upwards [ae_tendsto_log_conorm_cocycle_div hT hA hint_A hint_symm,
    ae_tendsto_log_norm_cocycle_div hT hA hint_A hint_symm] with ω hbot htop
  refine le_of_tendsto_of_tendsto hbot htop (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : (1 : ℝ) ≤ ‖((linearEquivCocycle T A n ω).symm : E2 →L[ℝ] E2)‖ *
      ‖operatorCocycle T A n ω‖ := by
    calc (1 : ℝ) = ‖(ContinuousLinearMap.id ℝ E2 : E2 →L[ℝ] E2)‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖((linearEquivCocycle T A n ω).symm : E2 →L[ℝ] E2).comp (operatorCocycle T A n ω)‖ := by
          rw [symm_comp_operatorCocycle]
      _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
  have hlog := Real.log_le_log zero_lt_one hid
  rw [Real.log_one, Real.log_mul (norm_symm_linearEquivCocycle_pos T A n ω).ne'
    (norm_operatorCocycle_pos T A n ω).ne'] at hlog
  exact div_le_div_of_nonneg_right (by linarith) hn_pos.le

/-- **Planar determinant expectation identity**:
`∫ ω, (chiTop T A μ ω + chiBot T A μ ω) ∂μ = ∫ ω, Real.log |LinearMap.det (A ω : _ →ₗ[ℝ] _)| ∂μ`. -/
theorem integral_chiTop_add_chiBot :
    ∫ ω, (chiTop T A μ ω + chiBot T A μ ω) ∂μ =
      ∫ ω, Real.log |LinearMap.det (A ω :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| ∂μ := by
  obtain ⟨hTs, hinvA, hint_inv, hint_inv_s⟩ := invCocycle_hypotheses hT hA hint_A hint_symm
  let fDet : Ω → ℝ := fun ω ↦ Real.log |LinearMap.det (A ω : E2 →ₗ[ℝ] E2)|
  have hint_det : Integrable fDet μ :=
    (hint_A.sub hint_symm).congr (Eventually.of_forall fun ω ↦
      (ContinuousLinearEquiv.log_abs_det_euclidean_fin_two (A ω)).symm)
  have hdet_cocycle : ∀ n ω,
      Real.log |LinearMap.det (linearEquivCocycle T A n ω : E2 →ₗ[ℝ] E2)| =
        birkhoffSum T fDet n ω := by
    intro n ω
    induction n with
    | zero =>
      change Real.log |LinearMap.det (LinearMap.id : E2 →ₗ[ℝ] E2)| = birkhoffSum T fDet 0 ω
      simp [birkhoffSum_zero]
    | succ n ih =>
      have hd1 : LinearMap.det (A ((T : Ω → Ω)^[n] ω) : E2 →ₗ[ℝ] E2) ≠ 0 :=
        (A ((T : Ω → Ω)^[n] ω)).toLinearEquiv.isUnit_det'.ne_zero
      have hd2 : LinearMap.det (linearEquivCocycle T A n ω : E2 →ₗ[ℝ] E2) ≠ 0 :=
        (linearEquivCocycle T A n ω).toLinearEquiv.isUnit_det'.ne_zero
      have hcomp : (linearEquivCocycle T A (n + 1) ω : E2 →ₗ[ℝ] E2) =
          (A ((T : Ω → Ω)^[n] ω) : E2 →ₗ[ℝ] E2).comp
            (linearEquivCocycle T A n ω : E2 →ₗ[ℝ] E2) := rfl
      rw [hcomp, LinearMap.det_comp, abs_mul,
        Real.log_mul (abs_ne_zero.mpr hd1) (abs_ne_zero.mpr hd2), ih, birkhoffSum_succ_apply,
        add_comm]
  have hpt : ∀ n ω, logOperatorCocycle T A n ω -
      logOperatorCocycle T.symm (invCocycle T A) n ((T : Ω → Ω)^[n] ω) =
      birkhoffSum T fDet n ω := fun n ω ↦ by
    rw [← hdet_cocycle n ω,
      ContinuousLinearEquiv.log_abs_det_euclidean_fin_two (linearEquivCocycle T A n ω),
      logOperatorCocycle_def, operatorCocycle_def, logOperatorCocycle_def, operatorCocycle_def,
      linearEquivCocycle_invCocycle_iterate]
  have hbirk_int : ∀ n : ℕ, ∫ ω, birkhoffSum T fDet n ω ∂μ = (n : ℝ) * ∫ ω, fDet ω ∂μ := by
    intro n
    induction n with
    | zero => simp [birkhoffSum_zero]
    | succ n ih =>
      have hi_b : Integrable (birkhoffSum T fDet n) μ :=
        ((hT.integrable_logOperatorCocycle hA hint_A hint_symm n).sub
          ((hT.iterate n).integrable_comp_of_integrable
            (hTs.integrable_logOperatorCocycle hinvA hint_inv hint_inv_s n))).congr
          (Eventually.of_forall fun ω ↦ hpt n ω)
      have hi_step : Integrable (fun ω ↦ fDet ((T : Ω → Ω)^[n] ω)) μ :=
        (hT.iterate n).integrable_comp_of_integrable hint_det
      simp_rw [birkhoffSum_succ_apply]
      rw [integral_add hi_b hi_step, ih, integral_comp_iterate hT fDet n]
      push_cast; ring
  have hseq_eq : ∀ᶠ n : ℕ in atTop,
      (∫ ω, logOperatorCocycle T A n ω ∂μ) / (n : ℝ) -
        (∫ ω, logOperatorCocycle T.symm (invCocycle T A) n ω ∂μ) / (n : ℝ) =
        ∫ ω, fDet ω ∂μ := by
    refine eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hi1 := hT.integrable_logOperatorCocycle hA hint_A hint_symm n
    have hi2 : Integrable
        (fun ω ↦ logOperatorCocycle T.symm (invCocycle T A) n ((T : Ω → Ω)^[n] ω)) μ :=
      (hT.iterate n).integrable_comp_of_integrable
        (hTs.integrable_logOperatorCocycle hinvA hint_inv hint_inv_s n)
    rw [← integral_comp_iterate hT (logOperatorCocycle T.symm (invCocycle T A) n) n, ← sub_div,
      ← integral_sub hi1 hi2]
    simp_rw [hpt n, hbirk_int n, mul_div_cancel_left₀ _ hn_ne]
  have hlim1 := hT.tendsto_integral_logOperatorCocycle_div hA hint_A hint_symm
  have hlim2 := hTs.tendsto_integral_logOperatorCocycle_div hinvA hint_inv hint_inv_s
  rw [← integral_topLyapunovExponent hT hA hint_A hint_symm] at hlim1
  rw [← integral_topLyapunovExponent hTs hinvA hint_inv hint_inv_s] at hlim2
  have hconst : Tendsto
      (fun n : ℕ ↦ (∫ ω, logOperatorCocycle T A n ω ∂μ) / (n : ℝ) -
        (∫ ω, logOperatorCocycle T.symm (invCocycle T A) n ω ∂μ) / (n : ℝ))
      atTop (𝓝 (∫ ω, fDet ω ∂μ)) := tendsto_const_nhds.congr' (hseq_eq.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique (hlim1.sub hlim2) hconst
  have hi_top := integrable_topLyapunovExponent hT hA hint_A hint_symm
  have hi_bot := (integrable_topLyapunovExponent hTs hinvA hint_inv hint_inv_s).neg
  calc ∫ ω, (chiTop T A μ ω + chiBot T A μ ω) ∂μ
      = ∫ ω, chiTop T A μ ω ∂μ + ∫ ω, chiBot T A μ ω ∂μ := integral_add hi_top hi_bot
    _ = ∫ ω, topLyapunovExponent T A μ ω ∂μ -
          ∫ ω, topLyapunovExponent T.symm (invCocycle T A) μ ω ∂μ := by
        simp [chiTop, chiBot, integral_neg, sub_eq_add_neg]
    _ = ∫ ω, fDet ω ∂μ := heq

end PlanarMeasurePreserving

end PlanarLyapunovSymmetry

end MeasureTheory
