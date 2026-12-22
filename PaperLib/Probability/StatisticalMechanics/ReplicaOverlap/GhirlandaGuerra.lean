module

public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Defs

import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Guerra's Replica Identities and Separation Witnesses for Replica Overlap Laws

Guerra's three-replica and four-replica identities, the one-third quenched overlap covariance
identity, and non-vacuity and separation witnesses for weakly exchangeable laws, exchangeable
replica overlap laws, Ghirlanda–Guerra laws, and ultrametrically supported laws on `OverlapArray`.

## Main declarations

* `ProbabilityTheory.guerra_three_replica_identity`,
  `ProbabilityTheory.guerra_four_replica_identity`,
  `ProbabilityTheory.guerra_four_replica_covariance_eq_one_third_variance`.
* `ProbabilityTheory.instNontrivialOverlapArray`,
  `ProbabilityTheory.instNontrivialProbabilityMeasureOverlapArray`,
  `ProbabilityTheory.exists_replicaOverlapLaw_satisfiesGhirlandaGuerra_ultrametric`,
  `ProbabilityTheory.exists_not_isWeaklyExchangeable`,
  `ProbabilityTheory.exists_isWeaklyExchangeable_not_isReplicaOverlapLaw`,
  `ProbabilityTheory.exists_isReplicaOverlapLaw_not_satisfiesGhirlandaGuerra`,
  `ProbabilityTheory.exists_satisfiesAsymptoticGhirlandaGuerra`,
  `ProbabilityTheory.exists_not_satisfiesAsymptoticGhirlandaGuerra`,
  `ProbabilityTheory.exists_not_hasUltrametricSupport`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-- Guerra's three-replica identity: for any probability law `μ` satisfying the Ghirlanda–Guerra
identities and any bounded Borel `f : [-1, 1] → ℝ`,
`𝔼_μ[f(R_{0, 1}) f(R_{0, 2})] = (1/2) 𝔼_μ[f(R_{0, 1})²] + (1/2) (𝔼_μ[f(R_{0, 1})])²`. -/
theorem guerra_three_replica_identity {μ : ProbabilityMeasure OverlapArray}
    (hGG : SatisfiesGhirlandaGuerra μ) {f : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf : Measurable f) (hbdd : ∃ M, ∀ x, |f x| ≤ M) :
    ∫ Q, f (Q (0, 1)) * f (Q (0, 2)) ∂(μ : Measure OverlapArray) =
      (1 / 2 : ℝ) * (∫ Q, f (Q (0, 1)) ^ 2 ∂(μ : Measure OverlapArray)) +
        (1 / 2 : ℝ) * (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) ^ 2 := by
  obtain ⟨Mf, hMf⟩ := hbdd
  let ψ : (Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1) → ℝ := fun A ↦ f (A (0, 1))
  have hzero := (satisfiesGhirlandaGuerra_iff.mp hGG) 2 (by omega) ψ f
    (hf.comp (measurable_pi_apply (0, 1))) ⟨Mf, fun A ↦ hMf (A (0, 1))⟩ hf ⟨Mf, hMf⟩
  simp only [ghirlandaGuerraDefect_def, ψ, overlapPrincipal_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_ofNat, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton, ← sq] at hzero
  linarith

private lemma finite_support_swap (a b : ℕ) : {k | Equiv.swap a b k ≠ k}.Finite :=
  ({a, b} : Finset ℕ).finite_toSet.subset fun k hk ↦ by
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hk (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

private lemma ae_symm_of_psd {μ : ProbabilityMeasure OverlapArray}
    (hpsd : (μ : Measure OverlapArray) psdOverlapCone = 1) (ℓ ℓ' : ℕ) :
    ∀ᵐ Q ∂(μ : Measure OverlapArray), Q (ℓ, ℓ') = Q (ℓ', ℓ) := by
  have hae : ∀ᵐ Q ∂(μ : Measure OverlapArray), Q ∈ psdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_psdOverlapCone.measurableSet).mpr hpsd
  filter_upwards [hae] with Q hQ using (mem_psdOverlapCone_iff.mp hQ).1 ℓ ℓ'

/-- Guerra's four-replica identity: for any exchangeable replica overlap law `μ` satisfying the
Ghirlanda–Guerra identities and any bounded Borel `f : [-1, 1] → ℝ`,
`𝔼_μ[f(R_{0, 1}) f(R_{2, 3})] = (1/3) 𝔼_μ[f(R_{0, 1})²] + (2/3) (𝔼_μ[f(R_{0, 1})])²`. -/
theorem guerra_four_replica_identity {μ : ProbabilityMeasure OverlapArray}
    (hrep : IsReplicaOverlapLaw μ) (hGG : SatisfiesGhirlandaGuerra μ)
    {f : Set.Icc (-1 : ℝ) 1 → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ x, |f x| ≤ M) :
    ∫ Q, f (Q (0, 1)) * f (Q (2, 3)) ∂(μ : Measure OverlapArray) =
      (1 / 3 : ℝ) * (∫ Q, f (Q (0, 1)) ^ 2 ∂(μ : Measure OverlapArray)) +
        (2 / 3 : ℝ) * (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) ^ 2 := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  obtain ⟨hexch, hpsd⟩ := isReplicaOverlapLaw_iff.mp hrep
  obtain ⟨Mf, hMf⟩ := hbdd
  let ψ : (Fin 3 × Fin 3 → Set.Icc (-1 : ℝ) 1) → ℝ := fun A ↦ f (A (1, 2))
  have hzero := (satisfiesGhirlandaGuerra_iff.mp hGG) 3 (by omega) ψ f
    (hf.comp (measurable_pi_apply (1, 2))) ⟨Mf, fun A ↦ hMf (A (1, 2))⟩ hf ⟨Mf, hMf⟩
  have hψ : ∀ Q : OverlapArray, ψ (overlapPrincipal 3 Q) = f (Q (1, 2)) := fun Q ↦ by
    simp [ψ]
  have hsum : ∑ ℓ ∈ Finset.Ico 1 3, ∫ Q, ψ (overlapPrincipal 3 Q) * f (Q (0, ℓ)) ∂μ0 =
      (∫ Q, f (Q (1, 2)) * f (Q (0, 1)) ∂μ0) + (∫ Q, f (Q (1, 2)) * f (Q (0, 2)) ∂μ0) := by
    rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp_rw [hψ]
  rw [ghirlandaGuerraDefect_def] at hzero
  change (∫ Q, ψ (overlapPrincipal 3 Q) * f (Q (0, 3)) ∂μ0) -
      (1 / (3 : ℝ)) * (∫ Q, ψ (overlapPrincipal 3 Q) ∂μ0) * (∫ Q, f (Q (0, 1)) ∂μ0) -
      (1 / (3 : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 3,
        ∫ Q, ψ (overlapPrincipal 3 Q) * f (Q (0, ℓ)) ∂μ0 = 0 at hzero
  rw [hsum] at hzero
  simp_rw [hψ] at hzero
  have h12_03 : ∫ Q, f (Q (1, 2)) * f (Q (0, 3)) ∂μ0 = ∫ Q, f (Q (0, 1)) * f (Q (2, 3)) ∂μ0 := by
    have hperm := integral_permOverlap_eq hexch (finite_support_swap 0 2)
      (F := fun Q ↦ f (Q (0, 1)) * f (Q (2, 3)))
      ((hf.comp (measurable_pi_apply (0, 1))).mul (hf.comp (measurable_pi_apply (2, 3))))
    simp only [permOverlap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap 0 2 1 = 1 by decide, show Equiv.swap 0 2 3 = 3 by decide] at hperm
    rw [← hperm]
    refine integral_congr_ae ?_
    filter_upwards [ae_symm_of_psd hpsd 1 2] with Q hQ
    rw [hQ]
  have h12 : ∫ Q, f (Q (1, 2)) ∂μ0 = ∫ Q, f (Q (0, 1)) ∂μ0 := by
    have hperm := integral_permOverlap_eq hexch (finite_support_swap 0 2)
      (F := fun Q ↦ f (Q (0, 1))) (hf.comp (measurable_pi_apply (0, 1)))
    simp only [permOverlap_apply, Equiv.swap_apply_left, show Equiv.swap 0 2 1 = 1 by decide]
      at hperm
    rw [← hperm]
    refine integral_congr_ae ?_
    filter_upwards [ae_symm_of_psd hpsd 1 2] with Q hQ
    rw [hQ]
  have h12_01 : ∫ Q, f (Q (1, 2)) * f (Q (0, 1)) ∂μ0 = ∫ Q, f (Q (0, 1)) * f (Q (0, 2)) ∂μ0 := by
    have hperm := integral_permOverlap_eq hexch (finite_support_swap 0 1)
      (F := fun Q ↦ f (Q (0, 2)) * f (Q (0, 1)))
      ((hf.comp (measurable_pi_apply (0, 2))).mul (hf.comp (measurable_pi_apply (0, 1))))
    simp only [permOverlap_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap 0 1 2 = 2 by decide] at hperm
    have hstep1 : ∫ Q, f (Q (1, 2)) * f (Q (0, 1)) ∂μ0 = ∫ Q, f (Q (1, 2)) * f (Q (1, 0)) ∂μ0 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_symm_of_psd hpsd 0 1] with Q hQ
      rw [hQ]
    exact (hstep1.trans hperm).trans (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))
  have h12_02 : ∫ Q, f (Q (1, 2)) * f (Q (0, 2)) ∂μ0 = ∫ Q, f (Q (0, 1)) * f (Q (0, 2)) ∂μ0 := by
    have hperm := integral_permOverlap_eq hexch (finite_support_swap 0 2)
      (F := fun Q ↦ f (Q (0, 1)) * f (Q (0, 2)))
      ((hf.comp (measurable_pi_apply (0, 1))).mul (hf.comp (measurable_pi_apply (0, 2))))
    simp only [permOverlap_apply, Equiv.swap_apply_left, show Equiv.swap 0 2 1 = 1 by decide,
      Equiv.swap_apply_right] at hperm
    rw [← hperm]
    refine integral_congr_ae ?_
    filter_upwards [ae_symm_of_psd hpsd 1 2, ae_symm_of_psd hpsd 0 2] with Q hQ1 hQ2
    rw [hQ1, hQ2]
  have hthree := guerra_three_replica_identity hGG hf ⟨Mf, hMf⟩
  rw [h12_03, h12, h12_01, h12_02] at hzero
  change ∫ Q, f (Q (0, 1)) * f (Q (0, 2)) ∂μ0 =
    (1 / 2 : ℝ) * (∫ Q, f (Q (0, 1)) ^ 2 ∂μ0) + (1 / 2 : ℝ) * (∫ Q, f (Q (0, 1)) ∂μ0) ^ 2 at hthree
  rw [hthree] at hzero
  linarith

/-- Quenched overlap covariance identity: for any exchangeable replica overlap law `μ` satisfying
the Ghirlanda–Guerra identities and any bounded Borel `f : [-1, 1] → ℝ`, the covariance between
disjoint replica pairs `f(R_{0, 1})` and `f(R_{2, 3})` equals `(1/3) Var_μ(f(R_{0, 1}))`. -/
theorem guerra_four_replica_covariance_eq_one_third_variance {μ : ProbabilityMeasure OverlapArray}
    (hrep : IsReplicaOverlapLaw μ) (hGG : SatisfiesGhirlandaGuerra μ)
    {f : Set.Icc (-1 : ℝ) 1 → ℝ} (hf : Measurable f) (hbdd : ∃ M, ∀ x, |f x| ≤ M) :
    ∫ Q, (f (Q (0, 1)) - ∫ Q', f (Q' (0, 1)) ∂(μ : Measure OverlapArray)) *
        (f (Q (2, 3)) - ∫ Q', f (Q' (0, 1)) ∂(μ : Measure OverlapArray))
        ∂(μ : Measure OverlapArray) =
      (1 / 3 : ℝ) * variance (fun Q ↦ f (Q (0, 1))) (μ : Measure OverlapArray) := by
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  obtain ⟨hexch, -⟩ := isReplicaOverlapLaw_iff.mp hrep
  obtain ⟨Mf, hMf⟩ := hbdd
  set m : ℝ := ∫ Q', f (Q' (0, 1)) ∂μ0
  have h23_mean : ∫ Q, f (Q (2, 3)) ∂μ0 = m := by
    let τ : Equiv.Perm ℕ := Equiv.swap 0 2 * Equiv.swap 1 3
    have hτfin : {k | τ k ≠ k}.Finite := ({0, 1, 2, 3} : Finset ℕ).finite_toSet.subset fun k hk ↦ by
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hk (by
        simp [τ, Equiv.swap_apply_of_ne_of_ne, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2])
    simpa only [permOverlap_apply, show τ 0 = 2 by decide, show τ 1 = 3 by decide] using
      integral_permOverlap_eq hexch hτfin (F := fun Q ↦ f (Q (0, 1)))
        (hf.comp (measurable_pi_apply (0, 1)))
  have hint01 : Integrable (fun Q : OverlapArray ↦ f (Q (0, 1))) μ0 :=
    Integrable.of_bound (hf.comp (measurable_pi_apply (0, 1))).aestronglyMeasurable Mf
      (.of_forall fun _ ↦ hMf _)
  have hint23 : Integrable (fun Q : OverlapArray ↦ f (Q (2, 3))) μ0 :=
    Integrable.of_bound (hf.comp (measurable_pi_apply (2, 3))).aestronglyMeasurable Mf
      (.of_forall fun _ ↦ hMf _)
  have hint_prod : Integrable (fun Q : OverlapArray ↦ f (Q (0, 1)) * f (Q (2, 3))) μ0 :=
    Integrable.of_bound
      ((hf.comp (measurable_pi_apply (0, 1))).mul
        (hf.comp (measurable_pi_apply (2, 3)))).aestronglyMeasurable
      (max Mf 0 * max Mf 0) (.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hMf _).trans (le_max_left _ _)) ((hMf _).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _))
  have hmemLp : MemLp (fun Q : OverlapArray ↦ f (Q (0, 1))) 2 μ0 :=
    MemLp.of_bound (hf.comp (measurable_pi_apply (0, 1))).aestronglyMeasurable Mf
      (.of_forall fun _ ↦ hMf _)
  have hvar : variance (fun Q ↦ f (Q (0, 1))) μ0 = (∫ Q, f (Q (0, 1)) ^ 2 ∂μ0) - m ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hmemLp
  have hexpand : ∫ Q, (f (Q (0, 1)) - m) * (f (Q (2, 3)) - m) ∂μ0 =
      (∫ Q, f (Q (0, 1)) * f (Q (2, 3)) ∂μ0) - m * m - m * m + m ^ 2 := by
    have h1 := integral_add (μ := μ0)
      (f := fun Q ↦ (f (Q (0, 1)) * f (Q (2, 3)) - m * f (Q (0, 1))) - m * f (Q (2, 3)))
      (g := fun _ ↦ m ^ 2)
      (((hint_prod.sub (hint01.const_mul m))).sub (hint23.const_mul m)) (integrable_const _)
    have h2 := integral_sub (μ := μ0)
      (f := fun Q ↦ f (Q (0, 1)) * f (Q (2, 3)) - m * f (Q (0, 1)))
      (g := fun Q ↦ m * f (Q (2, 3)))
      (hint_prod.sub (hint01.const_mul m)) (hint23.const_mul m)
    have h3 := integral_sub (μ := μ0)
      (f := fun Q ↦ f (Q (0, 1)) * f (Q (2, 3)))
      (g := fun Q ↦ m * f (Q (0, 1))) hint_prod (hint01.const_mul m)
    have hcongr : ∫ Q, (f (Q (0, 1)) - m) * (f (Q (2, 3)) - m) ∂μ0 =
        ∫ Q, ((f (Q (0, 1)) * f (Q (2, 3)) - m * f (Q (0, 1))) -
          m * f (Q (2, 3)) + m ^ 2) ∂μ0 :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hcongr, h1, h2, h3, integral_const_mul, integral_const_mul, h23_mean,
      integral_const, probReal_univ, one_smul]
  have hfour := guerra_four_replica_identity hrep hGG hf ⟨Mf, hMf⟩
  change ∫ Q, f (Q (0, 1)) * f (Q (2, 3)) ∂μ0 =
    (1 / 3 : ℝ) * (∫ Q, f (Q (0, 1)) ^ 2 ∂μ0) + (2 / 3 : ℝ) * m ^ 2 at hfour
  change ∫ Q, (f (Q (0, 1)) - m) * (f (Q (2, 3)) - m) ∂μ0 =
    (1 / 3 : ℝ) * variance (fun Q ↦ f (Q (0, 1))) μ0
  rw [hexpand, hvar, hfour]
  ring

private def constOverlap (q : Set.Icc (-1 : ℝ) 1) : OverlapArray := fun _ ↦ q

private noncomputable def diracOverlap (Q : OverlapArray) : ProbabilityMeasure OverlapArray :=
  ⟨Measure.dirac Q, inferInstance⟩

private lemma permOverlap_constOverlap (τ : Equiv.Perm ℕ) (q : Set.Icc (-1 : ℝ) 1) :
    permOverlap τ (constOverlap q) = constOverlap q :=
  funext fun _ ↦ permOverlap_apply ..

private lemma isWeaklyExchangeable_dirac_const (q : Set.Icc (-1 : ℝ) 1) :
    IsWeaklyExchangeable (diracOverlap (constOverlap q)) :=
  isWeaklyExchangeable_iff.mpr fun τ _ ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (Measure.dirac (constOverlap q)).map (permOverlap τ) = Measure.dirac (constOverlap q)
    rw [Measure.map_dirac' (measurable_permOverlap τ), permOverlap_constOverlap]

private lemma constOverlap_mem_psdOverlapCone {q : Set.Icc (-1 : ℝ) 1} (hq : 0 ≤ (q : ℝ)) :
    constOverlap q ∈ psdOverlapCone :=
  mem_psdOverlapCone_iff.mpr ⟨fun _ _ ↦ rfl, fun n c ↦ by
    have hsq : ∑ ℓ : Fin n, ∑ ℓ' : Fin n, c ℓ * c ℓ' * overlapCoord ℓ ℓ' (constOverlap q) =
        (q : ℝ) * (∑ ℓ : Fin n, c ℓ) ^ 2 := by
      simp only [overlapCoord_apply, constOverlap, sq, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hsq ▸ mul_nonneg hq (sq_nonneg _)⟩

/-- `OverlapArray` is nontrivial. -/
scoped instance instNontrivialOverlapArray : Nontrivial OverlapArray :=
  ⟨constOverlap ⟨0, by norm_num⟩, constOverlap ⟨1, by norm_num⟩, fun h ↦ by
    have h00 := congrArg Subtype.val (congrFun h (0, 0))
    norm_num [constOverlap] at h00⟩

/-- `ProbabilityMeasure OverlapArray` is nontrivial. -/
scoped instance instNontrivialProbabilityMeasureOverlapArray :
    Nontrivial (ProbabilityMeasure OverlapArray) := by
  let Q₀ := constOverlap ⟨0, by norm_num⟩
  let Q₁ := constOverlap ⟨1, by norm_num⟩
  refine ⟨diracOverlap Q₀, diracOverlap Q₁, fun h ↦ ?_⟩
  have hsing := congrArg (fun ν : ProbabilityMeasure OverlapArray ↦
    (ν : Measure OverlapArray) {Q₀}) h
  have hne : Q₁ ≠ Q₀ := fun heq ↦ by
    have hval := congrArg Subtype.val (congrFun heq (0, 0))
    norm_num [Q₀, Q₁, constOverlap] at hval
  simp [diracOverlap, Measure.dirac_apply' _ (measurableSet_singleton Q₀),
    Set.mem_singleton_iff, hne] at hsing

/-- Positive witness: there exists a probability law on `OverlapArray` that is weakly exchangeable,
an exchangeable replica overlap law, ultrametrically supported, and satisfies the exact
Ghirlanda–Guerra identities. -/
theorem exists_replicaOverlapLaw_satisfiesGhirlandaGuerra_ultrametric :
    ∃ μ : ProbabilityMeasure OverlapArray, IsWeaklyExchangeable μ ∧ IsReplicaOverlapLaw μ ∧
      SatisfiesGhirlandaGuerra μ ∧ HasUltrametricSupport μ := by
  let Q₁ := constOverlap ⟨1, by norm_num⟩
  let μ := diracOverlap Q₁
  have hexch : IsWeaklyExchangeable μ := isWeaklyExchangeable_dirac_const ⟨1, by norm_num⟩
  have hQ₁ : Q₁ ∈ psdOverlapCone := constOverlap_mem_psdOverlapCone (by norm_num)
  have hpsd : (μ : Measure OverlapArray) psdOverlapCone = 1 := by
    change Measure.dirac Q₁ psdOverlapCone = 1
    rw [Measure.dirac_apply' _ isClosed_psdOverlapCone.measurableSet]
    simp [hQ₁]
  have hGG : SatisfiesGhirlandaGuerra μ := by
    rw [satisfiesGhirlandaGuerra_iff]
    intro n hn ψ f _ _ _ _
    rw [ghirlandaGuerraDefect_def]
    change (∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, n)) ∂Measure.dirac Q₁) -
      (1 / (n : ℝ)) * (∫ Q, ψ (overlapPrincipal n Q) ∂Measure.dirac Q₁) *
        (∫ Q, f (Q (0, 1)) ∂Measure.dirac Q₁) -
      (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂Measure.dirac Q₁ = 0
    rw [integral_dirac, integral_dirac, integral_dirac]
    have hsum : ∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂Measure.dirac Q₁ =
        ((n : ℝ) - 1) * (ψ (overlapPrincipal n Q₁) * f ⟨1, by norm_num⟩) := by
      have hterm : ∀ ℓ ∈ Finset.Ico 1 n,
          ∫ Q, ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂Measure.dirac Q₁ =
            ψ (overlapPrincipal n Q₁) * f ⟨1, by norm_num⟩ := fun _ _ ↦ integral_dirac _ Q₁
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsum]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    change ψ (overlapPrincipal n Q₁) * f ⟨1, by norm_num⟩ -
      (1 / (n : ℝ)) * ψ (overlapPrincipal n Q₁) * f ⟨1, by norm_num⟩ -
      (1 / (n : ℝ)) * (((n : ℝ) - 1) *
        (ψ (overlapPrincipal n Q₁) * f ⟨1, by norm_num⟩)) = 0
    field_simp [hn_ne]
    ring
  have hultra : HasUltrametricSupport μ := by
    rw [hasUltrametricSupport_iff]
    change Measure.dirac Q₁ ultrametricSet012 = 1
    rw [Measure.dirac_apply' _ isClosed_ultrametricSet012.measurableSet]
    simp [mem_ultrametricSet012_iff, Q₁, constOverlap]
  exact ⟨μ, hexch, isReplicaOverlapLaw_iff.mpr ⟨hexch, hpsd⟩, hGG, hultra⟩

/-- Negative witness for `IsWeaklyExchangeable`: there exists a Borel probability measure on
`OverlapArray` that is not weakly exchangeable. -/
theorem exists_not_isWeaklyExchangeable :
    ∃ μ : ProbabilityMeasure OverlapArray, ¬ IsWeaklyExchangeable μ := by
  let Q_asym : OverlapArray :=
    fun p ↦ if p = (0, 0) then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩
  refine ⟨diracOverlap Q_asym, fun hexch ↦ ?_⟩
  have hswap := congrArg ProbabilityMeasure.toMeasure
    (isWeaklyExchangeable_iff.mp hexch (Equiv.swap 0 1) (finite_support_swap 0 1))
  rw [ProbabilityMeasure.toMeasure_map] at hswap
  change (Measure.dirac Q_asym).map (permOverlap (Equiv.swap 0 1)) = Measure.dirac Q_asym at hswap
  rw [Measure.map_dirac' (measurable_permOverlap (Equiv.swap 0 1))] at hswap
  have heval := congrArg (fun m : Measure OverlapArray ↦ m {Q_asym}) hswap
  have hne : permOverlap (Equiv.swap 0 1) Q_asym ≠ Q_asym := fun heq ↦ by
    have h00 := congrArg Subtype.val (congrFun heq (0, 0))
    simp [permOverlap_apply, Q_asym] at h00
  simp [Measure.dirac_apply' _ (measurableSet_singleton Q_asym), Set.mem_singleton_iff, hne]
    at heval

/-- Negative witness for `IsReplicaOverlapLaw`: there exists a weakly exchangeable probability
measure on `OverlapArray` that is not supported on `psdOverlapCone`. -/
theorem exists_isWeaklyExchangeable_not_isReplicaOverlapLaw :
    ∃ μ : ProbabilityMeasure OverlapArray,
      IsWeaklyExchangeable μ ∧ ¬ IsReplicaOverlapLaw μ := by
  let Q_neg := constOverlap ⟨-1, by norm_num⟩
  let μ := diracOverlap Q_neg
  refine ⟨μ, isWeaklyExchangeable_dirac_const ⟨-1, by norm_num⟩, fun hrep ↦ ?_⟩
  have hnot_psd : Q_neg ∉ psdOverlapCone := fun hmem ↦ by
    have h1 := (mem_psdOverlapCone_iff.mp hmem).2 1 (fun _ ↦ 1)
    norm_num [overlapCoord_apply, Q_neg, constOverlap] at h1
  have h0 : (μ : Measure OverlapArray) psdOverlapCone = 0 := by
    change Measure.dirac Q_neg psdOverlapCone = 0
    rw [Measure.dirac_apply' _ isClosed_psdOverlapCone.measurableSet]
    simp [hnot_psd]
  exact zero_ne_one (h0 ▸ (isReplicaOverlapLaw_iff.mp hrep).2)

private lemma exists_isReplicaOverlapLaw_defect_two_ne_zero :
    ∃ μ : ProbabilityMeasure OverlapArray,
      IsReplicaOverlapLaw μ ∧
        ghirlandaGuerraDefect 2 μ (fun A ↦ (A (0, 1) : ℝ)) Subtype.val ≠ 0 := by
  let Q₀ := constOverlap ⟨0, by norm_num⟩
  let Q₁ := constOverlap ⟨1, by norm_num⟩
  let y : Bool → OverlapArray := fun b ↦ if b then Q₀ else Q₁
  let w : Bool → ℝ≥0 := fun _ ↦ 1 / 2
  let m : Measure OverlapArray := ∑ b : Bool, w b • Measure.dirac (y b)
  have hm_eq : m = (1 / 2 : ℝ≥0) • Measure.dirac Q₀ + (1 / 2 : ℝ≥0) • Measure.dirac Q₁ := by
    change (∑ b : Bool, w b • Measure.dirac (y b)) = _
    rw [Fintype.sum_bool]
    rfl
  let μ : ProbabilityMeasure OverlapArray :=
    ⟨m, TauCeti.isProbabilityMeasure_sum_smul_dirac (w := w)
      (by rw [Fintype.sum_bool]; norm_num [w]) y⟩
  have hexch : IsWeaklyExchangeable μ := isWeaklyExchangeable_iff.mpr fun τ _ ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change m.map (permOverlap τ) = m
    rw [hm_eq, Measure.map_add _ _ (measurable_permOverlap τ), Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' (measurable_permOverlap τ), Measure.map_dirac' (measurable_permOverlap τ),
      permOverlap_constOverlap, permOverlap_constOverlap]
    all_goals exact (measurable_permOverlap τ).aemeasurable
  have hQ₀ : Q₀ ∈ psdOverlapCone := constOverlap_mem_psdOverlapCone (by norm_num)
  have hQ₁ : Q₁ ∈ psdOverlapCone := constOverlap_mem_psdOverlapCone (by norm_num)
  have hpsd : (μ : Measure OverlapArray) psdOverlapCone = 1 := by
    change m psdOverlapCone = 1
    rw [hm_eq]
    simp only [add_apply, Measure.coe_nnreal_smul_apply,
      Measure.dirac_apply' _ isClosed_psdOverlapCone.measurableSet, hQ₀, hQ₁,
      indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.coe_add]
    norm_num
  have eval_m (g : OverlapArray → ℝ) (hM : ∀ Q, |g Q| ≤ 1) (hg : Measurable g) :
      ∫ Q, g Q ∂(μ : Measure OverlapArray) = (1 / 2 : ℝ) * g Q₀ + (1 / 2 : ℝ) * g Q₁ := by
    have hint_d (Q : OverlapArray) : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac Q) :=
      Integrable.of_bound hg.aestronglyMeasurable 1 (.of_forall hM)
    change ∫ Q, g Q ∂m = _
    rw [hm_eq, integral_add_measure (hint_d Q₀) (hint_d Q₁), integral_smul_nnreal_measure,
      integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    norm_num [NNReal.smul_def, smul_eq_mul]
  let f : Set.Icc (-1 : ℝ) 1 → ℝ := Subtype.val
  have hf : Measurable f := measurable_subtypeVal
  have hprod (k : ℕ) : ∫ Q, f (Q (0, 1)) * f (Q (0, k)) ∂(μ : Measure OverlapArray) = 1 / 2 := by
    rw [eval_m (fun Q ↦ f (Q (0, 1)) * f (Q (0, k)))
      (fun Q ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr (Q (0, k)).property) (abs_nonneg _)).trans
          (by linarith [abs_le.mpr (Q (0, 1)).property]))
      ((hf.comp (measurable_pi_apply (0, 1))).mul (hf.comp (measurable_pi_apply (0, k))))]
    norm_num [f, Q₀, Q₁, constOverlap]
  have hm1 : ∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray) = 1 / 2 := by
    rw [eval_m (fun Q ↦ f (Q (0, 1))) (fun Q ↦ abs_le.mpr (Q (0, 1)).property)
      (hf.comp (measurable_pi_apply (0, 1)))]
    norm_num [f, Q₀, Q₁, constOverlap]
  refine ⟨μ, isReplicaOverlapLaw_iff.mpr ⟨hexch, hpsd⟩, ?_⟩
  rw [ghirlandaGuerraDefect_def]
  simp only [overlapPrincipal_apply, Fin.val_zero, Fin.val_one, Nat.cast_ofNat,
    show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
  change (∫ Q, f (Q (0, 1)) * f (Q (0, 2)) ∂(μ : Measure OverlapArray)) -
    (1 / (2 : ℝ)) * (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) *
      (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) -
    (1 / (2 : ℝ)) * (∫ Q, f (Q (0, 1)) * f (Q (0, 1)) ∂(μ : Measure OverlapArray)) ≠ 0
  rw [hprod 2, hprod 1, hm1]
  norm_num

/-- Negative witness for `SatisfiesGhirlandaGuerra`: an equal mixture of `δ_0` and `δ_1` is an
exchangeable replica overlap law violating Guerra's three-replica identity. -/
theorem exists_isReplicaOverlapLaw_not_satisfiesGhirlandaGuerra :
    ∃ μ : ProbabilityMeasure OverlapArray,
      IsReplicaOverlapLaw μ ∧ ¬ SatisfiesGhirlandaGuerra μ := by
  obtain ⟨μ, hrep, hne⟩ := exists_isReplicaOverlapLaw_defect_two_ne_zero
  refine ⟨μ, hrep, fun hGG ↦ hne ?_⟩
  exact (satisfiesGhirlandaGuerra_iff.mp hGG) 2 (by omega)
    (fun A ↦ (A (0, 1) : ℝ)) Subtype.val
    (measurable_subtypeVal.comp (measurable_pi_apply (0, 1)))
    ⟨1, fun A ↦ abs_le.mpr (A (0, 1)).property⟩
    measurable_subtypeVal ⟨1, fun x ↦ abs_le.mpr x.property⟩

/-- Positive witness for `SatisfiesAsymptoticGhirlandaGuerra`: a constant sequence of replica
overlap laws satisfying the exact Ghirlanda–Guerra identities also satisfies them asymptotically. -/
theorem exists_satisfiesAsymptoticGhirlandaGuerra :
    ∃ μs : ℕ → ProbabilityMeasure OverlapArray,
      (∀ k, IsReplicaOverlapLaw (μs k)) ∧ SatisfiesAsymptoticGhirlandaGuerra μs := by
  obtain ⟨μ, -, hrep, hGG, -⟩ := exists_replicaOverlapLaw_satisfiesGhirlandaGuerra_ultrametric
  refine ⟨fun _ ↦ μ, fun _ ↦ hrep, satisfiesAsymptoticGhirlandaGuerra_iff.mpr fun n hn ψ f ↦ ?_⟩
  obtain ⟨Cψ, hCψ⟩ := (isCompact_univ.image ψ.continuous.norm).bddAbove
  obtain ⟨Cf, hCf⟩ := (isCompact_univ.image f.continuous.norm).bddAbove
  have hzero : ghirlandaGuerraDefect n μ ψ f = 0 :=
    (satisfiesGhirlandaGuerra_iff.mp hGG) n hn ψ f ψ.continuous.measurable
      ⟨Cψ, fun x ↦ hCψ ⟨x, mem_univ x, rfl⟩⟩ f.continuous.measurable
      ⟨Cf, fun x ↦ hCf ⟨x, mem_univ x, rfl⟩⟩
  simpa only [hzero] using tendsto_const_nhds

/-- Negative witness for `SatisfiesAsymptoticGhirlandaGuerra`: a constant sequence of exchangeable
replica overlap laws whose two-replica defect is nonzero does not satisfy the asymptotic
Ghirlanda–Guerra identities. -/
theorem exists_not_satisfiesAsymptoticGhirlandaGuerra :
    ∃ μs : ℕ → ProbabilityMeasure OverlapArray,
      (∀ k, IsReplicaOverlapLaw (μs k)) ∧ ¬ SatisfiesAsymptoticGhirlandaGuerra μs := by
  obtain ⟨μ, hrep, hne⟩ := exists_isReplicaOverlapLaw_defect_two_ne_zero
  refine ⟨fun _ ↦ μ, fun _ ↦ hrep, fun hasymp ↦ hne ?_⟩
  let ψ : C(Fin 2 × Fin 2 → Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun A ↦ (A (0, 1) : ℝ), continuous_subtypeVal.comp (continuous_apply (0, 1))⟩
  let f : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hlim := (satisfiesAsymptoticGhirlandaGuerra_iff.mp hasymp) 2 (by omega) ψ f
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Negative witness for `HasUltrametricSupport`: there exists a Borel probability measure on
`OverlapArray` that does not have ultrametric overlap support. -/
theorem exists_not_hasUltrametricSupport :
    ∃ μ : ProbabilityMeasure OverlapArray, ¬ HasUltrametricSupport μ := by
  let Q_bad : OverlapArray :=
    fun p ↦ if p = (0, 1) ∨ p = (1, 0) then ⟨-1, by norm_num⟩ else ⟨1, by norm_num⟩
  let μ := diracOverlap Q_bad
  refine ⟨μ, fun hultra ↦ ?_⟩
  have hnot : Q_bad ∉ ultrametricSet012 := by simp [mem_ultrametricSet012_iff, Q_bad]
  have h0 : (μ : Measure OverlapArray) ultrametricSet012 = 0 := by
    change Measure.dirac Q_bad ultrametricSet012 = 0
    rw [Measure.dirac_apply' _ isClosed_ultrametricSet012.measurableSet]
    simp [hnot]
  exact zero_ne_one (h0 ▸ hasUltrametricSupport_iff.mp hultra)

end ProbabilityTheory
