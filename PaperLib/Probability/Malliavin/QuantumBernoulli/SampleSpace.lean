module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Independence.Integration

/-!
# Canonical Bernoulli Space and Standardized Bernoulli Functionals

This module constructs the canonical inhomogeneous Bernoulli probability space
`Ω = {-1, 1}^ℕ` (`ProbabilityTheory.BernoulliSampleSpace`) equipped with the infinite product
probability measure `ℙ_p` (`ProbabilityTheory.bernoulliNoiseMeasure`) associated with any
parameter sequence `p : ℕ → ℝ` satisfying `0 < p n < 1`, establishes its finite-marginal product
characterization and uniqueness, and develops the mutually independent standardized Bernoulli
functionals `Z_n` (`ProbabilityTheory.bernoulliStdVar`), their moments, their two-point coordinate
span, and their symmetric Rademacher specialization (`ProbabilityTheory.fairBernoulliSeq`).

## Main declarations

* `ProbabilityTheory.BernoulliSpin`, `ProbabilityTheory.posBernoulliSpin`,
  `ProbabilityTheory.negBernoulliSpin`: the two-point spin carrier `({-1, 1} : Set ℤ)` and its
  canonical `+1` and `-1` elements.
* `ProbabilityTheory.BernoulliSampleSpace`, `ProbabilityTheory.bernoulliCoord`,
  `ProbabilityTheory.measurableSpace_bernoulliSampleSpace_eq_iSup_comap`: the canonical path space
  `ℕ → BernoulliSpin`, coordinate projections `ζ_n(ω) = ω n`, and product `σ`-algebra identity.
* `ProbabilityTheory.bernoulliSpinCoordMeasure`, `ProbabilityTheory.bernoulliNoiseMeasure`: the
  single-coordinate Bernoulli law `p_n δ₁ + (1 - p_n) δ_{-1}` and infinite product measure `ℙ_p`.
* `ProbabilityTheory.bernoulliNoiseMeasure_real_cylinder`,
  `ProbabilityTheory.bernoulliNoiseMeasure_map_real_singleton`,
  `ProbabilityTheory.eq_bernoulliNoiseMeasure`,
  `ProbabilityTheory.existsUnique_bernoulliNoiseMeasure`: finite-marginal product formula and
  uniqueness of `ℙ_p` among probability measures on `BernoulliSampleSpace`.
* `ProbabilityTheory.bernoulliStdVarReal`, `ProbabilityTheory.bernoulliStdVar`,
  `ProbabilityTheory.iIndepFun_bernoulliStdVarReal`, `ProbabilityTheory.iIndepFun_bernoulliStdVar`,
  `ProbabilityTheory.integral_bernoulliStdVar`,
  `ProbabilityTheory.integral_norm_sq_bernoulliStdVar`,
  `ProbabilityTheory.existsUnique_add_mul_bernoulliStdVar`,
  `ProbabilityTheory.span_one_bernoulliStdVar_eq_range_comp`: standardized Bernoulli functionals,
  mutual independence, mean zero, unit variance, and two-point coordinate span.
* `ProbabilityTheory.fairBernoulliSeq`, `ProbabilityTheory.fairBernoulliSeq_mem_Ioo`,
  `ProbabilityTheory.bernoulliStdVarReal_fairBernoulliSeq`,
  `ProbabilityTheory.bernoulliStdVar_fairBernoulliSeq`: symmetric fair-coin parameter sequence
  `p_n = 1 / 2` and Rademacher specialization.

## References

* Ce Wang, *The uniform measure for quantum walk on hypercube: A quantum Bernoulli noises
  approach*, arXiv:2211.07948 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Canonical spin carrier, sample space, and coordinate projections -/

/-- The canonical two-point Bernoulli spin set `{-1, 1} ⊂ ℤ`. -/
abbrev BernoulliSpin : Type := ({-1, 1} : Set ℤ)

/-- The canonical discrete-time Bernoulli sample space `Ω = {-1, 1}^ℕ`. -/
abbrev BernoulliSampleSpace : Type := ℕ → BernoulliSpin

/-- The positive spin `+1` in `BernoulliSpin`. -/
def posBernoulliSpin : BernoulliSpin := ⟨1, by simp⟩

theorem posBernoulliSpin_def : posBernoulliSpin = ⟨1, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_posBernoulliSpin : (posBernoulliSpin : ℤ) = 1 := by rfl

/-- The negative spin `-1` in `BernoulliSpin`. -/
def negBernoulliSpin : BernoulliSpin := ⟨-1, by simp⟩

theorem negBernoulliSpin_def : negBernoulliSpin = ⟨-1, by simp⟩ := by rfl

@[simp, grind =]
theorem coe_negBernoulliSpin : (negBernoulliSpin : ℤ) = -1 := by rfl

/-- The two canonical spins `+1` and `-1` are distinct. -/
theorem posBernoulliSpin_ne_negBernoulliSpin : posBernoulliSpin ≠ negBernoulliSpin := by
  intro h
  have hval : (posBernoulliSpin : ℤ) = (negBernoulliSpin : ℤ) := congrArg Subtype.val h
  norm_num at hval

/-- The negative spin `-1` is distinct from `+1`. -/
theorem negBernoulliSpin_ne_posBernoulliSpin : negBernoulliSpin ≠ posBernoulliSpin :=
  posBernoulliSpin_ne_negBernoulliSpin.symm

/-- Every element of `BernoulliSpin` equals either `posBernoulliSpin` or `negBernoulliSpin`. -/
theorem eq_posBernoulliSpin_or_eq_negBernoulliSpin (s : BernoulliSpin) :
    s = posBernoulliSpin ∨ s = negBernoulliSpin := by
  rcases s with ⟨z, hz⟩
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hz : z = -1 ∨ z = 1) with
    rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The `n`-th canonical coordinate projection `ζ_n(ω) = ω n` on `BernoulliSampleSpace`. -/
def bernoulliCoord (n : ℕ) (ω : BernoulliSampleSpace) : BernoulliSpin := ω n

theorem bernoulliCoord_def (n : ℕ) (ω : BernoulliSampleSpace) : bernoulliCoord n ω = ω n := by rfl

@[simp, grind =]
theorem bernoulliCoord_apply (n : ℕ) (ω : BernoulliSampleSpace) : bernoulliCoord n ω = ω n := by rfl

/-- Each canonical coordinate projection `bernoulliCoord n` is measurable. -/
@[fun_prop]
theorem measurable_bernoulliCoord (n : ℕ) : Measurable (bernoulliCoord n) := measurable_pi_apply n

/-- Each canonical coordinate projection `bernoulliCoord n` is surjective. -/
theorem surjective_bernoulliCoord (n : ℕ) : Function.Surjective (bernoulliCoord n) :=
  fun s ↦ ⟨fun _ ↦ s, by rfl⟩

/-- The canonical product `σ`-algebra on `BernoulliSampleSpace` equals the supremum of the
pullback `σ`-algebras generated by the coordinate projections `bernoulliCoord n`. -/
theorem measurableSpace_bernoulliSampleSpace_eq_iSup_comap :
    (inferInstance : MeasurableSpace BernoulliSampleSpace) =
      ⨆ n : ℕ, MeasurableSpace.comap (bernoulliCoord n) inferInstance := by rfl

/-! ### Inhomogeneous Bernoulli product measure and finite-marginal uniqueness -/

/-- The `n`-th single-coordinate Bernoulli probability measure `p_n δ₁ + (1 - p_n) δ_{-1}` on
`BernoulliSpin` associated with a parameter sequence `p : ℕ → ℝ` satisfying `0 < p n < 1`. -/
def bernoulliSpinCoordMeasure (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    Measure BernoulliSpin :=
  bernoulliMeasure posBernoulliSpin negBernoulliSpin ⟨p n, Ioo_subset_Icc_self (hp n)⟩

theorem bernoulliSpinCoordMeasure_def (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    bernoulliSpinCoordMeasure p hp n =
      bernoulliMeasure posBernoulliSpin negBernoulliSpin ⟨p n, Ioo_subset_Icc_self (hp n)⟩ := by
  rfl

/-- Each single-coordinate Bernoulli measure `bernoulliSpinCoordMeasure p hp n` is a probability
measure. -/
instance instIsProbabilityMeasureBernoulliSpinCoordMeasure
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    IsProbabilityMeasure (bernoulliSpinCoordMeasure p hp n) := by
  rw [bernoulliSpinCoordMeasure_def]; infer_instance

@[simp, grind =]
theorem bernoulliSpinCoordMeasure_real_singleton_pos
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    (bernoulliSpinCoordMeasure p hp n).real {posBernoulliSpin} = p n := by
  rw [bernoulliSpinCoordMeasure_def]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
    (mem_singleton _) (by simpa [mem_singleton_iff] using negBernoulliSpin_ne_posBernoulliSpin)

@[simp, grind =]
theorem bernoulliSpinCoordMeasure_real_singleton_neg
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    (bernoulliSpinCoordMeasure p hp n).real {negBernoulliSpin} = 1 - p n := by
  rw [bernoulliSpinCoordMeasure_def]
  exact bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _)
    (by simpa [mem_singleton_iff] using posBernoulliSpin_ne_negBernoulliSpin) (mem_singleton _)

/-- Closed-form probability mass formula `p_n^{(1 + s)/2} (1 - p_n)^{(1 - s)/2}` for any spin
singleton `{s}` under `bernoulliSpinCoordMeasure p hp n`. -/
theorem bernoulliSpinCoordMeasure_real_singleton
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) (s : BernoulliSpin) :
    (bernoulliSpinCoordMeasure p hp n).real {s} =
      (p n) ^ ((1 + ((s : ℤ) : ℝ)) / 2) * (1 - p n) ^ ((1 - ((s : ℤ) : ℝ)) / 2) := by
  rcases eq_posBernoulliSpin_or_eq_negBernoulliSpin s with rfl | rfl <;> simp

/-- Integration against `bernoulliSpinCoordMeasure p hp n` expands as the two-point weighted sum
`p_n • f(+1) + (1 - p_n) • f(-1)`. -/
theorem integral_bernoulliSpinCoordMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) (f : BernoulliSpin → E) :
    ∫ s, f s ∂(bernoulliSpinCoordMeasure p hp n) =
      p n • f posBernoulliSpin + (1 - p n) • f negBernoulliSpin := by
  rw [bernoulliSpinCoordMeasure_def]
  exact integral_bernoulliMeasure posBernoulliSpin negBernoulliSpin
    ⟨p n, Ioo_subset_Icc_self (hp n)⟩ f

/-- The canonical inhomogeneous Bernoulli noise probability measure `ℙ_p = ⨂_{n ∈ ℕ} μ_n` on
`BernoulliSampleSpace`. -/
def bernoulliNoiseMeasure (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    Measure BernoulliSampleSpace :=
  Measure.infinitePi (bernoulliSpinCoordMeasure p hp)

theorem bernoulliNoiseMeasure_def (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    bernoulliNoiseMeasure p hp = Measure.infinitePi (bernoulliSpinCoordMeasure p hp) := by rfl

/-- The Bernoulli noise measure `bernoulliNoiseMeasure p hp` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliNoiseMeasure
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (bernoulliNoiseMeasure p hp) := by
  rw [bernoulliNoiseMeasure_def]; infer_instance

/-- Pushing `bernoulliNoiseMeasure p hp` forward along `bernoulliCoord n` recovers
`bernoulliSpinCoordMeasure p hp n`. -/
@[simp]
theorem map_bernoulliCoord_bernoulliNoiseMeasure
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    (bernoulliNoiseMeasure p hp).map (bernoulliCoord n) = bernoulliSpinCoordMeasure p hp n := by
  rw [bernoulliNoiseMeasure_def]
  exact Measure.infinitePi_map_eval (bernoulliSpinCoordMeasure p hp) n

/-- The canonical coordinate projections `(bernoulliCoord n)_{n ∈ ℕ}` are mutually independent
under `bernoulliNoiseMeasure p hp`. -/
theorem iIndepFun_bernoulliCoord (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    iIndepFun bernoulliCoord (bernoulliNoiseMeasure p hp) := by
  rw [bernoulliNoiseMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (s : BernoulliSpin) ↦ s) (fun _ ↦ measurable_id)

/-- Finite-marginal pushforward formula for `bernoulliNoiseMeasure p hp` along any injective tuple
of coordinate indices `idx : Fin k → ℕ`. -/
theorem bernoulliNoiseMeasure_map_real_singleton (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    {k : ℕ} {idx : Fin k → ℕ} (hidx : Function.Injective idx) (ε : Fin k → BernoulliSpin) :
    ((bernoulliNoiseMeasure p hp).map (fun ω j ↦ bernoulliCoord (idx j) ω)).real {ε} =
      ∏ j : Fin k,
        (p (idx j)) ^ ((1 + ((ε j : ℤ) : ℝ)) / 2) *
          (1 - p (idx j)) ^ ((1 - ((ε j : ℤ) : ℝ)) / 2) := by
  have hmap :
      (bernoulliNoiseMeasure p hp).map (fun ω j ↦ bernoulliCoord (idx j) ω) =
        Measure.infinitePi (fun j : Fin k ↦ bernoulliSpinCoordMeasure p hp (idx j)) := by
    rw [bernoulliNoiseMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj hidx
  rw [hmap, measureReal_def, Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def, bernoulliSpinCoordMeasure_real_singleton]

/-- Elementary cylinder probability formula for `bernoulliNoiseMeasure p hp` on any injective tuple
of coordinate indices `idx : Fin k → ℕ`. -/
theorem bernoulliNoiseMeasure_real_cylinder (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    {k : ℕ} {idx : Fin k → ℕ} (hidx : Function.Injective idx) (ε : Fin k → BernoulliSpin) :
    (bernoulliNoiseMeasure p hp).real {ω | ∀ j, bernoulliCoord (idx j) ω = ε j} =
      ∏ j : Fin k,
        (p (idx j)) ^ ((1 + ((ε j : ℤ) : ℝ)) / 2) *
          (1 - p (idx j)) ^ ((1 - ((ε j : ℤ) : ℝ)) / 2) := by
  have hpre :
      (fun (ω : BernoulliSampleSpace) (j : Fin k) ↦ bernoulliCoord (idx j) ω) ⁻¹' {ε} =
        {ω | ∀ j, bernoulliCoord (idx j) ω = ε j} := by
    ext ω
    simp [funext_iff]
  rw [← hpre, ← map_measureReal_apply (by fun_prop) (measurableSet_singleton ε)]
  exact bernoulliNoiseMeasure_map_real_singleton p hp hidx ε

/-- Any probability measure on `BernoulliSampleSpace` whose finite-dimensional coordinate
pushforwards satisfy the Bernoulli product formula for all `k ≥ 1` equals
`bernoulliNoiseMeasure p hp`. -/
theorem eq_bernoulliNoiseMeasure (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1)
    (P : Measure BernoulliSampleSpace) [IsProbabilityMeasure P]
    (hP : ∀ (k : ℕ), 1 ≤ k → ∀ (idx : Fin k → ℕ), Function.Injective idx →
      ∀ (ε : Fin k → BernoulliSpin),
        (P.map (fun ω j ↦ bernoulliCoord (idx j) ω)).real {ε} =
          ∏ j : Fin k,
            (p (idx j)) ^ ((1 + ((ε j : ℤ) : ℝ)) / 2) *
              (1 - p (idx j)) ^ ((1 - ((ε j : ℤ) : ℝ)) / 2)) :
    P = bernoulliNoiseMeasure p hp := by
  classical
  rw [bernoulliNoiseMeasure_def]
  refine Measure.eq_infinitePi (bernoulliSpinCoordMeasure p hp) fun I t ht ↦ ?_
  rw [← Measure.infinitePi_pi (bernoulliSpinCoordMeasure p hp) ht,
    ← bernoulliNoiseMeasure_def]
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp
  · let k := I.card
    have hk : 1 ≤ k := Finset.one_le_card.mpr hI
    let e : Fin k ≃ I := I.equivFin.symm
    let idx : Fin k → ℕ := fun j ↦ (e j : ℕ)
    have hidx : Function.Injective idx := Subtype.val_injective.comp e.injective
    let Φ : BernoulliSampleSpace → (Fin k → BernoulliSpin) := fun ω j ↦ bernoulliCoord (idx j) ω
    have hΦ : Measurable Φ := by fun_prop
    let A : Set (Fin k → BernoulliSpin) := Set.univ.pi fun j ↦ t (idx j)
    have hA : MeasurableSet A := MeasurableSet.univ_pi fun j ↦ ht (idx j) (e j).property
    have hpre : Φ ⁻¹' A = (I : Set ℕ).pi t := by
      ext ω
      simp only [Φ, A, bernoulliCoord_apply, mem_preimage, Set.mem_pi]
      refine ⟨fun h i hi ↦ ?_, fun h j _ ↦ h (idx j) (e j).property⟩
      simpa [idx, e] using h (I.equivFin ⟨i, hi⟩) (mem_univ _)
    rw [← hpre, ← Measure.map_apply hΦ hA, ← Measure.map_apply hΦ hA]
    have h_sing : ∀ ε : Fin k → BernoulliSpin,
        (P.map Φ) {ε} = ((bernoulliNoiseMeasure p hp).map Φ) {ε} := by
      intro ε
      rw [← ofReal_measureReal, ← ofReal_measureReal, hP k hk idx hidx ε,
        bernoulliNoiseMeasure_map_real_singleton p hp hidx ε]
    let S : Finset (Fin k → BernoulliSpin) := Finset.univ.filter (· ∈ A)
    have hAS : A = ⋃ ε ∈ S, ({ε} : Set (Fin k → BernoulliSpin)) := by
      ext ε
      simp [S]
    rw [hAS, measure_biUnion_finset, measure_biUnion_finset]
    · exact Finset.sum_congr rfl fun ε _ ↦ h_sing ε
    · exact fun _ _ _ _ hxy ↦ disjoint_singleton.mpr hxy
    · exact fun ε _ ↦ measurableSet_singleton ε
    · exact fun _ _ _ _ hxy ↦ disjoint_singleton.mpr hxy
    · exact fun ε _ ↦ measurableSet_singleton ε

/-- Existence and uniqueness of the inhomogeneous Bernoulli noise probability measure `ℙ_p`
characterized by its finite-dimensional marginal distributions for all `k ≥ 1`. -/
theorem existsUnique_bernoulliNoiseMeasure (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    ∃! P : Measure BernoulliSampleSpace, IsProbabilityMeasure P ∧
      ∀ (k : ℕ), 1 ≤ k → ∀ (idx : Fin k → ℕ), Function.Injective idx →
        ∀ (ε : Fin k → BernoulliSpin),
          (P.map (fun ω j ↦ bernoulliCoord (idx j) ω)).real {ε} =
            ∏ j : Fin k,
              (p (idx j)) ^ ((1 + ((ε j : ℤ) : ℝ)) / 2) *
                (1 - p (idx j)) ^ ((1 - ((ε j : ℤ) : ℝ)) / 2) := by
  refine ⟨bernoulliNoiseMeasure p hp,
    ⟨inferInstance, fun k _ idx hidx ε ↦ bernoulliNoiseMeasure_map_real_singleton p hp hidx ε⟩, ?_⟩
  rintro P ⟨hP_prob, hP_marg⟩
  exact @eq_bernoulliNoiseMeasure p hp P hP_prob hP_marg

/-! ### Standardized Bernoulli functionals: independence, moments, and coordinate span -/

/-- Real-valued `n`-th standardized Bernoulli functional
`Z_n(ω) = (ζ_n(ω) + (1 - p_n) - p_n) / (2 √(p_n (1 - p_n)))`. -/
def bernoulliStdVarReal (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) : ℝ :=
  (((bernoulliCoord n ω : ℤ) : ℝ) + (1 - p n) - p n) / (2 * Real.sqrt (p n * (1 - p n)))

theorem bernoulliStdVarReal_def (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliStdVarReal p n ω =
      (((bernoulliCoord n ω : ℤ) : ℝ) + (1 - p n) - p n) / (2 * Real.sqrt (p n * (1 - p n))) := by
  rfl

/-- Complex-valued `n`-th standardized Bernoulli functional `Z_n : Ω → ℂ`. -/
def bernoulliStdVar (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) : ℂ :=
  (bernoulliStdVarReal p n ω : ℂ)

theorem bernoulliStdVar_def (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliStdVar p n ω = (bernoulliStdVarReal p n ω : ℂ) := by rfl

@[simp, grind =]
theorem star_bernoulliStdVar (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) :
    star (bernoulliStdVar p n ω) = bernoulliStdVar p n ω := by simp [bernoulliStdVar_def]

/-- Single-coordinate standardized spin function on `BernoulliSpin` with parameter `q ∈ ℝ`. -/
private def bernoulliSpinStdReal (q : ℝ) (s : BernoulliSpin) : ℝ :=
  (((s : ℤ) : ℝ) + (1 - q) - q) / (2 * Real.sqrt (q * (1 - q)))

private def bernoulliSpinStd (q : ℝ) (s : BernoulliSpin) : ℂ := (bernoulliSpinStdReal q s : ℂ)

private lemma bernoulliStdVar_eq_comp (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliStdVar p n ω = bernoulliSpinStd (p n) (bernoulliCoord n ω) := rfl

/-- Each real standardized Bernoulli functional `bernoulliStdVarReal p n` is measurable. -/
@[fun_prop]
theorem measurable_bernoulliStdVarReal (p : ℕ → ℝ) (n : ℕ) :
    Measurable (bernoulliStdVarReal p n) :=
  (measurable_of_countable (bernoulliSpinStdReal (p n))).comp (measurable_bernoulliCoord n)

/-- Each complex standardized Bernoulli functional `bernoulliStdVar p n` is measurable. -/
@[fun_prop]
theorem measurable_bernoulliStdVar (p : ℕ → ℝ) (n : ℕ) : Measurable (bernoulliStdVar p n) :=
  Complex.measurable_ofReal.comp (measurable_bernoulliStdVarReal p n)

/-- Pointwise norm bound on `bernoulliStdVar p n` by its values on the two constant spin
configurations. -/
theorem norm_bernoulliStdVar_le_max (p : ℕ → ℝ) (n : ℕ) (ω : BernoulliSampleSpace) :
    ‖bernoulliStdVar p n ω‖ ≤
      max ‖bernoulliStdVar p n (fun _ ↦ posBernoulliSpin)‖
        ‖bernoulliStdVar p n (fun _ ↦ negBernoulliSpin)‖ := by
  simp only [bernoulliStdVar_eq_comp, bernoulliCoord_apply]
  rcases eq_posBernoulliSpin_or_eq_negBernoulliSpin (ω n) with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

/-- The real standardized Bernoulli functionals `(bernoulliStdVarReal p n)_{n ∈ ℕ}` are mutually
independent under `bernoulliNoiseMeasure p hp`. -/
theorem iIndepFun_bernoulliStdVarReal (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    iIndepFun (bernoulliStdVarReal p) (bernoulliNoiseMeasure p hp) := by
  rw [bernoulliNoiseMeasure_def]
  exact iIndepFun_infinitePi (X := fun n ↦ bernoulliSpinStdReal (p n))
    (fun n ↦ measurable_of_countable _)

/-- The complex standardized Bernoulli functionals `(bernoulliStdVar p n)_{n ∈ ℕ}` are mutually
independent under `bernoulliNoiseMeasure p hp`. -/
theorem iIndepFun_bernoulliStdVar (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) :
    iIndepFun (bernoulliStdVar p) (bernoulliNoiseMeasure p hp) := by
  rw [bernoulliNoiseMeasure_def]
  exact iIndepFun_infinitePi (X := fun n ↦ bernoulliSpinStd (p n))
    (fun n ↦ measurable_of_countable _)

/-- Each real standardized Bernoulli functional `bernoulliStdVarReal p n` has mean zero under
`bernoulliNoiseMeasure p hp`. -/
theorem integral_bernoulliStdVarReal (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    ∫ ω, bernoulliStdVarReal p n ω ∂(bernoulliNoiseMeasure p hp) = 0 := by
  have hmap : ∫ ω, bernoulliStdVarReal p n ω ∂(bernoulliNoiseMeasure p hp) =
      ∫ s, bernoulliSpinStdReal (p n) s ∂(bernoulliSpinCoordMeasure p hp n) := by
    rw [← map_bernoulliCoord_bernoulliNoiseMeasure p hp n,
      integral_map (measurable_bernoulliCoord n).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [hmap, integral_bernoulliSpinCoordMeasure]
  simp only [bernoulliSpinStdReal, coe_posBernoulliSpin, Int.cast_one,
    coe_negBernoulliSpin, Int.cast_neg, smul_eq_mul]
  ring

/-- Each complex standardized Bernoulli functional `bernoulliStdVar p n` has mean zero under
`bernoulliNoiseMeasure p hp`. -/
theorem integral_bernoulliStdVar (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    ∫ ω, bernoulliStdVar p n ω ∂(bernoulliNoiseMeasure p hp) = 0 := by
  simp_rw [bernoulliStdVar_def]
  rw [integral_complex_ofReal, integral_bernoulliStdVarReal p hp n, Complex.ofReal_zero]

/-- Each real standardized Bernoulli functional `bernoulliStdVarReal p n` has unit second moment
under `bernoulliNoiseMeasure p hp`. -/
theorem integral_sq_bernoulliStdVarReal (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    ∫ ω, (bernoulliStdVarReal p n ω) ^ 2 ∂(bernoulliNoiseMeasure p hp) = 1 := by
  have hp0 : 0 < p n := (hp n).1
  have hp1 : 0 < 1 - p n := sub_pos.mpr (hp n).2
  have hpq : 0 < p n * (1 - p n) := mul_pos hp0 hp1
  have hmap : ∫ ω, (bernoulliStdVarReal p n ω) ^ 2 ∂(bernoulliNoiseMeasure p hp) =
      ∫ s, (bernoulliSpinStdReal (p n) s) ^ 2 ∂(bernoulliSpinCoordMeasure p hp n) := by
    rw [← map_bernoulliCoord_bernoulliNoiseMeasure p hp n,
      integral_map (measurable_bernoulliCoord n).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [hmap, integral_bernoulliSpinCoordMeasure]
  simp only [bernoulliSpinStdReal, coe_posBernoulliSpin, Int.cast_one,
    coe_negBernoulliSpin, Int.cast_neg, smul_eq_mul]
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hpq.le]
  field_simp [hp0.ne', hp1.ne']
  ring

/-- Each complex standardized Bernoulli functional `bernoulliStdVar p n` has unit second moment
`∫ ‖Z_n(ω)‖² dℙ_p(ω) = 1`. -/
theorem integral_norm_sq_bernoulliStdVar (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    ∫ ω, ‖bernoulliStdVar p n ω‖ ^ 2 ∂(bernoulliNoiseMeasure p hp) = 1 := by
  have hnorm : ∀ ω, ‖bernoulliStdVar p n ω‖ ^ 2 = (bernoulliStdVarReal p n ω) ^ 2 := fun ω ↦ by
    rw [bernoulliStdVar_def, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  exact integral_sq_bernoulliStdVarReal p hp n

/-- Every complex function `φ : BernoulliSpin → ℂ` composed with `bernoulliCoord n` admits a
unique affine representation `a + b * bernoulliStdVar p n` when `0 < p n < 1`. -/
theorem existsUnique_add_mul_bernoulliStdVar
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) (φ : BernoulliSpin → ℂ) :
    ∃! ab : ℂ × ℂ, ∀ ω : BernoulliSampleSpace,
      φ (bernoulliCoord n ω) = ab.1 + ab.2 * bernoulliStdVar p n ω := by
  have hp0 : 0 < p n := (hp n).1
  have hp1 : 0 < 1 - p n := sub_pos.mpr (hp n).2
  have hsqrt_pos : 0 < Real.sqrt (p n * (1 - p n)) := Real.sqrt_pos.mpr (mul_pos hp0 hp1)
  let u := bernoulliSpinStd (p n)
  have hu_diff : u posBernoulliSpin - u negBernoulliSpin =
      (1 / (Real.sqrt (p n * (1 - p n)) : ℂ)) := by
    simp only [u, bernoulliSpinStd, bernoulliSpinStdReal, coe_posBernoulliSpin, Int.cast_one,
      coe_negBernoulliSpin, Int.cast_neg]
    push_cast
    have hsc : (Real.sqrt (p n * (1 - p n)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    field_simp [hsc]
    ring
  have hu_ne : u posBernoulliSpin - u negBernoulliSpin ≠ 0 := by
    rw [hu_diff]
    exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')
  let b : ℂ := (φ posBernoulliSpin - φ negBernoulliSpin) /
    (u posBernoulliSpin - u negBernoulliSpin)
  let a : ℂ := φ posBernoulliSpin - b * u posBernoulliSpin
  refine ⟨(a, b), ?_, ?_⟩
  · intro ω
    rw [bernoulliStdVar_eq_comp]
    change φ (bernoulliCoord n ω) = a + b * u (bernoulliCoord n ω)
    rcases eq_posBernoulliSpin_or_eq_negBernoulliSpin (bernoulliCoord n ω) with hs | hs
    · rw [hs]; simp [a]
    · rw [hs]
      calc
        φ negBernoulliSpin = φ posBernoulliSpin - (φ posBernoulliSpin - φ negBernoulliSpin) := by
          ring
        _ = φ posBernoulliSpin - b * (u posBernoulliSpin - u negBernoulliSpin) := by
          rw [div_mul_cancel₀ _ hu_ne]
        _ = a + b * u negBernoulliSpin := by simp [a]; ring
  · rintro ⟨a', b'⟩ hab'
    have hpos := hab' (fun _ ↦ posBernoulliSpin)
    have hneg := hab' (fun _ ↦ negBernoulliSpin)
    simp only [bernoulliCoord_apply, bernoulliStdVar_eq_comp] at hpos hneg
    change φ posBernoulliSpin = a' + b' * u posBernoulliSpin at hpos
    change φ negBernoulliSpin = a' + b' * u negBernoulliSpin at hneg
    have hb' : b' = b := eq_div_of_mul_eq hu_ne (by rw [hpos, hneg]; ring)
    have ha' : a' = a := by dsimp only [a]; rw [hpos, hb']; ring
    exact Prod.ext ha' hb'

/-- For `0 < p n < 1`, the complex linear span of `{1, bernoulliStdVar p n}` equals the space of
all complex functions on `BernoulliSampleSpace` factoring through `bernoulliCoord n`. -/
theorem span_one_bernoulliStdVar_eq_range_comp
    (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioo 0 1) (n : ℕ) :
    Submodule.span ℂ ({1, bernoulliStdVar p n} : Set (BernoulliSampleSpace → ℂ)) =
      LinearMap.range (LinearMap.funLeft ℂ ℂ (bernoulliCoord n)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro f (rfl | rfl)
    · exact ⟨fun _ ↦ 1, rfl⟩
    · exact ⟨bernoulliSpinStd (p n), rfl⟩
  · rintro f ⟨φ, rfl⟩
    obtain ⟨⟨a, b⟩, hab, -⟩ := existsUnique_add_mul_bernoulliStdVar p hp n φ
    have h_eq : LinearMap.funLeft ℂ ℂ (bernoulliCoord n) φ =
        a • (1 : BernoulliSampleSpace → ℂ) + b • bernoulliStdVar p n :=
      funext fun ω ↦ by simpa [LinearMap.funLeft_apply] using hab ω
    rw [h_eq]
    exact add_mem (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

/-! ### Symmetric fair-coin Rademacher specialization -/

/-- The canonical symmetric (fair-coin) Bernoulli parameter sequence `p_n = 1 / 2`. -/
def fairBernoulliSeq : ℕ → ℝ := fun _ ↦ 1 / 2

theorem fairBernoulliSeq_def : fairBernoulliSeq = fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp, grind =]
theorem fairBernoulliSeq_apply (n : ℕ) : fairBernoulliSeq n = 1 / 2 := by rfl

/-- Every entry of `fairBernoulliSeq` lies strictly between `0` and `1`. -/
theorem fairBernoulliSeq_mem_Ioo : ∀ n, fairBernoulliSeq n ∈ Set.Ioo 0 1 := fun n ↦ by
  simp only [fairBernoulliSeq_apply, mem_Ioo]; norm_num

/-- Under `fairBernoulliSeq`, `bernoulliStdVarReal` reduces to the Rademacher spin `ζ_n(ω)`. -/
@[simp, grind =]
theorem bernoulliStdVarReal_fairBernoulliSeq (n : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliStdVarReal fairBernoulliSeq n ω = ((bernoulliCoord n ω : ℤ) : ℝ) := by
  rw [bernoulliStdVarReal_def, fairBernoulliSeq_apply]
  have hquarter : ((1 / 2 : ℝ) * (1 - 1 / 2)) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hquarter, Real.sqrt_sq (by norm_num)]; ring

/-- Under `fairBernoulliSeq`, `bernoulliStdVar` reduces to the complex-valued Rademacher spin
`(ζ_n(ω) : ℂ)`. -/
@[simp, grind =]
theorem bernoulliStdVar_fairBernoulliSeq (n : ℕ) (ω : BernoulliSampleSpace) :
    bernoulliStdVar fairBernoulliSeq n ω = ((bernoulliCoord n ω : ℤ) : ℂ) := by
  rw [bernoulliStdVar_def, bernoulliStdVarReal_fairBernoulliSeq]; norm_cast

end ProbabilityTheory

end
