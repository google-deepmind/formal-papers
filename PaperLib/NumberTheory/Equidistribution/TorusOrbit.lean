module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.Analysis.Calculus.PeriodicDeriv
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.NumberTheory.Height.ProjectiveTuple

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.NumberTheory.Height.Absolute

/-!
# Galois Orbits on Algebraic Tori, Strict Sequences, and Logarithmic-Polar Regularity

This module develops the foundational carrier and regularity infrastructure for qualitative and
quantitative equidistribution of Galois orbits of algebraic points in $(\mathbb{C}^\times)^\iota$
toward the Haar probability measure on the compact unit torus $(S^1)^\iota$, proved under standard
Lean axioms:

- **Galois orbits and averages for algebraic tuples**: predicates `IsAlgebraicTuple` and
  `IsAlgebraicTorusPoint`, the finite Galois orbit `galoisOrbit ξ` in $\mathbb{C}^\iota$ formed by
  all complex embeddings of $\mathbb{Q}(\xi)$, injectivity of coordinate evaluation on embeddings,
  the degree identity `card_galoisOrbit_eq_finrank`, embedding-sum formulas, one-dimensional
  bridges to `((minpoly ℚ α).aroots ℂ).toFinset`, two-dimensional power-pair bridges for
  `(α, α^m)`, the orbit average `galoisOrbitAverage`, the torus embedding `torusEmbed` and Haar
  average `torusAverage`, probability measures `galoisOrbitMeasure` and `torusHaarMeasure` with
  integral bridge theorems, and the universe-polymorphic affine logarithmic Weil height
  `torusLogHeight`.
- **Strict torus sequences**: the multiplicative independence condition `IsStrictTorusSeq` ruling
  out infinite intersection with proper torsion cosets, subsequence permanence under strictly
  monotone reindexing, automatic strictness in dimension one when the degree tends to infinity,
  and two-dimensional strictness for non-torsion power pairs `(α_n, α_n^{d_n})` as
  $d_n \to \infty$.
- **Logarithmic-polar metric and angular Fourier $\ell^1$ regularity**: the metric `logPolarDist`
  in $(\log |z|, \arg z / (2\pi) \bmod 1)$ coordinates, its exponential polar formula and chordal
  comparison on $S^1$, the Lipschitz predicate `IsLogPolarLipschitzWith`, the unit-circle angular
  profile `circleAngularProfile` and periodic angular derivative lift `angularDerivOnCircle`, and
  absolute summability `summable_norm_fourierCoeff_angularDerivOnCircle` of the Fourier
  coefficients of `angularDerivOnCircle F` when `circleAngularProfile F` is $C^2$.

## Main declarations

- `TorusEquidistribution.IsAlgebraicTuple`, `TorusEquidistribution.IsAlgebraicTorusPoint`:
  coordinatewise algebraicity and nonzero algebraic torus predicates on $\iota \to \mathbb{C}$.
- `TorusEquidistribution.galoisOrbit`, `TorusEquidistribution.galoisOrbitAverage`: Galois orbit
  finite set and normalized orbit average of a finite complex tuple.
- `TorusEquidistribution.card_galoisOrbit_eq_finrank`,
  `TorusEquidistribution.galoisOrbit_fin_one`, `TorusEquidistribution.galoisOrbit_pair_pow`:
  cardinality and explicit root-set descriptions in dimensions $1$ and $2$.
- `TorusEquidistribution.torusEmbed`, `TorusEquidistribution.torusAverage`,
  `TorusEquidistribution.galoisOrbitMeasure`, `TorusEquidistribution.torusHaarMeasure`:
  unit-torus parametrization, Haar average, and probability measures on $\iota \to \mathbb{C}$.
- `TorusEquidistribution.torusLogHeight`,
  `TorusEquidistribution.torusLogHeight_fin_eq_absoluteLogHeightAff`,
  `TorusEquidistribution.torusLogHeight_fin_one`: affine logarithmic Weil height on
  $\iota \to \mathbb{C}$ and compatibility with `TauCeti.absoluteLogHeightAff` and
  `NumberField.absLogHeight₁`.
- `TorusEquidistribution.IsStrictTorusSeq`,
  `TorusEquidistribution.isStrictTorusSeq_fin_one_of_tendsto_natDegree`,
  `TorusEquidistribution.isStrictTorusSeq_pair_pow`: strict algebraic torus sequences and
  one- and two-dimensional criteria.
- `TorusEquidistribution.logPolarDist`,
  `TorusEquidistribution.norm_div_norm_sub_le_two_pi_mul_logPolarDist`,
  `TorusEquidistribution.IsLogPolarLipschitzWith`: logarithmic-polar distance, unit-circle chordal
  estimate, and logarithmic-polar Lipschitz regularity.
- `TorusEquidistribution.circleAngularProfile`, `TorusEquidistribution.angularDerivOnCircle`,
  `TorusEquidistribution.angularDerivFourierL1`,
  `TorusEquidistribution.summable_norm_fourierCoeff_angularDerivOnCircle`: angular profile, circle
  derivative lift, and Fourier $\ell^1$ regularity under $C^2$ smoothness.

## Source correspondence

- `sec:torus-orbit`: module overview of Galois orbits on algebraic tori and logarithmic-polar
  regularity.
- `def:torus-orbit-galois-orbit`: `TorusEquidistribution.IsAlgebraicTuple`,
  `TorusEquidistribution.isAlgebraicTuple_def`, `TorusEquidistribution.isAlgebraicTuple_iff`,
  `TorusEquidistribution.IsAlgebraicTorusPoint`,
  `TorusEquidistribution.isAlgebraicTorusPoint_def`,
  `TorusEquidistribution.isAlgebraicTorusPoint_iff`, `TorusEquidistribution.galoisOrbit`,
  `TorusEquidistribution.galoisOrbit_eq_image_embeddings`,
  `TorusEquidistribution.galoisOrbit_of_not_isAlgebraicTuple`,
  `TorusEquidistribution.galoisOrbitAverage`, `TorusEquidistribution.galoisOrbitAverage_def`.
- `prop:torus-orbit-cardinality-bridges`: `TorusEquidistribution.injective_eval_adjoin_range`,
  `TorusEquidistribution.mem_galoisOrbit_self`, `TorusEquidistribution.galoisOrbit_nonempty`,
  `TorusEquidistribution.card_galoisOrbit_eq_finrank`,
  `TorusEquidistribution.card_galoisOrbit_pos`,
  `TorusEquidistribution.sum_galoisOrbit_eq_sum_embeddings`,
  `TorusEquidistribution.galoisOrbit_fin_one`,
  `TorusEquidistribution.image_eval_zero_galoisOrbit_fin_one`,
  `TorusEquidistribution.card_galoisOrbit_fin_one`,
  `TorusEquidistribution.galoisOrbitAverage_fin_one`,
  `TorusEquidistribution.galoisOrbit_pair_pow`,
  `TorusEquidistribution.card_galoisOrbit_pair_pow`,
  `TorusEquidistribution.galoisOrbitAverage_pair_pow`.
- `def:torus-orbit-measures-height`: `TorusEquidistribution.torusEmbed`,
  `TorusEquidistribution.torusEmbed_def`, `TorusEquidistribution.torusAverage`,
  `TorusEquidistribution.torusAverage_def`, `TorusEquidistribution.galoisOrbitMeasure`,
  `TorusEquidistribution.torusHaarMeasure`, `TorusEquidistribution.torusLogHeight`,
  `TorusEquidistribution.torusLogHeight_def`.
- `prop:torus-orbit-measures-height-properties`:
  `TorusEquidistribution.integral_torusEmbed_monomial`,
  `TorusEquidistribution.instIsProbabilityMeasureGaloisOrbitMeasure`,
  `TorusEquidistribution.integral_galoisOrbitMeasure`,
  `TorusEquidistribution.instIsProbabilityMeasureTorusHaarMeasure`,
  `TorusEquidistribution.integral_torusHaarMeasure`,
  `TorusEquidistribution.torusLogHeight_nonneg`,
  `TorusEquidistribution.torusLogHeight_of_mem_galoisOrbit`,
  `TorusEquidistribution.torusLogHeight_fin_eq_absoluteLogHeightAff`,
  `TorusEquidistribution.torusLogHeight_fin_one`.
- `def:torus-orbit-strict-seq`: `TorusEquidistribution.IsStrictTorusSeq`,
  `TorusEquidistribution.isStrictTorusSeq_def`, `TorusEquidistribution.isStrictTorusSeq_iff`.
- `prop:torus-orbit-strict-criteria`: `TorusEquidistribution.IsStrictTorusSeq.comp_strictMono`,
  `TorusEquidistribution.isStrictTorusSeq_fin_one_of_tendsto_natDegree`,
  `TorusEquidistribution.isStrictTorusSeq_pair_pow`.
- `def:torus-orbit-log-polar`: `TorusEquidistribution.logPolarDist`,
  `TorusEquidistribution.logPolarDist_def`, `TorusEquidistribution.IsLogPolarLipschitzWith`,
  `TorusEquidistribution.isLogPolarLipschitzWith_def`,
  `TorusEquidistribution.isLogPolarLipschitzWith_iff`.
- `prop:torus-orbit-log-polar-bounds`: `TorusEquidistribution.logPolarDist_self`,
  `TorusEquidistribution.logPolarDist_nonneg`, `TorusEquidistribution.logPolarDist_comm`,
  `TorusEquidistribution.logPolarDist_exp`, `TorusEquidistribution.distInt_eq_ciInf_add`,
  `TorusEquidistribution.norm_div_norm_sub_le_two_pi_mul_logPolarDist`,
  `TorusEquidistribution.logPolarDist_triangle`,
  `TorusEquidistribution.isLogPolarLipschitzWith_const`,
  `TorusEquidistribution.isLogPolarLipschitzWith_log_norm`.
- `def:torus-orbit-angular-fourier`: `TorusEquidistribution.circleAngularProfile`,
  `TorusEquidistribution.angularDerivOnCircle`, `TorusEquidistribution.angularDerivFourierL1`.
- `thm:torus-orbit-angular-fourier-summable`:
  `TorusEquidistribution.periodic_circleAngularProfile`,
  `TorusEquidistribution.periodic_deriv_circleAngularProfile`,
  `TorusEquidistribution.fourierCoeff_angularDerivOnCircle_zero`,
  `TorusEquidistribution.summable_norm_fourierCoeff_angularDerivOnCircle`.

## References

* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Polynomial
open scoped ENNReal

namespace TorusEquidistribution

/-! ### Algebraic tuples, torus points, and Galois orbits -/

section AlgebraicTuples

variable {ι : Type*}

/-- A tuple $\xi : \iota \to \mathbb{C}$ is an algebraic tuple if every coordinate $\xi_i$ is
algebraic over $\mathbb{Q}$. -/
def IsAlgebraicTuple (ξ : ι → ℂ) : Prop :=
  ∀ i, IsAlgebraic ℚ (ξ i)

/-- Definitional equality for `TorusEquidistribution.IsAlgebraicTuple`. -/
theorem isAlgebraicTuple_def (ξ : ι → ℂ) :
    IsAlgebraicTuple ξ = (∀ i, IsAlgebraic ℚ (ξ i)) :=
  (rfl)

@[simp, grind =]
theorem isAlgebraicTuple_iff (ξ : ι → ℂ) :
    IsAlgebraicTuple ξ ↔ ∀ i, IsAlgebraic ℚ (ξ i) :=
  Iff.rfl

/-- Over $\mathbb{Q}$, coordinatewise algebraicity coincides with coordinatewise integrality. -/
theorem isAlgebraicTuple_iff_forall_isIntegral (ξ : ι → ℂ) :
    IsAlgebraicTuple ξ ↔ ∀ i, IsIntegral ℚ (ξ i) := by
  simp_rw [isAlgebraicTuple_iff, isAlgebraic_iff_isIntegral]

/-- Every coordinate of an algebraic tuple is integral over $\mathbb{Q}$. -/
theorem IsAlgebraicTuple.isIntegral {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ) (i : ι) :
    IsIntegral ℚ (ξ i) :=
  (hξ i).isIntegral

/-- A tuple $\xi : \iota \to \mathbb{C}$ is an algebraic torus point if every coordinate is
algebraic over $\mathbb{Q}$ and nonzero. -/
def IsAlgebraicTorusPoint (ξ : ι → ℂ) : Prop :=
  ∀ i, IsAlgebraic ℚ (ξ i) ∧ ξ i ≠ 0

/-- Definitional equality for `TorusEquidistribution.IsAlgebraicTorusPoint`. -/
theorem isAlgebraicTorusPoint_def (ξ : ι → ℂ) :
    IsAlgebraicTorusPoint ξ = (∀ i, IsAlgebraic ℚ (ξ i) ∧ ξ i ≠ 0) :=
  (rfl)

@[simp, grind =]
theorem isAlgebraicTorusPoint_iff (ξ : ι → ℂ) :
    IsAlgebraicTorusPoint ξ ↔ ∀ i, IsAlgebraic ℚ (ξ i) ∧ ξ i ≠ 0 :=
  Iff.rfl

/-- Every algebraic torus point is an algebraic tuple. -/
theorem IsAlgebraicTorusPoint.isAlgebraicTuple {ξ : ι → ℂ} (hξ : IsAlgebraicTorusPoint ξ) :
    IsAlgebraicTuple ξ :=
  fun i ↦ (hξ i).1

/-- Every coordinate of an algebraic torus point is nonzero. -/
theorem IsAlgebraicTorusPoint.ne_zero {ξ : ι → ℂ} (hξ : IsAlgebraicTorusPoint ξ) (i : ι) :
    ξ i ≠ 0 :=
  (hξ i).2

/-- Characterization of `IsAlgebraicTorusPoint` via `IsAlgebraicTuple` and nonvanishing. -/
theorem isAlgebraicTorusPoint_iff_isAlgebraicTuple_and_ne_zero (ξ : ι → ℂ) :
    IsAlgebraicTorusPoint ξ ↔ IsAlgebraicTuple ξ ∧ ∀ i, ξ i ≠ 0 := by
  simp [IsAlgebraicTorusPoint, IsAlgebraicTuple, forall_and]

/-- Two complex embeddings of $\mathbb{Q}(\xi)$ that agree on every coordinate $\xi_i$ are
equal. -/
theorem injective_eval_adjoin_range (ξ : ι → ℂ) :
    Function.Injective
      (fun (σ : IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ) (i : ι) ↦
        σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩) := by
  intro σ₁ σ₂ h
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ξ)
  let E : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ K, σ₁ ⟨z, hz⟩ = σ₂ ⟨z, hz⟩}
      add_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ ↦ ⟨K.add_mem ha hb, by
        change σ₁ (⟨_, ha⟩ + ⟨_, hb⟩) = σ₂ (⟨_, ha⟩ + ⟨_, hb⟩)
        rw [map_add, map_add, ea, eb]⟩
      zero_mem' := ⟨K.zero_mem, by
        change σ₁ 0 = σ₂ 0
        rw [map_zero, map_zero]⟩
      mul_mem' := fun ⟨ha, ea⟩ ⟨hb, eb⟩ ↦ ⟨K.mul_mem ha hb, by
        change σ₁ (⟨_, ha⟩ * ⟨_, hb⟩) = σ₂ (⟨_, ha⟩ * ⟨_, hb⟩)
        rw [map_mul, map_mul, ea, eb]⟩
      one_mem' := ⟨K.one_mem, by
        change σ₁ 1 = σ₂ 1
        rw [map_one, map_one]⟩
      inv_mem' := fun x ⟨ha, ea⟩ ↦ ⟨K.inv_mem ha, by
        change σ₁ (⟨x, ha⟩⁻¹) = σ₂ (⟨x, ha⟩⁻¹)
        rw [map_inv₀, map_inv₀, ea]⟩
      algebraMap_mem' := fun q ↦ ⟨K.algebraMap_mem q, by
        change σ₁ (q : K) = σ₂ (q : K)
        rw [map_ratCast, map_ratCast]⟩ }
  have hle : K ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i), congr_fun h i⟩
  ext x
  obtain ⟨hx, heq⟩ := hle x.property
  have hx' : (⟨(x : ℂ), hx⟩ : K) = x := Subtype.ext rfl
  rwa [hx'] at heq

end AlgebraicTuples

section AdjoinNumberField

variable {ι : Type*} [Finite ι]

/-- The intermediate field $\mathbb{Q}(\xi)$ generated by a finite algebraic tuple
$\xi : \iota \to \mathbb{C}$ is finite-dimensional over $\mathbb{Q}$. -/
theorem finiteDimensional_adjoin_range {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ξ)) :=
  IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hξ i).isIntegral)

/-- The intermediate field $\mathbb{Q}(\xi)$ generated by a finite algebraic tuple
$\xi : \iota \to \mathbb{C}$ is a number field. -/
theorem numberField_adjoin_range {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ) :
    NumberField (IntermediateField.adjoin ℚ (Set.range ξ)) :=
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ξ)) :=
    finiteDimensional_adjoin_range hξ
  {}

end AdjoinNumberField

section GaloisOrbit

variable {ι : Type*} [Fintype ι]

/-- The Galois orbit of a finite tuple $\xi : \iota \to \mathbb{C}$ over $\mathbb{Q}$: when every
coordinate is algebraic over $\mathbb{Q}$, this is the image of all complex embeddings
$\sigma : \mathbb{Q}(\xi) \hookrightarrow \mathbb{C}$ acting coordinatewise on $\xi$; otherwise it
defaults to the singleton $\{\xi\}$. -/
noncomputable def galoisOrbit (ξ : ι → ℂ) : Finset (ι → ℂ) := by
  classical
  exact if h : ∀ i, IsIntegral ℚ (ξ i) then
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ξ)
    have : FiniteDimensional ℚ K :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact h i)
    have : NumberField K := {}
    (Finset.univ : Finset (K →+* ℂ)).image
      (fun σ i ↦ σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩)
  else
    {ξ}

/-- For a tuple failing `IsAlgebraicTuple`, `galoisOrbit ξ` is `{ξ}`. -/
theorem galoisOrbit_of_not_isAlgebraicTuple {ξ : ι → ℂ} (hξ : ¬ IsAlgebraicTuple ξ) :
    galoisOrbit ξ = {ξ} := by
  classical
  have h : ¬ ∀ i, IsIntegral ℚ (ξ i) := by
    rwa [← isAlgebraicTuple_iff_forall_isIntegral]
  rw [galoisOrbit]
  split_ifs
  rfl

/-- Explicit image description of `galoisOrbit ξ` for an algebraic tuple $\xi$. -/
theorem galoisOrbit_eq_image_embeddings {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ)
    [Fintype (IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ)] :
    galoisOrbit ξ =
      (Finset.univ : Finset (IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ)).image
        (fun σ i ↦ σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩) := by
  classical
  have h : ∀ i, IsIntegral ℚ (ξ i) := (isAlgebraicTuple_iff_forall_isIntegral ξ).mp hξ
  rw [galoisOrbit]
  split_ifs
  ext z
  simp

/-- Membership in `galoisOrbit ξ` for an algebraic tuple $\xi$ is given by complex embeddings of
$\mathbb{Q}(\xi)$. -/
theorem mem_galoisOrbit_iff_exists_embedding {ξ z : ι → ℂ} (hξ : IsAlgebraicTuple ξ) :
    z ∈ galoisOrbit ξ ↔
      ∃ σ : IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ,
        z = fun i ↦ σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩ := by
  classical
  have : NumberField (IntermediateField.adjoin ℚ (Set.range ξ)) := numberField_adjoin_range hξ
  rw [galoisOrbit_eq_image_embeddings hξ, Finset.mem_image]
  simp [eq_comm]

/-- Every tuple $\xi : \iota \to \mathbb{C}$ belongs to its own Galois orbit. -/
theorem mem_galoisOrbit_self (ξ : ι → ℂ) : ξ ∈ galoisOrbit ξ := by
  by_cases hξ : IsAlgebraicTuple ξ
  · rw [mem_galoisOrbit_iff_exists_embedding hξ]
    exact ⟨(IntermediateField.adjoin ℚ (Set.range ξ)).val, rfl⟩
  · rw [galoisOrbit_of_not_isAlgebraicTuple hξ, Finset.mem_singleton]

/-- The Galois orbit of any tuple $\xi : \iota \to \mathbb{C}$ is nonempty. -/
theorem galoisOrbit_nonempty (ξ : ι → ℂ) : (galoisOrbit ξ).Nonempty :=
  ⟨ξ, mem_galoisOrbit_self ξ⟩

/-- Every element of the Galois orbit of an algebraic torus point is an algebraic torus point. -/
theorem IsAlgebraicTorusPoint.of_mem_galoisOrbit {ξ z : ι → ℂ} (hξ : IsAlgebraicTorusPoint ξ)
    (hz : z ∈ galoisOrbit ξ) : IsAlgebraicTorusPoint z := by
  obtain ⟨σ, rfl⟩ := (mem_galoisOrbit_iff_exists_embedding hξ.isAlgebraicTuple).mp hz
  have : NumberField (IntermediateField.adjoin ℚ (Set.range ξ)) :=
    numberField_adjoin_range hξ.isAlgebraicTuple
  intro i
  set x : IntermediateField.adjoin ℚ (Set.range ξ) :=
    ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have hx0 : x ≠ 0 := fun h ↦ hξ.ne_zero i (congrArg Subtype.val h)
  have hmin : minpoly ℚ (σ x) = minpoly ℚ x :=
    minpoly.algHom_eq σ.toRatAlgHom σ.injective x
  have halg : IsAlgebraic ℚ (σ x) := by
    rw [isAlgebraic_iff_isIntegral, ← minpoly.ne_zero_iff, hmin]
    exact minpoly.ne_zero (.of_finite ℚ x)
  exact ⟨halg, (map_ne_zero σ).mpr hx0⟩

/-- For an algebraic tuple $\xi$, the cardinality of `galoisOrbit ξ` equals the field degree
$[\mathbb{Q}(\xi) : \mathbb{Q}]$. -/
theorem card_galoisOrbit_eq_finrank {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ) :
    (galoisOrbit ξ).card = Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range ξ)) := by
  classical
  have : NumberField (IntermediateField.adjoin ℚ (Set.range ξ)) := numberField_adjoin_range hξ
  rw [galoisOrbit_eq_image_embeddings hξ,
    Finset.card_image_of_injective _ (injective_eval_adjoin_range ξ), Finset.card_univ,
    NumberField.Embeddings.card]

/-- The Galois orbit of any tuple $\xi : \iota \to \mathbb{C}$ has positive cardinality. -/
theorem card_galoisOrbit_pos (ξ : ι → ℂ) : 0 < (galoisOrbit ξ).card :=
  Finset.card_pos.mpr (galoisOrbit_nonempty ξ)

/-- Summing a function over `galoisOrbit ξ` for an algebraic tuple $\xi$ coincides with summing
over all complex embeddings $\sigma : \mathbb{Q}(\xi) \hookrightarrow \mathbb{C}$. -/
theorem sum_galoisOrbit_eq_sum_embeddings {M : Type*} [AddCommMonoid M] {ξ : ι → ℂ}
    (hξ : IsAlgebraicTuple ξ)
    [Fintype (IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ)] (f : (ι → ℂ) → M) :
    ∑ z ∈ galoisOrbit ξ, f z =
      ∑ σ : (IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ),
        f (fun i ↦ σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩) := by
  classical
  rw [galoisOrbit_eq_image_embeddings hξ,
    Finset.sum_image (fun _ _ _ _ h ↦ injective_eval_adjoin_range ξ h)]

end GaloisOrbit

/-! ### One-dimensional and two-dimensional power-pair orbit bridges -/

section LowDimBridges

private lemma nodup_aroots_minpoly {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ((minpoly ℚ α).aroots ℂ).Nodup :=
  nodup_roots ((minpoly.irreducible hα.isIntegral).separable.map)

private lemma card_aroots_minpoly :
    ∀ α : ℂ, ((minpoly ℚ α).aroots ℂ).card = (minpoly ℚ α).natDegree := by
  intro α
  rw [aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

private lemma card_aroots_toFinset_minpoly {α : ℂ} (hα : IsAlgebraic ℚ α) :
    ((minpoly ℚ α).aroots ℂ).toFinset.card = (minpoly ℚ α).natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_aroots_minpoly hα), card_aroots_minpoly α]

private lemma image_eval_embeddings_eq_aroots {K : Type*} [Field K] [NumberField K]
    [Fintype (K →+* ℂ)] (x : K) {α : ℂ} (hx : minpoly ℚ x = minpoly ℚ α) :
    (Finset.univ : Finset (K →+* ℂ)).image (fun σ ↦ σ x) = ((minpoly ℚ α).aroots ℂ).toFinset := by
  ext β
  have hrange := NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x
  rw [hx, Polynomial.rootSet_def, aroots_def] at hrange
  have hmem : β ∈ Set.range (fun σ : K →+* ℂ ↦ σ x) ↔
      β ∈ (((minpoly ℚ α).aroots ℂ).toFinset : Set ℂ) := by
    rw [aroots_def, ← hrange]
  simpa using hmem

/-- Evaluating at coordinate $0$ carries the one-dimensional Galois orbit
`galoisOrbit (fun _ : Fin 1 ↦ α)` onto the complex conjugates
`((minpoly ℚ α).aroots ℂ).toFinset`. -/
theorem image_eval_zero_galoisOrbit_fin_one {α : ℂ} (hα : IsAlgebraic ℚ α) :
    (galoisOrbit (fun _ : Fin 1 ↦ α)).image (fun z ↦ z 0) =
      ((minpoly ℚ α).aroots ℂ).toFinset := by
  classical
  have hξ : IsAlgebraicTuple (fun _ : Fin 1 ↦ α) := fun _ ↦ hα
  let K := IntermediateField.adjoin ℚ (Set.range (fun _ : Fin 1 ↦ α))
  have : NumberField K := numberField_adjoin_range hξ
  let x : K := ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self 0)⟩
  have hmin : minpoly ℚ x = minpoly ℚ α :=
    (minpoly.algHom_eq K.val.toRatAlgHom K.val.injective x).symm
  rw [galoisOrbit_eq_image_embeddings hξ, Finset.image_image]
  exact image_eval_embeddings_eq_aroots x hmin

/-- For an algebraic number $\alpha \in \mathbb{C}$, the one-dimensional Galois orbit
`galoisOrbit (fun _ : Fin 1 ↦ α)` is the image of `((minpoly ℚ α).aroots ℂ).toFinset` under
constant `Fin 1`-tuples. -/
theorem galoisOrbit_fin_one {α : ℂ} (hα : IsAlgebraic ℚ α) :
    galoisOrbit (fun _ : Fin 1 ↦ α) =
      (((minpoly ℚ α).aroots ℂ).toFinset).image (fun β (_ : Fin 1) ↦ β) := by
  ext z
  rw [← image_eval_zero_galoisOrbit_fin_one hα, Finset.mem_image]
  constructor
  · intro hz
    refine ⟨z 0, Finset.mem_image_of_mem _ hz, ?_⟩
    ext i
    fin_cases i
    rfl
  · rintro ⟨β, hβ, rfl⟩
    rcases Finset.mem_image.mp hβ with ⟨w, hw, rfl⟩
    have hwz : w = fun _ : Fin 1 ↦ w 0 := by
      ext i
      fin_cases i
      rfl
    rwa [← hwz]

/-- Evaluation at $0$ defines a bijection from `galoisOrbit (fun _ : Fin 1 ↦ α)` onto the finite
set of complex conjugates of an algebraic number $\alpha \in \mathbb{C}$. -/
theorem bijOn_eval_zero_galoisOrbit_fin_one {α : ℂ} (hα : IsAlgebraic ℚ α) :
    Set.BijOn (fun z : Fin 1 → ℂ ↦ z 0)
      (galoisOrbit (fun _ : Fin 1 ↦ α) : Set (Fin 1 → ℂ))
      (((minpoly ℚ α).aroots ℂ).toFinset : Set ℂ) := by
  refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [← image_eval_zero_galoisOrbit_fin_one hα]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hz))
  · ext i
    fin_cases i
    exact h
  · rw [← image_eval_zero_galoisOrbit_fin_one hα, Finset.coe_image] at hβ
    exact hβ

/-- For an algebraic number $\alpha \in \mathbb{C}$, `galoisOrbit (fun _ : Fin 1 ↦ α)` has
cardinality $\deg_{\mathbb{Q}}(\alpha)$. -/
theorem card_galoisOrbit_fin_one {α : ℂ} (hα : IsAlgebraic ℚ α) :
    (galoisOrbit (fun _ : Fin 1 ↦ α)).card = (minpoly ℚ α).natDegree := by
  rw [galoisOrbit_fin_one hα, Finset.card_image_of_injective _ (fun _ _ h ↦ congr_fun h 0),
    card_aroots_toFinset_minpoly hα]

/-- For an algebraic number $\alpha \in \mathbb{C}$ and $m \in \mathbb{N}$, the two-dimensional
Galois orbit of `![α, α ^ m]` is the image of the conjugates $\beta$ of $\alpha$ under
$\beta \mapsto (\beta, \beta^m)$. -/
theorem galoisOrbit_pair_pow {α : ℂ} (hα : IsAlgebraic ℚ α) (m : ℕ) :
    galoisOrbit ![α, α ^ m] =
      (((minpoly ℚ α).aroots ℂ).toFinset).image (fun β ↦ ![β, β ^ m]) := by
  have hξ : IsAlgebraicTuple ![α, α ^ m] := by
    intro i
    fin_cases i
    · exact hα
    · exact (hα.isIntegral.pow m).isAlgebraic
  let K := IntermediateField.adjoin ℚ (Set.range ![α, α ^ m])
  have : NumberField K := numberField_adjoin_range hξ
  let x₀ : K := ⟨α, IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩⟩
  have hmin : minpoly ℚ x₀ = minpoly ℚ α :=
    (minpoly.algHom_eq K.val.toRatAlgHom K.val.injective x₀).symm
  have hfun : (fun (σ : K →+* ℂ) (i : Fin 2) ↦
      σ ⟨![α, α ^ m] i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩) =
      (fun β ↦ ![β, β ^ m]) ∘ (fun σ : K →+* ℂ ↦ σ x₀) := by
    ext σ i
    rcases i with ⟨_ | ⟨_ | k, hk⟩, hi⟩
    · rfl
    · change σ ⟨![α, α ^ m] 1, _⟩ = (σ x₀) ^ m
      have hx₁ :
          (⟨![α, α ^ m] 1, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self 1)⟩ : K) =
            x₀ ^ m := by
        ext
        simp [x₀]
      rw [hx₁, map_pow]
    · omega
  rw [galoisOrbit_eq_image_embeddings hξ, hfun, ← Finset.image_image,
    image_eval_embeddings_eq_aroots x₀ hmin]

/-- Evaluation at coordinate $0$ defines a bijection from `galoisOrbit ![α, α ^ m]` onto
`((minpoly ℚ α).aroots ℂ).toFinset` for algebraic $\alpha \in \mathbb{C}$. -/
theorem bijOn_eval_zero_galoisOrbit_pair_pow {α : ℂ} (hα : IsAlgebraic ℚ α) (m : ℕ) :
    Set.BijOn (fun z : Fin 2 → ℂ ↦ z 0)
      (galoisOrbit ![α, α ^ m] : Set (Fin 2 → ℂ))
      (((minpoly ℚ α).aroots ℂ).toFinset : Set ℂ) := by
  rw [galoisOrbit_pair_pow hα m]
  refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun β hβ ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨β, hβ, rfl⟩
    exact Finset.mem_coe.mpr hβ
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₁) with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz₂) with ⟨β₂, _, rfl⟩
    simp only [Matrix.cons_val_zero] at h
    rw [h]
  · exact ⟨![β, β ^ m],
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hβ)), rfl⟩

/-- For an algebraic number $\alpha \in \mathbb{C}$ and $m \in \mathbb{N}$,
`galoisOrbit ![α, α ^ m]` has cardinality $\deg_{\mathbb{Q}}(\alpha)$. -/
theorem card_galoisOrbit_pair_pow {α : ℂ} (hα : IsAlgebraic ℚ α) (m : ℕ) :
    (galoisOrbit ![α, α ^ m]).card = (minpoly ℚ α).natDegree := by
  rw [galoisOrbit_pair_pow hα m,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using congr_fun h 0),
    card_aroots_toFinset_minpoly hα]

end LowDimBridges

/-! ### Galois orbit averages -/

section GaloisOrbitAverage

variable {ι : Type*} [Fintype ι]

/-- Normalized average of a real observable $\varphi : (\iota \to \mathbb{C}) \to \mathbb{R}$
over the Galois orbit of $\xi : \iota \to \mathbb{C}$. -/
noncomputable def galoisOrbitAverage (ξ : ι → ℂ) (φ : (ι → ℂ) → ℝ) : ℝ :=
  ((galoisOrbit ξ).card : ℝ)⁻¹ * ∑ z ∈ galoisOrbit ξ, φ z

/-- Definitional formula for `TorusEquidistribution.galoisOrbitAverage`. -/
theorem galoisOrbitAverage_def (ξ : ι → ℂ) (φ : (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ φ = ((galoisOrbit ξ).card : ℝ)⁻¹ * ∑ z ∈ galoisOrbit ξ, φ z :=
  (rfl)

@[simp]
theorem galoisOrbitAverage_const (ξ : ι → ℂ) (c : ℝ) :
    galoisOrbitAverage ξ (fun _ ↦ c) = c := by
  have hc : ((galoisOrbit ξ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_galoisOrbit_pos ξ).ne'
  simp [galoisOrbitAverage, hc]

/-- Pointwise agreement on `galoisOrbit ξ` preserves `galoisOrbitAverage ξ`. -/
theorem galoisOrbitAverage_congr {ξ : ι → ℂ} {φ ψ : (ι → ℂ) → ℝ}
    (h : ∀ z ∈ galoisOrbit ξ, φ z = ψ z) :
    galoisOrbitAverage ξ φ = galoisOrbitAverage ξ ψ := by
  rw [galoisOrbitAverage, galoisOrbitAverage, Finset.sum_congr rfl h]

/-- Additivity of `galoisOrbitAverage`. -/
theorem galoisOrbitAverage_add (ξ : ι → ℂ) (φ ψ : (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ (fun z ↦ φ z + ψ z) =
      galoisOrbitAverage ξ φ + galoisOrbitAverage ξ ψ := by
  rw [galoisOrbitAverage, Finset.sum_add_distrib, mul_add]
  rfl

/-- Negation commutes with `galoisOrbitAverage`. -/
theorem galoisOrbitAverage_neg (ξ : ι → ℂ) (φ : (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ (fun z ↦ -φ z) = -galoisOrbitAverage ξ φ := by
  rw [galoisOrbitAverage, Finset.sum_neg_distrib, mul_neg]
  rfl

/-- Subtraction linearity of `galoisOrbitAverage`. -/
theorem galoisOrbitAverage_sub (ξ : ι → ℂ) (φ ψ : (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ (fun z ↦ φ z - ψ z) =
      galoisOrbitAverage ξ φ - galoisOrbitAverage ξ ψ := by
  simp only [sub_eq_add_neg, galoisOrbitAverage_add, galoisOrbitAverage_neg]

/-- Scalar multiplication commutes with `galoisOrbitAverage`. -/
theorem galoisOrbitAverage_const_mul (ξ : ι → ℂ) (c : ℝ) (φ : (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ (fun z ↦ c * φ z) = c * galoisOrbitAverage ξ φ := by
  rw [galoisOrbitAverage, ← Finset.mul_sum, ← mul_assoc,
    mul_comm ((galoisOrbit ξ).card : ℝ)⁻¹ c, mul_assoc]
  rfl

/-- Finite sums commute with `galoisOrbitAverage`. -/
theorem galoisOrbitAverage_sum {α : Type*} (s : Finset α) (ξ : ι → ℂ)
    (f : α → (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ (fun z ↦ ∑ a ∈ s, f a z) = ∑ a ∈ s, galoisOrbitAverage ξ (f a) := by
  rw [galoisOrbitAverage, Finset.sum_comm, Finset.mul_sum]
  rfl

/-- Monotonicity of `galoisOrbitAverage` for observables ordered on `galoisOrbit ξ`. -/
theorem galoisOrbitAverage_mono {ξ : ι → ℂ} {φ ψ : (ι → ℂ) → ℝ}
    (h : ∀ z ∈ galoisOrbit ξ, φ z ≤ ψ z) :
    galoisOrbitAverage ξ φ ≤ galoisOrbitAverage ξ ψ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

/-- Nonnegativity of `galoisOrbitAverage` for observables nonnegative on `galoisOrbit ξ`. -/
theorem galoisOrbitAverage_nonneg {ξ : ι → ℂ} {φ : (ι → ℂ) → ℝ}
    (h : ∀ z ∈ galoisOrbit ξ, 0 ≤ φ z) :
    0 ≤ galoisOrbitAverage ξ φ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg h)

/-- Triangle inequality for `galoisOrbitAverage`. -/
theorem abs_galoisOrbitAverage_le (ξ : ι → ℂ) (φ : (ι → ℂ) → ℝ) :
    |galoisOrbitAverage ξ φ| ≤ galoisOrbitAverage ξ (fun z ↦ |φ z|) := by
  rw [galoisOrbitAverage, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Embedding-sum expression for `galoisOrbitAverage` on an algebraic tuple $\xi$. -/
theorem galoisOrbitAverage_eq_sum_embeddings {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ)
    [Fintype (IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ)] (φ : (ι → ℂ) → ℝ) :
    galoisOrbitAverage ξ φ =
      (Module.finrank ℚ (IntermediateField.adjoin ℚ (Set.range ξ)) : ℝ)⁻¹ *
        ∑ σ : (IntermediateField.adjoin ℚ (Set.range ξ) →+* ℂ),
          φ (fun i ↦ σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩) := by
  rw [galoisOrbitAverage, card_galoisOrbit_eq_finrank hξ, sum_galoisOrbit_eq_sum_embeddings hξ]

/-- One-dimensional Galois orbit average formula over the complex roots of
$\mathrm{minpoly}_{\mathbb{Q}}(\alpha)$. -/
theorem galoisOrbitAverage_fin_one {α : ℂ} (hα : IsAlgebraic ℚ α) (φ : (Fin 1 → ℂ) → ℝ) :
    galoisOrbitAverage (fun _ : Fin 1 ↦ α) φ =
      ((minpoly ℚ α).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ α).aroots ℂ).toFinset, φ (fun _ ↦ β) := by
  classical
  rw [galoisOrbitAverage, card_galoisOrbit_fin_one hα, galoisOrbit_fin_one hα,
    Finset.sum_image (fun _ _ _ _ h ↦ congr_fun h 0)]

/-- Two-dimensional Galois orbit average formula for the power pair $(\alpha, \alpha^m)$ over the
complex roots of $\mathrm{minpoly}_{\mathbb{Q}}(\alpha)$. -/
theorem galoisOrbitAverage_pair_pow {α : ℂ} (hα : IsAlgebraic ℚ α) (m : ℕ)
    (φ : (Fin 2 → ℂ) → ℝ) :
    galoisOrbitAverage ![α, α ^ m] φ =
      ((minpoly ℚ α).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ α).aroots ℂ).toFinset, φ ![β, β ^ m] := by
  classical
  rw [galoisOrbitAverage, card_galoisOrbit_pair_pow hα m, galoisOrbit_pair_pow hα m,
    Finset.sum_image (fun _ _ _ _ h ↦ by simpa using congr_fun h 0)]

end GaloisOrbitAverage

/-! ### Unit-torus embedding, Haar averages, probability measures, and affine Weil height -/

section TorusEmbedAndMeasures

/-- Coordinatewise embedding of the additive unit torus $(\mathbb{R}/\mathbb{Z})^\iota$ onto the
unit polycircle $(S^1)^\iota \subseteq \mathbb{C}^\iota$ via
$e(\theta_i) = \exp(2\pi i \theta_i)$. -/
noncomputable def torusEmbed (ι : Type*) (θ : UnitAddTorus ι) : ι → ℂ :=
  fun i ↦ (AddCircle.fourier 1 (θ i) : ℂ)

/-- Definitional formula for `TorusEquidistribution.torusEmbed`. -/
theorem torusEmbed_def (ι : Type*) (θ : UnitAddTorus ι) :
    torusEmbed ι θ = fun i ↦ (AddCircle.fourier 1 (θ i) : ℂ) :=
  (rfl)

@[simp, grind =]
theorem torusEmbed_apply {ι : Type*} (θ : UnitAddTorus ι) (i : ι) :
    torusEmbed ι θ i = AddCircle.fourier 1 (θ i) :=
  (rfl)

/-- Every coordinate of `torusEmbed ι θ` has unit modulus. -/
@[grind =]
theorem norm_torusEmbed_apply {ι : Type*} (θ : UnitAddTorus ι) (i : ι) :
    ‖torusEmbed ι θ i‖ = 1 := by
  rw [torusEmbed_apply, AddCircle.fourier_apply]
  exact Circle.norm_coe _

/-- Every coordinate of `torusEmbed ι θ` is nonzero. -/
theorem torusEmbed_apply_ne_zero {ι : Type*} (θ : UnitAddTorus ι) (i : ι) :
    torusEmbed ι θ i ≠ 0 := by
  rw [torusEmbed_apply, AddCircle.fourier_apply]
  exact Circle.coe_ne_zero _

@[simp]
theorem torusEmbed_zero (ι : Type*) : torusEmbed ι 0 = 1 := by
  ext i
  simp [torusEmbed_apply, AddCircle.fourier_apply]

/-- Additivity-to-multiplicativity identity for `torusEmbed`. -/
theorem torusEmbed_add {ι : Type*} (θ₁ θ₂ : UnitAddTorus ι) :
    torusEmbed ι (θ₁ + θ₂) = torusEmbed ι θ₁ * torusEmbed ι θ₂ := by
  ext i
  simp only [torusEmbed_apply, Pi.add_apply, Pi.mul_apply, AddCircle.fourier_apply, one_smul,
    AddCircle.toCircle_add, Circle.coe_mul]

/-- Integer powers of coordinates of `torusEmbed` evaluate the corresponding Fourier
characters. -/
theorem torusEmbed_apply_zpow {ι : Type*} (θ : UnitAddTorus ι) (i : ι) (n : ℤ) :
    (torusEmbed ι θ i) ^ n = AddCircle.fourier n (θ i) := by
  simp only [torusEmbed_apply, AddCircle.fourier_apply, one_smul, ← Circle.coe_zpow,
    AddCircle.toCircle_zsmul]

/-- Continuity of `torusEmbed ι : UnitAddTorus ι → (ι → ℂ)`. -/
@[fun_prop]
theorem continuous_torusEmbed (ι : Type*) : Continuous (torusEmbed ι) :=
  continuous_pi fun i ↦ (AddCircle.fourier 1).continuous.comp (continuous_apply i)

/-- Measurability of `torusEmbed ι : UnitAddTorus ι → (ι → ℂ)`. -/
@[fun_prop]
theorem measurable_torusEmbed (ι : Type*) : Measurable (torusEmbed ι) :=
  Measurable.of_eval fun i ↦ (AddCircle.fourier 1).continuous.measurable.comp
      (measurable_pi_apply i)

/-- Pushforward of the Haar probability measure on `UnitAddTorus ι` to $\iota \to \mathbb{C}$
along `torusEmbed ι`. -/
noncomputable def torusHaarMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  Measure.map (torusEmbed ι) volume

/-- Definitional formula for `TorusEquidistribution.torusHaarMeasure`. -/
theorem torusHaarMeasure_def (ι : Type*) [Fintype ι] :
    torusHaarMeasure ι = Measure.map (torusEmbed ι) volume :=
  (rfl)

/-- The pushforward Haar measure `torusHaarMeasure ι` is a probability measure on
$\iota \to \mathbb{C}$. -/
instance instIsProbabilityMeasureTorusHaarMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (torusHaarMeasure ι) := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (measurable_torusEmbed ι).aemeasurable).mpr this

variable {ι : Type*} [Fintype ι]

/-- Haar integral of a Laurent monomial $\prod_i z_i^{a_i}$ over `UnitAddTorus ι`: $1$ at $a = 0$
and $0$ for $a \neq 0$. -/
theorem integral_torusEmbed_monomial (a : ι → ℤ) :
    ∫ θ : UnitAddTorus ι, (∏ i, (torusEmbed ι θ i) ^ (a i)) = if a = 0 then 1 else 0 := by
  classical
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    set t₀ : ℝ := (2 * (a i₀ : ℝ))⁻¹
    set η : UnitAddTorus ι := Pi.single i₀ (t₀ : UnitAddCircle)
    have hη_i₀ : AddCircle.fourier (a i₀) (η i₀) = -1 := by
      simp only [η, Pi.single_eq_same, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
      have ha_ne : (a i₀ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (a i₀ : ℂ) * (t₀ : ℂ) =
          (Real.pi : ℂ) * Complex.I := by
        simp only [t₀, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Complex.ofReal_intCast]
        field_simp
      rw [hexp, Complex.exp_pi_mul_I]
    have hshift : ∀ θ : UnitAddTorus ι,
        (∏ i, (torusEmbed ι (θ + η) i) ^ (a i)) =
          -(∏ i, (torusEmbed ι θ i) ^ (a i)) := by
      intro θ
      have hterm : ∀ i : ι, (torusEmbed ι (θ + η) i) ^ (a i) =
          (if i = i₀ then -1 else 1) * (torusEmbed ι θ i) ^ (a i) := by
        intro i
        rw [torusEmbed_add, Pi.mul_apply, mul_zpow]
        by_cases hi : i = i₀
        · subst hi
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, torusEmbed_apply_zpow η i, hη_i₀,
            mul_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, one_mul, torusEmbed_apply_zpow η i]
          simp [η, Pi.single_eq_of_ne hi]
      simp_rw [hterm, Finset.prod_mul_distrib]
      have hprod_sign : (∏ i : ι, (if i = i₀ then (-1 : ℂ) else 1)) = -1 := by
        simp [Finset.prod_ite_eq']
      rw [hprod_sign, neg_one_mul]
    set I : ℂ := ∫ θ : UnitAddTorus ι, (∏ i, (torusEmbed ι θ i) ^ (a i))
    have hI : I = -I := by
      calc I = ∫ θ : UnitAddTorus ι, (∏ i, (torusEmbed ι (θ + η) i) ^ (a i)) :=
            (integral_add_right_eq_self _ η).symm
        _ = ∫ θ : UnitAddTorus ι, -(∏ i, (torusEmbed ι θ i) ^ (a i)) := by
            simp_rw [hshift]
        _ = -I := integral_neg _
    linear_combination (1 / 2 : ℂ) * hI

/-- Average of an observable $\varphi : (\iota \to \mathbb{C}) \to \mathbb{R}$ over the unit torus
with respect to Haar probability measure. -/
noncomputable def torusAverage (φ : (ι → ℂ) → ℝ) : ℝ :=
  ∫ θ : UnitAddTorus ι, φ (torusEmbed ι θ)

/-- Definitional formula for `TorusEquidistribution.torusAverage`. -/
theorem torusAverage_def (φ : (ι → ℂ) → ℝ) :
    torusAverage φ = ∫ θ : UnitAddTorus ι, φ (torusEmbed ι θ) :=
  (rfl)

@[simp]
theorem torusAverage_const (c : ℝ) : torusAverage (ι := ι) (fun _ ↦ c) = c := by
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  simp [torusAverage]

/-- Scalar multiplication commutes with `torusAverage`. -/
theorem torusAverage_const_mul (c : ℝ) (φ : (ι → ℂ) → ℝ) :
    torusAverage (fun z ↦ c * φ z) = c * torusAverage φ :=
  integral_const_mul c _

/-- Normalized empirical probability measure supported on `galoisOrbit ξ` in
$\mathbb{C}^\iota$. -/
noncomputable def galoisOrbitMeasure (ξ : ι → ℂ) : Measure (ι → ℂ) :=
  ((galoisOrbit ξ).card : ℝ≥0∞)⁻¹ • ∑ z ∈ galoisOrbit ξ, Measure.dirac z

/-- Definitional formula for `TorusEquidistribution.galoisOrbitMeasure`. -/
theorem galoisOrbitMeasure_def (ξ : ι → ℂ) :
    galoisOrbitMeasure ξ =
      ((galoisOrbit ξ).card : ℝ≥0∞)⁻¹ • ∑ z ∈ galoisOrbit ξ, Measure.dirac z :=
  (rfl)

/-- The normalized Galois orbit measure `galoisOrbitMeasure ξ` is a probability measure on
$\iota \to \mathbb{C}$. -/
instance instIsProbabilityMeasureGaloisOrbitMeasure (ξ : ι → ℂ) :
    IsProbabilityMeasure (galoisOrbitMeasure ξ) where
  measure_univ := by
    have h0 : ((galoisOrbit ξ).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_galoisOrbit_pos ξ).ne'
    have htop : ((galoisOrbit ξ).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp [galoisOrbitMeasure, ENNReal.inv_mul_cancel h0 htop]

/-- Integrating any real-valued observable against `galoisOrbitMeasure ξ` recovers
`galoisOrbitAverage ξ`. -/
theorem integral_galoisOrbitMeasure (ξ : ι → ℂ) (φ : (ι → ℂ) → ℝ) :
    ∫ z, φ z ∂(galoisOrbitMeasure ξ) = galoisOrbitAverage ξ φ := by
  rw [galoisOrbitMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun z _ ↦ integrable_dirac (by simp)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, galoisOrbitAverage]
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ integral_dirac φ z

/-- Integrating an `AEStronglyMeasurable` real-valued observable against `torusHaarMeasure ι`
recovers `torusAverage`. -/
theorem integral_torusHaarMeasure_of_aestronglyMeasurable {φ : (ι → ℂ) → ℝ}
    (hφ : AEStronglyMeasurable φ (torusHaarMeasure ι)) :
    ∫ z, φ z ∂(torusHaarMeasure ι) = torusAverage φ :=
  integral_map (measurable_torusEmbed ι).aemeasurable hφ

/-- Integrating a continuous real-valued observable against `torusHaarMeasure ι` recovers
`torusAverage`. -/
theorem integral_torusHaarMeasure {φ : (ι → ℂ) → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂(torusHaarMeasure ι) = torusAverage φ :=
  integral_torusHaarMeasure_of_aestronglyMeasurable hφ.aestronglyMeasurable

/-! ### Universe-polymorphic affine logarithmic Weil height on $\iota \to \mathbb{C}$ -/

/-- Universe-polymorphic affine logarithmic Weil height of a finite tuple
$\xi : \iota \to \mathbb{C}$, defined as $\log H_{\mathrm{proj}}(1, \xi)$ via `Option ι`. -/
noncomputable def torusLogHeight (ξ : ι → ℂ) : ℝ :=
  Real.log (TauCeti.absoluteProjectiveTupleHeight (fun o : Option ι ↦ o.elim 1 ξ))

/-- Definitional formula for `TorusEquidistribution.torusLogHeight`. -/
theorem torusLogHeight_def (ξ : ι → ℂ) :
    torusLogHeight ξ =
      Real.log (TauCeti.absoluteProjectiveTupleHeight (fun o : Option ι ↦ o.elim 1 ξ)) :=
  (rfl)

/-- The affine logarithmic Weil height `torusLogHeight ξ` is always nonnegative. -/
theorem torusLogHeight_nonneg (ξ : ι → ℂ) : 0 ≤ torusLogHeight ξ :=
  Real.log_nonneg (TauCeti.one_le_absoluteProjectiveTupleHeight _)

@[simp]
theorem torusLogHeight_one : torusLogHeight (1 : ι → ℂ) = 0 := by
  have h : (fun o : Option ι ↦ o.elim 1 (1 : ι → ℂ)) = (1 : Option ι → ℂ) := by
    ext (_ | i) <;> rfl
  rw [torusLogHeight, h, TauCeti.absoluteProjectiveTupleHeight_one, Real.log_one]

/-- Coordinatewise $n$-th powers scale `torusLogHeight` by $n$. -/
theorem torusLogHeight_pow (ξ : ι → ℂ) (n : ℕ) :
    torusLogHeight (ξ ^ n) = n * torusLogHeight ξ := by
  have h : (fun o : Option ι ↦ o.elim 1 (ξ ^ n)) =
      (fun o : Option ι ↦ o.elim 1 ξ) ^ n := by
    ext (_ | i) <;> simp
  rw [torusLogHeight, h, TauCeti.absoluteProjectiveTupleHeight_pow, Real.log_pow, torusLogHeight]

/-- Every conjugate $z \in \mathrm{galoisOrbit}(\xi)$ has the same `torusLogHeight` as $\xi$. -/
theorem torusLogHeight_of_mem_galoisOrbit {ξ z : ι → ℂ} (hz : z ∈ galoisOrbit ξ) :
    torusLogHeight z = torusLogHeight ξ := by
  by_cases hξ : IsAlgebraicTuple ξ
  · obtain ⟨σ, rfl⟩ := (mem_galoisOrbit_iff_exists_embedding hξ).mp hz
    let K := IntermediateField.adjoin ℚ (Set.range ξ)
    let y : Option ι → K :=
      fun o ↦ o.elim 1 fun i ↦ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
    have hz_eq : (fun o : Option ι ↦ o.elim 1
        (fun i ↦ σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩)) =
        σ ∘ y := by
      ext (_ | i) <;> simp [y]
    have hξ_eq : (fun o : Option ι ↦ o.elim 1 ξ) = K.val.toRingHom ∘ y := by
      ext (_ | i) <;> simp [y]
    rw [torusLogHeight, torusLogHeight, hz_eq, hξ_eq, TauCeti.absoluteProjectiveTupleHeight_comp,
      TauCeti.absoluteProjectiveTupleHeight_comp]
  · rw [galoisOrbit_of_not_isAlgebraicTuple hξ, Finset.mem_singleton] at hz
    rw [hz]

/-- On `Fin N → ℂ`, `torusLogHeight` coincides with `TauCeti.absoluteLogHeightAff`. -/
theorem torusLogHeight_fin_eq_absoluteLogHeightAff {N : ℕ} (x : Fin N → ℂ) :
    torusLogHeight x = TauCeti.absoluteLogHeightAff x := by
  let e : Option (Fin N) ≃ Fin (N + 1) :=
    { toFun := fun o ↦ o.elim 0 Fin.succ
      invFun := Fin.cases none some
      left_inv := fun o ↦ by cases o <;> simp
      right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
  have h : (fun o : Option (Fin N) ↦ o.elim 1 x) = Fin.cons 1 x ∘ e := by
    ext (_ | i) <;> simp [e]
  rw [torusLogHeight, TauCeti.absoluteLogHeightAff_def, h,
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv]

/-- On `Fin 1 → ℂ`, `torusLogHeight (fun _ ↦ α)` coincides with `NumberField.absLogHeight₁ α`. -/
theorem torusLogHeight_fin_one (α : ℂ) :
    torusLogHeight (fun _ : Fin 1 ↦ α) = NumberField.absLogHeight₁ α := by
  have h : (fun _ : Fin 1 ↦ α) = ![α] := by
    ext i
    fin_cases i
    rfl
  rw [h, torusLogHeight_fin_eq_absoluteLogHeightAff, TauCeti.absoluteLogHeightAff_fin_one]

end TorusEmbedAndMeasures

/-! ### Strict torus sequences -/

section StrictTorusSeq

variable {ι : Type*} [Fintype ι]

/-- A sequence $\xi : \mathbb{N} \to \iota \to \mathbb{C}$ of algebraic torus points is strict if
every nontrivial Laurent monomial relation $\prod_i \xi_{n,i}^{a_i} = 1$ ($a \neq 0$) holds for at
most finitely many indices $n \in \mathbb{N}$. -/
def IsStrictTorusSeq (ξ : ℕ → ι → ℂ) : Prop :=
  (∀ n, IsAlgebraicTorusPoint (ξ n)) ∧
    ∀ a : ι → ℤ, a ≠ 0 → {n : ℕ | ∏ i, (ξ n i) ^ (a i) = 1}.Finite

/-- Definitional equality for `TorusEquidistribution.IsStrictTorusSeq`. -/
theorem isStrictTorusSeq_def (ξ : ℕ → ι → ℂ) :
    IsStrictTorusSeq ξ =
      ((∀ n, IsAlgebraicTorusPoint (ξ n)) ∧
        ∀ a : ι → ℤ, a ≠ 0 → {n : ℕ | ∏ i, (ξ n i) ^ (a i) = 1}.Finite) :=
  (rfl)

@[simp, grind =]
theorem isStrictTorusSeq_iff (ξ : ℕ → ι → ℂ) :
    IsStrictTorusSeq ξ ↔
      (∀ n, IsAlgebraicTorusPoint (ξ n)) ∧
        ∀ a : ι → ℤ, a ≠ 0 → {n : ℕ | ∏ i, (ξ n i) ^ (a i) = 1}.Finite :=
  Iff.rfl

/-- Every term of a strict torus sequence is an algebraic torus point. -/
theorem IsStrictTorusSeq.isAlgebraicTorusPoint {ξ : ℕ → ι → ℂ} (hξ : IsStrictTorusSeq ξ)
    (n : ℕ) : IsAlgebraicTorusPoint (ξ n) :=
  hξ.1 n

/-- Strictness of a torus sequence is preserved under passing to any strictly monotone
subsequence. -/
theorem IsStrictTorusSeq.comp_strictMono {ξ : ℕ → ι → ℂ} (hξ : IsStrictTorusSeq ξ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsStrictTorusSeq (ξ ∘ φ) :=
  ⟨fun n ↦ hξ.1 (φ n), fun a ha ↦ (hξ.2 a ha).preimage hφ.injective.injOn⟩

end StrictTorusSeq

section LowDimStrictTorusSeq

private lemma zpow_natAbs_eq_one_of_zpow_eq_one {z : ℂ} {k : ℤ} (h : z ^ k = 1) :
    z ^ k.natAbs = 1 := by
  rcases Int.natAbs_eq k with hk | hk
  · rw [hk, zpow_natCast] at h
    exact h
  · rw [hk, zpow_neg, zpow_natCast, inv_eq_one] at h
    exact h

private lemma natDegree_minpoly_le_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 0 < m)
    (hz : z ^ m = 1) : (minpoly ℚ z).natDegree ≤ m := by
  have hroot : Polynomial.aeval z (X ^ m - 1 : ℚ[X]) = 0 := by
    simp [hz]
  have hne : (X ^ m - 1 : ℚ[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hm (1 : ℚ)
  have hdvd : minpoly ℚ z ∣ (X ^ m - 1 : ℚ[X]) := minpoly.dvd ℚ z hroot
  exact (Polynomial.natDegree_le_of_dvd hdvd hne).trans (by compute_degree!)

/-- **One-dimensional automatic strictness.** Any sequence of nonzero algebraic numbers
$\alpha_n \in \mathbb{C}^\times$ with $\deg_{\mathbb{Q}}(\alpha_n) \to \infty$ defines a strict
sequence in the one-dimensional torus. -/
theorem isStrictTorusSeq_fin_one_of_tendsto_natDegree {α : ℕ → ℂ}
    (hα : ∀ n, IsAlgebraic ℚ (α n) ∧ α n ≠ 0)
    (hdeg : Filter.Tendsto (fun n ↦ (minpoly ℚ (α n)).natDegree) Filter.atTop Filter.atTop) :
    IsStrictTorusSeq (fun n (_ : Fin 1) ↦ α n) := by
  refine ⟨fun n _ ↦ hα n, fun a ha ↦ ?_⟩
  have hk0 : a 0 ≠ 0 := fun h0 ↦ ha (by ext i; fin_cases i; exact h0)
  have hm : 0 < (a 0).natAbs := Int.natAbs_pos.mpr hk0
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdeg.eventually_gt_atTop (a 0).natAbs)
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.prod_univ_one] at hn
  have hle : (minpoly ℚ (α n)).natDegree ≤ (a 0).natAbs :=
    natDegree_minpoly_le_of_pow_eq_one hm (zpow_natAbs_eq_one_of_zpow_eq_one hn)
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra! hge
  exact (hle.trans_lt (hN n hge)).false

/-- **Two-dimensional power-pair strictness.** If each $\alpha_n \in \mathbb{C}^\times$ is
algebraic and not a root of unity, and $d_n \to \infty$, then the sequence of pairs
$(\alpha_n, \alpha_n^{d_n})$ is a strict sequence in $(\mathbb{C}^\times)^2$. -/
theorem isStrictTorusSeq_pair_pow {α : ℕ → ℂ} {d : ℕ → ℕ}
    (hα : ∀ n, IsAlgebraic ℚ (α n) ∧ α n ≠ 0 ∧ ∀ k : ℕ, 0 < k → α n ^ k ≠ 1)
    (hd : Filter.Tendsto d Filter.atTop Filter.atTop) :
    IsStrictTorusSeq (fun n ↦ ![α n, (α n) ^ (d n)]) := by
  refine ⟨fun n i ↦ ?_, fun a ha ↦ ?_⟩
  · fin_cases i
    · exact ⟨(hα n).1, (hα n).2.1⟩
    · exact ⟨((hα n).1.isIntegral.pow (d n)).isAlgebraic, pow_ne_zero (d n) (hα n).2.1⟩
  · set r : ℤ := a 0
    set s : ℤ := a 1
    have hrel : ∀ n : ℕ, ∏ i : Fin 2, (![α n, (α n) ^ (d n)] i) ^ (a i) = 1 →
        r + s * (d n : ℤ) = 0 := by
      intro n hn
      rw [Fin.prod_univ_two] at hn
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hn
      have hzpow : (α n) ^ (r + s * (d n : ℤ)) = 1 := by
        rw [zpow_add₀ (hα n).2.1, mul_comm s (d n : ℤ), zpow_mul, zpow_natCast]
        exact hn
      by_contra he
      exact (hα n).2.2 (r + s * (d n : ℤ)).natAbs (Int.natAbs_pos.mpr he)
        (zpow_natAbs_eq_one_of_zpow_eq_one hzpow)
    rcases eq_or_ne s 0 with hs | hs
    · refine Set.finite_empty.subset fun n hn ↦ ?_
      have hr0 : r = 0 := by
        have h0 := hrel n hn
        rw [hs, zero_mul, add_zero] at h0
        exact h0
      exact ha (by ext i; fin_cases i <;> assumption)
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hd.eventually_gt_atTop r.natAbs)
      refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
      have heq := hrel n hn
      have hdn_le : d n ≤ r.natAbs := by
        have h1 : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs
        have hmul : s.natAbs * d n = r.natAbs := by
          have hlin : s * (d n : ℤ) = -r := by linarith
          have hna : (s * (d n : ℤ)).natAbs = (-r).natAbs := congrArg Int.natAbs hlin
          simpa [Int.natAbs_mul] using hna
        calc d n = 1 * d n := (one_mul _).symm
          _ ≤ s.natAbs * d n := Nat.mul_le_mul_right _ h1
          _ = r.natAbs := hmul
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra! hge
      exact (hdn_le.trans_lt (hN n hge)).false

end LowDimStrictTorusSeq

/-! ### Logarithmic-polar distance and Lipschitz observables -/

section LogPolar

/-- Additive-index infimum formula $\mathrm{distInt}(x) = \inf_{n \in \mathbb{Z}} |x + n|$
obtained from `Real.distInt_eq_ciInf` by negating the summation index. -/
theorem distInt_eq_ciInf_add (x : ℝ) :
    Real.distInt x = ⨅ n : ℤ, |x + n| := by
  rw [Real.distInt_eq_ciInf, ← (Equiv.neg ℤ).iInf_comp]
  refine iInf_congr fun n ↦ ?_
  simp [sub_neg_eq_add]

/-- Euclidean logarithmic-polar distance on $\mathbb{C}^\times$, combining the radial logarithmic
difference $\log |z| - \log |w|$ and the normalized nearest-integer angular difference
$\mathrm{distInt}(\arg(z / w) / (2\pi))$. -/
noncomputable def logPolarDist (z w : ℂ) : ℝ :=
  Real.sqrt ((Real.log ‖z‖ - Real.log ‖w‖) ^ 2 +
    (Real.distInt (Complex.arg (z / w) / (2 * Real.pi))) ^ 2)

/-- Definitional formula for `TorusEquidistribution.logPolarDist`. -/
theorem logPolarDist_def (z w : ℂ) :
    logPolarDist z w =
      Real.sqrt ((Real.log ‖z‖ - Real.log ‖w‖) ^ 2 +
        (Real.distInt (Complex.arg (z / w) / (2 * Real.pi))) ^ 2) :=
  (rfl)

@[simp, grind =]
theorem logPolarDist_self (z : ℂ) : logPolarDist z z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [logPolarDist]
  · simp [logPolarDist, div_self hz]

/-- Nonnegativity of `logPolarDist`. -/
theorem logPolarDist_nonneg (z w : ℂ) : 0 ≤ logPolarDist z w :=
  Real.sqrt_nonneg _

/-- Symmetry of `logPolarDist` for all $z, w \in \mathbb{C}$. -/
theorem logPolarDist_comm (z w : ℂ) : logPolarDist z w = logPolarDist w z := by
  have hrad : (Real.log ‖z‖ - Real.log ‖w‖) ^ 2 = (Real.log ‖w‖ - Real.log ‖z‖) ^ 2 := by ring
  have hang : Real.distInt (Complex.arg (z / w) / (2 * Real.pi)) =
      Real.distInt (Complex.arg (w / z) / (2 * Real.pi)) := by
    have hinv : w / z = (z / w)⁻¹ := (inv_div z w).symm
    rw [hinv, Complex.arg_inv]
    split_ifs with hpi
    · rw [hpi]
    · rw [neg_div, Real.distInt_neg]
  rw [logPolarDist, logPolarDist, hrad, hang]

/-- **Logarithmic-polar coordinate formula.** For $z = \exp(u + 2\pi i \theta)$ and
$w = \exp(v + 2\pi i \varphi)$ with $u, v, \theta, \varphi \in \mathbb{R}$,
$\mathrm{logPolarDist}(z, w) = \sqrt{(u - v)^2 + \mathrm{distInt}(\theta - \varphi)^2}$. -/
theorem logPolarDist_exp (u v θ φ : ℝ) :
    logPolarDist (Complex.exp ((u : ℂ) + 2 * Real.pi * Complex.I * θ))
        (Complex.exp ((v : ℂ) + 2 * Real.pi * Complex.I * φ)) =
      Real.sqrt ((u - v) ^ 2 + (Real.distInt (θ - φ)) ^ 2) := by
  have hnorm (r t : ℝ) : ‖Complex.exp ((r : ℂ) + 2 * Real.pi * Complex.I * t)‖ = Real.exp r := by
    rw [Complex.norm_exp]
    have hre : ((r : ℂ) + 2 * Real.pi * Complex.I * t).re = r := by simp
    rw [hre]
  set ζ : ℂ := Complex.exp (((2 * Real.pi * (θ - φ) : ℝ) : ℂ) * Complex.I)
  have hdiv : Complex.exp ((u : ℂ) + 2 * Real.pi * Complex.I * θ) /
      Complex.exp ((v : ℂ) + 2 * Real.pi * Complex.I * φ) =
      (Real.exp (u - v) : ℂ) * ζ := by
    rw [← Complex.exp_sub, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have harg : Complex.arg ((Real.exp (u - v) : ℂ) * ζ) = Complex.arg ζ :=
    Complex.arg_ofReal_mul (Real.exp_pos _) ζ
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hexp_eq : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    simpa [hζ_norm] using h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have htheta_eq : Complex.arg ζ / (2 * Real.pi) = (θ - φ) + k := by
    apply Complex.ofReal_injective
    have hk' : ((Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
        (((θ - φ) + k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((Complex.arg ζ / (2 * Real.pi) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = (Complex.arg ζ : ℂ) * Complex.I := by
              push_cast
              field_simp [Real.pi_ne_zero]
        _ = ((2 * Real.pi * (θ - φ) : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := hk
        _ = (((θ - φ) + k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast
              ring
    exact mul_right_cancel₀ h2piI hk'
  rw [logPolarDist, hnorm u θ, hnorm v φ, Real.log_exp, Real.log_exp, hdiv, harg, htheta_eq,
    Real.distInt_add_intCast]

/-- Infimum form of the logarithmic-polar coordinate formula for exponentials. -/
theorem logPolarDist_exp_eq_ciInf (u v θ φ : ℝ) :
    logPolarDist (Complex.exp ((u : ℂ) + 2 * Real.pi * Complex.I * θ))
        (Complex.exp ((v : ℂ) + 2 * Real.pi * Complex.I * φ)) =
      Real.sqrt ((u - v) ^ 2 + (⨅ n : ℤ, |θ - φ + n|) ^ 2) := by
  rw [logPolarDist_exp, distInt_eq_ciInf_add]

/-- Radial logarithmic differences are bounded by `logPolarDist`. -/
theorem abs_log_norm_sub_le_logPolarDist (z w : ℂ) :
    |Real.log ‖z‖ - Real.log ‖w‖| ≤ logPolarDist z w := by
  rw [← Real.sqrt_sq_eq_abs, logPolarDist]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Normalized angular nearest-integer differences are bounded by `logPolarDist`. -/
theorem distInt_arg_div_le_logPolarDist (z w : ℂ) :
    Real.distInt (Complex.arg (z / w) / (2 * Real.pi)) ≤ logPolarDist z w := by
  have hnn : 0 ≤ Real.distInt (Complex.arg (z / w) / (2 * Real.pi)) := Real.distInt_nonneg _
  rw [← Real.sqrt_sq hnn, logPolarDist]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private lemma exp_log_norm_add_arg {u : ℂ} (hu : u ≠ 0) :
    u = Complex.exp ((Real.log ‖u‖ : ℂ) +
      2 * Real.pi * Complex.I * ((Complex.arg u / (2 * Real.pi) : ℝ) : ℂ)) := by
  have harg_eq : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) =
      (Complex.arg u : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hu), harg_eq,
    Complex.norm_mul_exp_arg_mul_I]

/-- **Chordal radial-projection bound.** For $z, w \in \mathbb{C}^\times$, the chordal distance
between their unit-circle projections $z / |z|$ and $w / |w|$ is at most
$2\pi \, \mathrm{logPolarDist}(z, w)$. -/
theorem norm_div_norm_sub_le_two_pi_mul_logPolarDist {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖z / ‖z‖ - w / ‖w‖‖ ≤ 2 * Real.pi * logPolarDist z w := by
  have hproj (u : ℂ) (hu : u ≠ 0) :
      u / ‖u‖ = CircleMethod.stdExp (Complex.arg u / (2 * Real.pi)) := by
    have hnorm_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    have harg_eq : 2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) =
        (Complex.arg u : ℂ) * Complex.I := by
      push_cast
      field_simp [Real.pi_ne_zero]
    rw [CircleMethod.stdExp_def, harg_eq, div_eq_iff hnorm_ne, mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  set θ := Complex.arg z / (2 * Real.pi)
  set φ := Complex.arg w / (2 * Real.pi)
  have hlp : logPolarDist z w =
      Real.sqrt ((Real.log ‖z‖ - Real.log ‖w‖) ^ 2 + (Real.distInt (θ - φ)) ^ 2) := by
    conv_lhs => rw [exp_log_norm_add_arg hz, exp_log_norm_add_arg hw]
    exact logPolarDist_exp _ _ θ φ
  have hdist : Real.distInt (θ - φ) ≤ logPolarDist z w := by
    have hnn : 0 ≤ Real.distInt (θ - φ) := Real.distInt_nonneg _
    rw [hlp]
    conv_lhs => rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  rw [hproj z hz, hproj w hw]
  exact (CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt θ φ).trans
    (mul_le_mul_of_nonneg_left hdist (by positivity))

/-- Triangle inequality for `logPolarDist` on $\mathbb{C}^\times$. -/
theorem logPolarDist_triangle {z w y : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hy : y ≠ 0) :
    logPolarDist z y ≤ logPolarDist z w + logPolarDist w y := by
  set uz := Real.log ‖z‖
  set uw := Real.log ‖w‖
  set uy := Real.log ‖y‖
  set θz := Complex.arg z / (2 * Real.pi)
  set θw := Complex.arg w / (2 * Real.pi)
  set θy := Complex.arg y / (2 * Real.pi)
  have hzy : logPolarDist z y = Real.sqrt ((uz - uy) ^ 2 + (Real.distInt (θz - θy)) ^ 2) := by
    conv_lhs => rw [exp_log_norm_add_arg hz, exp_log_norm_add_arg hy]
    exact logPolarDist_exp uz uy θz θy
  have hzw : logPolarDist z w = Real.sqrt ((uz - uw) ^ 2 + (Real.distInt (θz - θw)) ^ 2) := by
    conv_lhs => rw [exp_log_norm_add_arg hz, exp_log_norm_add_arg hw]
    exact logPolarDist_exp uz uw θz θw
  have hwy : logPolarDist w y = Real.sqrt ((uw - uy) ^ 2 + (Real.distInt (θw - θy)) ^ 2) := by
    conv_lhs => rw [exp_log_norm_add_arg hw, exp_log_norm_add_arg hy]
    exact logPolarDist_exp uw uy θw θy
  rw [hzy, hzw, hwy]
  set a₁ := uz - uw
  set a₂ := uw - uy
  set b₁ := Real.distInt (θz - θw)
  set b₂ := Real.distInt (θw - θy)
  have hb_tri : Real.distInt (θz - θy) ≤ b₁ + b₂ := by
    obtain ⟨m₁, hm₁⟩ := Real.exists_int_distInt_eq (θz - θw)
    obtain ⟨m₂, hm₂⟩ := Real.exists_int_distInt_eq (θw - θy)
    calc Real.distInt (θz - θy)
        ≤ |(θz - θy) - (m₁ + m₂ : ℤ)| := Real.distInt_le_abs_sub_int _ (m₁ + m₂)
      _ = |((θz - θw) - m₁) + ((θw - θy) - m₂)| := by push_cast; ring_nf
      _ ≤ |(θz - θw) - m₁| + |(θw - θy) - m₂| := abs_add_le _ _
      _ = b₁ + b₂ := by rw [← hm₁, ← hm₂]
  have hb_sq : (Real.distInt (θz - θy)) ^ 2 ≤ (b₁ + b₂) ^ 2 :=
    pow_le_pow_left₀ (Real.distInt_nonneg _) hb_tri 2
  have ha_eq : uz - uy = a₁ + a₂ := by ring
  rw [ha_eq]
  refine (Real.sqrt_le_sqrt (add_le_add_right hb_sq _)).trans ?_
  set r₁ := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
  set r₂ := Real.sqrt (a₂ ^ 2 + b₂ ^ 2)
  have hr₁_sq : r₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hr₂_sq : r₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ r₁ * r₂ := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (r₁ * r₂) ^ 2 := by
      rw [mul_pow, hr₁_sq, hr₂_sq]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    exact le_of_sq_le_sq hsq (by positivity)
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [hr₁_sq, hr₂_sq, hcs]

/-- An observable $F : \mathbb{C} \to \mathbb{R}$ is Lipschitz of constant $L \ge 0$ with respect
to `logPolarDist` on $\mathbb{C}^\times$ if $|F(z) - F(w)| \le L \, \mathrm{logPolarDist}(z, w)$
for all $z, w \in \mathbb{C}^\times$. -/
def IsLogPolarLipschitzWith (L : ℝ) (F : ℂ → ℝ) : Prop :=
  0 ≤ L ∧ ∀ ⦃z w : ℂ⦄, z ≠ 0 → w ≠ 0 → |F z - F w| ≤ L * logPolarDist z w

/-- Definitional equality for `TorusEquidistribution.IsLogPolarLipschitzWith`. -/
theorem isLogPolarLipschitzWith_def (L : ℝ) (F : ℂ → ℝ) :
    IsLogPolarLipschitzWith L F =
      (0 ≤ L ∧ ∀ ⦃z w : ℂ⦄, z ≠ 0 → w ≠ 0 → |F z - F w| ≤ L * logPolarDist z w) :=
  (rfl)

@[simp, grind =]
theorem isLogPolarLipschitzWith_iff (L : ℝ) (F : ℂ → ℝ) :
    IsLogPolarLipschitzWith L F ↔
      0 ≤ L ∧ ∀ ⦃z w : ℂ⦄, z ≠ 0 → w ≠ 0 → |F z - F w| ≤ L * logPolarDist z w :=
  Iff.rfl

/-- Constant functions are `0`-Lipschitz with respect to `logPolarDist`. -/
theorem isLogPolarLipschitzWith_const (c : ℝ) :
    IsLogPolarLipschitzWith 0 (fun _ : ℂ ↦ c) :=
  ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Monotonicity of `IsLogPolarLipschitzWith` in the Lipschitz constant. -/
theorem IsLogPolarLipschitzWith.mono {L₁ L₂ : ℝ} {F : ℂ → ℝ}
    (h : IsLogPolarLipschitzWith L₁ F) (hL : L₁ ≤ L₂) :
    IsLogPolarLipschitzWith L₂ F :=
  ⟨h.1.trans hL, fun _ _ hz hw ↦
    (h.2 hz hw).trans (mul_le_mul_of_nonneg_right hL (logPolarDist_nonneg _ _))⟩

/-- The logarithmic modulus $z \mapsto \log |z|$ is $1$-Lipschitz with respect to
`logPolarDist` on $\mathbb{C}^\times$. -/
theorem isLogPolarLipschitzWith_log_norm :
    IsLogPolarLipschitzWith 1 (fun z : ℂ ↦ Real.log ‖z‖) :=
  ⟨zero_le_one, fun z w _ _ ↦ by simpa only [one_mul] using abs_log_norm_sub_le_logPolarDist z w⟩

end LogPolar

/-! ### Angular profile on the unit circle and Fourier $\ell^1$ regularity -/

section AngularFourier

/-- Angular profile $t \mapsto F(\exp(2\pi i t))$ of $F : \mathbb{C} \to \mathbb{R}$ along the
unit circle. -/
noncomputable def circleAngularProfile (F : ℂ → ℝ) (t : ℝ) : ℝ :=
  F (Complex.exp (2 * Real.pi * Complex.I * t))

/-- Definitional formula for `TorusEquidistribution.circleAngularProfile`. -/
theorem circleAngularProfile_def (F : ℂ → ℝ) :
    circleAngularProfile F = fun t : ℝ ↦ F (Complex.exp (2 * Real.pi * Complex.I * t)) :=
  (rfl)

@[simp, grind =]
theorem circleAngularProfile_apply (F : ℂ → ℝ) (t : ℝ) :
    circleAngularProfile F t = F (Complex.exp (2 * Real.pi * Complex.I * t)) :=
  (rfl)

/-- Evaluating $F$ at a 1D torus point `torusEmbed (Fin 1) θ` agrees with
`circleAngularProfile F`. -/
theorem circleAngularProfile_eq_eval_torusEmbed (F : ℂ → ℝ) (t : ℝ) :
    circleAngularProfile F t = F (torusEmbed (Fin 1) (fun _ ↦ (t : UnitAddCircle)) 0) := by
  simp only [circleAngularProfile_apply, torusEmbed_apply, AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- The angular profile `circleAngularProfile F` has period $1$ on $\mathbb{R}$. -/
theorem periodic_circleAngularProfile (F : ℂ → ℝ) :
    Function.Periodic (circleAngularProfile F) 1 := by
  intro t
  simp only [circleAngularProfile_apply]
  congr 1
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((t + 1 : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * t + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The derivative `t ↦ deriv (circleAngularProfile F) t` has period $1$ on $\mathbb{R}$. -/
theorem periodic_deriv_circleAngularProfile (F : ℂ → ℝ) :
    Function.Periodic (fun t : ℝ ↦ deriv (circleAngularProfile F) t) 1 :=
  (periodic_circleAngularProfile F).deriv

/-- Complex-valued derivative of `circleAngularProfile F` is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_ofReal_deriv_circleAngularProfile (F : ℂ → ℝ) :
    Function.Periodic (fun t : ℝ ↦ ((deriv (circleAngularProfile F) t : ℝ) : ℂ)) 1 :=
  (periodic_deriv_circleAngularProfile F).comp (fun x : ℝ ↦ (x : ℂ))

/-- Complex-valued lift of the $1$-periodic derivative of `circleAngularProfile F` to
`UnitAddCircle`. -/
noncomputable def angularDerivOnCircle (F : ℂ → ℝ) : UnitAddCircle → ℂ :=
  (periodic_ofReal_deriv_circleAngularProfile F).lift

/-- Definitional formula for `TorusEquidistribution.angularDerivOnCircle`. -/
theorem angularDerivOnCircle_def (F : ℂ → ℝ) :
    angularDerivOnCircle F = (periodic_ofReal_deriv_circleAngularProfile F).lift :=
  (rfl)

@[simp, grind =]
theorem angularDerivOnCircle_coe (F : ℂ → ℝ) (t : ℝ) :
    angularDerivOnCircle F (t : UnitAddCircle) =
      ((deriv (circleAngularProfile F) t : ℝ) : ℂ) :=
  Function.Periodic.lift_coe (periodic_ofReal_deriv_circleAngularProfile F) t

/-- Fourier $\ell^1$ seminorm $\sum_{n \in \mathbb{Z}} \|\widehat{g}(n)\|$ of the angular
derivative `angularDerivOnCircle F` on `UnitAddCircle`. -/
noncomputable def angularDerivFourierL1 (F : ℂ → ℝ) : ℝ :=
  ∑' n : ℤ, ‖AddCircle.fourierCoeff (angularDerivOnCircle F) n‖

/-- Definitional formula for `TorusEquidistribution.angularDerivFourierL1`. -/
theorem angularDerivFourierL1_def (F : ℂ → ℝ) :
    angularDerivFourierL1 F = ∑' n : ℤ, ‖AddCircle.fourierCoeff (angularDerivOnCircle F) n‖ :=
  (rfl)

/-- Nonnegativity of `angularDerivFourierL1 F`. -/
theorem angularDerivFourierL1_nonneg (F : ℂ → ℝ) : 0 ≤ angularDerivFourierL1 F :=
  tsum_nonneg fun _ ↦ norm_nonneg _

/-- Zero-frequency Fourier coefficient of `angularDerivOnCircle F` vanishes when
`circleAngularProfile F` is $C^1$. -/
theorem fourierCoeff_angularDerivOnCircle_zero {F : ℂ → ℝ}
    (hC1 : ContDiff ℝ 1 (circleAngularProfile F)) :
    AddCircle.fourierCoeff (angularDerivOnCircle F) 0 = 0 := by
  let g : ℝ → ℂ := fun t ↦ (circleAngularProfile F t : ℂ)
  have hg : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hC1
  have hg_per : Function.Periodic g 1 :=
    (periodic_circleAngularProfile F).comp (fun x : ℝ ↦ (x : ℂ))
  have hd : ∀ t : ℝ, iteratedDeriv 1 g t = angularDerivOnCircle F (t : UnitAddCircle) := by
    intro t
    rw [iteratedDeriv_one, angularDerivOnCircle_coe]
    exact ((hC1.differentiable one_ne_zero).differentiableAt.hasDerivAt.ofReal_comp).deriv
  rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 (angularDerivOnCircle F) 0,
    ← funext hd, TauCeti.fourierCoeffOn_iteratedDeriv hg hg_per 0 0 le_rfl]
  simp

/-- **Fourier $\ell^1$ summability of the angular derivative.** If `circleAngularProfile F` is
$C^2$ on $\mathbb{R}$, then the Fourier coefficients of `angularDerivOnCircle F` are absolutely
summable over $\mathbb{Z}$. -/
theorem summable_norm_fourierCoeff_angularDerivOnCircle {F : ℂ → ℝ}
    (hC2 : ContDiff ℝ 2 (circleAngularProfile F)) :
    Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (angularDerivOnCircle F) n‖) := by
  let g : ℝ → ℂ := fun t ↦ (circleAngularProfile F t : ℂ)
  have hg : ContDiff ℝ 2 g := Complex.ofRealCLM.contDiff.comp hC2
  have hg_per : Function.Periodic g 1 :=
    (periodic_circleAngularProfile F).comp (fun x : ℝ ↦ (x : ℂ))
  have hd : ∀ t : ℝ, iteratedDeriv 1 g t = angularDerivOnCircle F (t : UnitAddCircle) := by
    intro t
    rw [iteratedDeriv_one, angularDerivOnCircle_coe]
    exact ((hC2.differentiable (by norm_num)).differentiableAt.hasDerivAt.ofReal_comp).deriv
  let hab : (0 : ℝ) < 0 + 1 := lt_add_of_pos_right 0 zero_lt_one
  have hg2_cont : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv 2 le_rfl
  have hg2_L2 : MemLp (iteratedDeriv 2 g) 2 (volume.restrict (Set.Ioc 0 (0 + 1))) :=
    (hg2_cont.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Set.Ioc_subset_Icc_self).mono_exponent le_top
  have hsum_g2 : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n‖ ^ 2) :=
    (AddCircle.hasSum_sq_fourierCoeffOn hab hg2_L2).summable
  have hsum_inv : Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    simpa [one_div] using Real.summable_one_div_int_pow.mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hsum_g2.add hsum_inv).div_const 2)
  rcases eq_or_ne n 0 with rfl | hn
  · rw [fourierCoeff_angularDerivOnCircle_zero (hC2.of_le (by norm_num)), norm_zero]
    positivity
  · have h1 := TauCeti.fourierCoeffOn_iteratedDeriv hg hg_per 0 n (j := 1) (by norm_num)
    have h2 := TauCeti.fourierCoeffOn_iteratedDeriv hg hg_per 0 n (j := 2) le_rfl
    have hcoeff_eq : AddCircle.fourierCoeff (angularDerivOnCircle F) n =
        AddCircle.fourierCoeffOn hab (iteratedDeriv 1 g) n := by
      rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 (angularDerivOnCircle F) n, funext hd]
    have hmul : (2 * (Real.pi : ℂ) * Complex.I * n) * AddCircle.fourierCoeff
        (angularDerivOnCircle F) n =
        AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n := by
      rw [hcoeff_eq, h1, h2]
      simp only [Complex.ofReal_one, div_one, pow_one]
      ring
    have h2pi_ge_one : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hn_abs_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hnorm_factor : ‖(2 * (Real.pi : ℂ) * Complex.I * n)‖ = 2 * Real.pi * |(n : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    have hnorm_prod : (2 * Real.pi * |(n : ℝ)|) * ‖AddCircle.fourierCoeff
        (angularDerivOnCircle F) n‖ =
        ‖AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n‖ := by
      rw [← hnorm_factor, ← norm_mul, hmul]
    have hle_prod : ‖AddCircle.fourierCoeff (angularDerivOnCircle F) n‖ ≤
        ‖AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n‖ * |(n : ℝ)|⁻¹ := by
      have hpos : (0 : ℝ) < 2 * Real.pi * |(n : ℝ)| := by positivity
      have hdiv : ‖AddCircle.fourierCoeff (angularDerivOnCircle F) n‖ =
          ‖AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n‖ * (2 * Real.pi * |(n : ℝ)|)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact eq_div_of_mul_eq hpos.ne' (by linarith [hnorm_prod])
      rw [hdiv]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact inv_anti₀ hn_abs_pos (by nlinarith)
    have hamgm : 2 * ‖AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n‖ * |(n : ℝ)|⁻¹ ≤
        ‖AddCircle.fourierCoeffOn hab (iteratedDeriv 2 g) n‖ ^ 2 + (|(n : ℝ)|⁻¹) ^ 2 :=
      two_mul_le_add_sq _ _
    have hinv_sq : (|(n : ℝ)|⁻¹) ^ 2 = ((n : ℝ) ^ 2)⁻¹ := by
      rw [inv_pow, sq_abs]
    rw [hinv_sq] at hamgm
    linarith

end AngularFourier

end TorusEquidistribution
