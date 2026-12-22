module

public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Independent Sums and Convolutions of Multivariate Gaussian Laws

Closure under independent addition is a structural pillar of multivariate Gaussian distributions on
finite-dimensional Euclidean spaces `EuclideanSpace ℝ κ`: adding independent vectors with
positive-semidefinite multivariate Gaussian laws `multivariateGaussian (m i) (S i)` adds both their
mean vectors and their covariance matrices.

Building directly on Mathlib's `ProbabilityTheory.multivariateGaussian`, `IndepFun.hasLaw_add`,
and `TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian`, this module lifts binary
measure convolution to `HasLaw` statements for pairs, arbitrary `Finset` sums, and full
`[Fintype ι]` families (including empty index sets `[IsEmpty ι]` and empty coordinate types
`[IsEmpty κ]`), extracts Bochner mean, coordinate mean, and `TauCeti.covMatrix` identities, and
provides non-vacuity and sharpness witnesses showing that neither independence nor positive
semidefiniteness can be omitted.

## Main declarations

- `ProbabilityTheory.IndepFun.hasLaw_add_multivariateGaussian`,
  `ProbabilityTheory.IndepFun.hasLaw_add_multivariateGaussian_zero`: law of the sum of two
  independent multivariate Gaussian random vectors (general and zero-mean cases).
- `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_multivariateGaussian`,
  `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_multivariateGaussian_zero`: law of a finite
  `Finset` sum of mutually independent multivariate Gaussian random vectors.
- `ProbabilityTheory.iIndepFun.hasLaw_sum_multivariateGaussian`,
  `ProbabilityTheory.iIndepFun.hasLaw_sum_multivariateGaussian_zero`: law of a full `[Fintype ι]`
  sum of mutually independent multivariate Gaussian random vectors (including `[IsEmpty ι]`).
- `ProbabilityTheory.integral_sum_of_hasLaw_multivariateGaussian`,
  `ProbabilityTheory.integral_sum_of_hasLaw_multivariateGaussian_zero`,
  `ProbabilityTheory.integral_eval_sum_of_hasLaw_multivariateGaussian`: Bochner and coordinate
  mean additivity for finite multivariate Gaussian sums (without independence or PSD).
- `ProbabilityTheory.iIndepFun.covMatrix_map_sum_multivariateGaussian`,
  `ProbabilityTheory.iIndepFun.covariance_eval_sum_multivariateGaussian`: law covariance matrix and
  coordinatewise covariance of an independent finite multivariate Gaussian sum.
- `ProbabilityTheory.exists_iIndepFun_hasLaw_sum_multivariateGaussian`,
  `ProbabilityTheory.exists_hasLaw_covMatrix_map_sum_ne_multivariateGaussian`,
  `ProbabilityTheory.exists_not_posSemidef_indepFun_hasLaw_add_ne`: positive non-vacuity and
  negative sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

section BinarySum

variable {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype κ] [DecidableEq κ]
  {X Y : Ω → EuclideanSpace ℝ κ} {m₁ m₂ : EuclideanSpace ℝ κ}
  {S₁ S₂ : Matrix κ κ ℝ}

/-! ### Binary and finite independent sums -/

/-- The sum of two independent random vectors with positive-semidefinite multivariate Gaussian
laws `multivariateGaussian m₁ S₁` and `multivariateGaussian m₂ S₂` has law
`multivariateGaussian (m₁ + m₂) (S₁ + S₂)`. -/
theorem IndepFun.hasLaw_add_multivariateGaussian
    (hXY : IndepFun X Y P) (hX : HasLaw X (multivariateGaussian m₁ S₁) P)
    (hY : HasLaw Y (multivariateGaussian m₂ S₂) P)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    HasLaw (X + Y) (multivariateGaussian (m₁ + m₂) (S₁ + S₂)) P := by
  rw [← TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian m₁ m₂ hS₁ hS₂]
  exact hXY.hasLaw_add hX hY

/-- Zero-mean specialization of `IndepFun.hasLaw_add_multivariateGaussian`: the sum of two
independent centered multivariate Gaussian random vectors has centered multivariate Gaussian law
with covariance matrix `S₁ + S₂`. -/
theorem IndepFun.hasLaw_add_multivariateGaussian_zero
    (hXY : IndepFun X Y P) (hX : HasLaw X (multivariateGaussian 0 S₁) P)
    (hY : HasLaw Y (multivariateGaussian 0 S₂) P)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    HasLaw (X + Y) (multivariateGaussian 0 (S₁ + S₂)) P := by
  simpa only [zero_add] using hXY.hasLaw_add_multivariateGaussian hX hY hS₁ hS₂

end BinarySum

section FamilySum

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype κ] [DecidableEq κ]
  {X : ι → Ω → EuclideanSpace ℝ κ} {m : ι → EuclideanSpace ℝ κ}
  {S : ι → Matrix κ κ ℝ}

/-- A finite `Finset` sum of mutually independent random vectors with positive-semidefinite
multivariate Gaussian laws on `s` has law
`multivariateGaussian (∑ i ∈ s, m i) (∑ i ∈ s, S i)`. Handles `s = ∅` cleanly without
nonemptiness hypotheses. -/
theorem iIndepFun.hasLaw_finset_sum_multivariateGaussian
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (multivariateGaussian (m i) (S i)) P)
    (hS : ∀ i ∈ s, (S i).PosSemidef) :
    HasLaw (∑ i ∈ s, X i) (multivariateGaussian (∑ i ∈ s, m i) (∑ i ∈ s, S i)) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub : iIndepFun (fun i : s ↦ X i) P := hindep.precomp Subtype.val_injective
  have hsublaw : ∀ i : s, HasLaw (X i) (multivariateGaussian (m i) (S i)) P :=
    fun i ↦ hX i i.property
  have key : ∀ t : Finset s,
      HasLaw (∑ i ∈ t, X (i : ι)) (multivariateGaussian (∑ i ∈ t, m (i : ι))
        (∑ i ∈ t, S (i : ι))) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, TauCeti.Probability.multivariateGaussian_zero_right]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i t hi ih =>
        have hind : IndepFun (∑ j ∈ t, X (j : ι)) (X (i : ι)) P :=
          hsub.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hsublaw j).aemeasurable) hi
        have hSt : (∑ j ∈ t, S (j : ι)).PosSemidef :=
          Matrix.posSemidef_sum t fun j _ ↦ hS j j.property
        have hadd := hind.symm.hasLaw_add_multivariateGaussian (hsublaw i) ih (hS i i.property) hSt
        simpa only [Finset.sum_insert hi] using hadd
  have hfun : (∑ i ∈ s, X i) = ∑ i : s, X (i : ι) := (Finset.sum_coe_sort s X).symm
  rw [hfun, ← Finset.sum_coe_sort s m, ← Finset.sum_coe_sort s S]
  exact key Finset.univ

/-- Zero-mean specialization of `iIndepFun.hasLaw_finset_sum_multivariateGaussian`. -/
theorem iIndepFun.hasLaw_finset_sum_multivariateGaussian_zero
    (hindep : iIndepFun X P) (s : Finset ι)
    (hX : ∀ i ∈ s, HasLaw (X i) (multivariateGaussian 0 (S i)) P)
    (hS : ∀ i ∈ s, (S i).PosSemidef) :
    HasLaw (∑ i ∈ s, X i) (multivariateGaussian 0 (∑ i ∈ s, S i)) P := by
  simpa only [Finset.sum_const_zero] using
    hindep.hasLaw_finset_sum_multivariateGaussian s hX hS

/-- A finite `[Fintype ι]` sum of mutually independent random vectors with positive-semidefinite
multivariate Gaussian laws has law `multivariateGaussian (∑ i, m i) (∑ i, S i)`, including when
`ι` or `κ` is empty. -/
theorem iIndepFun.hasLaw_sum_multivariateGaussian [Fintype ι]
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian (m i) (S i)) P)
    (hS : ∀ i, (S i).PosSemidef) :
    HasLaw (∑ i, X i) (multivariateGaussian (∑ i, m i) (∑ i, S i)) P :=
  hindep.hasLaw_finset_sum_multivariateGaussian Finset.univ (fun i _ ↦ hX i) (fun i _ ↦ hS i)

/-- Zero-mean specialization of `iIndepFun.hasLaw_sum_multivariateGaussian`. -/
theorem iIndepFun.hasLaw_sum_multivariateGaussian_zero [Fintype ι]
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 (S i)) P)
    (hS : ∀ i, (S i).PosSemidef) :
    HasLaw (∑ i, X i) (multivariateGaussian 0 (∑ i, S i)) P := by
  simpa only [Finset.sum_const_zero] using hindep.hasLaw_sum_multivariateGaussian hX hS

/-! ### Mean and covariance matrix extraction corollaries -/

/-- Bochner mean of a finite sum of multivariate Gaussian random vectors:
`∫ ω, ∑ i, X i ω ∂P = ∑ i, m i`. Holds unconditionally without independence or positive
semidefiniteness, and covers empty index types `[IsEmpty ι]`. -/
theorem integral_sum_of_hasLaw_multivariateGaussian [Fintype ι]
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian (m i) (S i)) P) :
    ∫ ω, (∑ i, X i ω) ∂P = ∑ i, m i := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hX i).integrable IsGaussian.integrable_id]
  exact Finset.sum_congr rfl fun i _ ↦
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (hX i)

/-- Zero-mean specialization of `integral_sum_of_hasLaw_multivariateGaussian`. -/
theorem integral_sum_of_hasLaw_multivariateGaussian_zero [Fintype ι]
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 (S i)) P) :
    ∫ ω, (∑ i, X i ω) ∂P = 0 := by
  simpa only [Finset.sum_const_zero] using integral_sum_of_hasLaw_multivariateGaussian hX

/-- Coordinate mean of a finite sum of multivariate Gaussian random vectors:
`∫ ω, (∑ i, X i ω) k ∂P = ∑ i, m i k`. Holds unconditionally without independence or
positive semidefiniteness. -/
theorem integral_eval_sum_of_hasLaw_multivariateGaussian [Fintype ι]
    (hX : ∀ i, HasLaw (X i) (multivariateGaussian (m i) (S i)) P) (k : κ) :
    ∫ ω, (∑ i, X i ω) k ∂P = ∑ i, m i k := by
  have hint (i : ι) : Integrable (fun ω ↦ X i ω k) P :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp
      ((hX i).integrable IsGaussian.integrable_id)
  have hcoord : (fun ω ↦ (∑ i, X i ω) k) = fun ω ↦ ∑ i, X i ω k :=
    funext fun ω ↦ by simp
  rw [hcoord, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TauCeti.Probability.integral_eval_multivariateGaussian (m i) (S i) k]
  simpa only [Function.comp_apply] using (hX i).integral_comp
    (f := fun x : EuclideanSpace ℝ κ ↦ x k) (Measurable.aestronglyMeasurable (by fun_prop))

/-- The `TauCeti.covMatrix` of the law of a finite independent sum of positive-semidefinite
multivariate Gaussian vectors is `∑ i, S i`, including when `ι` or `κ` is empty. -/
theorem iIndepFun.covMatrix_map_sum_multivariateGaussian [Fintype ι]
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian (m i) (S i)) P)
    (hS : ∀ i, (S i).PosSemidef) :
    TauCeti.covMatrix (P.map (∑ i, X i)) = ∑ i, S i := by
  rw [(hindep.hasLaw_sum_multivariateGaussian hX hS).map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian (∑ i, m i)
      (Matrix.posSemidef_sum Finset.univ fun i _ ↦ hS i)]

/-- Coordinatewise covariance of a finite independent sum of positive-semidefinite multivariate
Gaussian vectors equals `(∑ i, S i) a b`. -/
theorem iIndepFun.covariance_eval_sum_multivariateGaussian [Fintype ι]
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (multivariateGaussian (m i) (S i)) P)
    (hS : ∀ i, (S i).PosSemidef) (a b : κ) :
    cov[fun ω ↦ (∑ i, X i ω) a, fun ω ↦ (∑ i, X i ω) b; P] = (∑ i, S i) a b := by
  have hcomp := (hindep.hasLaw_sum_multivariateGaussian hX hS).covariance_comp
    (f := fun x : EuclideanSpace ℝ κ ↦ x a) (g := fun x : EuclideanSpace ℝ κ ↦ x b)
    (by fun_prop) (by fun_prop)
  rw [covariance_eval_multivariateGaussian
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ hS i)] at hcomp
  have ha :
      ((fun x : EuclideanSpace ℝ κ ↦ x a) ∘ ∑ i, X i) = fun ω ↦ (∑ i, X i ω) a :=
    funext fun ω ↦ by simp only [Function.comp_apply, Finset.sum_apply]
  have hb :
      ((fun x : EuclideanSpace ℝ κ ↦ x b) ∘ ∑ i, X i) = fun ω ↦ (∑ i, X i ω) b :=
    funext fun ω ↦ by simp only [Function.comp_apply, Finset.sum_apply]
  rwa [ha, hb] at hcomp

end FamilySum

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: two independent centered standard
two-dimensional Gaussian vectors have sum law `multivariateGaussian 0 (2 • 1)` and covariance
matrix `2 • 1`. -/
theorem exists_iIndepFun_hasLaw_sum_multivariateGaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ i, HasLaw (X i) (multivariateGaussian 0 1) P) ∧
      HasLaw (∑ i, X i) (multivariateGaussian 0 (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      TauCeti.covMatrix (P.map (∑ i, X i)) = 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := Measure.pi fun _ ↦ μ
  let X : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
    fun i ω ↦ ω i
  have hindep : iIndepFun X P := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hX : ∀ i, HasLaw (X i) μ P := fun i ↦ (measurePreserving_eval (fun _ ↦ μ) i).hasLaw
  have hS : ∀ _ : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := fun _ ↦ .one
  have hsumS : (∑ _ : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 • 1 := by
    rw [Fin.sum_univ_two, two_smul]
  refine ⟨Fin 2 → EuclideanSpace ℝ (Fin 2), inferInstance, P, X, inferInstance,
    hindep, hX, ?_, ?_⟩
  · simpa only [hsumS] using hindep.hasLaw_sum_multivariateGaussian_zero hX hS
  · simpa only [hsumS] using hindep.covMatrix_map_sum_multivariateGaussian hX hS

/-- Negative sharpness witness for independence on `EuclideanSpace ℝ (Fin 2)`: taking two
identical copies `X₀ = X₁ = id` under `multivariateGaussian 0 1` yields sum covariance matrix
`4 • 1 ≠ 2 • 1`, refuting `HasLaw (∑ i, X i) (multivariateGaussian 0 (2 • 1)) P` and
`iIndepFun X P`. -/
theorem exists_hasLaw_covMatrix_map_sum_ne_multivariateGaussian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧ (∀ i, HasLaw (X i) (multivariateGaussian 0 1) P) ∧
      TauCeti.covMatrix (P.map (∑ i, X i)) = 4 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      TauCeti.covMatrix (P.map (∑ i, X i)) ≠ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ HasLaw (∑ i, X i) (multivariateGaussian 0 (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      ¬ iIndepFun X P := by
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ id
  have hX : ∀ i, HasLaw (X i) (multivariateGaussian 0 1) P := fun _ ↦ HasLaw.id
  have hsum : (∑ i : Fin 2, X i) = fun x ↦ (0 : EuclideanSpace ℝ (Fin 2)) + (2 : ℝ) • x :=
    funext fun x ↦ by
      simp only [Finset.sum_apply, Fin.sum_univ_two, X, id_eq, zero_add, two_smul]
  have hmap :
      P.map (∑ i, X i) = multivariateGaussian 0 (4 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hsum, TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 2]
    norm_num [← Nat.cast_smul_eq_nsmul ℝ 4]
  have hpsd4 : (4 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [nsmul_eq_mul, mul_one]; exact Matrix.PosSemidef.natCast 4
  have hpsd2 : (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    rw [nsmul_eq_mul, mul_one]; exact Matrix.PosSemidef.natCast 2
  have hcov : TauCeti.covMatrix (P.map (∑ i, X i)) = 4 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hmap, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd4]
  have hne : (4 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun h ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
      norm_num at h00
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance, P, X, inferInstance, hX, hcov, ?_, ?_, ?_⟩
  · simpa only [hcov] using hne
  · intro hlaw
    have hcov2 :
        TauCeti.covMatrix (P.map (∑ i, X i)) = 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hlaw.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian _ hpsd2]
    exact hne (hcov.symm.trans hcov2)
  · intro hind
    have hcov2 := hind.covMatrix_map_sum_multivariateGaussian hX fun _ ↦ Matrix.PosSemidef.one
    have hsumS : (∑ _ : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 • 1 := by
      rw [Fin.sum_univ_two, two_smul]
    rw [hsumS] at hcov2
    exact hne (hcov.symm.trans hcov2)

/-- Negative sharpness witness for positive semidefiniteness on `EuclideanSpace ℝ (Fin 1)`: for
`S₁ = -1` (not positive semidefinite) and `S₂ = 1`, independent random vectors with laws
`multivariateGaussian 0 S₁` and `multivariateGaussian 0 S₂` have sum law
`multivariateGaussian 0 S₂` whose covariance matrix `1` differs from
`0 = TauCeti.covMatrix (multivariateGaussian 0 (S₁ + S₂))`. -/
theorem exists_not_posSemidef_indepFun_hasLaw_add_ne :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X Y : Ω → EuclideanSpace ℝ (Fin 1)) (S₁ S₂ : Matrix (Fin 1) (Fin 1) ℝ),
      ¬ S₁.PosSemidef ∧ S₂.PosSemidef ∧ IndepFun X Y P ∧
      HasLaw X (multivariateGaussian 0 S₁) P ∧ HasLaw Y (multivariateGaussian 0 S₂) P ∧
      ¬ HasLaw (X + Y) (multivariateGaussian 0 (S₁ + S₂)) P := by
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := -1
  let S₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hnpsd : ¬ S₁.PosSemidef := fun h ↦ by
    have h00 : (0 : ℝ) ≤ S₁ 0 0 := h.diag_nonneg
    norm_num [S₁] at h00
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S₁
  let μ₂ : Measure (EuclideanSpace ℝ (Fin 1)) := multivariateGaussian 0 S₂
  refine ⟨EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), inferInstance,
    μ₁.prod μ₂, Prod.fst, Prod.snd, S₁, S₂, hnpsd, Matrix.PosSemidef.one,
    indepFun_prod measurable_id measurable_id, measurePreserving_fst.hasLaw,
    measurePreserving_snd.hasLaw, fun hadd ↦ ?_⟩
  have hmap : (μ₁.prod μ₂).map (Prod.fst + Prod.snd) = μ₂ := by
    rw [(indepFun_prod measurable_id measurable_id).map_add_eq_map_conv_map₀
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
      measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
    simp only [μ₁, multivariateGaussian_of_not_posSemidef _ hnpsd, Measure.dirac_conv,
      zero_add, Measure.map_id']
  have hsum0 : S₁ + S₂ = 0 := neg_add_cancel 1
  have hcov := congrArg TauCeti.covMatrix (hadd.map_eq.symm.trans hmap)
  dsimp only [μ₂] at hcov
  rw [hsum0, TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.zero,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one] at hcov
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hcov
  norm_num [S₂] at h00

end ProbabilityTheory
