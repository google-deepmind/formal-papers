module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Multivariate Local Central Limit Theorem for the Lazy Simple Random Walk on `ℤ^d`

This module develops the canonical step law, walk law, compact Fourier inversion formula,
uniform multivariate local central limit theorem, and diffusive spreading lower bounds for the
lazy symmetric simple random walk on the integer lattice `Fin d → ℤ` under standard Lean axioms.

At each step, the walk stays at `0` with probability `1 / (2d + 1)` and jumps by `± e_j` along
each coordinate axis `j : Fin d` with probability `1 / (2d + 1)` each. Unlike the non-lazy simple
random walk (which has period `2` and fails the unrestricted local limit theorem at
`θ = (π, …, π)`), the lazy `0` atom keeps the characteristic function strictly bounded away from
`-1` across the entire torus `[-π, π]^d`, yielding a global Gaussian decay bound and a parity-free
uniform `L^∞` local central limit theorem for all dimensions `1 ≤ d`.

## Main declarations

* `ProbabilityTheory.lazyLatticeStep`, `ProbabilityTheory.lazyLatticeStepMeasure`: injective
  step parameterization on `Option (Fin d × Bool)` and uniform step probability measure on
  `Fin d → ℤ` with negation symmetry and exact singleton masses `1 / (2d + 1)`.
* `ProbabilityTheory.lazyLatticeWalkMeasure`, `ProbabilityTheory.lazyLatticeSum`,
  `ProbabilityTheory.lazyLatticePositionMeasure`,
  `ProbabilityTheory.hasLaw_sum_range_lazyLatticePositionMeasure`: `n`-step product path measure,
  trajectory displacement map, `n`-step position distribution, and law bridge to arbitrary
  independent identically distributed step sequences.
* `ProbabilityTheory.lazyLatticeCharFun`,
  `ProbabilityTheory.lazyLatticePositionMeasure_real_eq_fourierIntegral`,
  `ProbabilityTheory.exists_abs_lazyLatticeCharFun_le_exp`: real characteristic function on
  `Fin d → ℝ`, multivariate Fourier inversion on `[-π, π]^d`, and global quadratic exponential
  upper bound on `[-π, π]^d` for `d ≥ 1`.
* `ProbabilityTheory.lazyLatticeGaussianDensity`,
  `ProbabilityTheory.tendsto_sup_lazyLatticeWalk_sub_gaussian`: multivariate Gaussian local
  approximation density and uniform `L^∞` local central limit theorem on `Fin d → ℤ` (`1 ≤ d`).
* `ProbabilityTheory.exists_lazyLatticeWalk_diag_bounds`,
  `ProbabilityTheory.exists_lazyLatticeWalk_ball_lower`,
  `ProbabilityTheory.exists_lazyLatticeWalk_sphere_lower`: two-sided return-probability bounds of
  order `n^(-d / 2)` and uniform diffusive lower bounds on `ℓ_1` balls of radius `√n` and `ℓ_1`
  spheres of radius `n` at time `n^2`.

## References

* Ivan Kryven, Rik Versendaal, *Giant component in the configuration model under geometric
  constraints*, arXiv:2108.04112 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### 1. Lazy Lattice Step and Walk Measures on `Fin d → ℤ` -/

local instance instMeasurableSingletonClassOptionLazyStep (d : ℕ) :
    MeasurableSingletonClass (Option (Fin d × Bool)) where
  measurableSet_singleton s := by
    cases s with
    | none => exact Option.measurableSet_none
    | some p =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton p)

/-- Canonical step encoding for the `d`-dimensional lazy simple symmetric random walk on
`Fin d → ℤ`: `none` stays at `0`, `some (j, true)` steps by `+e_j`, and `some (j, false)` steps
by `-e_j`. -/
def lazyLatticeStep (d : ℕ) : Option (Fin d × Bool) → Fin d → ℤ
  | none => 0
  | some (j, true) => Pi.single j 1
  | some (j, false) => -Pi.single j 1

theorem lazyLatticeStep_def (d : ℕ) (s : Option (Fin d × Bool)) :
    lazyLatticeStep d s =
      match s with
      | none => 0
      | some (j, true) => Pi.single j 1
      | some (j, false) => -Pi.single j 1 := by
  rfl

@[simp, grind =]
theorem lazyLatticeStep_none (d : ℕ) : lazyLatticeStep d none = 0 := by
  rfl

@[simp, grind =]
theorem lazyLatticeStep_some_true (d : ℕ) (j : Fin d) :
    lazyLatticeStep d (some (j, true)) = Pi.single j 1 := by
  rfl

@[simp, grind =]
theorem lazyLatticeStep_some_false (d : ℕ) (j : Fin d) :
    lazyLatticeStep d (some (j, false)) = -Pi.single j 1 := by
  rfl

private lemma card_option_fin_prod_bool (d : ℕ) :
    Fintype.card (Option (Fin d × Bool)) = 2 * d + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, mul_comm]

/-- The step encoding `lazyLatticeStep d` is injective on `Option (Fin d × Bool)`. -/
theorem lazyLatticeStep_injective (d : ℕ) : Function.Injective (lazyLatticeStep d) := by
  intro s₁ s₂ h
  cases s₁ with
  | none =>
    cases s₂ with
    | none => rfl
    | some p =>
      rcases p with ⟨j, b⟩
      have hj := congrFun h j
      cases b <;> simp at hj
  | some p₁ =>
    rcases p₁ with ⟨j₁, b₁⟩
    cases s₂ with
    | none =>
      have hj := congrFun h j₁
      cases b₁ <;> simp at hj
    | some p₂ =>
      rcases p₂ with ⟨j₂, b₂⟩
      by_cases hjj : j₁ = j₂
      · subst hjj
        have hj := congrFun h j₁
        cases b₁ <;> cases b₂ <;> simp at hj ⊢
      · exfalso
        have hj := congrFun h j₁
        cases b₁ <;> cases b₂ <;> simp [Pi.single_eq_of_ne hjj] at hj

private def lazyStepNegEquiv (d : ℕ) : Option (Fin d × Bool) ≃ Option (Fin d × Bool) where
  toFun
    | none => none
    | some (j, b) => some (j, !b)
  invFun
    | none => none
    | some (j, b) => some (j, !b)
  left_inv s := by cases s with | none => rfl | some p => rcases p with ⟨j, b⟩; cases b <;> rfl
  right_inv s := by cases s with | none => rfl | some p => rcases p with ⟨j, b⟩; cases b <;> rfl

private lemma neg_lazyLatticeStep (d : ℕ) (s : Option (Fin d × Bool)) :
    -lazyLatticeStep d s = lazyLatticeStep d (lazyStepNegEquiv d s) := by
  cases s with
  | none => simp [lazyStepNegEquiv]
  | some p =>
    rcases p with ⟨j, b⟩
    cases b <;> simp [lazyStepNegEquiv]

/-- The single-step probability distribution of the `d`-dimensional lazy simple symmetric random
walk on `Fin d → ℤ`, assigning mass `1 / (2d + 1)` to `0` and to each signed standard basis vector
`± Pi.single j 1`. -/
noncomputable def lazyLatticeStepMeasure (d : ℕ) : Measure (Fin d → ℤ) :=
  (uniformOn (Set.univ : Set (Option (Fin d × Bool)))).map (lazyLatticeStep d)

theorem lazyLatticeStepMeasure_def (d : ℕ) :
    lazyLatticeStepMeasure d =
      (uniformOn (Set.univ : Set (Option (Fin d × Bool)))).map (lazyLatticeStep d) := by
  rfl

/-- For every dimension `d : ℕ` (including `d = 0`), `lazyLatticeStepMeasure d` is a probability
measure on `Fin d → ℤ`. -/
instance instIsProbabilityMeasureLazyLatticeStepMeasure (d : ℕ) :
    IsProbabilityMeasure (lazyLatticeStepMeasure d) where
  measure_univ := by
    rw [lazyLatticeStepMeasure_def,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Negation invariance of `lazyLatticeStepMeasure d`. -/
theorem lazyLatticeStepMeasure_map_neg (d : ℕ) :
    (lazyLatticeStepMeasure d).map Neg.neg = lazyLatticeStepMeasure d := by
  rw [lazyLatticeStepMeasure_def,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hcomp : (Neg.neg ∘ lazyLatticeStep d) = lazyLatticeStep d ∘ lazyStepNegEquiv d := by
    ext s j
    exact congrFun (neg_lazyLatticeStep d s) j
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Equiv.map_uniformOn_univ]

/-- Exact real mass `1 / (2d + 1)` of each atom `lazyLatticeStep d s`. -/
theorem lazyLatticeStepMeasure_real_step (d : ℕ) (s : Option (Fin d × Bool)) :
    (lazyLatticeStepMeasure d).real {lazyLatticeStep d s} = 1 / (2 * (d : ℝ) + 1) := by
  rw [lazyLatticeStepMeasure_def,
    map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : lazyLatticeStep d ⁻¹' {lazyLatticeStep d s} = ({s} : Finset _) := by
    ext t
    simp [(lazyLatticeStep_injective d).eq_iff]
  rw [hpre, Finset.uniformOn_univ_real_finset, Finset.card_singleton, Nat.cast_one,
    card_option_fin_prod_bool]
  push_cast
  rfl

@[simp, grind =]
theorem lazyLatticeStepMeasure_real_zero (d : ℕ) :
    (lazyLatticeStepMeasure d).real {0} = 1 / (2 * (d : ℝ) + 1) :=
  lazyLatticeStepMeasure_real_step d none

@[simp, grind =]
theorem lazyLatticeStepMeasure_real_single_one (d : ℕ) (j : Fin d) :
    (lazyLatticeStepMeasure d).real {Pi.single j 1} = 1 / (2 * (d : ℝ) + 1) :=
  lazyLatticeStepMeasure_real_step d (some (j, true))

@[simp, grind =]
theorem lazyLatticeStepMeasure_real_neg_single_one (d : ℕ) (j : Fin d) :
    (lazyLatticeStepMeasure d).real {-Pi.single j 1} = 1 / (2 * (d : ℝ) + 1) :=
  lazyLatticeStepMeasure_real_step d (some (j, false))

/-- Outside `{0} ∪ {± Pi.single j 1 | j : Fin d}`, `lazyLatticeStepMeasure d` assigns zero mass. -/
theorem lazyLatticeStepMeasure_real_eq_zero (d : ℕ) {v : Fin d → ℤ}
    (h0 : v ≠ 0) (hpos : ∀ j : Fin d, v ≠ Pi.single j 1)
    (hneg : ∀ j : Fin d, v ≠ -Pi.single j 1) :
    (lazyLatticeStepMeasure d).real {v} = 0 := by
  rw [lazyLatticeStepMeasure_def,
    map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hempty : lazyLatticeStep d ⁻¹' {v} = ∅ := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hs
    cases s with
    | none => exact h0 hs.symm
    | some p =>
      rcases p with ⟨j, b⟩
      cases b
      · exact hneg j hs.symm
      · exact hpos j hs.symm
  simp [hempty]

/-- Product path measure for `n` independent steps of the `d`-dimensional lazy lattice walk. -/
noncomputable def lazyLatticeWalkMeasure (d n : ℕ) : Measure (Fin n → Fin d → ℤ) :=
  Measure.pi fun _ : Fin n ↦ lazyLatticeStepMeasure d

theorem lazyLatticeWalkMeasure_def (d n : ℕ) :
    lazyLatticeWalkMeasure d n = Measure.pi fun _ : Fin n ↦ lazyLatticeStepMeasure d := by
  rfl

/-- `lazyLatticeWalkMeasure d n` is a probability measure for all `d, n : ℕ`. -/
instance instIsProbabilityMeasureLazyLatticeWalkMeasure (d n : ℕ) :
    IsProbabilityMeasure (lazyLatticeWalkMeasure d n) := by
  rw [lazyLatticeWalkMeasure_def]
  infer_instance

/-- Total displacement of an `n`-step walk trajectory `w : Fin n → Fin d → ℤ`. -/
def lazyLatticeSum {d n : ℕ} (w : Fin n → Fin d → ℤ) : Fin d → ℤ :=
  ∑ t : Fin n, w t

theorem lazyLatticeSum_def {d n : ℕ} (w : Fin n → Fin d → ℤ) :
    lazyLatticeSum w = ∑ t : Fin n, w t := by
  rfl

@[simp, grind =]
theorem lazyLatticeSum_apply {d n : ℕ} (w : Fin n → Fin d → ℤ) (j : Fin d) :
    lazyLatticeSum w j = ∑ t : Fin n, w t j := by
  simp [lazyLatticeSum]

/-- Position distribution at time `n` of the `d`-dimensional lazy simple random walk started at
the origin. -/
noncomputable def lazyLatticePositionMeasure (d n : ℕ) : Measure (Fin d → ℤ) :=
  (lazyLatticeWalkMeasure d n).map lazyLatticeSum

theorem lazyLatticePositionMeasure_def (d n : ℕ) :
    lazyLatticePositionMeasure d n = (lazyLatticeWalkMeasure d n).map lazyLatticeSum := by
  rfl

/-- `lazyLatticePositionMeasure d n` is a probability measure for all `d, n : ℕ`. -/
instance instIsProbabilityMeasureLazyLatticePositionMeasure (d n : ℕ) :
    IsProbabilityMeasure (lazyLatticePositionMeasure d n) where
  measure_univ := by
    rw [lazyLatticePositionMeasure_def,
      Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

@[simp, grind =]
theorem lazyLatticePositionMeasure_zero_steps (d : ℕ) :
    lazyLatticePositionMeasure d 0 = Measure.dirac 0 := by
  rw [lazyLatticePositionMeasure_def]
  have hsum : (lazyLatticeSum : (Fin 0 → Fin d → ℤ) → Fin d → ℤ) = fun _ ↦ 0 := by
    ext w j
    simp
  rw [hsum, Measure.map_const, measure_univ, one_smul]

@[simp, grind =]
theorem lazyLatticePositionMeasure_one_step (d : ℕ) :
    lazyLatticePositionMeasure d 1 = lazyLatticeStepMeasure d := by
  rw [lazyLatticePositionMeasure_def, lazyLatticeWalkMeasure_def]
  have heval : (lazyLatticeSum : (Fin 1 → Fin d → ℤ) → Fin d → ℤ) = fun w ↦ w 0 := by
    ext w j
    simp
  rw [heval, Measure.pi_map_eval]
  simp

/-- Any independent sequence `X : ℕ → Ω → (Fin d → ℤ)` whose terms each have law
`lazyLatticeStepMeasure d` has partial sums `∑ t ∈ Finset.range n, X t ω` distributed according to
`lazyLatticePositionMeasure d n`. -/
theorem hasLaw_sum_range_lazyLatticePositionMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℤ}
    (hindep : iIndepFun X P) (hlaw : ∀ t : ℕ, HasLaw (X t) (lazyLatticeStepMeasure d) P)
    (n : ℕ) :
    HasLaw (fun ω ↦ ∑ t ∈ Finset.range n, X t ω) (lazyLatticePositionMeasure d n) P := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure_iff.mpr inferInstance
  have hindep_fin : iIndepFun (fun t : Fin n ↦ X t) P := hindep.precomp Fin.val_injective
  have hpi : HasLaw (fun ω (t : Fin n) ↦ X t ω) (lazyLatticeWalkMeasure d n) P := by
    rw [lazyLatticeWalkMeasure_def]
    exact hindep_fin.hasLaw_pi fun t ↦ hlaw t
  have hsum_meas : Measurable (lazyLatticeSum (d := d) (n := n)) := measurable_of_countable _
  have hcomp : HasLaw (lazyLatticeSum ∘ fun ω (t : Fin n) ↦ X t ω)
      (lazyLatticePositionMeasure d n) P := by
    rw [lazyLatticePositionMeasure_def]
    exact (hasLaw_map hsum_meas.aemeasurable).comp hpi
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_apply, lazyLatticeSum_def]
  exact (Fin.sum_univ_eq_sum_range (fun t ↦ X t ω) n).symm

/-! ### 2. Fourier Inversion and Global Characteristic Function Decay -/

/-- Characteristic function of a single step of the `d`-dimensional lazy simple symmetric random
walk: `φ_d(θ) = (1 + 2 ∑_{j=1}^d cos θ_j) / (2d + 1)`. -/
noncomputable def lazyLatticeCharFun (d : ℕ) (θ : Fin d → ℝ) : ℝ :=
  (1 + 2 * ∑ j : Fin d, Real.cos (θ j)) / (2 * (d : ℝ) + 1)

theorem lazyLatticeCharFun_def (d : ℕ) (θ : Fin d → ℝ) :
    lazyLatticeCharFun d θ = (1 + 2 * ∑ j : Fin d, Real.cos (θ j)) / (2 * (d : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem lazyLatticeCharFun_zero (d : ℕ) : lazyLatticeCharFun d 0 = 1 := by
  rw [lazyLatticeCharFun_def]
  have hpos : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hpos]
  ring

@[simp, grind =]
theorem lazyLatticeCharFun_neg (d : ℕ) (θ : Fin d → ℝ) :
    lazyLatticeCharFun d (-θ) = lazyLatticeCharFun d θ := by
  simp [lazyLatticeCharFun_def]

private lemma lazyLatticeCharFun_eq_one_sub_sin_sq (d : ℕ) (θ : Fin d → ℝ) :
    lazyLatticeCharFun d θ =
      1 - (4 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (Real.sin (θ j / 2)) ^ 2 := by
  have hpos : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hcos : ∀ j : Fin d, Real.cos (θ j) = 1 - 2 * (Real.sin (θ j / 2)) ^ 2 := fun j ↦ by
    have h := Real.sin_sq_eq_half_sub (θ j / 2)
    have h2 : 2 * (θ j / 2) = θ j := by ring
    rw [h2] at h
    linarith
  rw [lazyLatticeCharFun_def]
  simp_rw [hcos, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hpos]
  ring

private lemma integral_cexp_lazyLatticeStepMeasure (d : ℕ) (θ : Fin d → ℝ) :
    (∫ x : Fin d → ℤ,
        Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (x j : ℂ))
        ∂lazyLatticeStepMeasure d) =
      (lazyLatticeCharFun d θ : ℂ) := by
  rw [lazyLatticeStepMeasure_def,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    TauCeti.Probability.integral_uniformOn_univ, card_option_fin_prod_bool, Fintype.sum_option,
    Fintype.sum_prod_type]
  simp only [lazyLatticeStep_none, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    Complex.exp_zero, Fintype.sum_bool, lazyLatticeStep_some_true, lazyLatticeStep_some_false,
    Pi.neg_apply, Int.cast_neg]
  have hsingle : ∀ j : Fin d,
      (∑ k : Fin d, (θ k : ℂ) * (((Pi.single j (1 : ℤ) : Fin d → ℤ) k : ℤ) : ℂ)) = (θ j : ℂ) :=
    fun j ↦ by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsingle_neg : ∀ j : Fin d,
      (∑ k : Fin d, (θ k : ℂ) * -(((Pi.single j (1 : ℤ) : Fin d → ℤ) k : ℤ) : ℂ)) =
        -(θ j : ℂ) := fun j ↦ by
    simp_rw [mul_neg, Finset.sum_neg_distrib, hsingle j]
  simp_rw [hsingle, hsingle_neg]
  have hcos : ∀ j : Fin d,
      Complex.exp (Complex.I * (θ j : ℂ)) + Complex.exp (Complex.I * -(θ j : ℂ)) =
        2 * ((Real.cos (θ j) : ℝ) : ℂ) := fun j ↦ by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.I * (θ j : ℂ) = (θ j : ℂ) * Complex.I := mul_comm _ _
    have h2 : Complex.I * -(θ j : ℂ) = -(θ j : ℂ) * Complex.I := by ring
    rw [h1, h2]
    ring
  simp_rw [hcos, ← Finset.mul_sum, Complex.real_smul, lazyLatticeCharFun_def]
  push_cast
  have hpos : (2 * (d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (2 * (d : ℝ) + 1) ≠ 0 by positivity)
  field_simp [hpos]

private lemma integral_cexp_lazyLatticePositionMeasure (d n : ℕ) (θ : Fin d → ℝ) :
    (∫ x : Fin d → ℤ,
        Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (x j : ℂ))
        ∂lazyLatticePositionMeasure d n) =
      (lazyLatticeCharFun d θ : ℂ) ^ n := by
  rw [lazyLatticePositionMeasure_def, lazyLatticeWalkMeasure_def,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  let f : (Fin d → ℤ) → ℂ := fun y ↦
    Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (y j : ℂ))
  have hprod : ∀ w : Fin n → Fin d → ℤ,
      Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * (lazyLatticeSum w j : ℂ)) =
        ∏ t : Fin n, f (w t) := fun w ↦ by
    dsimp only [f]
    rw [← Complex.exp_sum]
    congr 1
    simp_rw [lazyLatticeSum_apply, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_eq_pow f, Fintype.card_fin]
  exact congrArg (· ^ n) (integral_cexp_lazyLatticeStepMeasure d θ)

/-- Multivariate compact Fourier inversion on `[-π, π]^d` for the `n`-step transition probabilities
of the `d`-dimensional lazy simple random walk on `Fin d → ℤ`. -/
theorem lazyLatticePositionMeasure_real_eq_fourierIntegral (d n : ℕ) (v : Fin d → ℤ) :
    (lazyLatticePositionMeasure d n).real {v} =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ θ in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi),
          (lazyLatticeCharFun d θ) ^ n * Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) := by
  set Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)
  set μI : Measure ℝ := volume.restrict (Set.Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  set μQ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict Q
  have hμQ_eq : μQ = Measure.pi (fun _ : Fin d ↦ μI) := by
    change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict Q = _
    exact Measure.restrict_pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)
  have : IsFiniteMeasure μQ := by rw [hμQ_eq]; infer_instance
  set ν : Measure (Fin d → ℤ) := lazyLatticePositionMeasure d n
  let F : (Fin d → ℝ) → (Fin d → ℤ) → ℂ := fun θ x ↦
    Complex.exp (Complex.I * ∑ j : Fin d, (θ j : ℂ) * ((x j - v j : ℤ) : ℂ))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine Complex.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have h1 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℤ) ↦ (p.1 j : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply j).comp measurable_fst)
    have h2 : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℤ) ↦ ((p.2 j - v j : ℤ) : ℂ)) :=
      (measurable_of_countable (fun x : Fin d → ℤ ↦ ((x j - v j : ℤ) : ℂ))).comp measurable_snd
    exact h1.mul h2
  have hF_int : Integrable (Function.uncurry F) (μQ.prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    have harg : Complex.I * ∑ j : Fin d, (p.1 j : ℂ) * ((p.2 j - v j : ℤ) : ℂ) =
        ((∑ j : Fin d, p.1 j * ((p.2 j - v j : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    dsimp only [Function.uncurry, F]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  let G : (Fin d → ℝ) → ℂ := fun θ ↦
    Complex.exp (-Complex.I * ∑ j : Fin d, (θ j : ℂ) * (v j : ℂ)) *
      ((lazyLatticeCharFun d θ : ℂ) ^ n)
  have hleft : ∀ θ : Fin d → ℝ, ∫ x, F θ x ∂ν = G θ := fun θ ↦ by
    dsimp only [G]
    rw [← integral_cexp_lazyLatticePositionMeasure d n θ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [F]
    rw [← Complex.exp_add]
    congr 1
    simp_rw [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have hright : ∀ x : Fin d → ℤ,
      ∫ θ, F θ x ∂μQ = ({v} : Set (Fin d → ℤ)).indicator (fun _ ↦ (2 * Real.pi : ℂ) ^ d) x := by
    intro x
    let g : Fin d → ℝ → ℂ := fun j t ↦
      Complex.exp (Complex.I * (t : ℂ) * ((x j - v j : ℤ) : ℂ))
    have hprod : ∀ θ : Fin d → ℝ, F θ x = ∏ j : Fin d, g j (θ j) := fun θ ↦ by
      dsimp only [F, g]
      rw [Finset.mul_sum, Complex.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← mul_assoc]
    simp_rw [hprod]
    rw [hμQ_eq, MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ μI) g]
    have h1d : ∀ j : Fin d,
        ∫ t : ℝ, g j t ∂μI = if x j - v j = 0 then (2 * Real.pi : ℂ) else 0 :=
      fun j ↦ setIntegral_Icc_cexp_I_mul_intCast (x j - v j)
    simp_rw [h1d]
    by_cases hxv : x = v
    · subst hxv
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hxv
      have hne : x j - v j ≠ 0 := sub_ne_zero.mpr hj
      rw [Set.indicator_of_notMem (by simpa using hxv)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hne])
  have hEq : ∫ θ, G θ ∂μQ = (ν.real {v} : ℂ) * (2 * Real.pi : ℂ) ^ d := by
    calc ∫ θ, G θ ∂μQ
        = ∫ θ, ∫ x, F θ x ∂ν ∂μQ := by simp_rw [← hleft]
      _ = ∫ x, ∫ θ, F θ x ∂μQ ∂ν := hswap
      _ = ∫ x, ({v} : Set (Fin d → ℤ)).indicator (fun _ ↦ (2 * Real.pi : ℂ) ^ d) x ∂ν := by
            simp_rw [hright]
      _ = (ν.real {v} : ℂ) * (2 * Real.pi : ℂ) ^ d := by
            rw [integral_indicator (measurableSet_singleton v), setIntegral_const,
              Complex.real_smul]
  have hG_int : Integrable G μQ := by
    simpa [hleft] using hF_int.integral_prod_left
  have hre_comm := Complex.reCLM.integral_comp_comm hG_int
  change (∫ θ, (G θ).re ∂μQ) = (∫ θ, G θ ∂μQ).re at hre_comm
  have hG_re : ∀ θ : Fin d → ℝ,
      (G θ).re = (lazyLatticeCharFun d θ) ^ n * Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) :=
    fun θ ↦ by
      dsimp only [G]
      have hpow : (lazyLatticeCharFun d θ : ℂ) ^ n = (((lazyLatticeCharFun d θ) ^ n : ℝ) : ℂ) := by
        push_cast; rfl
      have harg : -Complex.I * ∑ j : Fin d, (θ j : ℂ) * (v j : ℂ) =
          ((-(∑ j : Fin d, θ j * (v j : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hpow, harg, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hRHS_re :
      ((ν.real {v} : ℂ) * (2 * Real.pi : ℂ) ^ d).re = ν.real {v} * (2 * Real.pi) ^ d := by
    have hp : (2 * Real.pi : ℂ) ^ d = (((2 * Real.pi) ^ d : ℝ) : ℂ) := by push_cast; rfl
    rw [hp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hreal_eq :
      (∫ θ, (lazyLatticeCharFun d θ) ^ n * Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) ∂μQ) =
        ν.real {v} * (2 * Real.pi) ^ d := by
    simp_rw [← hG_re]
    rw [hre_comm, hEq, hRHS_re]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pi_pos, neg_add_cancel, Real.rpow_zero]
  change ν.real {v} = (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ θ, (lazyLatticeCharFun d θ) ^ n * Real.cos (∑ j : Fin d, θ j * (v j : ℝ)) ∂μQ
  rw [hreal_eq, ← mul_assoc, mul_comm ((2 * Real.pi) ^ (-(d : ℝ))) (ν.real {v}), mul_assoc,
    hcancel, mul_one]

/-- Because of the lazy `0` atom of mass `1 / (2d + 1)`, `lazyLatticeCharFun d θ` is bounded
below everywhere by `-(2d - 1) / (2d + 1)`. -/
theorem neg_div_le_lazyLatticeCharFun (d : ℕ) (θ : Fin d → ℝ) :
    -(2 * (d : ℝ) - 1) / (2 * (d : ℝ) + 1) ≤ lazyLatticeCharFun d θ := by
  rw [lazyLatticeCharFun_def]
  have hsum : -(d : ℝ) ≤ ∑ j : Fin d, Real.cos (θ j) := by
    calc -(d : ℝ)
        = ∑ _ : Fin d, (-1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : Fin d, Real.cos (θ j) :=
          Finset.sum_le_sum fun j _ ↦ Real.neg_one_le_cos (θ j)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `lazyLatticeCharFun d θ` is strictly greater than `-1` for all `d : ℕ` and `θ : Fin d → ℝ`. -/
theorem neg_one_lt_lazyLatticeCharFun (d : ℕ) (θ : Fin d → ℝ) :
    -1 < lazyLatticeCharFun d θ := by
  have hlt : -1 < -(2 * (d : ℝ) - 1) / (2 * (d : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact hlt.trans_le (neg_div_le_lazyLatticeCharFun d θ)

/-- Global quadratic exponential bound on `[-π, π]^d` for `d ≥ 1`: there exists `c > 0` such that
`|lazyLatticeCharFun d θ| ≤ exp(-c ∑_j θ_j^2)` for all `θ ∈ [-π, π]^d`. -/
theorem exists_abs_lazyLatticeCharFun_le_exp (d : ℕ) [NeZero d] :
    ∃ c > 0, ∀ θ ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi),
      |lazyLatticeCharFun d θ| ≤ Real.exp (-c * ∑ j : Fin d, (θ j) ^ 2) := by
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  let c : ℝ := 2 / ((d : ℝ) * Real.pi ^ 2 * (2 * (d : ℝ) + 1))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun θ hθ ↦ ?_⟩
  let S : ℝ := ∑ j : Fin d, (θ j) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg (θ j)
  have habs_j : ∀ j : Fin d, |θ j| ≤ Real.pi := fun j ↦
    abs_le.mpr (hθ j (Set.mem_univ j))
  have hS_le : S ≤ (d : ℝ) * Real.pi ^ 2 := by
    calc S = ∑ j : Fin d, |θ j| ^ 2 := by dsimp only [S]; simp_rw [sq_abs]
      _ ≤ ∑ _ : Fin d, Real.pi ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (habs_j j) 2
      _ = (d : ℝ) * Real.pi ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hupper : lazyLatticeCharFun d θ ≤ 1 - c * S := by
    have hcos_sum : (∑ j : Fin d, Real.cos (θ j)) ≤ (d : ℝ) - (2 / Real.pi ^ 2) * S := by
      have hj : ∀ j : Fin d, Real.cos (θ j) ≤ 1 - 2 / Real.pi ^ 2 * (θ j) ^ 2 := fun j ↦
        Real.cos_le_one_sub_mul_cos_sq (habs_j j)
      calc (∑ j : Fin d, Real.cos (θ j))
          ≤ ∑ j : Fin d, (1 - 2 / Real.pi ^ 2 * (θ j) ^ 2) := Finset.sum_le_sum fun j _ ↦ hj j
        _ = (d : ℝ) - (2 / Real.pi ^ 2) * S := by
            dsimp only [S]
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            simp [Finset.sum_const, nsmul_eq_mul]
    have hφ_le : lazyLatticeCharFun d θ ≤
        1 - (4 / (Real.pi ^ 2 * (2 * (d : ℝ) + 1))) * S := by
      rw [lazyLatticeCharFun_def]
      have hden : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hden]
      have hpi2 : (Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      have hlin : (1 - (4 / (Real.pi ^ 2 * (2 * (d : ℝ) + 1))) * S) * (2 * (d : ℝ) + 1) =
          (2 * (d : ℝ) + 1) - (4 / Real.pi ^ 2) * S := by
        field_simp [hpi2, hden.ne']
      have h24 : 2 * ((2 / Real.pi ^ 2) * S) = (4 / Real.pi ^ 2) * S := by ring
      rw [hlin]
      linarith [hcos_sum, h24]
    have hc_le : c ≤ 4 / (Real.pi ^ 2 * (2 * (d : ℝ) + 1)) := by
      dsimp only [c]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_right hc_le hS_nonneg]
  have hlower : -(1 - c * S) ≤ lazyLatticeCharFun d θ := by
    have hcS : c * S ≤ 2 / (2 * (d : ℝ) + 1) := by
      calc c * S
          ≤ c * ((d : ℝ) * Real.pi ^ 2) := mul_le_mul_of_nonneg_left hS_le hc_pos.le
        _ = 2 / (2 * (d : ℝ) + 1) := by
            dsimp only [c]
            have hd_ne : (d : ℝ) ≠ 0 := by positivity
            have hpi_ne : Real.pi ^ 2 ≠ 0 := by positivity
            field_simp [hd_ne, hpi_ne]
    have hneg : -(1 - c * S) ≤ -(2 * (d : ℝ) - 1) / (2 * (d : ℝ) + 1) := by
      have hden : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hden]
      have hmul : (2 / (2 * (d : ℝ) + 1)) * (2 * (d : ℝ) + 1) = 2 :=
        div_mul_cancel₀ 2 hden.ne'
      nlinarith [mul_le_mul_of_nonneg_right hcS hden.le]
    exact hneg.trans (neg_div_le_lazyLatticeCharFun d θ)
  exact (abs_le.mpr ⟨hlower, hupper⟩).trans
    (by simpa [S, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-c * S))

/-! ### 3. Multivariate Local Central Limit Theorem and Spreading Bounds -/

/-- Approximating centered Gaussian local density at time `n` and lattice site `v : Fin d → ℤ` for
the `d`-dimensional lazy simple random walk (with per-coordinate step variance `2 / (2d + 1)`). -/
noncomputable def lazyLatticeGaussianDensity (d : ℕ) (n : ℕ) (v : Fin d → ℤ) : ℝ :=
  ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) *
    Real.exp (-((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * ∑ j : Fin d, (v j : ℝ) ^ 2)

theorem lazyLatticeGaussianDensity_def (d : ℕ) (n : ℕ) (v : Fin d → ℤ) :
    lazyLatticeGaussianDensity d n v =
      ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) *
        Real.exp (-((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * ∑ j : Fin d, (v j : ℝ) ^ 2) := by
  rfl

theorem lazyLatticeGaussianDensity_nonneg (d : ℕ) (n : ℕ) (v : Fin d → ℤ) :
    0 ≤ lazyLatticeGaussianDensity d n v := by
  rw [lazyLatticeGaussianDensity_def]
  positivity

@[simp, grind =]
theorem lazyLatticeGaussianDensity_zero (d : ℕ) (n : ℕ) :
    lazyLatticeGaussianDensity d n 0 = ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) := by
  simp [lazyLatticeGaussianDensity_def]

/-- For every `d, n : ℕ`, the pointwise local CLT discrepancies over `v : Fin d → ℤ` are bounded
above. -/
theorem bddAbove_range_abs_lazyLatticeWalk_sub_gaussian (d n : ℕ) :
    BddAbove (Set.range fun v : Fin d → ℤ ↦
      |(n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} -
        lazyLatticeGaussianDensity d n v|) := by
  refine ⟨(n : ℝ) ^ ((d : ℝ) / 2) + ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2), ?_⟩
  rintro _ ⟨v, rfl⟩
  have hprob : (lazyLatticePositionMeasure d n).real {v} ≤ 1 := by
    calc (lazyLatticePositionMeasure d n).real {v}
        ≤ (lazyLatticePositionMeasure d n).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  have h1 : |(n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v}| ≤
      (n : ℝ) ^ ((d : ℝ) / 2) := by
    have hrpow : 0 ≤ (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    rw [abs_of_nonneg (mul_nonneg hrpow measureReal_nonneg)]
    exact mul_le_of_le_one_right hrpow hprob
  have h2 : |lazyLatticeGaussianDensity d n v| ≤
      ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) := by
    rw [abs_of_nonneg (lazyLatticeGaussianDensity_nonneg d n v), lazyLatticeGaussianDensity_def]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have hsum : 0 ≤ ∑ j : Fin d, (v j : ℝ) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hcoef : -((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) ≤ 0 :=
      neg_nonpos.mpr (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hcoef hsum
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma integrable_exp_neg_mul_sum_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : Fin d → ℝ ↦ Real.exp (-a * ∑ j : Fin d, (s j) ^ 2)) volume := by
  have hprod : (fun s : Fin d → ℝ ↦ Real.exp (-a * ∑ j : Fin d, (s j) ^ 2)) =
      fun s : Fin d → ℝ ↦ ∏ j : Fin d, Real.exp (-a * (s j) ^ 2) := by
    ext s
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hprod]
  exact Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
    fun _ ↦ integrable_exp_neg_mul_sq ha

private lemma lazyLatticeGaussianDensity_eq_fourierIntegral
    (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (v : Fin d → ℤ) :
    lazyLatticeGaussianDensity d n v =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ s : Fin d → ℝ,
          Real.exp (-(1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2) *
            Real.cos (∑ j : Fin d, (s j / Real.sqrt (n : ℝ)) * (v j : ℝ)) := by
  set r : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_sq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set a : ℝ := 1 / (2 * (d : ℝ) + 1)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  set σ2 : ℝ := 2 / (2 * (d : ℝ) + 1)
  have hσ2_pos : 0 < σ2 := by dsimp only [σ2]; positivity
  let u : Fin d → ℝ := fun j ↦ (v j : ℝ) / r
  let H : Fin d → ℝ → ℂ := fun j x ↦
    Complex.exp (-Complex.I * (x : ℂ) * (u j : ℂ)) *
      Complex.exp (-((a * x ^ 2 : ℝ) : ℂ))
  have h1D : ∀ j : Fin d,
      ∫ x : ℝ, H j x =
        (((2 * Real.pi) * ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((1 : ℝ) / 2) *
          Real.exp (-((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * (v j : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro j
    have hg := ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hσ2_pos (u j)
    have hH_eq : (∫ x : ℝ, H j x) =
        ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (u j : ℂ)) *
          Complex.exp (-((σ2 * x ^ 2 / 2 : ℝ) : ℂ)) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [H, a, σ2]
      congr 2
      push_cast
      ring
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hint : (∫ x : ℝ, H j x) =
        (2 * (Real.pi : ℂ)) *
          (((1 / Real.sqrt (2 * Real.pi * σ2)) * Real.exp (-(u j) ^ 2 / (2 * σ2)) : ℝ) : ℂ) := by
      rw [hH_eq]
      have := congrArg ((2 * (Real.pi : ℂ)) * ·) hg
      simpa [← mul_assoc, mul_inv_cancel₀ h2pi_ne] using this.symm
    rw [hint]
    have hpref : 1 / Real.sqrt (2 * Real.pi * σ2) =
        ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((1 : ℝ) / 2) := by
      have harg : 2 * Real.pi * σ2 = (4 * Real.pi) / (2 * (d : ℝ) + 1) := by
        dsimp only [σ2]; ring
      rw [harg, Real.sqrt_div (by positivity), one_div_div,
        ← Real.sqrt_div (by positivity), Real.sqrt_eq_rpow]
    have hexp : -(u j) ^ 2 / (2 * σ2) =
        -((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * (v j : ℝ) ^ 2 := by
      dsimp only [u, σ2]
      rw [div_pow, hr_sq]
      have hd_ne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn_pos.ne', hd_ne]
      ring
    rw [hpref, hexp]
    push_cast
    ring
  have hprod_int :
      (∫ s : Fin d → ℝ, ∏ j : Fin d, H j (s j)) =
        (((2 * Real.pi) ^ d * lazyLatticeGaussianDensity d n v : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp_rw [h1D]
    rw [← Complex.ofReal_prod]
    congr 1
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
    have hb_nonneg : 0 ≤ (2 * (d : ℝ) + 1) / (4 * Real.pi) := by positivity
    have hrpow : (((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((1 : ℝ) / 2)) ^ d =
        ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_nonneg]
      congr 1
      ring
    rw [hrpow, lazyLatticeGaussianDensity_def, mul_pow]
    ring
  let G : (Fin d → ℝ) → ℂ := fun s ↦
    Complex.exp (-Complex.I * ∑ j : Fin d, (s j : ℂ) * (u j : ℂ)) *
      ((Real.exp (-a * ∑ j : Fin d, (s j) ^ 2) : ℝ) : ℂ)
  have hHG : ∀ s : Fin d → ℝ, (∏ j : Fin d, H j (s j)) = G s := fun s ↦ by
    dsimp only [H, G]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, Complex.ofReal_exp]
    congr 1
    · congr 1; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · congr 1; push_cast; simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hHG] at hprod_int
  have hG_int : Integrable G volume := by
    refine (integrable_exp_neg_mul_sum_sq ha_pos).mono' ?_ (ae_of_all _ fun s ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      dsimp only [G]
      fun_prop
    · dsimp only [G]
      have harg : -Complex.I * ∑ j : Fin d, (s j : ℂ) * (u j : ℂ) =
          ((-(∑ j : Fin d, s j * u j) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hre_comm := Complex.reCLM.integral_comp_comm hG_int
  change (∫ s : Fin d → ℝ, (G s).re) = (∫ s : Fin d → ℝ, G s).re at hre_comm
  have hG_re : ∀ s : Fin d → ℝ,
      (G s).re = Real.exp (-a * ∑ j : Fin d, (s j) ^ 2) *
        Real.cos (∑ j : Fin d, (s j / r) * (v j : ℝ)) := fun s ↦ by
    dsimp only [G, u]
    have hsum_eq : (∑ j : Fin d, (s j : ℂ) * (((v j : ℝ) / r : ℝ) : ℂ)) =
        (((∑ j : Fin d, (s j / r) * (v j : ℝ)) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have harg : -Complex.I * ∑ j : Fin d, (s j : ℂ) * (((v j : ℝ) / r : ℝ) : ℂ) =
        ((-(∑ j : Fin d, (s j / r) * (v j : ℝ)) : ℝ) : ℂ) * Complex.I := by
      rw [hsum_eq]; push_cast; ring
    rw [harg, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hreal_eq :
      (∫ s : Fin d → ℝ,
          Real.exp (-a * ∑ j : Fin d, (s j) ^ 2) *
            Real.cos (∑ j : Fin d, (s j / r) * (v j : ℝ))) =
        (2 * Real.pi) ^ d * lazyLatticeGaussianDensity d n v := by
    simp_rw [← hG_re]
    rw [hre_comm, hprod_int, Complex.ofReal_re]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pi_pos, neg_add_cancel, Real.rpow_zero]
  rw [hreal_eq, ← mul_assoc, hcancel, one_mul]

private lemma tendsto_ite_zero {q : ℝ → ℝ} {L : ℝ} (hq : Tendsto q (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ if x = 0 then L else q x) (𝓝 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds] at *
  intro ε hε
  have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, dist (q x) L < ε := hq ε hε
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with x hx
  split_ifs with hx0
  · simpa using hε
  · exact hx hx0

private lemma tendsto_sinc_zero :
    Tendsto (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else Real.sin x / x) (𝓝 0) (𝓝 1) := by
  refine tendsto_ite_zero ?_
  have hder := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at hder
  exact hder.congr fun x ↦ by simp [div_eq_inv_mul]

private lemma tendsto_log_one_sub_div_zero :
    Tendsto (fun x : ℝ ↦ if x = 0 then (-1 : ℝ) else Real.log (1 - x) / x) (𝓝 0) (𝓝 (-1)) := by
  refine tendsto_ite_zero ?_
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun x hx ↦
        neg_ne_zero.mpr hx)
  have hder := ((hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)).comp
    hneg).neg
  rw [inv_one] at hder
  refine hder.congr fun x ↦ ?_
  simp only [Function.comp_apply, Real.log_one, sub_zero, smul_eq_mul]
  rw [sub_eq_add_neg, div_eq_inv_mul, inv_neg]
  ring

private lemma tendsto_lazyLatticeCharFun_rescaled_pow (d : ℕ) (s : Fin d → ℝ) :
    Tendsto (fun n : ℕ ↦ (lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n) atTop
      (𝓝 (Real.exp (-(1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2))) := by
  let sinc : ℝ → ℝ := fun x ↦ if x = 0 then 1 else Real.sin x / x
  have hsinc_eq : ∀ x : ℝ, Real.sin x = x * sinc x := fun x ↦ by
    dsimp only [sinc]
    split_ifs with hx
    · subst hx; simp
    · exact (mul_div_cancel₀ _ hx).symm
  let logq : ℝ → ℝ := fun x ↦ if x = 0 then -1 else Real.log (1 - x) / x
  have hlogq_eq : ∀ x : ℝ, Real.log (1 - x) = x * logq x := fun x ↦ by
    dsimp only [logq]
    split_ifs with hx
    · subst hx; simp
    · exact (mul_div_cancel₀ _ hx).symm
  let y : ℕ → ℝ := fun n ↦
    (4 / (2 * (d : ℝ) + 1)) *
      ∑ j : Fin d, (Real.sin ((s j * (Real.sqrt (n : ℝ))⁻¹) / 2)) ^ 2
  have harg_zero : ∀ j : Fin d,
      Tendsto (fun n : ℕ ↦ (s j * (Real.sqrt (n : ℝ))⁻¹) / 2) atTop (𝓝 0) := fun j ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ s j / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using h1.div_const 2
  have hy_zero : Tendsto y atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n : ℕ ↦ ∑ j : Fin d, (Real.sin ((s j * (Real.sqrt (n : ℝ))⁻¹) / 2)) ^ 2)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦
        (((Real.continuous_sin.tendsto 0).comp (harg_zero j)).pow 2)
    simpa [y] using hsum.const_mul (4 / (2 * (d : ℝ) + 1))
  have hny : Tendsto (fun n : ℕ ↦ (n : ℝ) * y n) atTop
      (𝓝 ((1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2)) := by
    have hcoord : ∀ j : Fin d,
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.sin ((s j * (Real.sqrt (n : ℝ))⁻¹) / 2)) ^ 2)
          atTop (𝓝 ((s j) ^ 2 / 4)) := fun j ↦ by
      have hsinc_lim : Tendsto (fun n : ℕ ↦ (sinc ((s j * (Real.sqrt (n : ℝ))⁻¹) / 2)) ^ 2)
          atTop (𝓝 (1 ^ 2)) := (tendsto_sinc_zero.comp (harg_zero j)).pow 2
      have hm := hsinc_lim.const_mul ((s j) ^ 2 / 4)
      rw [one_pow, mul_one] at hm
      refine hm.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [hsinc_eq ((s j * (Real.sqrt (n : ℝ))⁻¹) / 2), mul_pow, div_pow, mul_pow, inv_pow,
        Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
      ring
    have hsum := (tendsto_finsetSum Finset.univ fun j _ ↦ hcoord j).const_mul
      (4 / (2 * (d : ℝ) + 1))
    have htarget : (4 / (2 * (d : ℝ) + 1)) * (∑ j : Fin d, (s j) ^ 2 / 4) =
        (1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2 := by
      simp_rw [div_eq_mul_inv _ (4 : ℝ), ← Finset.sum_mul]
      ring
    rw [htarget] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [y]
    rw [← Finset.mul_sum]
    ring
  have hlog_lim : Tendsto (fun n : ℕ ↦ logq (y n)) atTop (𝓝 (-1)) :=
    tendsto_log_one_sub_div_zero.comp hy_zero
  have hprod := hny.mul hlog_lim
  rw [mul_neg_one, ← neg_mul] at hprod
  have hexp := (Real.continuous_exp.tendsto _).comp hprod
  refine hexp.congr' ?_
  filter_upwards [hy_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hφ : lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s) = 1 - y n := by
    rw [lazyLatticeCharFun_eq_one_sub_sin_sq]
    dsimp only [y]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [Function.comp_apply, hφ, ← Real.rpow_natCast, Real.rpow_def_of_pos (sub_pos.mpr hn)]
  congr 1
  rw [hlogq_eq (y n)]
  ring

private lemma abs_lazyLatticeWalk_sub_gaussian_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (v : Fin d → ℤ) :
    |(n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} -
        lazyLatticeGaussianDensity d n v| ≤
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ((∫ s in Set.pi Set.univ
            (fun _ : Fin d ↦ Set.Icc (-Real.pi * Real.sqrt (n : ℝ))
              (Real.pi * Real.sqrt (n : ℝ))),
            |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n -
              Real.exp (-(1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2)|) +
          ∫ s in (Set.pi Set.univ
            (fun _ : Fin d ↦ Set.Icc (-Real.pi * Real.sqrt (n : ℝ))
              (Real.pi * Real.sqrt (n : ℝ))))ᶜ,
            Real.exp (-(1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2)) := by
  set r : ℝ := Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_pos
  set Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi)
  set Ir : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi * r) (Real.pi * r))
  have hIr_meas : MeasurableSet Ir := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  set g : (Fin d → ℝ) → ℝ := fun s ↦
    Real.exp (-(1 / (2 * (d : ℝ) + 1)) * ∑ j : Fin d, (s j) ^ 2)
  set φn : (Fin d → ℝ) → ℝ := fun s ↦ (lazyLatticeCharFun d (r⁻¹ • s)) ^ n
  set cfun : (Fin d → ℝ) → ℝ := fun s ↦ Real.cos (∑ j : Fin d, (s j / r) * (v j : ℝ))
  have hsmul_Ir : r⁻¹ • Ir = Q := by
    ext θ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr_pos.ne'), inv_inv]
    simp only [Ir, Q, Set.mem_pi, Set.mem_univ, forall_true_left, Pi.smul_apply, smul_eq_mul,
      Set.mem_Icc]
    refine forall_congr' fun j ↦ ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
    · nlinarith [h.1, hr_pos]
    · nlinarith [h.2, hr_pos]
    · nlinarith [h.1, hr_pos]
    · nlinarith [h.2, hr_pos]
  have hr_pow : r ^ d = (n : ℝ) ^ ((d : ℝ) / 2) := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hcov :
      (n : ℝ) ^ ((d : ℝ) / 2) *
          (∫ θ in Q, (lazyLatticeCharFun d θ) ^ n * Real.cos (∑ j : Fin d, θ j * (v j : ℝ))) =
        ∫ s in Ir, φn s * cfun s := by
    have hsmul := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (μ := (volume : Measure (Fin d → ℝ)))
      (fun θ : Fin d → ℝ ↦ (lazyLatticeCharFun d θ) ^ n * Real.cos (∑ j : Fin d, θ j * (v j : ℝ)))
      Ir (inv_pos.mpr hr_pos)
    rw [Module.finrank_fin_fun, inv_pow, inv_inv, hsmul_Ir, smul_eq_mul, hr_pow] at hsmul
    rw [← hsmul]
    refine setIntegral_congr_fun hIr_meas fun s _ ↦ ?_
    dsimp only [φn, cfun]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hLHS :
      (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} =
        (2 * Real.pi) ^ (-(d : ℝ)) * ∫ s in Ir, φn s * cfun s := by
    rw [lazyLatticePositionMeasure_real_eq_fourierIntegral, ← mul_assoc,
      mul_comm ((n : ℝ) ^ ((d : ℝ) / 2)), mul_assoc, hcov]
  have hRHS :
      lazyLatticeGaussianDensity d n v =
        (2 * Real.pi) ^ (-(d : ℝ)) * ∫ s : Fin d → ℝ, g s * cfun s :=
    lazyLatticeGaussianDensity_eq_fourierIntegral d hn v
  have hg_int : Integrable g volume :=
    integrable_exp_neg_mul_sum_sq (by positivity)
  have hgc_int : Integrable (fun s : Fin d → ℝ ↦ g s * cfun s) volume := by
    refine hg_int.mono' ?_ (ae_of_all _ fun s ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_
      dsimp only [g, cfun]
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit : (∫ s : Fin d → ℝ, g s * cfun s) =
      (∫ s in Ir, g s * cfun s) + ∫ s in Irᶜ, g s * cfun s :=
    (MeasureTheory.integral_add_compl hIr_meas hgc_int).symm
  have hIr_compact : IsCompact Ir := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hφc_intOn : IntegrableOn (fun s : Fin d → ℝ ↦ φn s * cfun s) Ir volume := by
    have hcont : Continuous (fun s : Fin d → ℝ ↦ φn s * cfun s) := by
      dsimp only [φn, cfun, lazyLatticeCharFun]
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hIr_compact
  have hφg_abs_intOn : IntegrableOn (fun s : Fin d → ℝ ↦ |φn s - g s|) Ir volume := by
    have hcont : Continuous (fun s : Fin d → ℝ ↦ |φn s - g s|) := by
      dsimp only [φn, g, lazyLatticeCharFun]
      fun_prop
    exact hcont.continuousOn.integrableOn_compact hIr_compact
  have hdiff :
      (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} -
          lazyLatticeGaussianDensity d n v =
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ((∫ s in Ir, (φn s - g s) * cfun s) - ∫ s in Irᶜ, g s * cfun s) := by
    rw [hLHS, hRHS, hsplit, ← mul_sub]
    congr 1
    rw [sub_add_eq_sub_sub, ← integral_sub hφc_intOn hgc_int.integrableOn]
    congr 1
    exact setIntegral_congr_fun hIr_meas fun s _ ↦ by ring
  have h1 : |∫ s in Ir, (φn s - g s) * cfun s| ≤ ∫ s in Ir, |φn s - g s| := by
    calc |∫ s in Ir, (φn s - g s) * cfun s|
        ≤ ∫ s in Ir, |(φn s - g s) * cfun s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ir, |φn s - g s| := by
          refine setIntegral_mono_on ?_ hφg_abs_intOn hIr_meas fun s _ ↦ ?_
          · exact (hφc_intOn.sub hgc_int.integrableOn).congr_fun
              (fun s _ ↦ by simp only [Pi.sub_apply]; ring) hIr_meas |>.abs
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |∫ s in Irᶜ, g s * cfun s| ≤ ∫ s in Irᶜ, g s := by
    calc |∫ s in Irᶜ, g s * cfun s|
        ≤ ∫ s in Irᶜ, |g s * cfun s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Irᶜ, g s := by
          refine setIntegral_mono_on hgc_int.integrableOn.abs hg_int.integrableOn hIr_meas.compl
            fun s _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hpref_pos : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) := by positivity
  rw [hdiff, abs_mul, abs_of_nonneg hpref_pos]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) hpref_pos

/-- Uniform multivariate local central limit theorem for the `d`-dimensional lazy simple random
walk (`1 ≤ d`): `sup_{v ∈ ℤ^d} |n^(d/2) P_n(v) - G_{d,n}(v)| → 0` as `n → ∞`. -/
theorem tendsto_sup_lazyLatticeWalk_sub_gaussian {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun n : ℕ ↦ ⨆ v : Fin d → ℤ,
        |(n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} -
          lazyLatticeGaussianDensity d n v|)
      atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_abs_lazyLatticeCharFun_le_exp d
  set a : ℝ := 1 / (2 * (d : ℝ) + 1)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  set g : (Fin d → ℝ) → ℝ := fun s ↦ Real.exp (-a * ∑ j : Fin d, (s j) ^ 2)
  let IBox : ℕ → Set (Fin d → ℝ) := fun n ↦
    Set.pi Set.univ
      (fun _ : Fin d ↦ Set.Icc (-Real.pi * Real.sqrt (n : ℝ)) (Real.pi * Real.sqrt (n : ℝ)))
  have hIBox_meas : ∀ n : ℕ, MeasurableSet (IBox n) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hevent_mem : ∀ s : Fin d → ℝ, ∀ᶠ n : ℕ in atTop, s ∈ IBox n := fun s ↦ by
    have hpi_sqrt : Tendsto (fun n : ℕ ↦ Real.pi * Real.sqrt (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop Real.pi_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hall : ∀ j : Fin d, ∀ᶠ n : ℕ in atTop, |s j| ≤ Real.pi * Real.sqrt (n : ℝ) :=
      fun j ↦ hpi_sqrt.eventually_ge_atTop |s j|
    filter_upwards [Filter.eventually_all.mpr hall] with n hn
    intro j _
    obtain ⟨h1, h2⟩ := abs_le.mp (hn j)
    exact ⟨by linarith, h2⟩
  let fMain : ℕ → (Fin d → ℝ) → ℝ := fun n s ↦
    if n = 0 then 0
    else (IBox n).indicator
      (fun s ↦ |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n - g s|) s
  let B : (Fin d → ℝ) → ℝ := fun s ↦ Real.exp (-c * ∑ j : Fin d, (s j) ^ 2) + g s
  have hB_int : Integrable B volume :=
    (integrable_exp_neg_mul_sum_sq hc_pos).add (integrable_exp_neg_mul_sum_sq ha_pos)
  have hMain_lim : Tendsto (fun n : ℕ ↦ ∫ s : Fin d → ℝ, fMain n s) atTop (𝓝 0) := by
    rw [← integral_zero (Fin d → ℝ) ℝ]
    refine tendsto_integral_of_dominated_convergence B ?_ hB_int ?_ ?_
    · intro n
      by_cases hn0 : n = 0
      · simp [fMain, hn0, aestronglyMeasurable_const]
      · simp only [fMain, hn0, ↓reduceIte]
        have hcont : Continuous (fun s : Fin d → ℝ ↦
            |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n - g s|) := by
          dsimp only [g, lazyLatticeCharFun]
          fun_prop
        exact hcont.aestronglyMeasurable.indicator (hIBox_meas n)
    · intro n
      refine ae_of_all _ fun s ↦ ?_
      have hB_nonneg : 0 ≤ B s := by dsimp only [B, g]; positivity
      by_cases hn0 : n = 0
      · simp [fMain, hn0, hB_nonneg]
      · simp only [fMain, hn0, ↓reduceIte]
        by_cases hs : s ∈ IBox n
        · rw [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hr_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          have hθ_mem : (Real.sqrt (n : ℝ))⁻¹ • s ∈
              Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi) := by
            intro j _
            have hj := hs j (Set.mem_univ j)
            simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hj ⊢
            have hmul : Real.sqrt (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ * s j) = s j :=
              mul_inv_cancel_left₀ hr_pos.ne' (s j)
            exact ⟨by nlinarith [hj.1, hr_pos, hmul], by nlinarith [hj.2, hr_pos, hmul]⟩
          have hφ_le : |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n| ≤
              Real.exp (-c * ∑ j : Fin d, (s j) ^ 2) := by
            rw [abs_pow]
            calc |lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)| ^ n
                ≤ (Real.exp (-c * ∑ j : Fin d, (((Real.sqrt (n : ℝ))⁻¹ • s) j) ^ 2)) ^ n :=
                  pow_le_pow_left₀ (abs_nonneg _) (hc_bound _ hθ_mem) n
              _ = Real.exp ((n : ℝ) *
                    (-c * ∑ j : Fin d, ((Real.sqrt (n : ℝ))⁻¹ * s j) ^ 2)) := by
                  rw [← exp_natCast_mul]
                  rfl
              _ = Real.exp (-c * ∑ j : Fin d, (s j) ^ 2) := by
                  congr 1
                  simp_rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, ← Finset.mul_sum]
                  field_simp [hn_pos.ne']
          calc |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n - g s|
              ≤ |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n| + |g s| :=
                abs_sub _ _
            _ ≤ Real.exp (-c * ∑ j : Fin d, (s j) ^ 2) + g s :=
                add_le_add hφ_le (le_of_eq (abs_of_pos (Real.exp_pos _)))
        · simp [Set.indicator_of_notMem hs, hB_nonneg]
    · refine ae_of_all _ fun s ↦ ?_
      have hlim :=
        ((tendsto_lazyLatticeCharFun_rescaled_pow d s).sub (tendsto_const_nhds (x := g s))).abs
      rw [sub_self, abs_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hevent_mem s] with n hn hs
      have hn0 : n ≠ 0 := by omega
      simp [fMain, hn0, Set.indicator_of_mem hs]
  have hTail_lim : Tendsto (fun n : ℕ ↦ ∫ s in (IBox n)ᶜ, g s) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ ∫ s in (IBox n)ᶜ, g s) =
        fun n : ℕ ↦ ∫ s : Fin d → ℝ, (IBox n)ᶜ.indicator g s := by
      ext n; exact (integral_indicator (hIBox_meas n).compl).symm
    rw [hrew, ← integral_zero (Fin d → ℝ) ℝ]
    refine tendsto_integral_of_dominated_convergence g ?_ (integrable_exp_neg_mul_sum_sq ha_pos)
      ?_ ?_
    · intro n
      exact (integrable_exp_neg_mul_sum_sq ha_pos).aestronglyMeasurable.indicator
        (hIBox_meas n).compl
    · intro n
      refine ae_of_all _ fun s ↦ ?_
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) s)]
      exact Set.indicator_le_self' (fun _ _ ↦ (Real.exp_pos _).le) s
    · refine ae_of_all _ fun s ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [hevent_mem s] with n hs
      exact (Set.indicator_of_notMem (not_not_intro hs : ¬ s ∈ (IBox n)ᶜ) _).symm
  let E : ℕ → ℝ := fun n ↦
    (2 * Real.pi) ^ (-(d : ℝ)) *
      ((∫ s : Fin d → ℝ, fMain n s) + ∫ s in (IBox n)ᶜ, g s)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hMain_lim.add hTail_lim).const_mul ((2 * Real.pi) ^ (-(d : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE_lim ?_ ?_
  · exact Filter.Eventually.of_forall fun n ↦
      le_ciSup_of_le (bddAbove_range_abs_lazyLatticeWalk_sub_gaussian d n) 0 (abs_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hfMain_eq : (∫ s : Fin d → ℝ, fMain n s) =
        ∫ s in IBox n, |(lazyLatticeCharFun d ((Real.sqrt (n : ℝ))⁻¹ • s)) ^ n - g s| := by
      simp only [fMain, hn0, ↓reduceIte]
      exact integral_indicator (hIBox_meas n)
    refine ciSup_le fun v ↦ ?_
    dsimp only [E]
    rw [hfMain_eq]
    exact abs_lazyLatticeWalk_sub_gaussian_le d hn v

/-- Two-sided return-probability bounds of order `n^(-d / 2)` for the `d`-dimensional lazy simple
random walk (`1 ≤ d`). -/
theorem exists_lazyLatticeWalk_diag_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (-(d : ℝ) / 2) ≤ (lazyLatticePositionMeasure d n).real {0} ∧
        (lazyLatticePositionMeasure d n).real {0} ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  set γ : ℝ := ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨γ / 2, 3 * γ / 2, by linarith, by linarith, ?_⟩
  have hlim := (Metric.tendsto_atTop.mp (tendsto_sup_lazyLatticeWalk_sub_gaussian hd))
    (γ / 2) (half_pos hγ_pos)
  obtain ⟨N, hN⟩ := hlim
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hdist
  have h0_lt : |(n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {0} - γ| <
      γ / 2 := by
    have hle := le_ciSup (bddAbove_range_abs_lazyLatticeWalk_sub_gaussian d n) (0 : Fin d → ℤ)
    rw [lazyLatticeGaussianDensity_zero] at hle
    exact hle.trans_lt ((le_abs_self _).trans_lt hdist)
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp h0_lt
  have hmul_inv : (n : ℝ) ^ (-(d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hn_pos]
    have hexp : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hrpow_pos : 0 < (n : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  constructor
  · have h1 : γ / 2 ≤ (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {0} := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hrpow_pos.le
    rw [← mul_assoc, hmul_inv, one_mul] at h2
    linarith
  · have h1 : (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {0} ≤
        3 * γ / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hrpow_pos.le
    rw [← mul_assoc, hmul_inv, one_mul] at h2
    linarith

private lemma sum_sq_intCast_le_sq_sum_natAbs {d : ℕ} (v : Fin d → ℤ) :
    (∑ j : Fin d, (v j : ℝ) ^ 2) ≤ ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ^ 2 := by
  have heq : (∑ j : Fin d, (v j : ℝ) ^ 2) = ∑ j : Fin d, ((v j).natAbs : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [heq, Nat.cast_sum]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ Nat.cast_nonneg _

/-- Uniform diffusive lower bound on the `ℓ_1` ball of radius `√n` (`1 ≤ d`): there exists `δ > 0`
such that eventually for all `v` with `‖v‖_1 ≤ √n`, `P_n(v) ≥ δ P_n(0)`. -/
theorem exists_lazyLatticeWalk_ball_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ v : Fin d → ℤ,
      ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) →
        δ * (lazyLatticePositionMeasure d n).real {0} ≤
          (lazyLatticePositionMeasure d n).real {v} := by
  set γ : ℝ := ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2)
  set β : ℝ := Real.exp (-((2 * (d : ℝ) + 1) / 4))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le_one : β ≤ 1 := by
    dsimp only [β]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨β / 4, by positivity, ?_⟩
  have hlim := (Metric.tendsto_atTop.mp (tendsto_sup_lazyLatticeWalk_sub_gaussian hd))
    (γ * β / 2) (by positivity)
  obtain ⟨N, hN⟩ := hlim
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn v hv
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist := hN n (le_of_max_le_left hn)
  rw [Real.dist_eq, sub_zero] at hdist
  have hsup_lt : (⨆ w : Fin d → ℤ,
      |(n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {w} -
        lazyLatticeGaussianDensity d n w|) < γ * β / 2 :=
    (le_abs_self _).trans_lt hdist
  have hv_err := (le_ciSup (bddAbove_range_abs_lazyLatticeWalk_sub_gaussian d n) v).trans_lt
    hsup_lt
  have h0_err := (le_ciSup (bddAbove_range_abs_lazyLatticeWalk_sub_gaussian d n) 0).trans_lt
    hsup_lt
  rw [lazyLatticeGaussianDensity_zero] at h0_err
  have hv_sq : (∑ j : Fin d, (v j : ℝ) ^ 2) ≤ (n : ℝ) := by
    calc (∑ j : Fin d, (v j : ℝ) ^ 2)
        ≤ ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ^ 2 := sum_sq_intCast_le_sq_sum_natAbs v
      _ ≤ (Real.sqrt (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2
      _ = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hg_low : γ * β ≤ lazyLatticeGaussianDensity d n v := by
    rw [lazyLatticeGaussianDensity_def]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ_pos.le
    have hdiv : ((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * ∑ j : Fin d, (v j : ℝ) ^ 2 ≤
        (2 * (d : ℝ) + 1) / 4 := by
      calc ((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * ∑ j : Fin d, (v j : ℝ) ^ 2
          ≤ ((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hv_sq (by positivity)
        _ = (2 * (d : ℝ) + 1) / 4 := by field_simp [hn_pos.ne']
    linarith
  have hv_scaled : γ * β / 2 ≤
      (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} := by
    linarith [(abs_lt.mp hv_err).1, hg_low]
  have h0_scaled : (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {0} ≤
      2 * γ := by
    nlinarith [(abs_lt.mp h0_err).2, hβ_le_one, hγ_pos]
  have hrpow_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hscaled_cmp :
      (n : ℝ) ^ ((d : ℝ) / 2) * ((β / 4) * (lazyLatticePositionMeasure d n).real {0}) ≤
        (n : ℝ) ^ ((d : ℝ) / 2) * (lazyLatticePositionMeasure d n).real {v} := by
    have hmul := mul_le_mul_of_nonneg_left h0_scaled (by positivity : (0 : ℝ) ≤ β / 4)
    nlinarith [hv_scaled]
  exact le_of_mul_le_mul_left hscaled_cmp hrpow_pos

/-- Uniform diffusive lower bound on the `ℓ_1` sphere of radius `n` at time `n^2` (`1 ≤ d`):
there exists `δ > 0` such that eventually for all `v` with `‖v‖_1 = n`,
`P_{n^2}(v) ≥ δ P_{n^2}(0)`. -/
theorem exists_lazyLatticeWalk_sphere_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ v : Fin d → ℤ,
      (∑ j : Fin d, (v j).natAbs) = n →
        δ * (lazyLatticePositionMeasure d (n ^ 2)).real {0} ≤
          (lazyLatticePositionMeasure d (n ^ 2)).real {v} := by
  obtain ⟨δ, hδ_pos, hball⟩ := exists_lazyLatticeWalk_ball_lower hd
  refine ⟨δ, hδ_pos, ?_⟩
  have hpow_top : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  filter_upwards [hpow_top.eventually hball] with n hn v hv
  refine hn v ?_
  rw [hv, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)]

/-! ### 4. Concrete Benchmarks and Non-Vacuity Witnesses -/

/-- One-dimensional 1-step benchmark: the lazy walk on `Fin 1 → ℤ` stays at `0` with probability
`1 / 3`. -/
theorem lazyLatticePositionMeasure_one_one_real_zero :
    (lazyLatticePositionMeasure 1 1).real {0} = 1 / 3 := by
  rw [lazyLatticePositionMeasure_one_step, lazyLatticeStepMeasure_real_zero]
  norm_num

/-- One-dimensional 1-step benchmark: the lazy walk on `Fin 1 → ℤ` steps to `+e_0` with probability
`1 / 3`. -/
theorem lazyLatticePositionMeasure_one_one_real_single :
    (lazyLatticePositionMeasure 1 1).real {Pi.single 0 1} = 1 / 3 := by
  rw [lazyLatticePositionMeasure_one_step, lazyLatticeStepMeasure_real_single_one]
  norm_num

/-- Concrete planar (`d = 2`) realization on the infinite product probability space
`ℕ → Option (Fin 2 × Bool)`: there exists an independent identically distributed sequence of steps
with law `lazyLatticeStepMeasure 2` whose partial sums satisfy the uniform planar Gaussian local
central limit theorem. -/
theorem exists_planar_lazyLatticeWalk_localCLT :
    Nontrivial (Fin 2 → ℤ) ∧
      ∃ (P : Measure (ℕ → Option (Fin 2 × Bool))) (_ : IsProbabilityMeasure P)
        (X : ℕ → (ℕ → Option (Fin 2 × Bool)) → Fin 2 → ℤ),
        iIndepFun X P ∧
          (∀ t : ℕ, HasLaw (X t) (lazyLatticeStepMeasure 2) P) ∧
          Tendsto
            (fun n : ℕ ↦ ⨆ v : Fin 2 → ℤ,
              |(n : ℝ) * P.real {ω | (∑ t ∈ Finset.range n, X t ω) = v} -
                (5 / (4 * Real.pi)) *
                  Real.exp (-(5 / (4 * (n : ℝ))) * ∑ j : Fin 2, (v j : ℝ) ^ 2)|)
            atTop (𝓝 0) := by
  let μ0 : Measure (Option (Fin 2 × Bool)) := uniformOn Set.univ
  let P : Measure (ℕ → Option (Fin 2 × Bool)) := Measure.infinitePi (fun _ : ℕ ↦ μ0)
  let X : ℕ → (ℕ → Option (Fin 2 × Bool)) → Fin 2 → ℤ :=
    fun t ω ↦ lazyLatticeStep 2 (ω t)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ0) (X := fun _ ↦ lazyLatticeStep 2)
      (fun _ ↦ measurable_of_countable _)
  have hlaw : ∀ t : ℕ, HasLaw (X t) (lazyLatticeStepMeasure 2) P := fun t ↦
    { aemeasurable :=
        ((measurable_of_countable (lazyLatticeStep 2)).comp (measurable_pi_apply t)).aemeasurable
      map_eq := by
        have hcomp : X t = lazyLatticeStep 2 ∘ (fun ω : ℕ → Option (Fin 2 × Bool) ↦ ω t) := rfl
        rw [hcomp, ← Measure.map_map (measurable_of_countable (lazyLatticeStep 2))
          (measurable_pi_apply t)]
        change Measure.map (lazyLatticeStep 2)
          ((Measure.infinitePi (fun _ : ℕ ↦ μ0)).map (fun ω ↦ ω t)) = lazyLatticeStepMeasure 2
        rw [Measure.infinitePi_map_eval, lazyLatticeStepMeasure_def] }
  have hclt := tendsto_sup_lazyLatticeWalk_sub_gaussian (d := 2) (by omega)
  refine ⟨inferInstance, P, inferInstance, X, hindep, hlaw, ?_⟩
  refine hclt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  refine congrArg sSup (Set.ext fun y ↦ exists_congr fun v ↦ ?_)
  dsimp only
  have hsum_law := hasLaw_sum_range_lazyLatticePositionMeasure hindep hlaw n
  have hprob_eq : P.real {ω | (∑ t ∈ Finset.range n, X t ω) = v} =
      (lazyLatticePositionMeasure 2 n).real {v} :=
    hsum_law.measureReal_eq (measurableSet_singleton v)
  have hg_eq : lazyLatticeGaussianDensity 2 n v =
      (5 / (4 * Real.pi)) * Real.exp (-(5 / (4 * (n : ℝ))) * ∑ j : Fin 2, (v j : ℝ) ^ 2) := by
    rw [lazyLatticeGaussianDensity_def]
    norm_num
  rw [hprob_eq, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, hg_eq]

end ProbabilityTheory
