module

public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Basic

import Mathlib.Data.Fintype.Order

/-!
# Finite-Rank Symmetric Kernels

A symmetric kernel `K : SymmKernel Ω μ` has **finite rank** (of rank at most `r`) if it decomposes
`(μ.prod μ)`-almost everywhere as a finite symmetric sum of outer products of bounded measurable
functions:
`K x y = ∑ k : Fin r, lam k * phi k x * phi k y`.
This module develops the algebraic, pullback, and operator theory of finite-rank symmetric kernels
on arbitrary measurable and probability carriers:

1. **Bundled finite-rank kernels and rank predicates** (`SymmKernel.rankOne`,
   `SymmKernel.ofFiniteRank`, `SymmKernel.IsFiniteRankOf`, `SymmKernel.IsFiniteRank`,
   `SymmKernel.IsFiniteRankOfPointwise`, `SymmKernel.IsFiniteRankPointwise`): constructors for
   rank-one and finite-rank symmetric kernels, almost-everywhere and pointwise finite-rank
   predicates with rank bounds `r : ℕ`, and equivalence with `SymmKernel.ofFiniteRank`.
2. **Vector-space closure, rank monotonicity, and pullback invariance**: rank-zero characterization
   (`K.IsFiniteRankOf 0 ↔ K =ᵐ[μ.prod μ] 0`), rank-bound monotonicity (`r ≤ s`), closure under
   scalar multiplication, addition, negation, and subtraction, contravariant pullback invariance
   along measurable maps (everywhere without measure hypotheses for pointwise finite rank, and along
   measure-preserving maps for a.e. finite rank), and preservation under two-edge path composition
   `SymmKernel.pathTwo` and graphon signed kernels `Graphon.signedKernel`.
3. **Step graphons and finite matrix graphons** (`isFiniteRankOf_stepGraphon`,
   `isFiniteRank_stepGraphon`, `isFiniteRankOf_ofMatrix`, `isFiniteRank_ofMatrix`): every step
   graphon on a finite measurable partition `P` has rank at most `Fintype.card P.parts ^ 2` via
   polarization on part indicator functions, and every finite matrix graphon `Graphon.ofMatrix` has
   finite rank.
4. **Finite-dimensional range of the integral operator**
   (`SymmKernel.IsFiniteRankOf.exists_integralOp_ae_eq_sum`, `SymmKernel.integralOpAEEq`,
   `SymmKernel.IsFiniteRankOf.finrank_range_integralOpAEEq_le`): for any `K` with `IsFiniteRankOf r`
   and any integrable `h : Ω → ℝ`, `K.integralOp h` agrees `μ`-a.e. with a linear combination of
   the `r` factor functions `phi k`, so the range of the induced linear operator in `Ω →ₘ[μ] ℝ`
   has `ℝ`-dimension at most `r`.
5. **Positive and sharpness witnesses**: constant graphons `Graphon.const` have rank at most `1`
   (and strictly rank `1` when `p ≠ 0`), while `K.IsFiniteRankOf 0 ↔ K =ᵐ[μ.prod μ] 0`.

## Main declarations

- `TauCeti.DenseGraphLimits.SymmKernel.rankOne`, `TauCeti.DenseGraphLimits.SymmKernel.ofFiniteRank`:
  bundled rank-one and finite-rank symmetric kernels.
- `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRank`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOfPointwise`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankPointwise`: almost-everywhere and pointwise
  finite-rank predicates with rank bounds.
- `TauCeti.DenseGraphLimits.SymmKernel.isFiniteRankOf_zero`,
  `TauCeti.DenseGraphLimits.SymmKernel.isFiniteRank_zero`,
  `TauCeti.DenseGraphLimits.SymmKernel.isFiniteRankOf_zero_iff`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.mono`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.smul`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.add`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.neg`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.sub`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.comap`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOfPointwise.comap`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.pathTwo`,
  `TauCeti.DenseGraphLimits.Graphon.IsFiniteRankOf.signedKernel`: structural closure laws.
- `TauCeti.DenseGraphLimits.isFiniteRankOf_stepGraphon`,
  `TauCeti.DenseGraphLimits.isFiniteRank_stepGraphon`,
  `TauCeti.DenseGraphLimits.isFiniteRankOf_ofMatrix`,
  `TauCeti.DenseGraphLimits.isFiniteRank_ofMatrix`: finite rank of step graphons and finite matrix
  graphons.
- `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.exists_integralOp_ae_eq_sum`,
  `TauCeti.DenseGraphLimits.SymmKernel.integralOpAEEq`,
  `TauCeti.DenseGraphLimits.SymmKernel.IsFiniteRankOf.finrank_range_integralOpAEEq_le`:
  finite-dimensional range of the integral operator.
- `TauCeti.DenseGraphLimits.isFiniteRankOf_const`,
  `TauCeti.DenseGraphLimits.isFiniteRank_const`,
  `TauCeti.DenseGraphLimits.not_isFiniteRankOf_const_zero`: constant-graphon witnesses.

## References

* Madelyn Andersen, *Finite rank kernel varieties: A variant of Hilbert's Nullstellensatz for
  graphons and applications to Hadamard matrices*, arXiv:2112.03885 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

namespace DenseGraphLimits

/-! ### 1. Bundled finite-rank kernels and rank predicates -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The bundled rank-one symmetric kernel `(x, y) ↦ c * φ x * φ y` generated by a measurable
uniformly bounded function `φ : Ω → ℝ` and scalar weight `c : ℝ`. -/
def SymmKernel.rankOne (μ : Measure Ω) (c : ℝ) (φ : Ω → ℝ)
    (hφ : Measurable φ) (hbdd : ∃ C, ∀ x, |φ x| ≤ C) : SymmKernel Ω μ where
  toFun x y := c * φ x * φ y
  symm' x y := by ring
  meas' := (measurable_const.mul (hφ.comp measurable_fst)).mul (hφ.comp measurable_snd)
  bdd' := by
    obtain ⟨C, hC⟩ := hbdd
    have hM : 0 ≤ max C 0 := le_max_right _ _
    refine ⟨|c| * max C 0 ^ 2, fun x y ↦ ?_⟩
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    have h1 : |φ x| ≤ max C 0 := (hC x).trans (le_max_left _ _)
    have h2 : |φ y| ≤ max C 0 := (hC y).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) h2 (abs_nonneg _)
      (mul_nonneg (abs_nonneg c) hM)

/-- Underlying-function equation for `SymmKernel.rankOne`. -/
theorem SymmKernel.rankOne_def (μ : Measure Ω) (c : ℝ) (φ : Ω → ℝ)
    (hφ : Measurable φ) (hbdd : ∃ C, ∀ x, |φ x| ≤ C) :
    ⇑(SymmKernel.rankOne μ c φ hφ hbdd) = fun x y ↦ c * φ x * φ y := by
  rfl

@[simp, grind =]
theorem SymmKernel.rankOne_apply (μ : Measure Ω) (c : ℝ) (φ : Ω → ℝ)
    (hφ : Measurable φ) (hbdd : ∃ C, ∀ x, |φ x| ≤ C) (x y : Ω) :
    SymmKernel.rankOne μ c φ hφ hbdd x y = c * φ x * φ y := by
  rfl

/-- The bundled finite-rank symmetric kernel `(x, y) ↦ ∑ k : Fin r, lam k * phi k x * phi k y`
built from weights `lam : Fin r → ℝ` and measurable uniformly bounded functions
`phi : Fin r → Ω → ℝ`. -/
def SymmKernel.ofFiniteRank (μ : Measure Ω) {r : ℕ} (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ)
    (hmeas : ∀ k, Measurable (phi k)) (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) :
    SymmKernel Ω μ where
  toFun x y := ∑ k : Fin r, lam k * phi k x * phi k y
  symm' x y := Finset.sum_congr rfl fun k _ ↦ by ring
  meas' := Finset.measurable_sum _ fun k _ ↦
    (measurable_const.mul ((hmeas k).comp measurable_fst)).mul ((hmeas k).comp measurable_snd)
  bdd' := by
    choose C hC using hbdd
    refine ⟨∑ k : Fin r, |lam k| * max (C k) 0 ^ 2, fun x y ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    have hM : 0 ≤ max (C k) 0 := le_max_right _ _
    have h1 : |phi k x| ≤ max (C k) 0 := (hC k x).trans (le_max_left _ _)
    have h2 : |phi k y| ≤ max (C k) 0 := (hC k y).trans (le_max_left _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) h2 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hM)

/-- Underlying-function equation for `SymmKernel.ofFiniteRank`. -/
theorem SymmKernel.ofFiniteRank_def (μ : Measure Ω) {r : ℕ} (lam : Fin r → ℝ)
    (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) :
    ⇑(SymmKernel.ofFiniteRank μ lam phi hmeas hbdd) =
      fun x y ↦ ∑ k : Fin r, lam k * phi k x * phi k y := by
  rfl

@[simp, grind =]
theorem SymmKernel.ofFiniteRank_apply (μ : Measure Ω) {r : ℕ} (lam : Fin r → ℝ)
    (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) (x y : Ω) :
    SymmKernel.ofFiniteRank μ lam phi hmeas hbdd x y =
      ∑ k : Fin r, lam k * phi k x * phi k y := by
  rfl

private theorem sum_symmKernel_apply {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    (f : ι → SymmKernel Ω μ) (x y : Ω) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, SymmKernel.coe_add, Pi.add_apply, ih]

/-- `SymmKernel.ofFiniteRank` equals the finite sum of the corresponding `SymmKernel.rankOne`
kernels. -/
theorem SymmKernel.ofFiniteRank_eq_sum_rankOne (μ : Measure Ω) {r : ℕ} (lam : Fin r → ℝ)
    (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) :
    SymmKernel.ofFiniteRank μ lam phi hmeas hbdd =
      ∑ k : Fin r, SymmKernel.rankOne μ (lam k) (phi k) (hmeas k) (hbdd k) := by
  ext x y
  rw [SymmKernel.ofFiniteRank_apply, sum_symmKernel_apply]
  rfl

variable {μ : Measure Ω}

/-- A symmetric kernel `K : SymmKernel Ω μ` has **finite rank at most `r`** (almost everywhere) if
there exist weights `lam : Fin r → ℝ` and measurable, uniformly bounded functions
`phi : Fin r → Ω → ℝ` such that `K x y = ∑ k : Fin r, lam k * phi k x * phi k y` for
`(μ.prod μ)`-almost every `(x, y)`. -/
def SymmKernel.IsFiniteRankOf (K : SymmKernel Ω μ) (r : ℕ) : Prop :=
  ∃ (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ),
    (∀ k, Measurable (phi k)) ∧
    (∀ k, ∃ C, ∀ x, |phi k x| ≤ C) ∧
    ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = ∑ k : Fin r, lam k * phi k p.1 * phi k p.2

/-- Unfolding lemma for `SymmKernel.IsFiniteRankOf`. -/
theorem SymmKernel.isFiniteRankOf_def (K : SymmKernel Ω μ) (r : ℕ) :
    K.IsFiniteRankOf r ↔
      ∃ (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ),
        (∀ k, Measurable (phi k)) ∧
        (∀ k, ∃ C, ∀ x, |phi k x| ≤ C) ∧
        ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = ∑ k : Fin r, lam k * phi k p.1 * phi k p.2 := by
  rfl

/-- `K.IsFiniteRankOf r` holds if and only if `K` agrees `(μ.prod μ)`-almost everywhere with some
bundled `SymmKernel.ofFiniteRank`. -/
theorem SymmKernel.isFiniteRankOf_iff_exists_ofFiniteRank (K : SymmKernel Ω μ) (r : ℕ) :
    K.IsFiniteRankOf r ↔
      ∃ (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
        (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C),
        ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = SymmKernel.ofFiniteRank μ lam phi hmeas hbdd p.1 p.2 := by
  constructor
  · rintro ⟨lam, phi, hmeas, hbdd, hae⟩
    exact ⟨lam, phi, hmeas, hbdd, hae⟩
  · rintro ⟨lam, phi, hmeas, hbdd, hae⟩
    exact ⟨lam, phi, hmeas, hbdd, hae⟩

/-- A symmetric kernel `K : SymmKernel Ω μ` has **finite rank** if `K.IsFiniteRankOf r` holds for
some natural number `r : ℕ`. -/
def SymmKernel.IsFiniteRank (K : SymmKernel Ω μ) : Prop :=
  ∃ r : ℕ, K.IsFiniteRankOf r

/-- Unfolding lemma for `SymmKernel.IsFiniteRank`. -/
theorem SymmKernel.isFiniteRank_def (K : SymmKernel Ω μ) :
    K.IsFiniteRank ↔ ∃ r : ℕ, K.IsFiniteRankOf r := by
  rfl

/-- Characterization of `SymmKernel.IsFiniteRank` in terms of `SymmKernel.IsFiniteRankOf`. -/
theorem SymmKernel.isFiniteRank_iff (K : SymmKernel Ω μ) :
    K.IsFiniteRank ↔ ∃ r : ℕ, K.IsFiniteRankOf r := by
  rfl

/-- Pointwise variant of `SymmKernel.IsFiniteRankOf`, requiring the finite-rank expansion to hold
at every pair `(x, y) : Ω × Ω` rather than `(μ.prod μ)`-almost everywhere. -/
def SymmKernel.IsFiniteRankOfPointwise (K : SymmKernel Ω μ) (r : ℕ) : Prop :=
  ∃ (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ),
    (∀ k, Measurable (phi k)) ∧
    (∀ k, ∃ C, ∀ x, |phi k x| ≤ C) ∧
    ∀ x y, K x y = ∑ k : Fin r, lam k * phi k x * phi k y

/-- Unfolding lemma for `SymmKernel.IsFiniteRankOfPointwise`. -/
theorem SymmKernel.isFiniteRankOfPointwise_def (K : SymmKernel Ω μ) (r : ℕ) :
    K.IsFiniteRankOfPointwise r ↔
      ∃ (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ),
        (∀ k, Measurable (phi k)) ∧
        (∀ k, ∃ C, ∀ x, |phi k x| ≤ C) ∧
        ∀ x y, K x y = ∑ k : Fin r, lam k * phi k x * phi k y := by
  rfl

/-- `K.IsFiniteRankOfPointwise r` holds if and only if `K` equals some bundled
`SymmKernel.ofFiniteRank`. -/
theorem SymmKernel.isFiniteRankOfPointwise_iff_exists_ofFiniteRank
    (K : SymmKernel Ω μ) (r : ℕ) :
    K.IsFiniteRankOfPointwise r ↔
      ∃ (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
        (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C),
        K = SymmKernel.ofFiniteRank μ lam phi hmeas hbdd := by
  constructor
  · rintro ⟨lam, phi, hmeas, hbdd, hpt⟩
    refine ⟨lam, phi, hmeas, hbdd, ?_⟩
    ext x y
    exact hpt x y
  · rintro ⟨lam, phi, hmeas, hbdd, rfl⟩
    exact ⟨lam, phi, hmeas, hbdd, fun _ _ ↦ rfl⟩

/-- Pointwise finite-rank predicate: `K.IsFiniteRankOfPointwise r` for some `r : ℕ`. -/
def SymmKernel.IsFiniteRankPointwise (K : SymmKernel Ω μ) : Prop :=
  ∃ r : ℕ, K.IsFiniteRankOfPointwise r

/-- Unfolding lemma for `SymmKernel.IsFiniteRankPointwise`. -/
theorem SymmKernel.isFiniteRankPointwise_def (K : SymmKernel Ω μ) :
    K.IsFiniteRankPointwise ↔ ∃ r : ℕ, K.IsFiniteRankOfPointwise r := by
  rfl

/-- Characterization of `SymmKernel.IsFiniteRankPointwise`. -/
theorem SymmKernel.isFiniteRankPointwise_iff (K : SymmKernel Ω μ) :
    K.IsFiniteRankPointwise ↔ ∃ r : ℕ, K.IsFiniteRankOfPointwise r := by
  rfl

/-- Every pointwise rank-`≤ r` decomposition yields an almost-everywhere rank-`≤ r`
decomposition. -/
theorem SymmKernel.IsFiniteRankOfPointwise.isFiniteRankOf {K : SymmKernel Ω μ} {r : ℕ}
    (hK : K.IsFiniteRankOfPointwise r) : K.IsFiniteRankOf r := by
  obtain ⟨lam, phi, hmeas, hbdd, hpt⟩ := hK
  exact ⟨lam, phi, hmeas, hbdd, ae_of_all _ fun p ↦ hpt p.1 p.2⟩

/-- Every pointwise finite-rank kernel is finite-rank. -/
theorem SymmKernel.IsFiniteRankPointwise.isFiniteRank {K : SymmKernel Ω μ}
    (hK : K.IsFiniteRankPointwise) : K.IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  ⟨r, hr.isFiniteRankOf⟩

/-- Every bundled `SymmKernel.ofFiniteRank` has pointwise finite rank at most `r`. -/
theorem SymmKernel.isFiniteRankOfPointwise_ofFiniteRank (μ : Measure Ω) {r : ℕ}
    (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) :
    (SymmKernel.ofFiniteRank μ lam phi hmeas hbdd).IsFiniteRankOfPointwise r :=
  ⟨lam, phi, hmeas, hbdd, fun _ _ ↦ rfl⟩

/-- Every bundled `SymmKernel.ofFiniteRank` has finite rank at most `r`. -/
theorem SymmKernel.isFiniteRankOf_ofFiniteRank (μ : Measure Ω) {r : ℕ}
    (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) :
    (SymmKernel.ofFiniteRank μ lam phi hmeas hbdd).IsFiniteRankOf r :=
  (SymmKernel.isFiniteRankOfPointwise_ofFiniteRank μ lam phi hmeas hbdd).isFiniteRankOf

/-- Every bundled `SymmKernel.ofFiniteRank` has finite rank. -/
theorem SymmKernel.isFiniteRank_ofFiniteRank (μ : Measure Ω) {r : ℕ}
    (lam : Fin r → ℝ) (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) :
    (SymmKernel.ofFiniteRank μ lam phi hmeas hbdd).IsFiniteRank :=
  ⟨r, SymmKernel.isFiniteRankOf_ofFiniteRank μ lam phi hmeas hbdd⟩

end Definitions

/-! ### 2. Structural closure and pullback invariance -/

section Closure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The zero symmetric kernel has pointwise rank `0`. -/
theorem SymmKernel.isFiniteRankOfPointwise_zero :
    (0 : SymmKernel Ω μ).IsFiniteRankOfPointwise 0 :=
  ⟨Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun _ _ ↦ by simp⟩

/-- The zero symmetric kernel has rank `0`. -/
theorem SymmKernel.isFiniteRankOf_zero :
    (0 : SymmKernel Ω μ).IsFiniteRankOf 0 :=
  SymmKernel.isFiniteRankOfPointwise_zero.isFiniteRankOf

/-- The zero symmetric kernel has finite rank. -/
theorem SymmKernel.isFiniteRank_zero :
    (0 : SymmKernel Ω μ).IsFiniteRank :=
  ⟨0, SymmKernel.isFiniteRankOf_zero⟩

/-- A symmetric kernel has pointwise rank `0` if and only if it is identically zero. -/
theorem SymmKernel.isFiniteRankOfPointwise_zero_iff (K : SymmKernel Ω μ) :
    K.IsFiniteRankOfPointwise 0 ↔ K = 0 := by
  constructor
  · rintro ⟨_, _, _, _, hpt⟩
    ext x y
    simpa using hpt x y
  · rintro rfl
    exact SymmKernel.isFiniteRankOfPointwise_zero

/-- A symmetric kernel has rank `0` if and only if it vanishes `(μ.prod μ)`-almost everywhere. -/
theorem SymmKernel.isFiniteRankOf_zero_iff (K : SymmKernel Ω μ) :
    K.IsFiniteRankOf 0 ↔ ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = 0 := by
  constructor
  · rintro ⟨_, _, _, _, hae⟩
    filter_upwards [hae] with p hp
    simpa using hp
  · intro hae
    refine ⟨Fin.elim0, Fin.elim0, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, ?_⟩
    filter_upwards [hae] with p hp
    simpa using hp

/-- Almost-everywhere equality preserves `IsFiniteRankOf r`. -/
theorem SymmKernel.IsFiniteRankOf.congr {K L : SymmKernel Ω μ} {r : ℕ}
    (h : ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = L p.1 p.2) (hK : K.IsFiniteRankOf r) :
    L.IsFiniteRankOf r := by
  obtain ⟨lam, phi, hmeas, hbdd, hae⟩ := hK
  refine ⟨lam, phi, hmeas, hbdd, ?_⟩
  filter_upwards [h, hae] with p hp hKp
  exact hp.symm.trans hKp

/-- Almost-everywhere equality preserves `IsFiniteRank`. -/
theorem SymmKernel.IsFiniteRank.congr {K L : SymmKernel Ω μ}
    (h : ∀ᵐ p ∂(μ.prod μ), K p.1 p.2 = L p.1 p.2) (hK : K.IsFiniteRank) :
    L.IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  ⟨r, hr.congr h⟩

/-- Monotonicity of pointwise finite-rank bounds: if `r ≤ s`, then any kernel of pointwise rank at
most `r` also has pointwise rank at most `s`. -/
theorem SymmKernel.IsFiniteRankOfPointwise.mono {K : SymmKernel Ω μ} {r s : ℕ} (hrs : r ≤ s)
    (hK : K.IsFiniteRankOfPointwise r) : K.IsFiniteRankOfPointwise s := by
  obtain ⟨lam, phi, hmeas, hbdd, hpt⟩ := hK
  let lam' : Fin s → ℝ := fun k ↦ if hk : k.val < r then lam ⟨k.val, hk⟩ else 0
  let phi' : Fin s → Ω → ℝ := fun k ↦ if hk : k.val < r then phi ⟨k.val, hk⟩ else fun _ ↦ 0
  refine ⟨lam', phi', ?_, ?_, ?_⟩
  · intro k
    dsimp only [phi']
    split_ifs with hk
    · exact hmeas ⟨k.val, hk⟩
    · exact measurable_const
  · intro k
    dsimp only [phi']
    split_ifs with hk
    · exact hbdd ⟨k.val, hk⟩
    · exact ⟨0, fun _ ↦ by simp⟩
  · intro x y
    rw [hpt x y]
    have hsum :
        ∑ k : Fin s, lam' k * phi' k x * phi' k y =
          ∑ k ∈ Finset.univ.map (Fin.castLEEmb hrs), lam' k * phi' k x * phi' k y := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      have hnot : ¬ k.val < r := by
        intro hlt
        exact hk (Finset.mem_map.2 ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp only [lam', dite_eq_right hnot, zero_mul]
    rw [hsum, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [lam', phi', Fin.coe_castLEEmb, Fin.val_castLE, dite_eq_left i.isLt]

/-- Monotonicity of finite-rank bounds: if `r ≤ s`, then any kernel of rank at most `r` also has
rank at most `s`. -/
theorem SymmKernel.IsFiniteRankOf.mono {K : SymmKernel Ω μ} {r s : ℕ} (hrs : r ≤ s)
    (hK : K.IsFiniteRankOf r) : K.IsFiniteRankOf s := by
  obtain ⟨lam, phi, hmeas, hbdd, hae⟩ := hK
  obtain ⟨lam', phi', hmeas', hbdd', hpt⟩ :=
    (SymmKernel.isFiniteRankOfPointwise_ofFiniteRank μ lam phi hmeas hbdd).mono hrs
  refine ⟨lam', phi', hmeas', hbdd', ?_⟩
  filter_upwards [hae] with p hp
  exact hp.trans (hpt p.1 p.2)

/-- Scalar multiplication preserves `IsFiniteRankOfPointwise r`. -/
theorem SymmKernel.IsFiniteRankOfPointwise.smul {K : SymmKernel Ω μ} {r : ℕ} (c : ℝ)
    (hK : K.IsFiniteRankOfPointwise r) : (c • K).IsFiniteRankOfPointwise r := by
  obtain ⟨lam, phi, hmeas, hbdd, hpt⟩ := hK
  refine ⟨fun k ↦ c * lam k, phi, hmeas, hbdd, fun x y ↦ ?_⟩
  simp only [SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul, hpt x y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scalar multiplication preserves `IsFiniteRankOf r`. -/
theorem SymmKernel.IsFiniteRankOf.smul {K : SymmKernel Ω μ} {r : ℕ} (c : ℝ)
    (hK : K.IsFiniteRankOf r) : (c • K).IsFiniteRankOf r := by
  obtain ⟨lam, phi, hmeas, hbdd, hae⟩ := hK
  refine ⟨fun k ↦ c * lam k, phi, hmeas, hbdd, ?_⟩
  filter_upwards [hae] with p hp
  simp only [SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul, hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Scalar multiplication preserves `IsFiniteRank`. -/
theorem SymmKernel.IsFiniteRank.smul {K : SymmKernel Ω μ} (c : ℝ)
    (hK : K.IsFiniteRank) : (c • K).IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  ⟨r, hr.smul c⟩

/-- Addition of kernels adds their pointwise rank bounds (`r + s`). -/
theorem SymmKernel.IsFiniteRankOfPointwise.add {K L : SymmKernel Ω μ} {r s : ℕ}
    (hK : K.IsFiniteRankOfPointwise r) (hL : L.IsFiniteRankOfPointwise s) :
    (K + L).IsFiniteRankOfPointwise (r + s) := by
  obtain ⟨lam₁, phi₁, hmeas₁, hbdd₁, hpt₁⟩ := hK
  obtain ⟨lam₂, phi₂, hmeas₂, hbdd₂, hpt₂⟩ := hL
  refine ⟨Fin.addCases lam₁ lam₂, Fin.addCases phi₁ phi₂, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hmeas₁ i
    · simpa using hmeas₂ j
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hbdd₁ i
    · simpa using hbdd₂ j
  · intro x y
    simp only [SymmKernel.coe_add, Pi.add_apply, hpt₁ x y, hpt₂ x y, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right]

/-- Addition of kernels adds their finite-rank bounds (`r + s`). -/
theorem SymmKernel.IsFiniteRankOf.add {K L : SymmKernel Ω μ} {r s : ℕ}
    (hK : K.IsFiniteRankOf r) (hL : L.IsFiniteRankOf s) :
    (K + L).IsFiniteRankOf (r + s) := by
  obtain ⟨lam₁, phi₁, hmeas₁, hbdd₁, hae₁⟩ := hK
  obtain ⟨lam₂, phi₂, hmeas₂, hbdd₂, hae₂⟩ := hL
  refine ⟨Fin.addCases lam₁ lam₂, Fin.addCases phi₁ phi₂, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hmeas₁ i
    · simpa using hmeas₂ j
  · intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using hbdd₁ i
    · simpa using hbdd₂ j
  · filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    simp only [SymmKernel.coe_add, Pi.add_apply, hp₁, hp₂, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right]

/-- The sum of two finite-rank symmetric kernels has finite rank. -/
theorem SymmKernel.IsFiniteRank.add {K L : SymmKernel Ω μ}
    (hK : K.IsFiniteRank) (hL : L.IsFiniteRank) : (K + L).IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  let ⟨s, hs⟩ := hL
  ⟨r + s, hr.add hs⟩

/-- Negation preserves `IsFiniteRankOfPointwise r`. -/
theorem SymmKernel.IsFiniteRankOfPointwise.neg {K : SymmKernel Ω μ} {r : ℕ}
    (hK : K.IsFiniteRankOfPointwise r) : (-K).IsFiniteRankOfPointwise r := by
  simpa only [neg_one_smul] using hK.smul (-1)

/-- Negation preserves `IsFiniteRankOf r`. -/
theorem SymmKernel.IsFiniteRankOf.neg {K : SymmKernel Ω μ} {r : ℕ}
    (hK : K.IsFiniteRankOf r) : (-K).IsFiniteRankOf r := by
  simpa only [neg_one_smul] using hK.smul (-1)

/-- Negation preserves `IsFiniteRank`. -/
theorem SymmKernel.IsFiniteRank.neg {K : SymmKernel Ω μ}
    (hK : K.IsFiniteRank) : (-K).IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  ⟨r, hr.neg⟩

/-- Subtraction of kernels yields pointwise rank at most `r + s`. -/
theorem SymmKernel.IsFiniteRankOfPointwise.sub {K L : SymmKernel Ω μ} {r s : ℕ}
    (hK : K.IsFiniteRankOfPointwise r) (hL : L.IsFiniteRankOfPointwise s) :
    (K - L).IsFiniteRankOfPointwise (r + s) := by
  rw [sub_eq_add_neg]
  exact hK.add hL.neg

/-- Subtraction of kernels yields finite rank at most `r + s`. -/
theorem SymmKernel.IsFiniteRankOf.sub {K L : SymmKernel Ω μ} {r s : ℕ}
    (hK : K.IsFiniteRankOf r) (hL : L.IsFiniteRankOf s) :
    (K - L).IsFiniteRankOf (r + s) := by
  rw [sub_eq_add_neg]
  exact hK.add hL.neg

/-- The difference of two finite-rank symmetric kernels has finite rank. -/
theorem SymmKernel.IsFiniteRank.sub {K L : SymmKernel Ω μ}
    (hK : K.IsFiniteRank) (hL : L.IsFiniteRank) : (K - L).IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  let ⟨s, hs⟩ := hL
  ⟨r + s, hr.sub hs⟩

/-- Pointwise finite rank pulls back along **any** measurable map `f : Ω' → Ω` with no measure
hypotheses required. -/
theorem SymmKernel.IsFiniteRankOfPointwise.comap {Ω' : Type*} [MeasurableSpace Ω']
    {K : SymmKernel Ω μ} {r : ℕ} (f : Ω' → Ω) (hf : Measurable f) (μ' : Measure Ω')
    (hK : K.IsFiniteRankOfPointwise r) :
    (K.comap f hf μ').IsFiniteRankOfPointwise r := by
  obtain ⟨lam, phi, hmeas, hbdd, hpt⟩ := hK
  refine ⟨lam, fun k x' ↦ phi k (f x'), fun k ↦ (hmeas k).comp hf, ?_, fun x' y' ↦ ?_⟩
  · intro k
    obtain ⟨C, hC⟩ := hbdd k
    exact ⟨C, fun x' ↦ hC (f x')⟩
  · rw [SymmKernel.comap_apply, hpt]

/-- Pointwise finite rank is preserved under pullback along any measurable map. -/
theorem SymmKernel.IsFiniteRankPointwise.comap {Ω' : Type*} [MeasurableSpace Ω']
    {K : SymmKernel Ω μ} (f : Ω' → Ω) (hf : Measurable f) (μ' : Measure Ω')
    (hK : K.IsFiniteRankPointwise) :
    (K.comap f hf μ').IsFiniteRankPointwise :=
  let ⟨r, hr⟩ := hK
  ⟨r, hr.comap f hf μ'⟩

/-- Almost-everywhere finite rank pulls back along any measure-preserving map `f : Ω' → Ω`. -/
theorem SymmKernel.IsFiniteRankOf.comap {Ω' : Type*} [MeasurableSpace Ω']
    {K : SymmKernel Ω μ} {r : ℕ} (f : Ω' → Ω) (hf : Measurable f) {μ' : Measure Ω'}
    [SFinite μ'] (hmp : MeasurePreserving f μ' μ)
    (hK : K.IsFiniteRankOf r) :
    (K.comap f hf μ').IsFiniteRankOf r := by
  obtain ⟨lam, phi, hmeas, hbdd, hae⟩ := hK
  refine ⟨lam, fun k x' ↦ phi k (f x'), fun k ↦ (hmeas k).comp hf, ?_, ?_⟩
  · intro k
    obtain ⟨C, hC⟩ := hbdd k
    exact ⟨C, fun x' ↦ hC (f x')⟩
  · let L := SymmKernel.ofFiniteRank μ lam phi hmeas hbdd
    have hmeas_eq : MeasurableSet {p : Ω × Ω | K p.1 p.2 = L p.1 p.2} :=
      measurableSet_eq_fun K.measurable L.measurable
    have hnull : (μ.prod μ) {p : Ω × Ω | K p.1 p.2 = L p.1 p.2}ᶜ = 0 :=
      ae_iff.1 hae
    have hnull' :
        (μ'.prod μ') ((Prod.map f f) ⁻¹' {p : Ω × Ω | K p.1 p.2 = L p.1 p.2}ᶜ) = 0 := by
      rw [← (hmp.prod hmp).map_eq, Measure.map_apply (hf.prodMap hf) hmeas_eq.compl] at hnull
      exact hnull
    rw [ae_iff]
    convert hnull' using 2
    ext q
    simp [L, SymmKernel.comap_apply, SymmKernel.ofFiniteRank_apply]

/-- Almost-everywhere finite rank is preserved under pullback along any measure-preserving map. -/
theorem SymmKernel.IsFiniteRank.comap {Ω' : Type*} [MeasurableSpace Ω']
    {K : SymmKernel Ω μ} (f : Ω' → Ω) (hf : Measurable f) {μ' : Measure Ω'}
    [SFinite μ'] (hmp : MeasurePreserving f μ' μ)
    (hK : K.IsFiniteRank) :
    (K.comap f hf μ').IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  ⟨r, hr.comap f hf hmp⟩

/-- The signed kernel `U = 2 W - 1` of a finite-rank graphon `W` has rank at most `r + 1`. -/
theorem Graphon.IsFiniteRankOf.signedKernel [IsProbabilityMeasure μ] {W : Graphon Ω μ} {r : ℕ}
    (hW : W.toSymmKernel.IsFiniteRankOf r) :
    W.signedKernel.IsFiniteRankOf (r + 1) := by
  have hconst : (Graphon.const μ 1).toSymmKernel.IsFiniteRankOf 1 :=
    ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ measurable_const,
      fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩, ae_of_all _ fun _ ↦ by simp⟩
  have heq : W.signedKernel = (2 : ℝ) • W.toSymmKernel - (Graphon.const μ 1).toSymmKernel := by
    ext x y
    simp [Graphon.signedKernel_apply]
  rw [heq]
  exact (hW.smul 2).sub hconst

/-- The signed kernel `U = 2 W - 1` of a finite-rank graphon has finite rank. -/
theorem Graphon.IsFiniteRank.signedKernel [IsProbabilityMeasure μ] {W : Graphon Ω μ}
    (hW : W.toSymmKernel.IsFiniteRank) :
    W.signedKernel.IsFiniteRank :=
  let ⟨r, hr⟩ := hW
  ⟨r + 1, Graphon.IsFiniteRankOf.signedKernel hr⟩

end Closure

/-! ### 3. Step graphons and finite matrix graphons -/

section StepAndMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Polarization for symmetric finite bilinear kernel expansions:** any symmetric kernel of the
form `K x y = ∑ i : ι, ∑ j : ι, A i j * ψ i x * ψ j y` with `A` symmetric and `ψ i` bounded and
measurable has pointwise rank at most `Fintype.card ι ^ 2`. -/
theorem SymmKernel.isFiniteRankOfPointwise_bilinear_sum {ι : Type*} [Fintype ι]
    (K : SymmKernel Ω μ) (A : ι → ι → ℝ) (hA : ∀ i j, A i j = A j i)
    (ψ : ι → Ω → ℝ) (hmeas : ∀ i, Measurable (ψ i)) (hbdd : ∀ i, ∃ C, ∀ x, |ψ i x| ≤ C)
    (hK : ∀ x y, K x y = ∑ i : ι, ∑ j : ι, A i j * ψ i x * ψ j y) :
    K.IsFiniteRankOfPointwise (Fintype.card ι ^ 2) := by
  classical
  let idx : ι → ℕ := fun i ↦ (Fintype.equivFin ι i).val
  let e : Fin (Fintype.card ι ^ 2) ≃ ι × ι :=
    (finCongr (by rw [Fintype.card_prod, sq])).symm.trans (Fintype.equivFin (ι × ι)).symm
  let lamPair : ι × ι → ℝ := fun p ↦
    if p.1 = p.2 then A p.1 p.1
    else if idx p.1 < idx p.2 then A p.1 p.2 / 2
    else -(A p.2 p.1 / 2)
  let phiPair : ι × ι → Ω → ℝ := fun p ↦
    if p.1 = p.2 then ψ p.1
    else if idx p.1 < idx p.2 then fun x ↦ ψ p.1 x + ψ p.2 x
    else fun x ↦ ψ p.2 x - ψ p.1 x
  refine ⟨fun k ↦ lamPair (e k), fun k ↦ phiPair (e k), ?_, ?_, ?_⟩
  · intro k
    dsimp only [phiPair]
    split_ifs
    · exact hmeas _
    · exact (hmeas _).add (hmeas _)
    · exact (hmeas _).sub (hmeas _)
  · intro k
    obtain ⟨C₁, hC₁⟩ := hbdd (e k).1
    obtain ⟨C₂, hC₂⟩ := hbdd (e k).2
    refine ⟨max C₁ 0 + max C₂ 0, fun x ↦ ?_⟩
    have h1 : |ψ (e k).1 x| ≤ max C₁ 0 := (hC₁ x).trans (le_max_left _ _)
    have h2 : |ψ (e k).2 x| ≤ max C₂ 0 := (hC₂ x).trans (le_max_left _ _)
    dsimp only [phiPair]
    split_ifs
    · linarith [le_max_right C₂ 0]
    · exact (abs_add_le _ _).trans (add_le_add h1 h2)
    · exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (add_comm _ _))
  · intro x y
    rw [hK x y, ← Fintype.sum_prod_type (f := fun p : ι × ι ↦ A p.1 p.2 * ψ p.1 x * ψ p.2 y)]
    have hreindex :
        ∑ k : Fin (Fintype.card ι ^ 2), lamPair (e k) * phiPair (e k) x * phiPair (e k) y =
          ∑ p : ι × ι, lamPair p * phiPair p x * phiPair p y :=
      e.sum_comp (fun p : ι × ι ↦ lamPair p * phiPair p x * phiPair p y)
    rw [hreindex]
    let f : ι × ι → ℝ := fun p ↦ lamPair p * phiPair p x * phiPair p y
    let g : ι × ι → ℝ := fun p ↦ A p.1 p.2 * ψ p.1 x * ψ p.2 y
    have hf_swap : ∑ p : ι × ι, f p.swap = ∑ p : ι × ι, f p :=
      (Equiv.prodComm ι ι).sum_comp f
    have hg_swap : ∑ p : ι × ι, g p.swap = ∑ p : ι × ι, g p :=
      (Equiv.prodComm ι ι).sum_comp g
    have hpair : ∀ p : ι × ι, f p + f p.swap = g p + g p.swap := by
      rintro ⟨i, j⟩
      rcases lt_trichotomy (idx i) (idx j) with hij | heq_idx | hji
      · have hij' : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hij
        have hji' : j ≠ i := hij'.symm
        have hnot : ¬ idx j < idx i := not_lt_of_gt hij
        simp only [f, g, Prod.swap_prod_mk, lamPair, phiPair, ite_eq_right hij',
          ite_eq_left hij, ite_eq_right hji', ite_eq_right hnot, hA i j]
        ring
      · have hij : i = j :=
          (Fintype.equivFin ι).injective (Fin.ext heq_idx)
        subst hij
        simp only [f, g, Prod.swap_prod_mk, lamPair, phiPair, ↓reduceIte]
      · have hij' : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hji
        have hji' : j ≠ i := hij'.symm
        have hnot : ¬ idx i < idx j := not_lt_of_gt hji
        simp only [f, g, Prod.swap_prod_mk, lamPair, phiPair, ite_eq_right hij',
          ite_eq_right hnot, ite_eq_right hji', ite_eq_left hji, hA i j]
        ring
    have h2 : (2 : ℝ) * ∑ p : ι × ι, f p = (2 : ℝ) * ∑ p : ι × ι, g p := by
      calc (2 : ℝ) * ∑ p : ι × ι, f p
          = (∑ p : ι × ι, f p) + ∑ p : ι × ι, f p.swap := by rw [hf_swap]; ring
        _ = ∑ p : ι × ι, (f p + f p.swap) := (Finset.sum_add_distrib).symm
        _ = ∑ p : ι × ι, (g p + g p.swap) := Finset.sum_congr rfl fun p _ ↦ hpair p
        _ = (∑ p : ι × ι, g p) + ∑ p : ι × ι, g p.swap := Finset.sum_add_distrib
        _ = (2 : ℝ) * ∑ p : ι × ι, g p := by rw [hg_swap]; ring
    linarith

/-- Every step graphon on a finite measurable partition `P` has pointwise rank at most
`Fintype.card P.parts ^ 2`. -/
theorem isFiniteRankOfPointwise_stepGraphon [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set Ω)) (hP : ∀ p ∈ P.parts, MeasurableSet p)
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ p q, val p q = val q p) :
    ((stepGraphon (μ := μ) P hP val hsymm).toSymmKernel).IsFiniteRankOfPointwise
      (Fintype.card P.parts ^ 2) := by
  classical
  refine SymmKernel.isFiniteRankOfPointwise_bilinear_sum
    ((stepGraphon (μ := μ) P hP val hsymm).toSymmKernel)
    (fun p q ↦ (val p q : ℝ)) (fun p q ↦ congrArg Subtype.val (hsymm p q))
    (fun p ↦ (p : Set Ω).indicator (fun _ ↦ (1 : ℝ)))
    (fun p ↦ measurable_const.indicator (hP p p.property))
    (fun p ↦ ⟨1, fun x ↦ by
      by_cases hx : x ∈ (p : Set Ω) <;> simp [hx]⟩)
    (fun x y ↦ ?_)
  let p₀ := P.indexedPartition.index x
  let q₀ := P.indexedPartition.index y
  have hx₀ : x ∈ (p₀ : Set Ω) := P.indexedPartition.mem_index x
  have hy₀ : y ∈ (q₀ : Set Ω) := P.indexedPartition.mem_index y
  rw [Graphon.coe_toSymmKernel, stepGraphon_apply P hP val hsymm hx₀ hy₀,
    Fintype.sum_eq_single p₀]
  · rw [Fintype.sum_eq_single q₀]
    · simp [hx₀, hy₀]
    · intro q hq
      have hy : y ∉ (q : Set Ω) := by
        intro hy
        apply hq
        apply Subtype.ext
        exact P.disjoint.elim q.property q₀.property (not_disjoint_iff.2 ⟨y, hy, hy₀⟩)
      simp [hy]
  · intro p hp
    have hx : x ∉ (p : Set Ω) := by
      intro hx
      apply hp
      apply Subtype.ext
      exact P.disjoint.elim p.property p₀.property (not_disjoint_iff.2 ⟨x, hx, hx₀⟩)
    simp [hx]

/-- Every step graphon on a finite measurable partition `P` has rank at most
`Fintype.card P.parts ^ 2`. -/
theorem isFiniteRankOf_stepGraphon [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set Ω)) (hP : ∀ p ∈ P.parts, MeasurableSet p)
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ p q, val p q = val q p) :
    ((stepGraphon (μ := μ) P hP val hsymm).toSymmKernel).IsFiniteRankOf
      (Fintype.card P.parts ^ 2) :=
  (isFiniteRankOfPointwise_stepGraphon P hP val hsymm).isFiniteRankOf

/-- Every step graphon on a finite measurable partition `P` has finite rank. -/
theorem isFiniteRank_stepGraphon [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set Ω)) (hP : ∀ p ∈ P.parts, MeasurableSet p)
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ p q, val p q = val q p) :
    ((stepGraphon (μ := μ) P hP val hsymm).toSymmKernel).IsFiniteRank :=
  ⟨Fintype.card P.parts ^ 2, isFiniteRankOf_stepGraphon P hP val hsymm⟩

/-- Every matrix graphon `Graphon.ofMatrix` on a `Fintype` carrier has pointwise rank at most
`Fintype.card κ ^ 2`. -/
theorem isFiniteRankOfPointwise_ofMatrix {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν : Measure κ) [IsProbabilityMeasure ν]
    (b : κ → κ → Set.Icc (0 : ℝ) 1) (hb : ∀ i j, b i j = b j i) :
    ((Graphon.ofMatrix ν b hb).toSymmKernel).IsFiniteRankOfPointwise (Fintype.card κ ^ 2) := by
  classical
  refine SymmKernel.isFiniteRankOfPointwise_bilinear_sum
    ((Graphon.ofMatrix ν b hb).toSymmKernel)
    (fun i j ↦ (b i j : ℝ)) (fun i j ↦ congrArg Subtype.val (hb i j))
    (fun i ↦ ({i} : Set κ).indicator (fun _ ↦ (1 : ℝ)))
    (fun i ↦ measurable_const.indicator (measurableSet_singleton i))
    (fun i ↦ ⟨1, fun x ↦ by by_cases hx : x = i <;> simp [hx]⟩)
    (fun x y ↦ ?_)
  rw [Graphon.coe_toSymmKernel, Graphon.ofMatrix_apply, Fintype.sum_eq_single x]
  · rw [Fintype.sum_eq_single y]
    · simp
    · intro j hj
      simp [Ne.symm hj]
  · intro i hi
    simp [Ne.symm hi]

/-- Every matrix graphon `Graphon.ofMatrix` on a `Fintype` carrier has rank at most
`Fintype.card κ ^ 2`. -/
theorem isFiniteRankOf_ofMatrix {κ : Type*} [Fintype κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν : Measure κ) [IsProbabilityMeasure ν]
    (b : κ → κ → Set.Icc (0 : ℝ) 1) (hb : ∀ i j, b i j = b j i) :
    ((Graphon.ofMatrix ν b hb).toSymmKernel).IsFiniteRankOf (Fintype.card κ ^ 2) :=
  (isFiniteRankOfPointwise_ofMatrix ν b hb).isFiniteRankOf

/-- Every matrix graphon `Graphon.ofMatrix` on a `Finite` carrier has finite rank. -/
theorem isFiniteRank_ofMatrix {κ : Type*} [Finite κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (ν : Measure κ) [IsProbabilityMeasure ν]
    (b : κ → κ → Set.Icc (0 : ℝ) 1) (hb : ∀ i j, b i j = b j i) :
    ((Graphon.ofMatrix ν b hb).toSymmKernel).IsFiniteRank := by
  let _ : Fintype κ := Fintype.ofFinite κ
  exact ⟨Fintype.card κ ^ 2, isFiniteRankOf_ofMatrix ν b hb⟩

end StepAndMatrix

/-! ### 4. Two-edge path kernel and finite-dimensional integral operator range -/

section IntegralOperator

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ μ
  | @insert a s ha ih =>
    have hsum : (fun z ↦ ∑ i ∈ insert a s, f i z) = f a + fun z ↦ ∑ i ∈ s, f i z := by
      ext z
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ z, ∑ i ∈ s, f i z ∂μ = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun z ↦ ∑ i ∈ s, f i z) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Two-edge path composition `K.pathTwo` of a finite-rank kernel `K` (`IsFiniteRankOf r`) has
rank at most `r * r`. -/
theorem SymmKernel.IsFiniteRankOf.pathTwo [IsProbabilityMeasure μ]
    {K : SymmKernel Ω μ} {r : ℕ} (hK : K.IsFiniteRankOf r) :
    K.pathTwo.IsFiniteRankOf (r * r) := by
  obtain ⟨lam, phi, hmeas, hbdd, hae⟩ := hK
  choose C hC using hbdd
  have hint_prod : ∀ i j : Fin r, Integrable (fun z ↦ phi i z * phi j z) μ := by
    intro i j
    refine (integrable_const (max (C i) 0 * max (C j) 0)).mono'
      ((hmeas i).mul (hmeas j)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hC i z).trans (le_max_left _ _)) ((hC j z).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  let A : Fin r → Fin r → ℝ := fun i j ↦ lam i * lam j * ∫ z, phi i z * phi j z ∂μ
  have hA : ∀ i j, A i j = A j i := fun i j ↦ by
    dsimp only [A]
    have hint_eq : ∫ z, phi i z * phi j z ∂μ = ∫ z, phi j z * phi i z ∂μ :=
      integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
    rw [hint_eq]
    ring
  have hbil := SymmKernel.isFiniteRankOfPointwise_bilinear_sum
    (SymmKernel.ofFiniteRank μ lam phi hmeas (fun k ↦ ⟨C k, hC k⟩)).pathTwo
    A hA phi hmeas (fun k ↦ ⟨C k, hC k⟩) (fun x y ↦ ?_)
  · rw [Fintype.card_fin, sq] at hbil
    have hae_slices : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = ∑ k : Fin r, lam k * phi k x * phi k y :=
      Measure.ae_ae_of_ae_prod hae
    have hae_path : ∀ᵐ p ∂(μ.prod μ),
        (SymmKernel.ofFiniteRank μ lam phi hmeas (fun k ↦ ⟨C k, hC k⟩)).pathTwo p.1 p.2 =
          K.pathTwo p.1 p.2 := by
      have hprod_slices : ∀ᵐ p : Ω × Ω ∂(μ.prod μ),
          (∀ᵐ z ∂μ, K p.1 z = ∑ k : Fin r, lam k * phi k p.1 * phi k z) ∧
          (∀ᵐ z ∂μ, K p.2 z = ∑ k : Fin r, lam k * phi k p.2 * phi k z) :=
        (Measure.quasiMeasurePreserving_fst.ae hae_slices).and
          (Measure.quasiMeasurePreserving_snd.ae hae_slices)
      filter_upwards [hprod_slices] with p ⟨hp1, hp2⟩
      rw [SymmKernel.pathTwo_apply_eq_integral, SymmKernel.pathTwo_apply_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hp1, hp2] with z hz1 hz2
      rw [SymmKernel.ofFiniteRank_apply, SymmKernel.ofFiniteRank_apply, ← hz1,
        K.symm z p.2, hz2]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact hbil.isFiniteRankOf.congr hae_path
  · rw [SymmKernel.pathTwo_apply_eq_integral]
    have hprod_expand : ∀ z,
        (SymmKernel.ofFiniteRank μ lam phi hmeas (fun k ↦ ⟨C k, hC k⟩)) x z *
          (SymmKernel.ofFiniteRank μ lam phi hmeas (fun k ↦ ⟨C k, hC k⟩)) z y =
          ∑ j : Fin r, ∑ i : Fin r,
            (lam i * phi i x) * (lam j * phi j y) * (phi i z * phi j z) := by
      intro z
      simp only [SymmKernel.ofFiniteRank_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hprod_expand]
    rw [integral_finset_sum_real _ _ fun j _ ↦
      integrable_finset_sum_real _ _ fun i _ ↦ (hint_prod i j).const_mul _]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_real _ _ fun j _ ↦ (hint_prod j i).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    dsimp only [A]
    ring

/-- Two-edge path composition `K.pathTwo` of a finite-rank kernel `K` has finite rank. -/
theorem SymmKernel.IsFiniteRank.pathTwo [IsProbabilityMeasure μ]
    {K : SymmKernel Ω μ} (hK : K.IsFiniteRank) : K.pathTwo.IsFiniteRank :=
  let ⟨r, hr⟩ := hK
  ⟨r * r, hr.pathTwo⟩

/-- Explicit evaluation of the integral operator of `SymmKernel.ofFiniteRank` on any integrable
function `h : Ω → ℝ`. -/
theorem SymmKernel.integralOp_ofFiniteRank_apply {r : ℕ} (lam : Fin r → ℝ)
    (phi : Fin r → Ω → ℝ) (hmeas : ∀ k, Measurable (phi k))
    (hbdd : ∀ k, ∃ C, ∀ x, |phi k x| ≤ C) {h : Ω → ℝ} (hh : Integrable h μ) (x : Ω) :
    (SymmKernel.ofFiniteRank μ lam phi hmeas hbdd).integralOp h x =
      ∑ k : Fin r, (lam k * ∫ y, phi k y * h y ∂μ) * phi k x := by
  have hbdd' := hbdd
  choose C hC using hbdd'
  have hint_term : ∀ k : Fin r, Integrable (fun y ↦ phi k y * h y) μ := fun k ↦
    hh.bdd_mul (hmeas k).aestronglyMeasurable
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hC k y))
  rw [SymmKernel.integralOp_def]
  have heq : ∀ y,
      (SymmKernel.ofFiniteRank μ lam phi hmeas hbdd) x y * h y =
        ∑ k : Fin r, (lam k * phi k x) * (phi k y * h y) := by
    intro y
    simp only [SymmKernel.ofFiniteRank_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [heq]
  rw [integral_finset_sum_real _ _ fun k _ ↦ (hint_term k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  ring

/-- For a pointwise rank-`≤ r` kernel `K`, `K.integralOp h` is everywhere a linear combination of
the `r` generating functions `phi k`. -/
theorem SymmKernel.IsFiniteRankOfPointwise.exists_integralOp_eq_sum
    {K : SymmKernel Ω μ} {r : ℕ} (hK : K.IsFiniteRankOfPointwise r) :
    ∃ (phi : Fin r → Ω → ℝ),
      (∀ k, Measurable (phi k)) ∧
      (∀ k, ∃ C, ∀ x, |phi k x| ≤ C) ∧
      ∀ (h : Ω → ℝ), Integrable h μ →
        ∃ c : Fin r → ℝ, ∀ x, K.integralOp h x = ∑ k : Fin r, c k * phi k x := by
  obtain ⟨lam, phi, hmeas, hbdd, rfl⟩ :=
    (K.isFiniteRankOfPointwise_iff_exists_ofFiniteRank r).1 hK
  refine ⟨phi, hmeas, hbdd, fun h hh ↦ ?_⟩
  exact ⟨fun k ↦ lam k * ∫ y, phi k y * h y ∂μ,
    fun x ↦ SymmKernel.integralOp_ofFiniteRank_apply lam phi hmeas hbdd hh x⟩

/-- For a finite-rank kernel `K` (`IsFiniteRankOf r`), `K.integralOp h` agrees `μ`-almost
everywhere with a linear combination of the `r` generating functions `phi k`. -/
theorem SymmKernel.IsFiniteRankOf.exists_integralOp_ae_eq_sum [SFinite μ]
    {K : SymmKernel Ω μ} {r : ℕ} (hK : K.IsFiniteRankOf r) :
    ∃ (phi : Fin r → Ω → ℝ),
      (∀ k, Measurable (phi k)) ∧
      (∀ k, ∃ C, ∀ x, |phi k x| ≤ C) ∧
      ∀ (h : Ω → ℝ), Integrable h μ →
        ∃ c : Fin r → ℝ, ∀ᵐ x ∂μ, K.integralOp h x = ∑ k : Fin r, c k * phi k x := by
  obtain ⟨lam, phi, hmeas, hbdd, hae⟩ := hK
  refine ⟨phi, hmeas, hbdd, fun h hh ↦ ?_⟩
  refine ⟨fun k ↦ lam k * ∫ y, phi k y * h y ∂μ, ?_⟩
  have hae_slices : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = ∑ k : Fin r, lam k * phi k x * phi k y :=
    Measure.ae_ae_of_ae_prod hae
  filter_upwards [hae_slices] with x hx
  have hcongr : K.integralOp h x =
      (SymmKernel.ofFiniteRank μ lam phi hmeas hbdd).integralOp h x := by
    rw [SymmKernel.integralOp_def, SymmKernel.integralOp_def]
    refine integral_congr_ae ?_
    filter_upwards [hx] with y hy
    rw [hy, SymmKernel.ofFiniteRank_apply]
  rw [hcongr, SymmKernel.integralOp_ofFiniteRank_apply lam phi hmeas hbdd hh x]

/-- The integral operator of `K : SymmKernel Ω μ` viewed as an `ℝ`-linear map from `Lp ℝ 1 μ`
into the space `Ω →ₘ[μ] ℝ` of `μ`-almost-everywhere equivalence classes of measurable functions. -/
def SymmKernel.integralOpAEEq (K : SymmKernel Ω μ) [IsProbabilityMeasure μ] :
    MeasureTheory.Lp ℝ 1 μ →ₗ[ℝ] (Ω →ₘ[μ] ℝ) where
  toFun f := MeasureTheory.AEEqFun.mk (K.integralOp f)
    (K.integrable_integralOp ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable
  map_add' f g := by
    apply MeasureTheory.AEEqFun.ext
    have hfg : ∀ᵐ y ∂μ, ((f + g : MeasureTheory.Lp ℝ 1 μ) : Ω → ℝ) y = f y + g y :=
      MeasureTheory.Lp.coeFn_add f g
    have hlhs := MeasureTheory.AEEqFun.coeFn_mk (K.integralOp (f + g : MeasureTheory.Lp ℝ 1 μ))
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp (f + g)).integrable le_rfl)).aestronglyMeasurable
    have hadd := MeasureTheory.AEEqFun.coeFn_add
      (MeasureTheory.AEEqFun.mk (K.integralOp f)
        (K.integrable_integralOp
          ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable)
      (MeasureTheory.AEEqFun.mk (K.integralOp g)
        (K.integrable_integralOp
          ((MeasureTheory.Lp.memLp g).integrable le_rfl)).aestronglyMeasurable)
    have hf_mk := MeasureTheory.AEEqFun.coeFn_mk (K.integralOp f)
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable
    have hg_mk := MeasureTheory.AEEqFun.coeFn_mk (K.integralOp g)
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp g).integrable le_rfl)).aestronglyMeasurable
    filter_upwards [hlhs, hadd, hf_mk, hg_mk] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, SymmKernel.integralOp_def, SymmKernel.integralOp_def,
      SymmKernel.integralOp_def]
    have h_int : ∫ y, K x y * ((f + g : MeasureTheory.Lp ℝ 1 μ) : Ω → ℝ) y ∂μ =
        ∫ y, (K x y * f y + K x y * g y) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hfg] with y hy
      rw [hy, mul_add]
    obtain ⟨C, hC⟩ := K.exists_bound
    have hint_f : Integrable (fun y ↦ K x y * f y) μ :=
      ((MeasureTheory.Lp.memLp f).integrable le_rfl).bdd_mul
        (K.measurable.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hC x y))
    have hint_g : Integrable (fun y ↦ K x y * g y) μ :=
      ((MeasureTheory.Lp.memLp g).integrable le_rfl).bdd_mul
        (K.measurable.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hC x y))
    rw [h_int, integral_add hint_f hint_g]
  map_smul' c f := by
    rw [RingHom.id_apply]
    apply MeasureTheory.AEEqFun.ext
    have hcf : ∀ᵐ y ∂μ, ((c • f : MeasureTheory.Lp ℝ 1 μ) : Ω → ℝ) y = c * f y :=
      MeasureTheory.Lp.coeFn_smul c f
    have hlhs := MeasureTheory.AEEqFun.coeFn_mk (K.integralOp (c • f : MeasureTheory.Lp ℝ 1 μ))
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp (c • f)).integrable le_rfl)).aestronglyMeasurable
    have hsmul := MeasureTheory.AEEqFun.coeFn_smul c
      (MeasureTheory.AEEqFun.mk (K.integralOp f)
        (K.integrable_integralOp
          ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable)
    have hf_mk := MeasureTheory.AEEqFun.coeFn_mk (K.integralOp f)
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable
    filter_upwards [hlhs, hsmul, hf_mk] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, SymmKernel.integralOp_def,
      SymmKernel.integralOp_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcf] with y hy
    rw [hy]
    ring

/-- Defining equation for `SymmKernel.integralOpAEEq`. -/
theorem SymmKernel.integralOpAEEq_def (K : SymmKernel Ω μ) [IsProbabilityMeasure μ]
    (f : MeasureTheory.Lp ℝ 1 μ) :
    K.integralOpAEEq f = MeasureTheory.AEEqFun.mk (K.integralOp f)
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable := by
  rfl

@[simp]
theorem SymmKernel.integralOpAEEq_apply (K : SymmKernel Ω μ) [IsProbabilityMeasure μ]
    (f : MeasureTheory.Lp ℝ 1 μ) :
    K.integralOpAEEq f = MeasureTheory.AEEqFun.mk (K.integralOp f)
      (K.integrable_integralOp
        ((MeasureTheory.Lp.memLp f).integrable le_rfl)).aestronglyMeasurable := by
  rfl

/-- For a kernel `K` of finite rank at most `r`, the `μ`-a.e. equivalence classes of
`K.integralOp h` across all integrable `h : Ω → ℝ` lie in a fixed `ℝ`-subspace of `Ω →ₘ[μ] ℝ` of
dimension at most `r`. -/
theorem SymmKernel.IsFiniteRankOf.exists_span_integralOp_aeEqFun [IsProbabilityMeasure μ]
    {K : SymmKernel Ω μ} {r : ℕ} (hK : K.IsFiniteRankOf r) :
    ∃ V : Submodule ℝ (Ω →ₘ[μ] ℝ),
      Module.Finite ℝ V ∧
      Module.finrank ℝ V ≤ r ∧
      ∀ (h : Ω → ℝ) (hh : Integrable h μ),
        MeasureTheory.AEEqFun.mk (K.integralOp h)
          (K.integrable_integralOp hh).aestronglyMeasurable ∈ V := by
  obtain ⟨phi, hmeas, _, hex⟩ := hK.exists_integralOp_ae_eq_sum
  let v : Fin r → (Ω →ₘ[μ] ℝ) := fun k ↦
    MeasureTheory.AEEqFun.mk (phi k) (hmeas k).aestronglyMeasurable
  refine ⟨Submodule.span ℝ (Set.range v), FiniteDimensional.span_of_finite ℝ (Set.finite_range v),
    ?_, fun h hh ↦ ?_⟩
  · exact (finrank_range_le_card v).trans_eq (Fintype.card_fin r)
  · obtain ⟨c, hc⟩ := hex h hh
    have hsum_ae : ∀ᵐ x ∂μ, (∑ k : Fin r, c k • v k) x = ∑ k : Fin r, c k * phi k x := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty =>
        have hzero := MeasureTheory.AEEqFun.coeFn_zero (α := Ω) (β := ℝ) (μ := μ)
        filter_upwards [hzero] with x hx
        simp [hx]
      | @insert a s ha ih =>
        have hadd := MeasureTheory.AEEqFun.coeFn_add (c a • v a) (∑ k ∈ s, c k • v k)
        have hsmul := MeasureTheory.AEEqFun.coeFn_smul (c a) (v a)
        have hmk := MeasureTheory.AEEqFun.coeFn_mk (μ := μ) (phi a)
          (hmeas a).aestronglyMeasurable
        filter_upwards [ih, hadd, hsmul, hmk] with x hxs hadd_x hsmul_x hmk_x
        rw [Finset.sum_insert ha, hadd_x, Pi.add_apply, hsmul_x, Pi.smul_apply, smul_eq_mul,
          hmk_x, hxs, Finset.sum_insert ha]
    have hmk : MeasureTheory.AEEqFun.mk (K.integralOp h)
          (K.integrable_integralOp hh).aestronglyMeasurable =
        ∑ k : Fin r, c k • v k := by
      apply MeasureTheory.AEEqFun.ext
      have hmk_lhs := MeasureTheory.AEEqFun.coeFn_mk (K.integralOp h)
        (K.integrable_integralOp hh).aestronglyMeasurable
      filter_upwards [hc, hmk_lhs, hsum_ae] with x hcx hlhs hrhs
      rw [hlhs, hcx, hrhs]
    rw [hmk]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ (c k) (Submodule.subset_span ⟨k, rfl⟩)

/-- **Finite-rank integral operator dimension bound:** if `K` has rank at most `r`, then the
range of `K.integralOpAEEq` in `Ω →ₘ[μ] ℝ` has `ℝ`-dimension at most `r`. -/
theorem SymmKernel.IsFiniteRankOf.finrank_range_integralOpAEEq_le [IsProbabilityMeasure μ]
    {K : SymmKernel Ω μ} {r : ℕ} (hK : K.IsFiniteRankOf r) :
    Module.finrank ℝ (LinearMap.range K.integralOpAEEq) ≤ r := by
  obtain ⟨V, hV_fin, hV_dim, hV_mem⟩ := hK.exists_span_integralOp_aeEqFun
  have hle : LinearMap.range K.integralOpAEEq ≤ V := by
    rintro _ ⟨f, rfl⟩
    exact hV_mem f ((MeasureTheory.Lp.memLp f).integrable le_rfl)
  exact (Submodule.finrank_mono hle).trans hV_dim

end IntegralOperator

/-! ### 5. Positive and sharpness witnesses -/

section Witnesses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Positive witness: every constant graphon `Graphon.const μ p` has pointwise rank at most `1`. -/
theorem isFiniteRankOfPointwise_const (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Set.Icc (0 : ℝ) 1) :
    ((Graphon.const μ p).toSymmKernel).IsFiniteRankOfPointwise 1 :=
  ⟨fun _ ↦ (p : ℝ), fun _ _ ↦ 1, fun _ ↦ measurable_const,
    fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩, fun _ _ ↦ by simp⟩

/-- Positive witness: every constant graphon `Graphon.const μ p` has rank at most `1`. -/
theorem isFiniteRankOf_const (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Set.Icc (0 : ℝ) 1) :
    ((Graphon.const μ p).toSymmKernel).IsFiniteRankOf 1 :=
  (isFiniteRankOfPointwise_const μ p).isFiniteRankOf

/-- Positive witness: every constant graphon `Graphon.const μ p` has finite rank. -/
theorem isFiniteRank_const (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Set.Icc (0 : ℝ) 1) :
    ((Graphon.const μ p).toSymmKernel).IsFiniteRank :=
  ⟨1, isFiniteRankOf_const μ p⟩

/-- Sharpness witness: on any probability space `(Ω, μ)`, a nonzero constant graphon
`Graphon.const μ p` (`p ≠ 0`) does not have rank `0`. -/
theorem not_isFiniteRankOf_const_zero (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : Set.Icc (0 : ℝ) 1} (hp : (p : ℝ) ≠ 0) :
    ¬ ((Graphon.const μ p).toSymmKernel).IsFiniteRankOf 0 := by
  intro h0
  have hae : ∀ᵐ q ∂(μ.prod μ), ((Graphon.const μ p).toSymmKernel) q.1 q.2 = 0 :=
    (SymmKernel.isFiniteRankOf_zero_iff _).1 h0
  have hint : ∫ q : Ω × Ω, ((Graphon.const μ p).toSymmKernel) q.1 q.2 ∂(μ.prod μ) = 0 := by
    rw [integral_congr_ae hae]
    simp
  simp only [Graphon.coe_toSymmKernel, Graphon.const_apply, integral_const, probReal_univ,
    one_smul] at hint
  exact hp hint

end Witnesses

end DenseGraphLimits

end TauCeti
