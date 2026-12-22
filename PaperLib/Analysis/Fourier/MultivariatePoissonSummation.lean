/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Fourier.PoissonSummation
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Multivariate Poisson summation formula under polynomial decay

Let `E` be a finite-dimensional real inner product space with an orthonormal basis `o` indexed by a
finite type `ι`, and let `Λ = span ℤ (Set.range o)` be the corresponding orthonormal lattice. This
module establishes the classical multivariate **Poisson summation formula** (Grafakos, *Classical
Fourier Analysis*, Theorem 3.2.8) for continuous functions `f : E → ℂ` with polynomial decay of
order `dim E + ν` (`ν > 0`) and summable lattice Fourier transform:

`∑' ℓ : Λ, f (v + ℓ) = ∑' m : Λ, 𝓕 f (m : E) * exp (2πi ⟪v, m⟫)`.

Unlike the Schwartz-class version in `TauCeti.Analysis.Fourier.PoissonSummation`, only continuity,
an explicit bound `‖f x‖ ≤ C / (1 + ‖x‖) ^ (d + ν)` with `ν > 0`, and summability of `𝓕 f` on `Λ`
are required. In particular, every compactly supported `C^N` function on `ℝ^n` with `N > n`
satisfies these hypotheses via integration-by-parts Fourier decay, yielding both the unit-grid and
scaled-grid (`h > 0`) Poisson summation formulas.

## Main declarations

* `OrthonormalBasis.summable_one_add_norm_rpow_neg`: summability of `(1 + ‖ℓ‖) ^ (-(card ι + ν))`
  over `span ℤ (Set.range o)` for `ν > 0`.
* `EuclideanSpace.intPoint`: canonical embedding `k ↦ WithLp.toLp 2 (fun i ↦ (k i : ℝ))` of
  integer lattice points `Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`, with `@[simp, grind =]` API.
* `EuclideanSpace.summable_one_add_norm_rpow_neg`,
  `EuclideanSpace.summable_norm_rpow_neg_compl_zero`,
  `EuclideanSpace.summable_sup_abs_pow_inv_compl_zero`: lattice decay summability over `ℤ^n` and
  `ℤ^n \ {0}` in Euclidean and supremum norms.
* `OrthonormalBasis.integrable_of_norm_le_one_add_norm_rpow`,
  `OrthonormalBasis.exists_summable_forall_norm_add_le_of_decay`,
  `OrthonormalBasis.continuous_tsum_add_of_decay`: integrability, uniform-on-balls summable
  majorants via Peetre's inequality, and continuity of the periodization `x ↦ ∑' ℓ, f (x + ℓ)`.
* `OrthonormalBasis.tsum_eq_tsum_fourier_of_decay`: general multivariate Poisson summation formula
  over `span ℤ (Set.range o)` at arbitrary shift `v : E`.
* `EuclideanSpace.tsum_eq_tsum_fourier_of_decay`,
  `EuclideanSpace.tsum_eq_tsum_fourier_of_decay_of_summable_norm`: Poisson summation at `v = 0`
  over `ℤ^n` in `EuclideanSpace ℝ (Fin n)`.
* `EuclideanSpace.summable_norm_fourier_of_contDiff_hasCompactSupport`,
  `EuclideanSpace.tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport`,
  `EuclideanSpace.summable_norm_fourier_inv_smul_of_contDiff_hasCompactSupport`,
  `EuclideanSpace.tsum_smul_eq_tsum_fourier_inv_smul_of_contDiff_hasCompactSupport`: compactly
  supported `C^N` (`n < N`) specializations on unit and `h`-scaled grids (`h > 0`).
* `EuclideanSpace.summable_norm_fourier_inv_smul_schwartz`,
  `EuclideanSpace.tsum_smul_eq_tsum_fourier_inv_smul_schwartz`: scaled Schwartz specializations.

## References

* Senbao Jiang, Xiaofan Li, *A Modified Trapezoidal Rule for a Class of Weakly Singular
  Integrals in n Dimensions*, arXiv:2208.09753 (2022) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter MeasureTheory Module Set Submodule Topology UnitAddTorus
open scoped ContDiff FourierTransform Real RealInnerProductSpace SchwartzMap

/-! ### Integer lattice points in `EuclideanSpace ℝ (Fin n)` -/

namespace EuclideanSpace

/-- The canonical integer lattice point `k ↦ (k 0, ..., k (n - 1))` in `EuclideanSpace ℝ (Fin n)`.
-/
noncomputable def intPoint {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ (k i : ℝ))

theorem intPoint_def {n : ℕ} (k : Fin n → ℤ) :
    intPoint k = WithLp.toLp 2 (fun i : Fin n ↦ (k i : ℝ)) := by
  rw [intPoint]

@[simp, grind =]
theorem intPoint_apply {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    intPoint k i = (k i : ℝ) := by
  rw [intPoint_def]

@[simp, grind =]
theorem intPoint_zero (n : ℕ) : intPoint (0 : Fin n → ℤ) = 0 := by
  ext i
  simp [intPoint_apply]

@[simp, grind =]
theorem intPoint_add {n : ℕ} (k m : Fin n → ℤ) :
    intPoint (k + m) = intPoint k + intPoint m := by
  ext i
  simp [intPoint_apply]

@[simp, grind =]
theorem intPoint_neg {n : ℕ} (k : Fin n → ℤ) :
    intPoint (-k) = -intPoint k := by
  ext i
  simp [intPoint_apply]

@[simp, grind =]
theorem intPoint_eq_zero_iff {n : ℕ} {k : Fin n → ℤ} :
    intPoint k = 0 ↔ k = 0 := by
  constructor
  · intro h
    ext i
    have hi : (intPoint k) i = (0 : EuclideanSpace ℝ (Fin n)) i := congrArg (fun x ↦ x i) h
    simpa [intPoint_apply] using hi
  · rintro rfl
    exact intPoint_zero n

theorem intPoint_injective (n : ℕ) : Function.Injective (intPoint (n := n)) := by
  intro k m h
  ext i
  have hi : (intPoint k) i = (intPoint m) i := congrArg (fun x ↦ x i) h
  simpa [intPoint_apply] using hi

/-- The coordinate `k i` has absolute value bounded by `‖intPoint k‖`. -/
theorem abs_le_norm_intPoint {n : ℕ} (k : Fin n → ℤ) (i : Fin n) :
    |(k i : ℝ)| ≤ ‖intPoint k‖ := by
  simpa [intPoint_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (intPoint k) i

/-- Equivalence between `Fin n → ℤ` and `span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ))`. -/
private noncomputable def intPointEquiv (n : ℕ) :
    (Fin n → ℤ) ≃ span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.restrictScalars ℤ).equivFun.symm.toEquiv

private theorem coe_intPointEquiv {n : ℕ} (k : Fin n → ℤ) :
    ((intPointEquiv n k : span ℤ (range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) :
      EuclideanSpace ℝ (Fin n)) = intPoint k := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hrepr (i : Fin n) : b.repr ((intPointEquiv n k : span ℤ (range b.toBasis)) :
      EuclideanSpace ℝ (Fin n)) i = (k i : ℝ) := by
    rw [← b.coe_toBasis_repr_apply, ← b.toBasis.restrictScalars_repr_apply ℤ, intPointEquiv,
      LinearEquiv.coe_toEquiv, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp
  ext i
  simpa [b, intPoint_apply] using hrepr i

end EuclideanSpace

/-! ### Lattice decay summability -/

namespace OrthonormalBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Over the lattice `Λ = span ℤ (Set.range o)` spanned by an orthonormal basis `o`, the weight
`(1 + ‖ℓ‖) ^ (-(card ι + ν))` is summable for every `ν > 0`. -/
theorem summable_one_add_norm_rpow_neg [FiniteDimensional ℝ E] (o : OrthonormalBasis ι ℝ E)
    {ν : ℝ} (hν : 0 < ν) :
    Summable fun ℓ : span ℤ (Set.range o) ↦
      (1 + ‖(ℓ : E)‖) ^ (-((Fintype.card ι : ℝ) + ν)) := by
  have hrank : Module.finrank ℤ (span ℤ (Set.range o)) = Fintype.card ι := by
    rw [← o.coe_toBasis, ZLattice.rank ℝ (span ℤ (Set.range o.toBasis)),
      Module.finrank_eq_card_basis o.toBasis]
  have hr : -((Fintype.card ι : ℝ) + ν) < -(Module.finrank ℤ (span ℤ (Set.range o)) : ℝ) := by
    rw [hrank]
    linarith
  have hbase : Summable fun ℓ : span ℤ (Set.range o) ↦
      ‖(ℓ : E)‖ ^ (-((Fintype.card ι : ℝ) + ν)) := by
    simpa using ZLattice.summable_norm_rpow (span ℤ (Set.range o)) (-((Fintype.card ι : ℝ) + ν)) hr
  refine Summable.of_norm_bounded_eventually hbase ?_
  filter_upwards [(Set.finite_singleton (0 : span ℤ (Set.range o))).compl_mem_cofinite] with ℓ hℓ
  have hpos : 0 < ‖(ℓ : E)‖ := by
    rw [norm_pos_iff]
    exact fun h0 ↦ hℓ (Subtype.ext h0)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hpos (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])

end OrthonormalBasis

namespace EuclideanSpace

/-- The lattice weight `(1 + ‖intPoint k‖) ^ (-(n + ν))` is summable over `Fin n → ℤ` for
every `ν > 0`. -/
theorem summable_one_add_norm_rpow_neg (n : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Summable fun k : Fin n → ℤ ↦ (1 + ‖intPoint k‖) ^ (-((n : ℝ) + ν)) := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).summable_one_add_norm_rpow_neg hν
  rw [Fintype.card_fin, ← OrthonormalBasis.coe_toBasis] at h
  refine ((intPointEquiv n).summable_iff.2 h).congr fun k ↦ ?_
  simp only [Function.comp_apply, coe_intPointEquiv]

/-- Away from the origin, `‖intPoint k‖ ^ (-(n + ν))` is summable over `{k : Fin n → ℤ // k ≠ 0}`
for every `ν > 0`. -/
theorem summable_norm_rpow_neg_compl_zero (n : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦ ‖intPoint k.val‖ ^ (-((n : ℝ) + ν)) := by
  have hbase := summable_one_add_norm_rpow_neg n hν
  have hsub : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦
      (2 : ℝ) ^ ((n : ℝ) + ν) * (1 + ‖intPoint k.val‖) ^ (-((n : ℝ) + ν)) :=
    (hbase.comp_injective Subtype.val_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsub
  have h1 : (1 : ℝ) ≤ ‖intPoint k.val‖ := by
    have hne : ∃ i : Fin n, k.val i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact k.property (funext hall)
    obtain ⟨i, hi⟩ := hne
    have habs : (1 : ℝ) ≤ |(k.val i : ℝ)| := by
      have h1z : (1 : ℤ) ≤ |k.val i| := Int.one_le_abs hi
      exact_mod_cast h1z
    exact habs.trans (abs_le_norm_intPoint k.val i)
  have hpos : 0 < ‖intPoint k.val‖ := lt_of_lt_of_le zero_lt_one h1
  have hle : 1 + ‖intPoint k.val‖ ≤ 2 * ‖intPoint k.val‖ := by linarith
  have hle2 : (2 * ‖intPoint k.val‖) ^ (-((n : ℝ) + ν)) ≤
      (1 + ‖intPoint k.val‖) ^ (-((n : ℝ) + ν)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.mul_rpow zero_le_two hpos.le] at hle2
  calc ‖intPoint k.val‖ ^ (-((n : ℝ) + ν))
      = (2 : ℝ) ^ ((n : ℝ) + ν) * ((2 : ℝ) ^ (-((n : ℝ) + ν)) *
          ‖intPoint k.val‖ ^ (-((n : ℝ) + ν))) := by
        rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ ((n : ℝ) + ν) * (1 + ‖intPoint k.val‖) ^ (-((n : ℝ) + ν)) := by
        gcongr

/-- Away from the origin, the negative `N`-th power of the supremum coordinate norm
`sup_i |k i|` is summable over `{k : Fin n → ℤ // k ≠ 0}` whenever `n < N`. -/
theorem summable_sup_abs_pow_inv_compl_zero {n N : ℕ} (hN : n < N) :
    Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦
      (((Finset.univ.sup fun i : Fin n ↦ (k.val i).natAbs : ℕ) : ℝ) ^ N)⁻¹ := by
  have hν : (0 : ℝ) < (N : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hbase : Summable fun k : {k : Fin n → ℤ // k ≠ 0} ↦
      ‖intPoint k.val‖ ^ (-((N : ℝ))) := by
    simpa [add_sub_cancel] using summable_norm_rpow_neg_compl_zero n hν
  by_cases hn0 : n = 0
  · subst hn0
    exact .of_finite
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (hbase.mul_left ((Real.sqrt n) ^ N))
  set M : ℕ := Finset.univ.sup fun i : Fin n ↦ (k.val i).natAbs
  have hM_pos : 0 < M := by
    have hne : ∃ i : Fin n, k.val i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact k.property (funext hall)
    obtain ⟨i, hi⟩ := hne
    have h1 : 0 < (k.val i).natAbs := Int.natAbs_pos.2 hi
    exact lt_of_lt_of_le h1
      (Finset.le_sup (f := fun j : Fin n ↦ (k.val j).natAbs) (Finset.mem_univ i))
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hnorm_le : ‖intPoint k.val‖ ≤ Real.sqrt n * (M : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin n, ‖intPoint k.val i‖ ^ 2 ≤ (n : ℝ) * (M : ℝ) ^ 2 := by
      calc ∑ i : Fin n, ‖intPoint k.val i‖ ^ 2
          ≤ ∑ _i : Fin n, (M : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : (k.val i).natAbs ≤ M :=
              Finset.le_sup (f := fun j : Fin n ↦ (k.val j).natAbs) (Finset.mem_univ i)
            have hiR : |(k.val i : ℝ)| ≤ (M : ℝ) := by
              rw [← Int.cast_abs, ← Int.natCast_natAbs]
              exact_mod_cast hi
            simpa [intPoint_apply, Real.norm_eq_abs] using
              pow_le_pow_left₀ (abs_nonneg _) hiR 2
        _ = (n : ℝ) * (M : ℝ) ^ 2 := by simp
    calc √(∑ i : Fin n, ‖intPoint k.val i‖ ^ 2)
        ≤ √((n : ℝ) * (M : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * (M : ℝ) := by
        rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hM_posR.le]
  have hnorm_pos : 0 < ‖intPoint k.val‖ := by
    rw [norm_pos_iff, ne_eq, intPoint_eq_zero_iff]
    exact k.property
  have hpow_le : ‖intPoint k.val‖ ^ N ≤ (Real.sqrt n) ^ N * (M : ℝ) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hnorm_pos.le hnorm_le N
  rw [Real.rpow_neg hnorm_pos.le, Real.rpow_natCast]
  calc (((M : ℝ) ^ N)⁻¹)
      = (Real.sqrt n) ^ N * ((Real.sqrt n) ^ N * (M : ℝ) ^ N)⁻¹ := by
        have hs : (Real.sqrt n) ^ N ≠ 0 := by positivity
        field_simp [hs]
    _ ≤ (Real.sqrt n) ^ N * (‖intPoint k.val‖ ^ N)⁻¹ := by
        gcongr

end EuclideanSpace

/-! ### Periodization and Poisson summation under polynomial decay -/

namespace OrthonormalBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

section DecayInputs

variable [FiniteDimensional ℝ E]

/-- A continuous function on `E` satisfying `‖f x‖ ≤ C / (1 + ‖x‖) ^ (card ι + ν)` with `ν > 0`
is integrable with respect to Lebesgue measure. -/
theorem integrable_of_norm_le_one_add_norm_rpow [MeasurableSpace E] [BorelSpace E]
    (o : OrthonormalBasis ι ℝ E) {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : E, ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + ν)) :
    Integrable f := by
  have hdim : (Module.finrank ℝ E : ℝ) < (Fintype.card ι : ℝ) + ν := by
    rw [Module.finrank_eq_card_basis o.toBasis]
    linarith
  have hint : Integrable (fun x : E ↦ C * (1 + ‖x‖) ^ (-((Fintype.card ι : ℝ) + ν))) :=
    (integrable_one_add_norm (E := E) (μ := volume) hdim).const_mul C
  refine hint.mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hpos : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  simpa only [div_eq_mul_inv, ← Real.rpow_neg hpos] using hdecay x

/-- **Uniform-on-balls summable majorant from polynomial decay.** If
`‖f x‖ ≤ C / (1 + ‖x‖) ^ (card ι + ν)` with `ν > 0`, then for every radius `R ≥ 0` there is a
summable majorant `u : span ℤ (Set.range o) → ℝ` dominating `‖f (x + ℓ)‖` uniformly for `‖x‖ ≤ R`.
-/
theorem exists_summable_forall_norm_add_le_of_decay (o : OrthonormalBasis ι ℝ E)
    {F : Type*} [NormedAddCommGroup F] {f : E → F} {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : E, ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + ν))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ u : span ℤ (Set.range o) → ℝ, Summable u ∧
      ∀ ℓ : span ℤ (Set.range o), ∀ x : E, ‖x‖ ≤ R → ‖f (x + ℓ)‖ ≤ u ℓ := by
  set s : ℝ := (Fintype.card ι : ℝ) + ν
  have hs : 0 < s := by positivity
  have hC : 0 ≤ C := by
    have h0 := hdecay 0
    simp only [norm_zero, add_zero, Real.one_rpow, div_one] at h0
    exact (norm_nonneg _).trans h0
  have hsum := (o.summable_one_add_norm_rpow_neg hν).mul_left (C * (1 + R) ^ s)
  refine ⟨fun ℓ ↦ C * (1 + R) ^ s * (1 + ‖(ℓ : E)‖) ^ (-s), hsum, fun ℓ x hx ↦ ?_⟩
  -- Peetre's inequality: `1 + ‖ℓ‖ ≤ (1 + R) * (1 + ‖x + ℓ‖)` for `‖x‖ ≤ R`.
  have hpeetre : 1 + ‖(ℓ : E)‖ ≤ (1 + R) * (1 + ‖x + (ℓ : E)‖) := by
    have htri : ‖(ℓ : E)‖ ≤ ‖x + (ℓ : E)‖ + ‖x‖ := by
      have := norm_sub_le (x + (ℓ : E)) x
      rwa [add_sub_cancel_left] at this
    nlinarith [norm_nonneg x, norm_nonneg (x + (ℓ : E))]
  have hpos1 : 0 < 1 + ‖(ℓ : E)‖ := by positivity
  have hpos2 : 0 < 1 + ‖x + (ℓ : E)‖ := by positivity
  have hpow : (1 + ‖(ℓ : E)‖) ^ s ≤ (1 + R) ^ s * (1 + ‖x + (ℓ : E)‖) ^ s := by
    rw [← Real.mul_rpow (by linarith) hpos2.le]
    exact Real.rpow_le_rpow hpos1.le hpeetre hs.le
  have hstep : (1 + ‖x + (ℓ : E)‖) ^ (-s) ≤ (1 + R) ^ s * (1 + ‖(ℓ : E)‖) ^ (-s) := by
    rw [Real.rpow_neg hpos2.le, Real.rpow_neg hpos1.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos1 s), inv_mul_le_iff₀ (Real.rpow_pos_of_pos hpos2 s)]
    simpa [mul_comm] using hpow
  calc ‖f (x + ℓ)‖
      ≤ C / (1 + ‖x + (ℓ : E)‖) ^ s := hdecay (x + ℓ)
    _ = C * (1 + ‖x + (ℓ : E)‖) ^ (-s) := by
        rw [div_eq_mul_inv, Real.rpow_neg hpos2.le]
    _ ≤ C * ((1 + R) ^ s * (1 + ‖(ℓ : E)‖) ^ (-s)) := by gcongr
    _ = C * (1 + R) ^ s * (1 + ‖(ℓ : E)‖) ^ (-s) := by ring

/-- The periodization `x ↦ ∑' ℓ : span ℤ (Set.range o), f (x + ℓ)` of a continuous function with
polynomial decay of order `card ι + ν` (`ν > 0`) is continuous on `E`. -/
theorem continuous_tsum_add_of_decay (o : OrthonormalBasis ι ℝ E)
    {F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {f : E → F}
    (hf : Continuous f) {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : E, ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + ν)) :
    Continuous fun x : E ↦ ∑' ℓ : span ℤ (Set.range o), f (x + ℓ) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨u, hu, hle⟩ := o.exists_summable_forall_norm_add_le_of_decay hν hdecay
    (R := ‖x₀‖ + 1) (by positivity)
  have hcontOn : ContinuousOn (fun x : E ↦ ∑' ℓ : span ℤ (Set.range o), f (x + ℓ))
      (Metric.ball x₀ 1) :=
    continuousOn_tsum (fun ℓ ↦ (hf.comp (continuous_add_const _)).continuousOn) hu
      fun ℓ x hx ↦ hle ℓ x <| by
        have := norm_le_norm_add_norm_sub' x x₀
        rw [Metric.mem_ball, dist_eq_norm] at hx
        linarith
  exact hcontOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

end DecayInputs

/-! ### Torus descent and Fourier coefficients of the periodization -/

section TorusPoisson

variable (o : OrthonormalBasis ι ℝ E)

/-- The coordinates of `x` in the orthonormal basis `o`, read on the torus `(ℝ / ℤ)^ι`. -/
private noncomputable def toTorus (x : E) : UnitAddTorus ι :=
  fun i ↦ (o.repr x i : UnitAddCircle)

private theorem toTorus_def (x : E) : o.toTorus x = fun i ↦ (o.repr x i : UnitAddCircle) := rfl

private theorem toTorus_eq_toTorus_iff {x y : E} :
    o.toTorus x = o.toTorus y ↔ x - y ∈ span ℤ (range o.toBasis) := by
  rw [o.toBasis.mem_span_iff_repr_mem ℤ]
  simp [toTorus, funext_iff, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]

private theorem toTorus_add (x : E) (ℓ : span ℤ (range o.toBasis)) :
    o.toTorus (x + ℓ) = o.toTorus x :=
  o.toTorus_eq_toTorus_iff.2 (by rw [add_sub_cancel_left]; exact ℓ.property)

private theorem isQuotientMap_toTorus : Topology.IsQuotientMap o.toTorus :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.comp
    ((EuclideanSpace.equiv ι ℝ).toHomeomorph.isQuotientMap.comp o.repr.toHomeomorph.isQuotientMap)

private theorem mFourier_toTorus (n : ι → ℤ) (x : E) :
    mFourier n (o.toTorus x) = 𝐞 ⟪x, (o.latticeEquiv n : E)⟫ := by
  have h : ⟪x, (o.latticeEquiv n : E)⟫ = ∑ i, o.repr x i * n i := by
    rw [← o.sum_inner_mul_inner]
    simp only [real_inner_comm _ x, ← o.repr_apply_apply, OrthonormalBasis.repr_latticeEquiv]
  rw [h, toTorus_def, TauCeti.UnitAddTorus.mFourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem mFourier_neg_toTorus (n : ι → ℤ) (x : E) :
    mFourier (-n) (o.toTorus x) = 𝐞 (-⟪x, (o.latticeEquiv n : E)⟫) := by
  rw [mFourier_toTorus, map_neg, Submodule.coe_neg, inner_neg_right]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def coords : E ≃ᵐ (ι → ℝ) :=
  o.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm

omit [FiniteDimensional ℝ E] in
private theorem coords_apply (x : E) : o.coords x = ⇑(o.repr x) := rfl

private theorem coords_preimage_ae_eq_fundamentalDomain :
    o.coords ⁻¹' {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      ZSpan.fundamentalDomain o.toBasis := by
  have hcube : {y : ι → ℝ | ∀ i, y i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume]
      univ.pi fun _ : ι ↦ Ico (0 : ℝ) 1 := by
    have := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))
      (f := 0) (g := 1)).trans (Measure.univ_pi_Ico_ae_eq_Icc (f := 0) (g := 1)).symm
    simpa [Set.pi, volume_pi] using this
  have hset : o.coords ⁻¹' (univ.pi fun _ : ι ↦ Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain o.toBasis := by
    ext x
    simp only [mem_preimage, mem_univ_pi, coords_apply, ZSpan.mem_fundamentalDomain,
      o.coe_toBasis_repr_apply]
  rw [← hset]
  have hmp : MeasurePreserving o.coords :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).comp
      o.measurePreserving_measurableEquiv
  exact hmp.quasiMeasurePreserving.preimage_ae_eq hcube

/-- **Multivariate Poisson summation formula** (Grafakos, *Classical Fourier Analysis*,
Theorem 3.2.8) over the lattice `Λ = span ℤ (Set.range o)` spanned by an orthonormal basis `o`.
If `f : E → ℂ` is continuous, satisfies `‖f x‖ ≤ C / (1 + ‖x‖) ^ (card ι + ν)` for some `ν > 0`,
and its Fourier transform `𝓕 f` is summable on `Λ`, then for every `v : E`,
`∑' ℓ : Λ, f (v + ℓ) = ∑' m : Λ, 𝓕 f (m : E) * exp (2πi ⟪v, m⟫)`. -/
theorem tsum_eq_tsum_fourier_of_decay {f : E → ℂ} (hf : Continuous f) {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : E, ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((Fintype.card ι : ℝ) + ν))
    (hFf : Summable fun m : span ℤ (Set.range o) ↦ 𝓕 f (m : E)) (v : E) :
    ∑' ℓ : span ℤ (Set.range o), f (v + ℓ) =
      ∑' m : span ℤ (Set.range o), 𝓕 f (m : E) * cexp (2 * π * I * ⟪v, (m : E)⟫) := by
  have hint_f : Integrable f := o.integrable_of_norm_le_one_add_norm_rpow hf hν hdecay
  have hcont_per : Continuous fun x : E ↦ ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) := by
    simpa only [o.coe_toBasis] using o.continuous_tsum_add_of_decay hf hν hdecay
  let perAux : C(E, ℂ) := ⟨fun x ↦ ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ), hcont_per⟩
  have hfact : Function.FactorsThrough perAux o.toTorus := fun x y h ↦ by
    obtain ⟨ℓ₀, rfl⟩ : ∃ ℓ₀ : span ℤ (range o.toBasis), y + ℓ₀ = x :=
      ⟨⟨x - y, o.toTorus_eq_toTorus_iff.1 h⟩, add_sub_cancel _ _⟩
    simp only [perAux, ContinuousMap.coe_mk, add_assoc]
    exact (Equiv.addLeft ℓ₀).tsum_eq fun ℓ ↦ f (y + ℓ)
  let per : C(UnitAddTorus ι, ℂ) :=
    o.isQuotientMap_toTorus.lift (f := ⟨o.toTorus, o.isQuotientMap_toTorus.continuous⟩)
      perAux hfact
  have hper_toTorus (x : E) :
      per (o.toTorus x) = ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) :=
    DFunLike.congr_fun (o.isQuotientMap_toTorus.lift_comp
      (f := ⟨o.toTorus, o.isQuotientMap_toTorus.continuous⟩) perAux hfact) x
  have hmp : MeasurePreserving o.coords :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).comp
      o.measurePreserving_measurableEquiv
  -- Compute the `n`-th Fourier coefficient of `per` on the torus.
  have hcoeff (n : ι → ℤ) : mFourierCoeff per n = 𝓕 f (o.latticeEquiv n : E) := by
    have hstep1 : mFourierCoeff per n =
        ∫ x in ZSpan.fundamentalDomain o.toBasis,
          mFourier (-n) (o.toTorus x) * ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) := by
      rw [mFourierCoeff_eq_integral _ n 0,
        ← hmp.setIntegral_preimage_emb o.coords.measurableEmbedding,
        setIntegral_congr_set o.coords_preimage_ae_eq_fundamentalDomain]
      refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
      have hcx : (fun i ↦ ((o.coords x i : ℝ) : UnitAddCircle)) = o.toTorus x := rfl
      simp only [hcx, smul_eq_mul, hper_toTorus]
    set D := ZSpan.fundamentalDomain o.toBasis
    have hD := ZSpan.fundamentalDomain_isBounded o.toBasis
    have hχ : Continuous fun x ↦ mFourier (-n) (o.toTorus x) :=
      (mFourier (-n)).continuous.comp o.isQuotientMap_toTorus.continuous
    obtain ⟨R₀, hR₀⟩ := hD.subset_closedBall 0
    set R := max R₀ 0
    have hRD : D ⊆ Metric.closedBall 0 R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    obtain ⟨u, hu, hle⟩ := o.exists_summable_forall_norm_add_le_of_decay hν hdecay
      (le_max_right R₀ 0)
    have hint_term (ℓ : span ℤ (range o.toBasis)) :
        Integrable (fun x ↦ mFourier (-n) (o.toTorus x) * f (x + ℓ)) (volume.restrict D) :=
      ((hχ.mul (hf.comp (continuous_add_const _))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mono_set hRD
    have hsum_int : Summable fun ℓ : span ℤ (range o.toBasis) ↦
        ∫ x in D, ‖mFourier (-n) (o.toTorus x) * f (x + ℓ)‖ := by
      have hmem (ℓ : span ℤ (range o.toBasis)) : (ℓ : E) ∈ span ℤ (range o) := by
        simpa only [o.coe_toBasis] using ℓ.property
      let u' : span ℤ (range o.toBasis) → ℝ := fun ℓ ↦ u ⟨ℓ.val, hmem ℓ⟩
      have hu' : Summable u' := by
        simpa [u', o.coe_toBasis] using hu
      refine Summable.of_nonneg_of_le (fun ℓ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun ℓ ↦ ?_) (hu'.mul_right (volume.real D))
      have hbound := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := D)
        (f := fun x ↦ ‖mFourier (-n) (o.toTorus x) * f (x + ℓ)‖) (C := u' ℓ) hD.measure_lt_top
        fun x hx ↦ by
          have hxr : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hRD hx)
          have hle' : ‖f (x + (ℓ : E))‖ ≤ u' ℓ := hle ⟨ℓ.val, hmem ℓ⟩ x hxr
          simpa [mFourier_neg_toTorus] using hle'
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hbound
    have hstep2 :
        ∫ x in D, mFourier (-n) (o.toTorus x) * ∑' ℓ : span ℤ (range o.toBasis), f (x + ℓ) =
          ∑' ℓ : span ℤ (range o.toBasis),
            ∫ x in D, mFourier (-n) (o.toTorus x) * f (x + ℓ) := by
      simp_rw [← tsum_mul_left]
      exact (integral_tsum_of_summable_integral_norm hint_term hsum_int).symm
    have : VAddInvariantMeasure (span ℤ (range o.toBasis)) E volume :=
      inferInstanceAs (VAddInvariantMeasure (span ℤ (range o.toBasis)).toAddSubgroup E volume)
    rw [hstep1, hstep2, Real.fourier_eq,
      (ZSpan.isAddFundamentalDomain o.toBasis volume).integral_eq_tsum'' _
        ((Real.fourierIntegral_convergent_iff _).2 hint_f)]
    congr 1 with ℓ
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet o.toBasis) fun x _ ↦ ?_
    simp only [Submodule.vadd_def, vadd_eq_add, Circle.smul_def, smul_eq_mul, add_comm (ℓ : E) x]
    rw [← mFourier_neg_toTorus, toTorus_add]
  have hsum_coeff : Summable (mFourierCoeff per) := by
    have hFf' : Summable fun m : span ℤ (range o.toBasis) ↦ 𝓕 f (m : E) := by
      simpa only [o.coe_toBasis] using hFf
    convert o.latticeEquiv.toEquiv.summable_iff.2 hFf' using 1
    ext n
    exact hcoeff n
  have hhasSum := hasSum_mFourier_series_apply_of_summable hsum_coeff (o.toTorus v)
  rw [hper_toTorus] at hhasSum
  rw [← o.coe_toBasis, ← hhasSum.tsum_eq, ← o.latticeEquiv.toEquiv.tsum_eq]
  congr 1 with n
  rw [LinearEquiv.coe_toEquiv, hcoeff, mFourier_toTorus, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

end TorusPoisson

end OrthonormalBasis

/-! ### Multivariate Poisson summation on `EuclideanSpace ℝ (Fin n)` -/

namespace EuclideanSpace

/-- **Multivariate Poisson summation formula on `ℝ^n`** at `v = 0`: if
`f : EuclideanSpace ℝ (Fin n) → ℂ` is continuous, satisfies
`‖f x‖ ≤ C / (1 + ‖x‖) ^ (n + ν)` with `ν > 0`, and `m ↦ 𝓕 f (intPoint m)` is summable over
`Fin n → ℤ`, then `∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m)`. -/
theorem tsum_eq_tsum_fourier_of_decay {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Continuous f) {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν))
    (hFf : Summable fun m : Fin n → ℤ ↦ 𝓕 f (intPoint m)) :
    ∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m) := by
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hdecay' : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((Fintype.card (Fin n) : ℝ) + ν) := by
    simpa [Fintype.card_fin] using hdecay
  have hFf' : Summable fun m : span ℤ (Set.range o) ↦ 𝓕 f (m : EuclideanSpace ℝ (Fin n)) := by
    rw [← o.coe_toBasis]
    refine (intPointEquiv n).summable_iff.1 ?_
    refine hFf.congr fun m ↦ ?_
    simp only [Function.comp_apply, coe_intPointEquiv]
  have hpoiss := o.tsum_eq_tsum_fourier_of_decay hf hν hdecay' hFf' 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hpoiss
  calc ∑' k : Fin n → ℤ, f (intPoint k)
      = ∑' ℓ : span ℤ (Set.range o.toBasis), f (ℓ : EuclideanSpace ℝ (Fin n)) := by
        rw [← (intPointEquiv n).tsum_eq]
        congr 1 with k
        rw [coe_intPointEquiv]
    _ = ∑' m : span ℤ (Set.range o.toBasis), 𝓕 f (m : EuclideanSpace ℝ (Fin n)) := by
        simpa only [o.coe_toBasis] using hpoiss
    _ = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m) := by
        rw [← (intPointEquiv n).tsum_eq]
        congr 1 with m
        rw [coe_intPointEquiv]

/-- **Multivariate Poisson summation formula on `ℝ^n`** under absolute summability of `𝓕 f` on
`ℤ^n`: if `f : EuclideanSpace ℝ (Fin n) → ℂ` is continuous, satisfies
`‖f x‖ ≤ C / (1 + ‖x‖) ^ (n + ν)` with `ν > 0`, and `m ↦ ‖𝓕 f (intPoint m)‖` is summable over
`Fin n → ℤ`, then `∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m)`. -/
theorem tsum_eq_tsum_fourier_of_decay_of_summable_norm {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Continuous f) {C ν : ℝ} (hν : 0 < ν)
    (hdecay : ∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν))
    (hFf : Summable fun m : Fin n → ℤ ↦ ‖𝓕 f (intPoint m)‖) :
    ∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m) :=
  tsum_eq_tsum_fourier_of_decay hf hν hdecay hFf.of_norm

/-! ### Compactly supported `C^N` (`n < N`) specializations -/

/-- A compactly supported continuous function on `EuclideanSpace ℝ (Fin n)` satisfies a polynomial
decay bound of arbitrary positive order `n + ν`. -/
private theorem exists_norm_le_one_add_norm_rpow_of_hasCompactSupport {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Continuous f) (hsupp : HasCompactSupport f)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ≤ C / (1 + ‖x‖) ^ ((n : ℝ) + ν) := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  have hM_nonneg : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self hR_nonneg))
  refine ⟨M * (1 + R) ^ ((n : ℝ) + ν), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hxr : ‖x‖ ≤ R := (mem_closedBall_zero_iff.1 (hR₀ hx)).trans (le_max_left _ _)
    have hpos : 0 < (1 + ‖x‖) ^ ((n : ℝ) + ν) := by positivity
    rw [le_div_iff₀ hpos]
    calc ‖f x‖ * (1 + ‖x‖) ^ ((n : ℝ) + ν)
        ≤ M * (1 + ‖x‖) ^ ((n : ℝ) + ν) := by
          gcongr
          exact hM x (mem_closedBall_zero_iff.2 hxr)
      _ ≤ M * (1 + R) ^ ((n : ℝ) + ν) := by
          gcongr
  · have hzero : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hzero, norm_zero]
    positivity

/-- A compactly supported `C^N` function on `EuclideanSpace ℝ (Fin n)` with `n < N` has an
explicit Fourier decay bound `‖𝓕 f w‖ ≤ C / (1 + ‖w‖) ^ N`. -/
private theorem exists_norm_fourier_le_div_pow_of_contDiff_hasCompactSupport {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ N f) (hsupp : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin n), ‖𝓕 f w‖ ≤ C / (1 + ‖w‖) ^ N := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  set R := max R₀ 0
  set S : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hS_comp : IsCompact S := isCompact_closedBall 0 R
  have hS_fin : volume S ≠ ⊤ := hS_comp.measure_lt_top.ne
  have hsuppS : tsupport f ⊆ S :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hbound_p : ∀ p : Fin (N + 1), ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ S, ‖iteratedFDeriv ℝ p.val f x‖ ≤ M := fun p ↦ by
    have hcont : Continuous (iteratedFDeriv ℝ p.val f) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ p.isLt)
    obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ (hM x hx).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbound_p
  set C₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  have hC₀_nonneg : 0 ≤ C₀ :=
    (hM0 ⟨0, Nat.zero_lt_succ N⟩).trans (Finset.le_sup' M (Finset.mem_univ ⟨0, Nat.zero_lt_succ N⟩))
  have hC₀ : ∀ p ≤ N, ∀ x, ‖iteratedFDeriv ℝ p f x‖ ≤ C₀ := fun p hp x ↦ by
    by_cases hx : x ∈ S
    · exact (hM ⟨p, Nat.lt_succ_of_le hp⟩ x hx).trans
        (Finset.le_sup' M (Finset.mem_univ ⟨p, Nat.lt_succ_of_le hp⟩))
    · rw [Function.notMem_support.1 fun h ↦ hx (hsuppS (support_iteratedFDeriv_subset p h)),
        norm_zero]
      exact hC₀_nonneg
  refine ⟨2 ^ N * (C₀ * volume.real S), by positivity, fun w ↦ ?_⟩
  have hpos : 0 < (1 + ‖w‖) ^ N := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  exact TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS_fin hsuppS
    hC₀ w

/-- For a compactly supported `C^N` function `f : EuclideanSpace ℝ (Fin n) → ℂ` with `n < N`, the
Fourier transform `𝓕 f` is absolutely summable over the integer lattice `ℤ^n`. -/
theorem summable_norm_fourier_of_contDiff_hasCompactSupport {n N : ℕ} (hN : n < N)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ N f) (hsupp : HasCompactSupport f) :
    Summable fun m : Fin n → ℤ ↦ ‖𝓕 f (intPoint m)‖ := by
  obtain ⟨C, _, hC⟩ := exists_norm_fourier_le_div_pow_of_contDiff_hasCompactSupport hf hsupp
  have hν : (0 : ℝ) < (N : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hbase : Summable fun m : Fin n → ℤ ↦ (1 + ‖intPoint m‖) ^ (-(N : ℝ)) := by
    simpa [add_sub_cancel] using summable_one_add_norm_rpow_neg n hν
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hbase.mul_left C)
  have hpos : 0 ≤ 1 + ‖intPoint m‖ := by positivity
  simpa [div_eq_mul_inv, Real.rpow_neg hpos, Real.rpow_natCast] using hC (intPoint m)

/-- **Poisson summation for compactly supported `C^N` functions** (`n < N`): if
`f : EuclideanSpace ℝ (Fin n) → ℂ` is `C^N` with compact support and `n < N`, then
`∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m)`. -/
theorem tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport {n N : ℕ} (hN : n < N)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ N f) (hsupp : HasCompactSupport f) :
    ∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m) := by
  obtain ⟨C, hC⟩ := exists_norm_le_one_add_norm_rpow_of_hasCompactSupport hf.continuous hsupp
    one_pos
  exact tsum_eq_tsum_fourier_of_decay_of_summable_norm hf.continuous one_pos hC
    (summable_norm_fourier_of_contDiff_hasCompactSupport hN hf hsupp)

/-- For a compactly supported `C^N` function `f : EuclideanSpace ℝ (Fin n) → ℂ` with `n < N` and
any mesh size `h > 0`, `m ↦ ‖𝓕 f (h⁻¹ • intPoint m)‖` is summable over `Fin n → ℤ`. -/
theorem summable_norm_fourier_inv_smul_of_contDiff_hasCompactSupport {n N : ℕ} (hN : n < N)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ N f) (hsupp : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) :
    Summable fun m : Fin n → ℤ ↦ ‖𝓕 f (h⁻¹ • intPoint m)‖ := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ f (h • x)
  have hg_cd : ContDiff ℝ N g := hf.comp (contDiff_id.const_smul h)
  have hg_supp : HasCompactSupport g :=
    hsupp.comp_homeomorph (Homeomorph.smulOfNeZero h hh.ne')
  have hsum_g := summable_norm_fourier_of_contDiff_hasCompactSupport hN hg_cd hg_supp
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  have hscale (m : Fin n → ℤ) :
      ‖𝓕 f (h⁻¹ • intPoint m)‖ = h ^ n * ‖𝓕 g (intPoint m)‖ := by
    have hcov := TauCeti.fourier_comp_smul f h (intPoint m)
    rw [hdim, abs_of_pos (pow_pos hh n)] at hcov
    change ‖𝓕 f (h⁻¹ • intPoint m)‖ = h ^ n * ‖𝓕 (fun x ↦ f (h • x)) (intPoint m)‖
    rw [hcov, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]
  simpa only [hscale] using hsum_g.mul_left (h ^ n)

/-- **Scaled multivariate Poisson summation for compactly supported `C^N` functions** (`n < N`):
for `h > 0`,
`((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, f (h • intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (h⁻¹ • intPoint m)`.
-/
theorem tsum_smul_eq_tsum_fourier_inv_smul_of_contDiff_hasCompactSupport {n N : ℕ} (hN : n < N)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ N f) (hsupp : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) :
    ((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, f (h • intPoint k) =
      ∑' m : Fin n → ℤ, 𝓕 f (h⁻¹ • intPoint m) := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ f (h • x)
  have hg_cd : ContDiff ℝ N g := hf.comp (contDiff_id.const_smul h)
  have hg_supp : HasCompactSupport g :=
    hsupp.comp_homeomorph (Homeomorph.smulOfNeZero h hh.ne')
  have hpoiss := tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport hN hg_cd hg_supp
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  calc ((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, f (h • intPoint k)
      = ((h : ℂ) ^ n) * ∑' m : Fin n → ℤ, 𝓕 g (intPoint m) := by rw [hpoiss]
    _ = ∑' m : Fin n → ℤ, ((h : ℂ) ^ n) * 𝓕 g (intPoint m) := tsum_mul_left.symm
    _ = ∑' m : Fin n → ℤ, 𝓕 f (h⁻¹ • intPoint m) := by
        congr 1 with m
        have hcov := TauCeti.fourier_comp_smul f h (intPoint m)
        rw [hdim, abs_of_pos (pow_pos hh n)] at hcov
        change ((h : ℂ) ^ n) * 𝓕 (fun x ↦ f (h • x)) (intPoint m) = 𝓕 f (h⁻¹ • intPoint m)
        rw [hcov, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.2 hh.ne')), one_mul]

/-! ### Scaled Schwartz specializations on `EuclideanSpace ℝ (Fin n)` -/

/-- For a Schwartz function `f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` and `h > 0`,
`m ↦ ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • intPoint m)‖` is summable over `Fin n → ℤ`. -/
theorem summable_norm_fourier_inv_smul_schwartz {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {h : ℝ} (hh : 0 < h) :
    Summable fun m : Fin n → ℤ ↦
      ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • intPoint m)‖ := by
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 h hh.ne')
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hsum_g :
      Summable fun m : Fin n → ℤ ↦ ‖𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intPoint m)‖ := by
    have hlat := ZLattice.summable_norm_poisson_left
      (span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)) (𝓕 g) 0
    refine ((intPointEquiv n).summable_iff.2 hlat).congr fun m ↦ ?_
    simp only [Function.comp_apply, zero_add, SchwartzMap.fourier_coe]
    rw [coe_intPointEquiv]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  have hg_coe : (g : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ f (h • x) := by
    ext x
    simp [g, A]
  have hscale (m : Fin n → ℤ) :
      ‖𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • intPoint m)‖ =
        h ^ n * ‖𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intPoint m)‖ := by
    rw [hg_coe]
    have hcov := TauCeti.fourier_comp_smul (f : EuclideanSpace ℝ (Fin n) → ℂ) h (intPoint m)
    rw [hdim, abs_of_pos (pow_pos hh n)] at hcov
    rw [hcov, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]
  simpa only [hscale] using hsum_g.mul_left (h ^ n)

/-- **Scaled multivariate Poisson summation for Schwartz functions**: for
`f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)` and `h > 0`,
`((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, f (h • intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (h⁻¹ • intPoint m)`.
-/
theorem tsum_smul_eq_tsum_fourier_inv_smul_schwartz {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {h : ℝ} (hh : 0 < h) :
    ((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, f (h • intPoint k) =
      ∑' m : Fin n → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • intPoint m) := by
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 h hh.ne')
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hpoiss := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at hpoiss
  have hg_coe : (g : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ f (h • x) := by
    ext x
    simp [g, A]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp
  have hpoiss_int :
      ∑' k : Fin n → ℤ, f (h • intPoint k) =
        ∑' m : Fin n → ℤ, 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intPoint m) := by
    calc ∑' k : Fin n → ℤ, f (h • intPoint k)
        = ∑' k : Fin n → ℤ, g (intPoint k) := by
          refine tsum_congr fun k ↦ (congrFun hg_coe (intPoint k)).symm
      _ = ∑' ℓ : span ℤ (Set.range o.toBasis), g (ℓ : EuclideanSpace ℝ (Fin n)) := by
          rw [← (intPointEquiv n).tsum_eq]
          congr 1 with k
          rw [coe_intPointEquiv]
      _ = ∑' m : span ℤ (Set.range o.toBasis), 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ)
            (m : EuclideanSpace ℝ (Fin n)) := by
          simpa only [o.coe_toBasis] using hpoiss
      _ = ∑' m : Fin n → ℤ, 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intPoint m) := by
          rw [← (intPointEquiv n).tsum_eq]
          congr 1 with m
          rw [coe_intPointEquiv]
  calc ((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, f (h • intPoint k)
      = ((h : ℂ) ^ n) * ∑' m : Fin n → ℤ, 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intPoint m) := by
        rw [hpoiss_int]
    _ = ∑' m : Fin n → ℤ, ((h : ℂ) ^ n) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) (intPoint m) :=
        tsum_mul_left.symm
    _ = ∑' m : Fin n → ℤ, 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • intPoint m) := by
        congr 1 with m
        rw [hg_coe]
        have hcov := TauCeti.fourier_comp_smul (f : EuclideanSpace ℝ (Fin n) → ℂ) h (intPoint m)
        rw [hdim, abs_of_pos (pow_pos hh n)] at hcov
        rw [hcov, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.2 hh.ne')), one_mul]

/-! ### Non-vacuity witness -/

/-- **Non-vacuity witness**: in every dimension `n : ℕ`, there exists a smooth compactly supported
complex-valued function `f` on `EuclideanSpace ℝ (Fin n)` with `f 0 = 1` (hence nonzero) whose
Fourier transform is absolutely summable over `ℤ^n` and which satisfies the multivariate Poisson
summation formula `∑' k, f (intPoint k) = ∑' m, 𝓕 f (intPoint m)` with value `1`. -/
private theorem exists_nonzero_contDiff_hasCompactSupport_poisson_witness (n : ℕ) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiff ℝ (n + 1 : ℕ) f ∧
      HasCompactSupport f ∧
      f 0 = 1 ∧
      Summable (fun m : Fin n → ℤ ↦ ‖𝓕 f (intPoint m)‖) ∧
      ∑' k : Fin n → ℤ, f (intPoint k) = ∑' m : Fin n → ℤ, 𝓕 f (intPoint m) ∧
      ∑' m : Fin n → ℤ, 𝓕 f (intPoint m) = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (b x : ℂ)
  have hf_cd : ContDiff ℝ (n + 1 : ℕ) f :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).of_le (by exact_mod_cast le_top)
  have hf_supp : HasCompactSupport f := by
    have hb : HasCompactSupport b := b.hasCompactSupport
    exact hb.comp_left Complex.ofReal_zero
  have hf0 : f 0 = 1 := by
    simp [f, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))]
  have hsum :=
    summable_norm_fourier_of_contDiff_hasCompactSupport (Nat.lt_succ_self n) hf_cd hf_supp
  have hpoiss :=
    tsum_eq_tsum_fourier_of_contDiff_hasCompactSupport (Nat.lt_succ_self n) hf_cd hf_supp
  have htsum_eq_one : ∑' k : Fin n → ℤ, f (intPoint k) = 1 := by
    rw [tsum_eq_single (0 : Fin n → ℤ)]
    · simpa [intPoint_zero] using hf0
    · intro k hk
      have hge1 : (1 : ℝ) ≤ ‖intPoint k‖ := by
        have hne : ∃ i : Fin n, k i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hk (funext hall)
        obtain ⟨i, hi⟩ := hne
        have h1z : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
        have habs : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast h1z
        exact habs.trans (abs_le_norm_intPoint k i)
      have hnotmem : intPoint k ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      have hbz : b (intPoint k) = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]
        exact le_trans (by norm_num : b.rOut ≤ 1) hge1)
      simp [f, hbz]
  exact ⟨f, hf_cd, hf_supp, hf0, hsum, hpoiss, hpoiss.symm.trans htsum_eq_one⟩

end EuclideanSpace
