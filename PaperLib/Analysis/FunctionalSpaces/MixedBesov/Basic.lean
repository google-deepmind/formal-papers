module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Fejer
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Periodic Mixed Besov Spaces on the Unit Torus

Periodic Besov spaces with dominating mixed smoothness $S^r_{p,q} B(\mathbb{T}^d)$ on
`UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with Haar probability measure `volume`:

1. Smooth dyadic decompositions of unity (`IsDyadicUnityDecomp`), canonical smooth witness
   (`canonicalDyadicUnityDecomp`), and negative witness (`not_isDyadicUnityDecomp_zero`).
2. Mixed dyadic building blocks (`mixedFreqBox`, `mixedDyadicBlock`), Fourier coefficients,
   $L^2$ Parseval identity, and pointwise series reconstruction under summable uniform bounds.
3. Multivariate periodic Bernstein inequality (`norm_trigPoly_le_eLpNorm`) via tensorized 1D
   Fejér (`unitFejerKernel`) and de la Vallée Poussin (`unitVPKernel`) kernels.
4. Mixed Besov spaces (`mixedBesovENorm`, `MemMixedBesov`, `mixedBesovUnitBall`), homogeneity,
   triangle inequality, continuous embedding $S^r_{p,q} B(\mathbb{T}^d) \hookrightarrow
   C(\mathbb{T}^d)$
   for $r > 1/p$ (`mixedBesov_continuous_embedding`), smooth/constant witnesses, and the lacunary
   cosine counterexample (`lacunaryCosine`, `not_memMixedBesov_lacunaryCosine`).

## References

* Bernd Käßemodel, Tino Ullrich, *Quantum integration in Besov spaces with mixed smoothness*,
  arXiv:2610.17204 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Filter Topology Set
open scoped ContDiff ENNReal NNReal ComplexConjugate

namespace UnitAddTorus

private lemma cont_int {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-! ### 1. Smooth Dyadic Decomposition of Unity -/

section DyadicUnityDecomp

/-- A sequence `φ : ℕ → ℝ → ℝ` is a **smooth dyadic decomposition of unity** if each `φ n` is
smooth, `tsupport (φ n)` lies in `{|x| ≤ 2}` (`n = 0`) or `{2^(n-1) ≤ |x| ≤ 2^(n+1)}` (`n ≥ 1`),
`2^(n * ℓ) * |φ_n^(ℓ)(x)|` is uniformly bounded in `n, x`, and `∑' n, φ n x = 1`. -/
def IsDyadicUnityDecomp (φ : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, ContDiff ℝ ∞ (φ n)) ∧
  (∀ n x, x ∈ tsupport (φ n) →
    (if n = 0 then (0 : ℝ) else (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ |x| ∧ |x| ≤ (2 : ℝ) ^ ((n : ℤ) + 1)) ∧
  (∀ ℓ : ℕ, ∃ C : ℝ, ∀ n x, (2 : ℝ) ^ (n * ℓ) * |iteratedDeriv ℓ (φ n) x| ≤ C) ∧
  (∀ x : ℝ, HasSum (fun n ↦ φ n x) 1)

@[simp, grind =]
theorem isDyadicUnityDecomp_iff (φ : ℕ → ℝ → ℝ) :
    IsDyadicUnityDecomp φ ↔
      (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n x, x ∈ tsupport (φ n) → (if n = 0 then (0 : ℝ) else (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ |x| ∧
        |x| ≤ (2 : ℝ) ^ ((n : ℤ) + 1)) ∧
      (∀ ℓ : ℕ, ∃ C : ℝ, ∀ n x, (2 : ℝ) ^ (n * ℓ) * |iteratedDeriv ℓ (φ n) x| ≤ C) ∧
      (∀ x : ℝ, HasSum (fun n ↦ φ n x) 1) := by rfl

/-- Smoothness of each piece of a dyadic decomposition of unity. -/
theorem IsDyadicUnityDecomp.contDiff {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ) (n : ℕ) :
    ContDiff ℝ ∞ (φ n) := hφ.1 n

/-- Support bounds for each piece of a dyadic decomposition of unity. -/
theorem IsDyadicUnityDecomp.mem_tsupport_bounds {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {n : ℕ} {x : ℝ} (hx : x ∈ tsupport (φ n)) :
    (if n = 0 then (0 : ℝ) else (2 : ℝ) ^ ((n : ℤ) - 1)) ≤ |x| ∧
      |x| ≤ (2 : ℝ) ^ ((n : ℤ) + 1) := hφ.2.1 n x hx

/-- Uniform rescaled derivative bounds for a dyadic decomposition of unity. -/
theorem IsDyadicUnityDecomp.exists_deriv_bound {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (ℓ : ℕ) : ∃ C : ℝ, ∀ n x, (2 : ℝ) ^ (n * ℓ) * |iteratedDeriv ℓ (φ n) x| ≤ C := hφ.2.2.1 ℓ

/-- Uniform pointwise bound on all pieces of a dyadic decomposition of unity. -/
theorem IsDyadicUnityDecomp.exists_abs_le {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n x, |φ n x| ≤ C := by
  obtain ⟨C, hC⟩ := hφ.exists_deriv_bound 0
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun n x ↦ ?_⟩
  have h0 := hC n x; simp only [mul_zero, pow_zero, one_mul, iteratedDeriv_zero] at h0
  exact h0.trans (le_max_left _ _)

/-- Partition-of-unity property `HasSum (fun n ↦ φ n x) 1`. -/
theorem IsDyadicUnityDecomp.hasSum {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ) (x : ℝ) :
    HasSum (fun n ↦ φ n x) 1 := hφ.2.2.2 x

/-- The `n`-th piece vanishes whenever `|x| > 2^(n + 1)`. -/
theorem IsDyadicUnityDecomp.eq_zero_of_abs_gt {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {n : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ ((n : ℤ) + 1) < |x|) : φ n x = 0 := by
  by_contra hne; exact not_lt_of_ge (hφ.mem_tsupport_bounds (subset_tsupport (φ n) hne)).2 hx

/-- For `n ≥ 1`, the `n`-th piece vanishes whenever `|x| < 2^(n - 1)`. -/
theorem IsDyadicUnityDecomp.eq_zero_of_abs_lt {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| < (2 : ℝ) ^ ((n : ℤ) - 1)) : φ n x = 0 := by
  by_contra hne
  have hlo := (hφ.mem_tsupport_bounds (subset_tsupport (φ n) hne)).1
  rw [ite_eq_right (by omega : n ≠ 0)] at hlo; exact not_lt_of_ge hlo hx

/-- For `n ≥ 1`, the `n`-th piece also vanishes on `|x| ≤ 2^(n - 1)` by continuity. -/
theorem IsDyadicUnityDecomp.eq_zero_of_abs_le {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ ((n : ℤ) - 1)) : φ n x = 0 := by
  rcases hx.lt_or_eq with hlt | heq
  · exact hφ.eq_zero_of_abs_lt hn hlt
  · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hcomp : Tendsto (fun k : ℕ ↦ φ n ((1 - ((k : ℝ) + 2)⁻¹) * x)) atTop (𝓝 (φ n x)) :=
      ((hφ.contDiff n).continuous.tendsto x).comp (by simpa using h1.mul_const x)
    have hzero (k : ℕ) : φ n ((1 - ((k : ℝ) + 2)⁻¹) * x) = 0 := by
      apply hφ.eq_zero_of_abs_lt hn
      have hk2 : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ((k : ℝ) + 2)⁻¹), heq]
      nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) ((n : ℤ) - 1),
        show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
    simp_rw [hzero] at hcomp; exact tendsto_nhds_unique hcomp tendsto_const_nhds

/-- Finite-sum partition of unity: if `|x| ≤ 2^N`, then the pieces up to index `N` sum to `1`. -/
theorem IsDyadicUnityDecomp.sum_finset_eq_one {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {N : ℕ} {x : ℝ} (hx : |x| ≤ (2 : ℝ) ^ N) : ∑ n ∈ Finset.range (N + 1), φ n x = 1 := by
  refine (hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_).unique (hφ.hasSum x)
  rw [Finset.mem_range, not_lt] at hn
  exact hφ.eq_zero_of_abs_le (by omega)
    (hx.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)))

/-- At any frequency `x : ℝ`, at most three pieces of `φ` are nonzero. -/
theorem IsDyadicUnityDecomp.card_nonzero_le_three {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (x : ℝ) (s : Finset ℕ) : (s.filter fun n ↦ φ n x ≠ 0).card ≤ 3 := by
  set t := s.filter fun n ↦ φ n x ≠ 0
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  refine (Finset.card_le_card (t := Finset.Ico (t.min' ht) (t.min' ht + 3)) fun m hm ↦ ?_).trans
    (by simp)
  refine Finset.mem_Ico.2 ⟨t.min'_le m hm, lt_of_not_ge fun hge ↦ ?_⟩
  have hhi := (hφ.mem_tsupport_bounds
    (subset_tsupport (φ (t.min' ht)) (Finset.mem_filter.1 (t.min'_mem ht)).2)).2
  have hlo := (hφ.mem_tsupport_bounds (subset_tsupport (φ m) (Finset.mem_filter.1 hm).2)).1
  rw [ite_eq_right (by omega : m ≠ 0)] at hlo
  linarith [zpow_lt_zpow_right₀ (a := (2 : ℝ)) one_lt_two
    (by omega : (t.min' ht : ℤ) + 1 < (m : ℤ) - 1)]

private def canonicalDyadicBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Canonical smooth dyadic decomposition of unity from `inhomogeneousLittlewoodPaley`. -/
def canonicalDyadicUnityDecomp (n : ℕ) (x : ℝ) : ℝ :=
  canonicalDyadicBump.inhomogeneousLittlewoodPaley n x

/-- Definitional unfolding of `UnitAddTorus.canonicalDyadicUnityDecomp`. -/
theorem canonicalDyadicUnityDecomp_def (n : ℕ) (x : ℝ) :
    canonicalDyadicUnityDecomp n x =
      (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)).inhomogeneousLittlewoodPaley n
        x := by rfl

/-- At the dyadic points `2^(m + 1)`, the `(m + 1)`-th canonical piece evaluates to `1`. -/
theorem canonicalDyadicUnityDecomp_pow_two (m : ℕ) :
    canonicalDyadicUnityDecomp (m + 1) ((2 : ℝ) ^ (m + 1)) = 1 := by
  rw [canonicalDyadicUnityDecomp, ContDiffBump.inhomogeneousLittlewoodPaley_succ_apply]
  have h1 : canonicalDyadicBump (((2 : ℝ) ^ (m + 1))⁻¹ • (2 : ℝ) ^ (m + 1)) = 1 :=
    canonicalDyadicBump.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
      simp [canonicalDyadicBump])
  have h2 : canonicalDyadicBump (((2 : ℝ) ^ m)⁻¹ • (2 : ℝ) ^ (m + 1)) = 0 :=
    canonicalDyadicBump.zero_of_le_dist (by
      rw [dist_zero_right, smul_eq_mul, pow_succ, ← mul_assoc, inv_mul_cancel₀ (by positivity),
        one_mul, Real.norm_of_nonneg zero_le_two]; simp [canonicalDyadicBump])
  rw [h1, h2, sub_zero]

/-- **Canonical witness**: `canonicalDyadicUnityDecomp` is a smooth dyadic decomposition of
unity. -/
theorem isDyadicUnityDecomp_canonical : IsDyadicUnityDecomp canonicalDyadicUnityDecomp := by
  refine ⟨fun n ↦ canonicalDyadicBump.contDiff_inhomogeneousLittlewoodPaley n, ?_, ?_,
    fun x ↦ canonicalDyadicBump.hasSum_inhomogeneousLittlewoodPaley x⟩
  · intro n x hx; rcases n with _ | n
    · simp only [↓reduceIte, abs_nonneg, true_and]
      simpa [canonicalDyadicBump, Metric.mem_closedBall, dist_zero_right] using
        canonicalDyadicBump.tsupport_inhomogeneousLittlewoodPaley_zero_subset hx
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hsub := canonicalDyadicBump.tsupport_inhomogeneousLittlewoodPaley_succ_subset n hx
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, canonicalDyadicBump, mul_one] at hsub
      refine ⟨?_, ?_⟩
      · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, zpow_natCast]; exact hsub.1
      · rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega, zpow_natCast, pow_succ]
        exact hsub.2
  · intro ℓ
    obtain ⟨B, -, hB⟩ :=
      canonicalDyadicBump.exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le ℓ
    refine ⟨B, fun n x ↦ ?_⟩
    rw [← Real.norm_eq_abs, show ‖iteratedDeriv ℓ (canonicalDyadicUnityDecomp n) x‖ =
        ‖iteratedFDeriv ℝ ℓ (canonicalDyadicBump.inhomogeneousLittlewoodPaley n) x‖ from
      (norm_iteratedFDeriv_eq_norm_iteratedDeriv ..).symm, pow_mul]
    exact (mul_le_mul_of_nonneg_left (hB n x) (by positivity)).trans_eq
      (mul_div_cancel₀ B (by positivity))

/-- **Negative witness**: the identically zero sequence is not a dyadic decomposition of unity. -/
theorem not_isDyadicUnityDecomp_zero : ¬ IsDyadicUnityDecomp (fun _ _ ↦ 0) := fun h ↦
  zero_ne_one (hasSum_zero.unique (h.hasSum 0))

end DyadicUnityDecomp

/-! ### 2. Mixed Dyadic Frequency Building Blocks -/

section MixedDyadicBlock

variable {d : ℕ}

private lemma memLp_of_continuous {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p volume :=
  (memLp_const ‖(⟨f, hf⟩ : C(UnitAddTorus (Fin d), ℂ))‖).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (⟨f, hf⟩ : C(UnitAddTorus (Fin d), ℂ)).norm_coe_le_norm x)

/-- The finite frequency box `∏ i, [-2^(j i + 1), 2^(j i + 1)] ∩ ℤ^d` supporting the `j`-th
mixed dyadic block. -/
def mixedFreqBox (j : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (-(2 ^ (j i + 1) : ℤ)) (2 ^ (j i + 1) : ℤ)

/-- Definitional unfolding of `UnitAddTorus.mixedFreqBox`. -/
theorem mixedFreqBox_def (j : Fin d → ℕ) :
    mixedFreqBox j =
      Fintype.piFinset fun i ↦ Finset.Icc (-(2 ^ (j i + 1) : ℤ)) (2 ^ (j i + 1) : ℤ) := by rfl

@[simp, grind =]
theorem mem_mixedFreqBox {j : Fin d → ℕ} {k : Fin d → ℤ} :
    k ∈ mixedFreqBox j ↔
      ∀ i : Fin d, -(2 ^ (j i + 1) : ℤ) ≤ k i ∧ k i ≤ (2 ^ (j i + 1) : ℤ) := by
  simp [mixedFreqBox_def]

/-- The `j`-th mixed dyadic building block `f^φ_j` of `f : UnitAddTorus (Fin d) → ℂ`. -/
def mixedDyadicBlock (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) : ℂ :=
  ∑ k ∈ mixedFreqBox j, mFourierCoeff f k * (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * mFourier k x

/-- Definitional unfolding of `UnitAddTorus.mixedDyadicBlock`. -/
theorem mixedDyadicBlock_def (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    mixedDyadicBlock φ j f = fun x ↦ ∑ k ∈ mixedFreqBox j,
      mFourierCoeff f k * (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * mFourier k x := by rfl

/-- Pointwise evaluation formula for `UnitAddTorus.mixedDyadicBlock`. -/
theorem mixedDyadicBlock_apply (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) :
    mixedDyadicBlock φ j f x = ∑ k ∈ mixedFreqBox j,
      mFourierCoeff f k * (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * mFourier k x := by rfl

@[simp]
theorem mixedDyadicBlock_zero (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ) :
    mixedDyadicBlock φ j (0 : UnitAddTorus (Fin d) → ℂ) = 0 := by
  ext x; simp [mixedDyadicBlock_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Additivity of `mixedDyadicBlock` for integrable functions. -/
theorem mixedDyadicBlock_add (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ)
    {f g : UnitAddTorus (Fin d) → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) :
    mixedDyadicBlock φ j (f + g) = mixedDyadicBlock φ j f + mixedDyadicBlock φ j g := by
  ext x; simp only [mixedDyadicBlock_apply, Pi.add_apply, mFourierCoeff_add hf hg,
    add_mul, Finset.sum_add_distrib]

@[simp]
theorem mixedDyadicBlock_smul (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ) (c : ℂ)
    (f : UnitAddTorus (Fin d) → ℂ) :
    mixedDyadicBlock φ j (c • f) = c • mixedDyadicBlock φ j f := by
  ext x; simp only [mixedDyadicBlock_apply, Pi.smul_apply, smul_eq_mul, mFourierCoeff_smul,
    Finset.mul_sum, mul_assoc]

/-- Every mixed dyadic building block is a continuous trigonometric polynomial. -/
@[fun_prop]
theorem continuous_mixedDyadicBlock (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) : Continuous (mixedDyadicBlock φ j f) := by
  rw [mixedDyadicBlock_def]; fun_prop

/-- Every mixed dyadic building block lies in `L^p(volume)` for all `p : ℝ≥0∞`. -/
theorem memLp_mixedDyadicBlock (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ)
    (f : UnitAddTorus (Fin d) → ℂ) (p : ℝ≥0∞) : MemLp (mixedDyadicBlock φ j f) p volume :=
  memLp_of_continuous (continuous_mixedDyadicBlock φ j f) p

private lemma prod_dyadic_eq_zero_of_not_mem_mixedFreqBox {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {j : Fin d → ℕ} {k : Fin d → ℤ} (hk : k ∉ mixedFreqBox j) :
    ∃ i : Fin d, φ (j i) (k i : ℝ) = 0 := by
  rw [mem_mixedFreqBox, not_forall] at hk; obtain ⟨i, hi⟩ := hk
  refine ⟨i, hφ.eq_zero_of_abs_gt ?_⟩
  have hpos : (0 : ℤ) < 2 ^ (j i + 1) := by positivity
  have hi' : (2 ^ (j i + 1) : ℤ) < |k i| := by
    rcases lt_or_ge (k i) (-(2 ^ (j i + 1) : ℤ)) with h1 | h1
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  simpa [Int.cast_abs, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_succ] using
    (Int.cast_lt (R := ℝ)).mpr hi'

private lemma mFourierCoeff_finset_sum_mFourier (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (k : Fin d → ℤ) :
    mFourierCoeff (fun x ↦ ∑ m ∈ s, c m * mFourier m x) k = if k ∈ s then c k else 0 := by
  classical
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [Finset.smul_sum]; rw [integral_finsetSum s fun _ _ ↦ cont_int (by fun_prop)]
  have hterm (m : Fin d → ℤ) :
      ∫ x, mFourier (-k) x • (c m * mFourier m x) = if m = k then c m else 0 := by
    rw [show (fun x ↦ mFourier (-k) x • (c m * mFourier m x)) =
        fun x ↦ c m * (mFourier (-k) x • mFourier m x) from
      funext fun x ↦ by simp [smul_eq_mul]; ring, integral_const_mul,
      ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    by_cases hmk : m = k <;> simp [hmk]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']

/-- Exact Fourier coefficients of `mixedDyadicBlock φ j f` when `φ` is a dyadic decomposition. -/
theorem mFourierCoeff_mixedDyadicBlock {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (j : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) (k : Fin d → ℤ) :
    mFourierCoeff (mixedDyadicBlock φ j f) k =
      mFourierCoeff f k * ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ) := by
  rw [mixedDyadicBlock_def, mFourierCoeff_finset_sum_mFourier]; split_ifs with hk
  · rfl
  · obtain ⟨i, hi⟩ := prod_dyadic_eq_zero_of_not_mem_mixedFreqBox hφ hk
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

private lemma integral_norm_sq_trigPoly (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ x : UnitAddTorus (Fin d), ‖∑ k ∈ s, c k * mFourier k x‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hexp (x : UnitAddTorus (Fin d)) :
      ((‖∑ k ∈ s, c k * mFourier k x‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ s, ∑ m ∈ s, c k * conj (c m) * mFourier (k - m) x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_mul, ← mFourier_neg, sub_eq_add_neg, mFourier_add]; ring
  apply Complex.ofReal_injective
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm (cont_int (by fun_prop))]
  simp_rw [Complex.ofRealCLM_apply, hexp]
  rw [integral_finsetSum s fun _ _ ↦ cont_int (by fun_prop)]
  have hinner (k : Fin d → ℤ) : ∫ x, ∑ m ∈ s, c k * conj (c m) * mFourier (k - m) x =
      if k ∈ s then ((‖c k‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rw [integral_finsetSum s fun _ _ ↦ cont_int (by fun_prop)]
    have hterm (m : Fin d → ℤ) : ∫ x, c k * conj (c m) * mFourier (k - m) x =
        if m = k then ((‖c k‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [integral_const_mul]
      have hfc : ∫ x : UnitAddTorus (Fin d), mFourier (k - m) x = if m = k then 1 else 0 := by
        have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier (d := Fin d) k m
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          show (fun z : UnitAddTorus (Fin d) ↦ mFourier (-m) z • mFourier k z) =
            fun z ↦ mFourier (k - m) z from
            funext fun z ↦ by rw [smul_eq_mul, mul_comm, ← mFourier_add, ← sub_eq_add_neg]] at h
        rw [h]; by_cases hmk : m = k <;> simp [hmk]
      rw [hfc]; split_ifs with hmk
      · subst hmk; rw [mul_one, Complex.mul_conj', Complex.ofReal_pow]
      · rw [mul_zero]
    simp_rw [hterm]; rw [Finset.sum_ite_eq']
  simp_rw [hinner]; rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk, Complex.ofReal_sum]

/-- **Parseval identity for mixed dyadic blocks**: the squared `L²` seminorm of
`mixedDyadicBlock φ j f` equals `∑' k, ‖f̂(k)‖² * ∏ i, φ_{j_i}(k_i)²`. -/
theorem eLpNorm_two_mixedDyadicBlock_sq {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (j : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) :
    (eLpNorm (mixedDyadicBlock φ j f) 2 volume) ^ (2 : ℝ) =
      ∑' k : Fin d → ℤ,
        ENNReal.ofReal (‖mFourierCoeff f k‖ ^ 2 * ∏ i : Fin d, (φ (j i) (k i : ℝ)) ^ 2) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (continuous_mixedDyadicBlock φ j f).aestronglyMeasurable, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have hlin : ∫⁻ x : UnitAddTorus (Fin d), ‖mixedDyadicBlock φ j f x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x : UnitAddTorus (Fin d), ‖mixedDyadicBlock φ j f x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (cont_int (show Continuous fun x ↦ ‖mixedDyadicBlock φ j f x‖ ^ 2 by fun_prop))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlin, mixedDyadicBlock_def, integral_norm_sq_trigPoly]
  have hsum_eq : ∑ k ∈ mixedFreqBox j,
      ‖mFourierCoeff f k * ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)‖ ^ 2 =
      ∑ k ∈ mixedFreqBox j, ‖mFourierCoeff f k‖ ^ 2 * ∏ i : Fin d, (φ (j i) (k i : ℝ)) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)]
  symm; refine tsum_eq_sum fun k hk ↦ ?_
  obtain ⟨i, hi⟩ := prod_dyadic_eq_zero_of_not_mem_mixedFreqBox hφ hk
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero, ENNReal.ofReal_zero]

/-- Uniqueness of Fourier coefficients for continuous functions on `UnitAddTorus (Fin d)`. -/
theorem eq_of_mFourierCoeff_eq_of_continuous {f g : UnitAddTorus (Fin d) → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hcoeff : ∀ k : Fin d → ℤ, mFourierCoeff f k = mFourierCoeff g k) : f = g := by
  let fc : C(UnitAddTorus (Fin d), ℂ) := ⟨f, hf⟩
  let gc : C(UnitAddTorus (Fin d), ℂ) := ⟨g, hg⟩
  let μ : Measure (UnitAddTorus (Fin d)) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hμ : (volume : Measure (UnitAddTorus (Fin d))) = μ :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hLp : ContinuousMap.toLp 2 μ ℂ fc = ContinuousMap.toLp 2 μ ℂ gc := by
    apply mFourierBasis.repr.injective; ext k; rw [mFourierBasis_repr, mFourierBasis_repr]
    have hfc_eq (h : C(UnitAddTorus (Fin d), ℂ)) :
        mFourierCoeff (ContinuousMap.toLp 2 μ ℂ h) k = mFourierCoeff h k := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, hμ]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ h] with z hz; rw [hz]
    rw [hfc_eq fc, hfc_eq gc]; exact hcoeff k
  have hae : (f : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] g := by
    rw [hμ]
    have h1 := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ fc
    rw [hLp] at h1; exact h1.symm.trans (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ gc)
  exact Measure.eq_of_ae_eq hae hf hg

private def mFourierCoeffCLM (k : Fin d → ℤ) : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ mFourierCoeff h k
      map_add' := fun h₁ h₂ ↦ mFourierCoeff_add (cont_int h₁.continuous) (cont_int h₂.continuous) k
      map_smul' := fun c h ↦ by simp only [RingHom.id_apply]; exact mFourierCoeff_smul c h k }
    1 fun h ↦ (one_mul ‖h‖).symm ▸
      TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ h.norm_coe_le_norm z) k

/-- **Pointwise reconstruction from mixed dyadic blocks**: if `f` is continuous and the uniform
norms of its dyadic blocks are summable, then `∑' j, f^φ_j(x) = f(x)` for every `x`. -/
theorem hasSum_mixedDyadicBlock_of_summable_sup {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    {M : (Fin d → ℕ) → ℝ} (hM : Summable M)
    (hbound : ∀ j x, ‖mixedDyadicBlock φ j f x‖ ≤ M j) (x : UnitAddTorus (Fin d)) :
    HasSum (fun j ↦ mixedDyadicBlock φ j f x) (f x) := by
  let b : (Fin d → ℕ) → C(UnitAddTorus (Fin d), ℂ) :=
    fun j ↦ ⟨mixedDyadicBlock φ j f, continuous_mixedDyadicBlock φ j f⟩
  have hsum_b : Summable b := Summable.of_norm_bounded hM fun j ↦
    (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hbound j 0))).2 (hbound j)
  set g : C(UnitAddTorus (Fin d), ℂ) := ∑' j, b j
  have hcoeff_eq : ∀ k : Fin d → ℤ, mFourierCoeff g k = mFourierCoeff f k := fun k ↦ by
    have hL_f : HasSum (fun j ↦ mFourierCoeff (b j) k) (mFourierCoeff f k) := by
      simp_rw [show ∀ j, mFourierCoeff (b j) k =
          mFourierCoeff f k * ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ) from
        fun j ↦ mFourierCoeff_mixedDyadicBlock hφ j f k]
      choose N hN using fun i : Fin d ↦ pow_unbounded_of_one_lt |(k i : ℝ)| (one_lt_two (α := ℝ))
      let B : Finset (Fin d → ℕ) := Fintype.piFinset fun i ↦ Finset.range (N i + 1)
      have hzero : ∀ j ∉ B,
          mFourierCoeff f k * ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ) = 0 := fun j hj ↦ by
        simp only [B, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hj
        obtain ⟨i, hi⟩ := hj
        have hle : |(k i : ℝ)| ≤ (2 : ℝ) ^ ((j i : ℤ) - 1) :=
          (hN i).le.trans (by rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega))
        have hzero_i : φ (j i) (k i : ℝ) = 0 := hφ.eq_zero_of_abs_le (by omega) hle
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero_i]), mul_zero]
      have hfin : ∑ j ∈ B, mFourierCoeff f k * ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ) =
          mFourierCoeff f k := by
        rw [← Finset.mul_sum, show ∑ j ∈ B, ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ) =
            ∏ i : Fin d, ∑ n ∈ Finset.range (N i + 1), (φ n (k i : ℝ) : ℂ) from
          (Finset.prod_univ_sum (t := fun i ↦ Finset.range (N i + 1))
            (f := fun i n ↦ (φ n (k i : ℝ) : ℂ))).symm]
        have h1 (i : Fin d) : ∑ n ∈ Finset.range (N i + 1), (φ n (k i : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_sum, hφ.sum_finset_eq_one (hN i).le, Complex.ofReal_one]
        simp [h1]
      have hhs := hasSum_sum_of_ne_finset_zero (L := .unconditional _) hzero
      rwa [hfin] at hhs
    exact ((mFourierCoeffCLM k).hasSum hsum_b.hasSum).unique hL_f
  have hgf : (g : UnitAddTorus (Fin d) → ℂ) = f :=
    eq_of_mFourierCoeff_eq_of_continuous g.continuous hf hcoeff_eq
  have hev := (ContinuousMap.evalCLM ℂ x).hasSum hsum_b.hasSum
  change HasSum (fun j ↦ mixedDyadicBlock φ j f x) (g x) at hev; rwa [hgf] at hev

end MixedDyadicBlock

/-! ### 3. Fejér Kernel, de la Vallée Poussin Kernel, and Mixed Periodic Bernstein Inequality -/

section Bernstein

/-- 1D Fejér kernel on `UnitAddCircle`: `F_N(t) = N⁻¹ * ‖∑_{m < N} e_m(t)‖²` (`0` at `N = 0`). -/
def unitFejerKernel (N : ℕ) (t : UnitAddCircle) : ℝ :=
  if N = 0 then 0 else (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t‖ ^ 2

/-- Definitional unfolding of `UnitAddTorus.unitFejerKernel`. -/
theorem unitFejerKernel_def (N : ℕ) (t : UnitAddCircle) :
    unitFejerKernel N t =
      if N = 0 then 0 else (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t‖ ^ 2 := by
        rfl

/-- Nonnegativity of `unitFejerKernel`. -/
theorem unitFejerKernel_nonneg (N : ℕ) (t : UnitAddCircle) : 0 ≤ unitFejerKernel N t := by
  rw [unitFejerKernel_def]; split_ifs <;> positivity

/-- Pointwise upper bound `unitFejerKernel N t ≤ N`. -/
theorem unitFejerKernel_le (N : ℕ) (t : UnitAddCircle) : unitFejerKernel N t ≤ N := by
  rw [unitFejerKernel_def]; split_ifs with hN
  · simp [hN]
  · have hsum : ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t‖ ≤ N :=
    (norm_sum_le _ _).trans (by simp)
    have hsq : ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t)]
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hNp.ne'])

/-- Continuity of `unitFejerKernel`. -/
@[fun_prop]
theorem continuous_unitFejerKernel (N : ℕ) : Continuous (unitFejerKernel N) := by
  rw [show unitFejerKernel N = fun t ↦
    if N = 0 then 0 else (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t‖ ^ 2 from
    funext (unitFejerKernel_def N)]; split_ifs <;> fun_prop

private lemma unitFejerKernel_eq_fejerKernel (N : ℕ) (t : UnitAddCircle) :
    unitFejerKernel N t = TauCeti.fejerKernel N t := by
  rw [unitFejerKernel_def, TauCeti.fejerKernel_def]
  split_ifs with hN
  · simp [hN]
  · rfl

/-- Exact Fourier coefficients of `unitFejerKernel N` for `1 ≤ N`. -/
theorem fourierCoeff_unitFejerKernel {N : ℕ} (hN : 1 ≤ N) (k : ℤ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitFejerKernel N t : ℂ)) k =
      ((max (1 - |(k : ℝ)| / N) 0 : ℝ) : ℂ) := by
  simp_rw [unitFejerKernel_eq_fejerKernel]
  rw [TauCeti.fourierCoeff_fejerKernel N k]
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  suffices h : ((N - k.natAbs : ℕ) : ℝ) / (N : ℝ) = max (1 - |(k : ℝ)| / N) 0 by
    simpa using congrArg Complex.ofReal h
  by_cases hk : k.natAbs < N
  · have hle : |(k : ℝ)| / N ≤ 1 := by
      rw [div_le_one hNp, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hk.le
    rw [max_eq_left (sub_nonneg.mpr hle), Nat.cast_sub hk.le, Nat.cast_natAbs, Int.cast_abs]
    field_simp [hNp.ne']
  · have hge : 1 ≤ |(k : ℝ)| / N := by
      rw [one_le_div hNp, ← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast (not_lt.mp hk)
    rw [max_eq_right (sub_nonpos.mpr hge), Nat.sub_eq_zero_of_le (not_lt.mp hk)]
    simp

/-- The Fejér kernel has unit integral over `UnitAddCircle` for `1 ≤ N`. -/
theorem integral_unitFejerKernel {N : ℕ} (hN : 1 ≤ N) :
    ∫ t : UnitAddCircle, unitFejerKernel N t = 1 := by
  simp_rw [unitFejerKernel_eq_fejerKernel]
  rw [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
    simp [AddCircle.volume_eq_smul_haarAddCircle]]
  exact TauCeti.integral_fejerKernel N (by omega)

/-- 1D de la Vallée Poussin kernel on `UnitAddCircle`: `V_N = 2 F_{2(N+1)} - F_{N+1}`. -/
def unitVPKernel (N : ℕ) (t : UnitAddCircle) : ℝ :=
  2 * unitFejerKernel (2 * (N + 1)) t - unitFejerKernel (N + 1) t

/-- Definitional unfolding of `UnitAddTorus.unitVPKernel`. -/
theorem unitVPKernel_def (N : ℕ) (t : UnitAddCircle) :
    unitVPKernel N t = 2 * unitFejerKernel (2 * (N + 1)) t - unitFejerKernel (N + 1) t := by rfl

/-- Continuity of `unitVPKernel`. -/
@[fun_prop]
theorem continuous_unitVPKernel (N : ℕ) : Continuous (unitVPKernel N) := by
  rw [show unitVPKernel N =
    fun t ↦ 2 * unitFejerKernel (2 * (N + 1)) t - unitFejerKernel (N + 1) t
    from funext (unitVPKernel_def N)]; fun_prop

/-- The de la Vallée Poussin kernel reproduces all Fourier modes with `|k| ≤ N + 1`. -/
theorem fourierCoeff_unitVPKernel_eq_one {N : ℕ} {k : ℤ} (hk : |(k : ℝ)| ≤ (N + 1 : ℝ)) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) k = 1 := by
  have hfc : AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) k =
      2 * AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitFejerKernel (2 * (N + 1)) t : ℂ)) k -
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (unitFejerKernel (N + 1) t : ℂ)) k := by
    have h1 : (fun t : UnitAddCircle ↦ (unitVPKernel N t : ℂ)) =
        (fun t ↦ (2 : ℂ) * (unitFejerKernel (2 * (N + 1)) t : ℂ)) +
          fun t ↦ (-1 : ℂ) * (unitFejerKernel (N + 1) t : ℂ) := by
      ext t; simp [unitVPKernel_def]; ring
    rw [h1, AddCircle.fourierCoeff_add (cont_int (by fun_prop)) (cont_int (by fun_prop)),
      Pi.add_apply, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_const_mul]
    ring
  rw [hfc, fourierCoeff_unitFejerKernel (by omega), fourierCoeff_unitFejerKernel (by omega)]
  have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hle1 : |(k : ℝ)| / ((N : ℝ) + 1) ≤ 1 := (div_le_one hNp).2 hk
  have hle2 : |(k : ℝ)| / (2 * ((N : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hreal : 2 * max (1 - |(k : ℝ)| / (2 * ((N : ℝ) + 1))) 0 -
      max (1 - |(k : ℝ)| / ((N : ℝ) + 1)) 0 = 1 := by
    rw [max_eq_left (sub_nonneg.2 hle2), max_eq_left (sub_nonneg.2 hle1)]
    field_simp [hNp.ne']; ring
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
    congrArg (Complex.ofReal) hreal

/-- Uniform `L¹` norm bound `∫ |V_N| ≤ 3` on `UnitAddCircle`. -/
theorem integral_abs_unitVPKernel_le (N : ℕ) : ∫ t : UnitAddCircle, |unitVPKernel N t| ≤ 3 := by
  have hint1 : Integrable (fun t : UnitAddCircle ↦ 2 * unitFejerKernel (2 * (N + 1)) t) :=
    cont_int (by fun_prop)
  have hint2 : Integrable (fun t : UnitAddCircle ↦ unitFejerKernel (N + 1) t) :=
    cont_int (continuous_unitFejerKernel _)
  refine (integral_mono
    (g := fun t ↦ 2 * unitFejerKernel (2 * (N + 1)) t + unitFejerKernel (N + 1) t)
    (cont_int (continuous_unitVPKernel N).abs) (hint1.add hint2) fun t ↦ ?_).trans_eq ?_
  · rw [unitVPKernel_def]; exact (abs_sub _ _).trans_eq (by
      rw [abs_mul, abs_two, abs_of_nonneg (unitFejerKernel_nonneg _ _),
        abs_of_nonneg (unitFejerKernel_nonneg _ _)])
  · rw [integral_add hint1 hint2, integral_const_mul, integral_unitFejerKernel (by omega),
      integral_unitFejerKernel (by omega)]; norm_num

/-- Pointwise upper bound `|V_N(t)| ≤ 5 * (N + 1)`. -/
theorem abs_unitVPKernel_le (N : ℕ) (t : UnitAddCircle) :
    |unitVPKernel N t| ≤ 5 * ((N : ℝ) + 1) := by
  rw [unitVPKernel_def]
  have h1 := unitFejerKernel_le (2 * (N + 1)) t; have h2 := unitFejerKernel_le (N + 1) t
  push_cast at h1 h2; refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two, abs_of_nonneg (unitFejerKernel_nonneg _ _),
    abs_of_nonneg (unitFejerKernel_nonneg _ _)]; linarith

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) : (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma trigPoly_eq_integral_prodVPKernel {d : ℕ} (j : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    ∑ k ∈ mixedFreqBox j, c k * mFourier k x = ∫ y : UnitAddTorus (Fin d),
      (∏ i : Fin d, (unitVPKernel (2 ^ (j i + 1)) (x i - y i) : ℂ)) *
        (∑ k ∈ mixedFreqBox j, c k * mFourier k y) := by
  simp_rw [Finset.mul_sum]; rw [integral_finsetSum _ fun _ _ ↦ cont_int (by fun_prop)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show (fun y : UnitAddTorus (Fin d) ↦
      (∏ i : Fin d, (unitVPKernel (2 ^ (j i + 1)) (x i - y i) : ℂ)) * (c k * mFourier k y)) =
      fun y ↦ c k * ∏ i : Fin d,
        ((unitVPKernel (2 ^ (j i + 1)) (x i - y i) : ℂ) * AddCircle.fourier (k i) (y i)) from
    funext fun y ↦ by rw [Finset.prod_mul_distrib]; change _ = c k * (_ * mFourier k y); ring,
    integral_const_mul]; congr 1
  change ∏ i : Fin d, AddCircle.fourier (k i) (x i) = ∫ y : Fin d → UnitAddCircle,
      ∏ i : Fin d, ((unitVPKernel (2 ^ (j i + 1)) (x i - y i) : ℂ) * AddCircle.fourier (k i) (y i))
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : UnitAddCircle) ↦
      (unitVPKernel (2 ^ (j i + 1)) (x i - t) : ℂ) * AddCircle.fourier (k i) t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; symm
  rw [← integral_sub_left_eq_self
    (fun t : UnitAddCircle ↦ (unitVPKernel (2 ^ (j i +
      1)) (x i - t) : ℂ) * AddCircle.fourier (k i) t)
    volume (x i),
    show (fun u : UnitAddCircle ↦
      (unitVPKernel (2 ^ (j i + 1)) (x i - (x i - u)) : ℂ) * AddCircle.fourier (k i) (x i - u)) =
      fun u ↦ AddCircle.fourier (k i) (x i) *
        (AddCircle.fourier (-(k i)) u • (unitVPKernel (2 ^ (j i + 1)) u : ℂ)) from funext fun u ↦ by
      rw [sub_sub_cancel, AddCircle.fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg,
        AddCircle.toCircle_add, ← neg_zsmul, Circle.coe_mul, ← AddCircle.fourier_apply,
        ← AddCircle.fourier_apply, smul_eq_mul]; ring,
    integral_const_mul,
    show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
      simp [AddCircle.volume_eq_smul_haarAddCircle]]
  change AddCircle.fourier (k i) (x i) *
      AddCircle.fourierCoeff (fun u : UnitAddCircle ↦ (unitVPKernel (2 ^ (j i + 1)) u : ℂ)) (k i) =
        _
  have hki := (mem_mixedFreqBox.1 hk) i
  have h1 : |(k i : ℝ)| ≤ ((2 ^ (j i + 1) : ℕ) : ℝ) :=
    abs_le.2 ⟨by exact_mod_cast hki.1, by exact_mod_cast hki.2⟩
  rw [fourierCoeff_unitVPKernel_eq_one (by linarith), mul_one]

private lemma rpow_integral_unitVPKernel_le {pR qR : ℝ} (hpq : pR.HolderConjugate qR) (N : ℕ) :
    (∫ t : UnitAddCircle, |unitVPKernel N t| ^ qR) ^ (1 / qR) ≤
      3 * (5 * ((N : ℝ) + 1)) ^ (1 / pR) := by
  have hq0 : 0 < qR := hpq.symm.pos; have hq1 : 1 < qR := hpq.symm.lt
  have h1_sub : (qR - 1) * (1 / qR) = 1 / pR := by
    have h := hpq.one_div_add_one_div; rw [one_div_one] at h
    have h1 : 1 / pR * qR = qR - 1 := by
      have : (1 / qR) * qR = 1 := one_div_mul_cancel hq0.ne'
      linarith [congrArg (· * qR) h, add_mul (1 / pR) (1 / qR) qR]
    field_simp [hq0.ne']; rw [← h1]; ring
  have hpt (t : UnitAddCircle) :
      |unitVPKernel N t| ^ qR ≤ (5 * ((N : ℝ) + 1)) ^ (qR - 1) * |unitVPKernel N t| := by
    by_cases ht : |unitVPKernel N t| = 0
    · rw [ht, Real.zero_rpow hq0.ne', mul_zero]
    · have hpos : 0 < |unitVPKernel N t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ht)
      rw [show |unitVPKernel N t| ^ qR = |unitVPKernel N t| ^ (qR - 1) * |unitVPKernel N t| by
        conv_lhs => rw [show qR = (qR - 1) + 1 by ring]; rw [Real.rpow_add hpos, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (abs_unitVPKernel_le N t) (by linarith)) (abs_nonneg _)
  have hint_le : ∫ t : UnitAddCircle, |unitVPKernel N t| ^ qR ≤
      3 * (5 * ((N : ℝ) + 1)) ^ (qR - 1) := by
    refine (integral_mono (cont_int (((continuous_unitVPKernel N).abs).rpow_const
      fun _ ↦ Or.inr hq0.le)) (cont_int (by fun_prop)) hpt).trans ?_
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_abs_unitVPKernel_le N) (by positivity)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hint_le (by positivity)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity), h1_sub]
  have h3 : (3 : ℝ) ^ (1 / qR) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hq0).2 hq1.le)).trans_eq
      (Real.rpow_one 3)
  gcongr

private lemma bernstein_prod_factor {d : ℕ} (j : Fin d → ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∏ i : Fin d, (3 * (5 * (((2 ^ (j i + 1) : ℕ) : ℝ) + 1)) ^ α) ≤
      (45 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * α) := by
  refine (Finset.prod_le_prod₀ (g := fun i : Fin d ↦ 45 * (2 : ℝ) ^ ((j i : ℝ) * α))
    (fun _ _ ↦ by positivity) fun i _ ↦ ?_).trans_eq ?_
  · have hinner : 5 * (((2 ^ (j i + 1) : ℕ) : ℝ) + 1) ≤ 15 * (2 : ℝ) ^ j i := by
      push_cast; rw [pow_succ]; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := j i)]
    have h15 : (15 : ℝ) ^ α ≤ 15 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1).trans_eq (Real.rpow_one 15)
    calc 3 * (5 * (((2 ^ (j i + 1) : ℕ) : ℝ) + 1)) ^ α ≤ 3 * (15 * (2 : ℝ) ^ j i) ^ α := by gcongr
      _ = 3 * (15 : ℝ) ^ α * ((2 : ℝ) ^ j i) ^ α := by
          rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
      _ ≤ 3 * 15 * ((2 : ℝ) ^ j i) ^ α := by gcongr
      _ = 45 * (2 : ℝ) ^ ((j i : ℝ) * α) := by
          rw [← Real.rpow_natCast (2 : ℝ) (j i), ← Real.rpow_mul zero_le_two]; ring
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_sum_of_pos two_pos, Finset.sum_mul]

private lemma norm_trigPoly_le_eLpNorm_of_one_lt {d : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ⊤) (j : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    ‖∑ k ∈ mixedFreqBox j, c k * mFourier k x‖ ≤
      (45 : ℝ) ^ d * (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (1 / p.toReal)) *
        (eLpNorm (fun y ↦ ∑ k ∈ mixedFreqBox j, c k * mFourier k y) p volume).toReal := by
  set g : UnitAddTorus (Fin d) → ℂ := fun y ↦ ∑ k ∈ mixedFreqBox j, c k * mFourier k y
  set K : UnitAddTorus (Fin d) → ℂ :=
    fun z ↦ ∏ i : Fin d, (unitVPKernel (2 ^ (j i + 1)) (z i) : ℂ)
  have hg_cont : Continuous g := by fun_prop
  have hK_cont : Continuous K := by fun_prop
  have hp_gt1 : 1 < p.toReal := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  set pR := p.toReal; set qR := pR.conjExponent
  have hpq : pR.HolderConjugate qR := Real.HolderConjugate.conjExponent hp_gt1
  have hq0 : 0 < qR := hpq.symm.pos
  have hnorm_le : ‖g x‖ ≤ ∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ * ‖g y‖ := by
    rw [show g x = ∫ y, K (x - y) * g y from trigPoly_eq_integral_prodVPKernel j c x]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun y ↦ norm_mul _ _))
  set P := ∏ i : Fin d, (3 * (5 * (((2 ^ (j i + 1) : ℕ) : ℝ) + 1)) ^ (1 / pR))
  have hK_lq : (∫⁻ y : UnitAddTorus (Fin d), ‖K (x - y)‖ₑ ^ qR) ^ (1 / qR) ≤ ENNReal.ofReal P := by
    have hcont_Kq : Continuous (fun y : UnitAddTorus (Fin d) ↦ ‖K (x - y)‖ ^ qR) :=
      ((hK_cont.comp (continuous_const.sub continuous_id)).norm).rpow_const fun _ ↦ Or.inr hq0.le
    have hlin_K : ∫⁻ y : UnitAddTorus (Fin d), ‖K (x - y)‖ₑ ^ qR =
        ENNReal.ofReal (∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ ^ qR) := by
      rw [ofReal_integral_eq_lintegral_ofReal (cont_int hcont_Kq)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun y ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hlin_K, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (one_div_pos.2 hq0).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hK_prod_rpow : (fun y : Fin d → UnitAddCircle ↦ ‖K (x - y)‖ ^ qR) =
        fun y ↦ ∏ i : Fin d, |unitVPKernel (2 ^ (j i + 1)) (x i - y i)| ^ qR := funext fun y ↦ by
      simp only [K, norm_prod, Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply]
      exact prod_rpow_nonneg Finset.univ _ (fun i _ ↦ abs_nonneg _) qR
    change (∫ y : Fin d → UnitAddCircle, ‖K (x - y)‖ ^ qR) ^ (1 / qR) ≤ P
    rw [hK_prod_rpow, MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun (i : Fin d) (t : UnitAddCircle) ↦ |unitVPKernel (2 ^ (j i + 1)) (x i - t)| ^ qR),
      prod_rpow_nonneg Finset.univ _
        (fun i _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine Finset.prod_le_prod₀
      (fun _ _ ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      fun i _ ↦ ?_
    rw [integral_sub_left_eq_self
      (fun t : UnitAddCircle ↦ |unitVPKernel (2 ^ (j i + 1)) t| ^ qR) volume (x i)]
    exact rpow_integral_unitVPKernel_le hpq _
  have hKm : AEMeasurable (fun y : UnitAddTorus (Fin d) ↦ ‖K (x - y)‖ₑ) volume :=
    (show Continuous fun y : UnitAddTorus (Fin d) ↦ ‖K (x - y)‖ₑ by fun_prop).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm hKm hg_cont.eNorm.aemeasurable
  have hlin_lhs : ENNReal.ofReal (∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ * ‖g y‖) =
      ∫⁻ y : UnitAddTorus (Fin d), ‖K (x - y)‖ₑ * ‖g y‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal (cont_int (by fun_prop))
      (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact lintegral_congr fun y ↦ by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have hg_lp : (∫⁻ y : UnitAddTorus (Fin d), ‖g y‖ₑ ^ pR) ^ (1 / pR) = eLpNorm g p volume :=
    (eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp).ne' hp_top
      hg_cont.aestronglyMeasurable).symm
  have hle_enn : ENNReal.ofReal (∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ * ‖g y‖) ≤
      ENNReal.ofReal P * eLpNorm g p volume := by
    rw [hlin_lhs, ← hg_lp]; exact hholder.trans (mul_le_mul_left hK_lq _)
  have hle_real : ∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ * ‖g y‖ ≤
      P * (eLpNorm g p volume).toReal := by
    have h := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_of_continuous hg_cont p).eLpNorm_ne_top)).2
      hle_enn
    have hnn := integral_nonneg (μ := volume) fun y : UnitAddTorus (Fin d) ↦
      mul_nonneg (norm_nonneg (K (x - y))) (norm_nonneg (g y))
    rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by positivity)] at h
  exact hnorm_le.trans (hle_real.trans (mul_le_mul_of_nonneg_right
    (bernstein_prod_factor j (by positivity) ((div_le_one hpq.pos).2 hp_gt1.le))
    ENNReal.toReal_nonneg))

/-- **Multivariate periodic Bernstein inequality** on `UnitAddTorus (Fin d)`: for `1 ≤ p ≤ ∞`
and any trigonometric polynomial `g` with frequencies in `mixedFreqBox j`,
`‖g x‖ ≤ 45^d * 2^((∑ i, j i) / p) * ‖g‖_{L^p}`. -/
theorem norm_trigPoly_le_eLpNorm {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (j : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (x : UnitAddTorus (Fin d)) :
    ‖∑ k ∈ mixedFreqBox j, c k * mFourier k x‖ ≤
      (45 : ℝ) ^ d *
        (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (if p = ⊤ then (0 : ℝ) else 1 / p.toReal)) *
        (eLpNorm (fun y ↦ ∑ k ∈ mixedFreqBox j, c k * mFourier k y) p volume).toReal := by
  set g : UnitAddTorus (Fin d) → ℂ := fun y ↦ ∑ k ∈ mixedFreqBox j, c k * mFourier k y
  set K : UnitAddTorus (Fin d) → ℂ :=
    fun z ↦ ∏ i : Fin d, (unitVPKernel (2 ^ (j i + 1)) (z i) : ℂ)
  have hg_cont : Continuous g := by fun_prop
  have hnorm_le : ‖g x‖ ≤ ∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ * ‖g y‖ := by
    rw [show g x = ∫ y, K (x - y) * g y from trigPoly_eq_integral_prodVPKernel j c x]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun y ↦ norm_mul _ _))
  by_cases hp_top : p = ⊤
  · subst hp_top; simp only [↓reduceIte, mul_zero, Real.rpow_zero, mul_one]
    have hbound_ae : ∀ᵐ y : UnitAddTorus (Fin d),
        ‖K (x - y)‖ * ‖g y‖ ≤ ‖K (x - y)‖ * (eLpNorm g ⊤ volume).toReal := by
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
      have hne : eLpNormEssSup g volume ≠ ⊤ := by
        simpa [eLpNorm_exponent_top hg_cont.aestronglyMeasurable] using
          (memLp_of_continuous hg_cont ⊤).eLpNorm_ne_top
      exact (ENNReal.toReal_le_toReal (by simp) hne).2 hy |>.trans_eq' (by simp)
    have hK_int : ∫ y : UnitAddTorus (Fin d), ‖K (x - y)‖ ≤ (3 : ℝ) ^ d := by
      change ∫ y : Fin d → UnitAddCircle, ‖K (x - y)‖ ≤ _
      simp_rw [show ∀ y : Fin d → UnitAddCircle,
          ‖K (x - y)‖ = ∏ i : Fin d, |unitVPKernel (2 ^ (j i + 1)) (x i - y i)| from
        fun y ↦ by simp only [K, norm_prod, Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply]]
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun (i : Fin d) (t : UnitAddCircle) ↦ |unitVPKernel (2 ^ (j i + 1)) (x i - t)|)]
      refine (Finset.prod_congr rfl fun i _ ↦ integral_sub_left_eq_self
        (fun t : UnitAddCircle ↦ |unitVPKernel (2 ^ (j i + 1)) t|) volume (x i)).trans_le ?_
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        fun _ _ ↦ integral_abs_unitVPKernel_le _).trans_eq (by simp)
    refine hnorm_le.trans ((integral_mono_ae
      (cont_int (show Continuous fun y : UnitAddTorus (Fin d) ↦ ‖K (x - y)‖ * ‖g y‖ by fun_prop))
      (cont_int (show Continuous fun y : UnitAddTorus (Fin d) ↦
        ‖K (x - y)‖ * (eLpNorm g ⊤ volume).toReal by fun_prop)) hbound_ae).trans ?_)
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (hK_int.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) d)) ENNReal.toReal_nonneg
  · simp only [hp_top, ↓reduceIte]
    by_cases hp1 : p = 1
    · subst hp1; simp only [ENNReal.toReal_one, div_one]
      set P1 := ∏ i : Fin d, (3 * (5 * (((2 ^ (j i + 1) : ℕ) : ℝ) + 1)) ^ (1 : ℝ))
      have hK_sup (y : UnitAddTorus (Fin d)) : ‖K (x - y)‖ ≤ P1 := by
        simp only [K, P1, norm_prod, Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply,
          Real.rpow_one]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          linarith [abs_unitVPKernel_le (2 ^ (j i + 1)) (x i - y i),
            abs_nonneg (unitVPKernel (2 ^ (j i + 1)) (x i - y i))]
      have hg_int : ∫ y : UnitAddTorus (Fin d), ‖g y‖ = (eLpNorm g 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hg_cont.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm (cont_int hg_cont),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine hnorm_le.trans ((integral_mono
        (cont_int (show Continuous fun y : UnitAddTorus (Fin d) ↦ ‖K (x - y)‖ * ‖g y‖ by fun_prop))
        (cont_int (show Continuous fun y : UnitAddTorus (Fin d) ↦ P1 * ‖g y‖ by fun_prop))
        fun y ↦ mul_le_mul_of_nonneg_right (hK_sup y) (norm_nonneg _)).trans ?_)
      rw [integral_const_mul, hg_int]
      exact mul_le_mul_of_nonneg_right (bernstein_prod_factor j zero_le_one le_rfl)
        ENNReal.toReal_nonneg
    · exact norm_trigPoly_le_eLpNorm_of_one_lt (lt_of_le_of_ne hp (Ne.symm hp1)) hp_top j c x

/-- Specialization of the multivariate periodic Bernstein inequality to `mixedDyadicBlock`. -/
theorem norm_mixedDyadicBlock_le_eLpNorm {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (φ : ℕ → ℝ → ℝ) (j : Fin d → ℕ) (f : UnitAddTorus (Fin d) → ℂ) (x : UnitAddTorus (Fin d)) :
    ‖mixedDyadicBlock φ j f x‖ ≤ (45 : ℝ) ^ d *
      (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * (if p = ⊤ then (0 : ℝ) else 1 / p.toReal)) *
      (eLpNorm (mixedDyadicBlock φ j f) p volume).toReal :=
  norm_trigPoly_le_eLpNorm hp j
    (fun k ↦ mFourierCoeff f k * ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) x

end Bernstein

/-! ### 4. Periodic Mixed Besov Spaces $S^r_{p,q} B(\mathbb{T}^d)$ -/

section MixedBesovSpace

variable {d : ℕ}

/-- The `j`-th weighted `L^p` block term `2^(|j|_1 * r) * ‖f^φ_j‖_{L^p}`. -/
def mixedBesovBlockTerm (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞)
    (f : UnitAddTorus (Fin d) → ℝ) (j : Fin d → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * r)) *
    eLpNorm (mixedDyadicBlock φ j (fun x ↦ (f x : ℂ))) p volume

/-- Definitional unfolding of `UnitAddTorus.mixedBesovBlockTerm`. -/
theorem mixedBesovBlockTerm_def (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞)
    (f : UnitAddTorus (Fin d) → ℝ) (j : Fin d → ℕ) :
    mixedBesovBlockTerm φ r p f j = ENNReal.ofReal ((2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * r)) *
      eLpNorm (mixedDyadicBlock φ j (fun x ↦ (f x : ℂ))) p volume := by rfl

@[simp]
theorem mixedBesovBlockTerm_zero (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞) (j : Fin d → ℕ) :
    mixedBesovBlockTerm φ r p (0 : UnitAddTorus (Fin d) → ℝ) j = 0 := by
  have h0 : (fun x : UnitAddTorus (Fin d) ↦
    (((0 : UnitAddTorus (Fin d) → ℝ) x : ℝ) : ℂ)) = 0 := rfl
  rw [mixedBesovBlockTerm_def, h0, mixedDyadicBlock_zero, eLpNorm_zero, mul_zero]

/-- Homogeneity of `mixedBesovBlockTerm`. -/
theorem mixedBesovBlockTerm_smul (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞) (c : ℝ)
    (f : UnitAddTorus (Fin d) → ℝ) (j : Fin d → ℕ) :
    mixedBesovBlockTerm φ r p (c • f) j =
      ENNReal.ofReal |c| * mixedBesovBlockTerm φ r p f j := by
  have hsmul : (fun x : UnitAddTorus (Fin d) ↦ (((c • f) x : ℝ) : ℂ)) =
      (c : ℂ) • fun x ↦ (f x : ℂ) := by ext x; simp [Pi.smul_apply, smul_eq_mul]
  rw [mixedBesovBlockTerm_def, mixedBesovBlockTerm_def, hsmul, mixedDyadicBlock_smul,
    eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]

/-- Subadditivity of `mixedBesovBlockTerm` for `1 ≤ p` and integrable `f, g`. -/
theorem mixedBesovBlockTerm_add_le (φ : ℕ → ℝ → ℝ) (r : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (j : Fin d → ℕ) : mixedBesovBlockTerm φ r p (f + g) j ≤
      mixedBesovBlockTerm φ r p f j + mixedBesovBlockTerm φ r p g j := by
  have hfC : Integrable (fun x : UnitAddTorus (Fin d) ↦ (f x : ℂ)) volume := hf.ofReal
  have hgC : Integrable (fun x : UnitAddTorus (Fin d) ↦ (g x : ℂ)) volume := hg.ofReal
  have hadd : (fun x : UnitAddTorus (Fin d) ↦ (((f + g) x : ℝ) : ℂ)) =
      (fun x ↦ (f x : ℂ)) + fun x ↦ (g x : ℂ) := by ext x; simp
  rw [mixedBesovBlockTerm_def, mixedBesovBlockTerm_def, mixedBesovBlockTerm_def, hadd,
    mixedDyadicBlock_add φ j hfC hgC, ← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hp) _

/-- Extended-valued periodic mixed Besov quasi-norm in `ℝ≥0∞`. -/
def mixedBesovENorm (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞) (f : UnitAddTorus (Fin d) → ℝ) : ℝ≥0∞ :=
  if q = ⊤ then ⨆ j : Fin d → ℕ, mixedBesovBlockTerm φ r p f j
  else (∑' j : Fin d → ℕ, (mixedBesovBlockTerm φ r p f j) ^ q.toReal) ^ (1 / q.toReal)

/-- Definitional unfolding of `UnitAddTorus.mixedBesovENorm`. -/
theorem mixedBesovENorm_def (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedBesovENorm φ r p q f = if q = ⊤ then ⨆ j : Fin d → ℕ, mixedBesovBlockTerm φ r p f j
      else (∑' j : Fin d → ℕ, (mixedBesovBlockTerm φ r p f j) ^ q.toReal) ^ (1 / q.toReal) := by
  rfl

/-- Evaluation of `mixedBesovENorm` at `q = ⊤`. -/
theorem mixedBesovENorm_top (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedBesovENorm φ r p ⊤ f = ⨆ j : Fin d → ℕ, mixedBesovBlockTerm φ r p f j := by
  simp [mixedBesovENorm_def]

/-- Evaluation of `mixedBesovENorm` for `q ≠ ⊤`. -/
theorem mixedBesovENorm_of_ne_top (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : q ≠ ⊤)
    (f : UnitAddTorus (Fin d) → ℝ) : mixedBesovENorm φ r p q f =
      (∑' j : Fin d → ℕ, (mixedBesovBlockTerm φ r p f j) ^ q.toReal) ^ (1 / q.toReal) := by
  simp [mixedBesovENorm_def, hq]

/-- Membership predicate for the periodic mixed Besov space `S^r_{p,q} B(𝕋^d)`. -/
def MemMixedBesov (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞) (f : UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable f volume ∧ mixedBesovENorm φ r p q f ≠ ⊤

@[simp, grind =]
theorem memMixedBesov_iff (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞) (f : UnitAddTorus (Fin d) → ℝ) :
    MemMixedBesov φ r p q f ↔ Integrable f volume ∧ mixedBesovENorm φ r p q f ≠ ⊤ := by rfl

/-- Continuous unit ball of `S^r_{p,q} B(𝕋^d)`. -/
def mixedBesovUnitBall (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞) : Set (UnitAddTorus (Fin d) → ℝ) :=
  {f | Continuous f ∧ mixedBesovENorm φ r p q f ≤ 1}

@[simp, grind =]
theorem mem_mixedBesovUnitBall_iff (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞)
    (f : UnitAddTorus (Fin d) → ℝ) :
    f ∈ mixedBesovUnitBall φ r p q ↔ Continuous f ∧ mixedBesovENorm φ r p q f ≤ 1 := by rfl

/-- Integrable unit ball of `S^r_{p,q} B(𝕋^d)`. -/
def mixedBesovL1UnitBall (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞) : Set (UnitAddTorus (Fin d) → ℝ) :=
  {f | Integrable f volume ∧ mixedBesovENorm φ r p q f ≤ 1}

@[simp, grind =]
theorem mem_mixedBesovL1UnitBall_iff (φ : ℕ → ℝ → ℝ) (r : ℝ) (p q : ℝ≥0∞)
    (f : UnitAddTorus (Fin d) → ℝ) :
    f ∈ mixedBesovL1UnitBall φ r p q ↔ Integrable f volume ∧ mixedBesovENorm φ r p q f ≤ 1 := by
  rfl

/-- Each individual block term is bounded by the mixed Besov quasi-norm (for `0 < q`). -/
theorem mixedBesovBlockTerm_le_mixedBesovENorm (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞)
    {q : ℝ≥0∞} (hq : 0 < q) (f : UnitAddTorus (Fin d) → ℝ) (j : Fin d → ℕ) :
    mixedBesovBlockTerm φ r p f j ≤ mixedBesovENorm φ r p q f := by
  by_cases hqt : q = ⊤
  · rw [hqt, mixedBesovENorm_top]; exact le_iSup (mixedBesovBlockTerm φ r p f) j
  · rw [mixedBesovENorm_of_ne_top φ r p hqt]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    rw [show mixedBesovBlockTerm φ r p f j =
        ((mixedBesovBlockTerm φ r p f j) ^ q.toReal) ^ (1 / q.toReal) by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow
      (le_tsum (f := fun k : Fin d → ℕ ↦ (mixedBesovBlockTerm φ r p f k) ^ q.toReal) j)
      (by positivity)

/-- The mixed Besov quasi-norm of the zero function vanishes for `0 < q`. -/
@[simp]
theorem mixedBesovENorm_zero (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) :
    mixedBesovENorm φ r p q (0 : UnitAddTorus (Fin d) → ℝ) = 0 := by
  by_cases hqt : q = ⊤
  · simp [mixedBesovENorm_def, hqt]
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    rw [mixedBesovENorm_of_ne_top φ r p hqt]
    simp_rw [mixedBesovBlockTerm_zero, ENNReal.zero_rpow_of_pos hq0, tsum_zero,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 hq0)]

/-- Positive homogeneity of `mixedBesovENorm` for `0 < q`. -/
theorem mixedBesovENorm_smul (φ : ℕ → ℝ → ℝ) (r : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q)
    (c : ℝ) (f : UnitAddTorus (Fin d) → ℝ) :
    mixedBesovENorm φ r p q (c • f) = ENNReal.ofReal |c| * mixedBesovENorm φ r p q f := by
  by_cases hqt : q = ⊤
  · simp only [mixedBesovENorm_def, hqt, ↓reduceIte, mixedBesovBlockTerm_smul, ENNReal.mul_iSup]
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    rw [mixedBesovENorm_of_ne_top φ r p hqt, mixedBesovENorm_of_ne_top φ r p hqt]
    simp_rw [mixedBesovBlockTerm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq0).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- Triangle inequality for `mixedBesovENorm` when `1 ≤ p, q` and `f, g` are integrable. -/
theorem mixedBesovENorm_add_le (φ : ℕ → ℝ → ℝ) (r : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f g : UnitAddTorus (Fin d) → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    mixedBesovENorm φ r p q (f + g) ≤ mixedBesovENorm φ r p q f + mixedBesovENorm φ r p q g := by
  by_cases hqt : q = ⊤
  · rw [hqt, mixedBesovENorm_top, mixedBesovENorm_top, mixedBesovENorm_top]
    exact iSup_le fun j ↦ (mixedBesovBlockTerm_add_le φ r hp hf hg j).trans
      (add_le_add (le_iSup _ j) (le_iSup _ j))
  · have hq_ne0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq_ne0 hqt
    by_cases htop : mixedBesovENorm φ r p q f = ⊤ ∨ mixedBesovENorm φ r p q g = ⊤
    · rcases htop with h | h <;> simp [h]
    push Not at htop
    have ha_fin (j : Fin d → ℕ) : mixedBesovBlockTerm φ r p f j ≠ ⊤ := ne_top_of_le_ne_top htop.1
      (mixedBesovBlockTerm_le_mixedBesovENorm φ r p (lt_of_lt_of_le zero_lt_one hq) f j)
    have hb_fin (j : Fin d → ℕ) : mixedBesovBlockTerm φ r p g j ≠ ⊤ := ne_top_of_le_ne_top htop.2
      (mixedBesovBlockTerm_le_mixedBesovENorm φ r p (lt_of_lt_of_le zero_lt_one hq) g j)
    let a : (Fin d → ℕ) → ℝ := fun j ↦ (mixedBesovBlockTerm φ r p f j).toReal
    let b : (Fin d → ℕ) → ℝ := fun j ↦ (mixedBesovBlockTerm φ r p g j).toReal
    have hel_eq (u : (Fin d → ℕ) → ℝ) : eLpNorm u q Measure.count =
        (∑' j : Fin d → ℕ, ‖u j‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hqt
        (Measurable.of_discrete (f := u)).aestronglyMeasurable, lintegral_count]
    have htri := eLpNorm_add_le (f := a) (g := b)
      (μ := (Measure.count : Measure (Fin d → ℕ))) hq
    rw [hel_eq, hel_eq, hel_eq] at htri
    have hab_eq (j : Fin d → ℕ) : ‖a j + b j‖ₑ =
        mixedBesovBlockTerm φ r p f j + mixedBesovBlockTerm φ r p g j := by
      rw [Real.eNorm_eq_ofReal (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ha_fin j), ENNReal.ofReal_toReal (hb_fin j)]
    have ha_eq (j : Fin d → ℕ) : ‖a j‖ₑ = mixedBesovBlockTerm φ r p f j := by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ha_fin j)]
    have hb_eq (j : Fin d → ℕ) : ‖b j‖ₑ = mixedBesovBlockTerm φ r p g j := by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hb_fin j)]
    simp only [Pi.add_apply, hab_eq, ha_eq, hb_eq] at htri
    rw [mixedBesovENorm_of_ne_top φ r p hqt, mixedBesovENorm_of_ne_top φ r p hqt,
      mixedBesovENorm_of_ne_top φ r p hqt]
    exact (ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦
      ENNReal.rpow_le_rpow (mixedBesovBlockTerm_add_le φ r hp hf hg j) hq0.le)
      (one_div_pos.2 hq0).le).trans htri

private lemma hasSum_pi_geometric {d : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun j : Fin d → ℕ ↦ ∏ i : Fin d, ρ ^ (j i)) ((1 - ρ)⁻¹ ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : HasSum (fun n : ℕ ↦ ρ ^ n) (1 - ρ)⁻¹ := hasSum_geometric_of_lt_one hρ0 hρ1
    have hprod : HasSum (fun p : ℕ × (Fin d → ℕ) ↦ ρ ^ p.1 * ∏ i : Fin d, ρ ^ (p.2 i))
        ((1 - ρ)⁻¹ * (1 - ρ)⁻¹ ^ d) :=
      h1.mul ih (h1.summable.mul_of_nonneg ih.summable (fun _ ↦ pow_nonneg hρ0 _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hρ0 _))
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun j ↦ (j 0, fun i ↦ j i.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun j ↦ by ext i; cases i using Fin.cases <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    have heq : (fun j : Fin (d + 1) → ℕ ↦ ∏ i : Fin (d + 1), ρ ^ (j i)) =
        (fun p : ℕ × (Fin d → ℕ) ↦ ρ ^ p.1 * ∏ i : Fin d, ρ ^ (p.2 i)) ∘ e :=
      funext fun j ↦ by simp [e, Fin.prod_univ_succ]
    rw [heq, pow_succ']; exact (Equiv.hasSum_iff e).2 hprod

/-- **Continuous embedding $S^r_{p,q} B(\mathbb{T}^d) \hookrightarrow C(\mathbb{T}^d)$**: for
`1 ≤ p ≤ ∞`, `0 < q ≤ ∞`, and `r > 1 / p` (`1 / ∞ = 0`), there is `C > 0` such that
`|f x| ≤ C * ‖f‖_{S^r_{p,q} B}` for every continuous `f` with finite Besov quasi-norm. -/
theorem mixedBesov_continuous_embedding {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    {r : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 0 < q)
    (hr : (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : UnitAddTorus (Fin d) → ℝ, Continuous f →
      mixedBesovENorm φ r p q f ≠ ⊤ →
      ∀ x : UnitAddTorus (Fin d), |f x| ≤ C * (mixedBesovENorm φ r p q f).toReal := by
  set α : ℝ := if p = ⊤ then 0 else 1 / p.toReal; set ρ : ℝ := (2 : ℝ) ^ (-(r - α))
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (by linarith : -(r - α) < 0)).trans_eq (Real.rpow_zero 2)
  have hgeom := hasSum_pi_geometric (d := d) hρ0.le hρ1
  set C : ℝ := (45 : ℝ) ^ d * (1 - ρ)⁻¹ ^ d
  refine ⟨C, mul_pos (by positivity) (pow_pos (inv_pos.2 (by linarith)) d),
    fun f hf hfin x ↦ ?_⟩
  set B : ℝ := (mixedBesovENorm φ r p q f).toReal
  have hblock (j : Fin d → ℕ) (y : UnitAddTorus (Fin d)) :
      ‖mixedDyadicBlock φ j (fun z ↦ (f z : ℂ)) y‖ ≤
        (45 : ℝ) ^ d * (∏ i : Fin d, ρ ^ (j i)) * B := by
    have hterm_le := mixedBesovBlockTerm_le_mixedBesovENorm φ r p hq f j
    have hterm_toReal : (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * r) *
        (eLpNorm (mixedDyadicBlock φ j (fun z ↦ (f z : ℂ))) p volume).toReal ≤ B := by
      have h := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hterm_le) hfin).2 hterm_le
      rwa [mixedBesovBlockTerm_def, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)] at h
    have heLp_le : (eLpNorm (mixedDyadicBlock φ j (fun z ↦ (f z : ℂ))) p volume).toReal ≤
        (2 : ℝ) ^ (-((∑ i : Fin d, (j i : ℝ)) * r)) * B := by
      rw [Real.rpow_neg zero_le_two]
      exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos two_pos _)).2 hterm_toReal
    have hprod_eq : ∏ i : Fin d, ρ ^ (j i) = (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * α) *
        (2 : ℝ) ^ (-((∑ i : Fin d, (j i : ℝ)) * r)) := by
      rw [← Real.rpow_add two_pos]
      have h1 (i : Fin d) : ρ ^ (j i) = (2 : ℝ) ^ ((j i : ℝ) * -(r - α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
      simp_rw [h1]; rw [← Real.rpow_sum_of_pos two_pos, ← Finset.sum_mul]; congr 1; ring
    refine (norm_mixedDyadicBlock_le_eLpNorm hp φ j (fun z ↦ (f z : ℂ)) y).trans ?_
    refine (mul_le_mul_of_nonneg_left heLp_le (by positivity)).trans_eq ?_
    rw [hprod_eq]; ring
  set M : (Fin d → ℕ) → ℝ := fun j ↦ (45 : ℝ) ^ d * (∏ i : Fin d, ρ ^ (j i)) * B
  have hM_hasSum : HasSum M (C * B) := by
    simpa [M, C, mul_assoc] using (hgeom.mul_left ((45 : ℝ) ^ d)).mul_right B
  have hsum_fx := hasSum_mixedDyadicBlock_of_summable_sup hφ
    (show Continuous fun z : UnitAddTorus (Fin d) ↦ (f z : ℂ) by fun_prop) hM_hasSum.summable
    hblock x
  have hnorm_summable :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hblock j x) hM_hasSum.summable
  have habs : |f x| = ‖(f x : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, ← hsum_fx.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_summable).trans
    ((hnorm_summable.tsum_le_tsum (fun j ↦ hblock j x) hM_hasSum.summable).trans_eq
      hM_hasSum.tsum_eq)

/-! ### 5. Positive and Negative Membership Witnesses -/

/-- **Positive witness (constants)**: every constant function on `UnitAddTorus (Fin d)` belongs
to `S^r_{p,q} B(𝕋^d)` for every `r : ℝ`, `p : ℝ≥0∞`, and `0 < q ≤ ∞`. -/
theorem memMixedBesov_const {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (r : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) (c : ℝ) :
    MemMixedBesov φ r p q (fun _ : UnitAddTorus (Fin d) ↦ c) := by
  refine ⟨integrable_const c, ?_⟩
  have hblock_zero (j : Fin d → ℕ) (hj : j ≠ 0) :
      mixedBesovBlockTerm φ r p (fun _ : UnitAddTorus (Fin d) ↦ c) j = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ 0 := by by_contra h; push Not at h; exact hj (funext h)
    have hzero_f : mixedDyadicBlock φ j (fun _ : UnitAddTorus (Fin d) ↦ (c : ℂ)) = 0 := by
      ext x; rw [mixedDyadicBlock_apply, Pi.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 0
      · subst hk
        have hφ0 := hφ.eq_zero_of_abs_lt (n := j i) (by omega)
          (by rw [abs_zero]; exact zpow_pos two_pos _)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hφ0]), mul_zero, zero_mul]
      · rw [show (fun _ : UnitAddTorus (Fin d) ↦ (c : ℂ)) = (c : ℂ) • mFourier (0 : Fin d → ℤ) from
          funext fun _ ↦ by simp [mFourier_zero], mFourierCoeff_smul,
          TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne hk, smul_zero,
          zero_mul, zero_mul]
    rw [mixedBesovBlockTerm_def, hzero_f, eLpNorm_zero, mul_zero]
  have hterm0_fin : mixedBesovBlockTerm φ r p (fun _ : UnitAddTorus (Fin d) ↦ c) 0 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_mixedDyadicBlock φ 0 _ p).eLpNorm_ne_top
  by_cases hqt : q = ⊤
  · rw [hqt, mixedBesovENorm_top]; refine ne_top_of_le_ne_top hterm0_fin (iSup_le fun j ↦ ?_)
    by_cases hj : j = 0
    · rw [hj]
    · rw [hblock_zero j hj]; exact zero_le
  · rw [mixedBesovENorm_of_ne_top φ r p hqt]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    have htsum : (∑' j : Fin d → ℕ,
        (mixedBesovBlockTerm φ r p (fun _ : UnitAddTorus (Fin d) ↦ c) j) ^ q.toReal) =
        (mixedBesovBlockTerm φ r p (fun _ : UnitAddTorus (Fin d) ↦ c) 0) ^ q.toReal :=
      tsum_eq_single 0 fun j hj ↦ by rw [hblock_zero j hj, ENNReal.zero_rpow_of_pos hq0]
    rw [htsum, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]; exact hterm0_fin

private lemma norm_mixedDyadicBlock_le_of_decay {φ : ℕ → ℝ → ℝ}
    (hφ : IsDyadicUnityDecomp φ) {M₀ : ℝ} (hM₀ : ∀ n x, |φ n x| ≤ M₀) (hM₀_pos : 0 < M₀)
    {N : ℕ} {B : ℝ} (hB0 : 0 ≤ B) {f : UnitAddTorus (Fin d) → ℂ}
    (hdecay : ∀ k : Fin d → ℤ, (1 + ‖k‖) ^ (d * N) * ‖mFourierCoeff f k‖ ≤ B)
    (j : Fin d → ℕ) (x : UnitAddTorus (Fin d)) :
    ‖mixedDyadicBlock φ j f x‖ ≤ (5 ^ d * M₀ ^ d * B * (2 : ℝ) ^ (d * N)) *
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N - 1 : ℝ)) := by
  set K := d * N; rw [mixedDyadicBlock_apply]
  have hterm (k : Fin d → ℤ) :
      ‖mFourierCoeff f k * (∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)) * mFourier k x‖ ≤
        M₀ ^ d * B * (2 : ℝ) ^ K * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N : ℝ)) := by
    by_cases hprod : ∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ) = 0
    · rw [hprod, mul_zero, zero_mul, norm_zero]; positivity
    · have hne (i : Fin d) : φ (j i) (k i : ℝ) ≠ 0 := fun hi ↦
        hprod (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]))
      have h2j_le (i : Fin d) : (2 : ℝ) ^ (j i) ≤ 2 * (1 + ‖k‖) := by
        rcases Nat.eq_zero_or_pos (j i) with hji | hji
        · rw [hji, pow_zero]; linarith [norm_nonneg k]
        · have hlo := (hφ.mem_tsupport_bounds (subset_tsupport (φ (j i)) (hne i))).1
          rw [ite_eq_right hji.ne'] at hlo
          have hki : |(k i : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k i
          rw [show (2 : ℝ) ^ (j i) = 2 * (2 : ℝ) ^ ((j i : ℤ) - 1) by
            rw [← zpow_natCast, zpow_sub_one₀ two_ne_zero]; ring]; linarith
      have hsum_pow : ((2 : ℝ) ^ (∑ i : Fin d, j i)) ^ N ≤ (2 : ℝ) ^ K * (1 + ‖k‖) ^ K := by
        have h1 : (2 : ℝ) ^ (∑ i : Fin d, j i) ≤ (2 * (1 + ‖k‖)) ^ d := by
          rw [← Finset.prod_pow_eq_pow_sum]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun i _ ↦ h2j_le i).trans_eq (by simp)
        exact (pow_le_pow_left₀ (by positivity) h1 N).trans_eq (by rw [← pow_mul, mul_pow])
      have hfc_le : ‖mFourierCoeff f k‖ ≤
          B * (2 : ℝ) ^ K * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N : ℝ)) := by
        have hpos_k : (0 : ℝ) < (1 + ‖k‖) ^ K := by positivity
        have hpos_2 : (0 : ℝ) < ((2 : ℝ) ^ (∑ i : Fin d, j i)) ^ N := by positivity
        have h1 : ‖mFourierCoeff f k‖ ≤ B / (1 + ‖k‖) ^ K :=
          (le_div_iff₀ hpos_k).2 (by rw [mul_comm]; exact hdecay k)
        have h2 : (1 : ℝ) / (1 + ‖k‖) ^ K ≤
            (2 : ℝ) ^ K / ((2 : ℝ) ^ (∑ i : Fin d, j i)) ^ N := by
          rw [div_le_div_iff₀ hpos_k hpos_2, one_mul]; exact hsum_pow
        rw [show (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N : ℝ)) =
            (((2 : ℝ) ^ (∑ i : Fin d, j i)) ^ N)⁻¹ by
          rw [show -(∑ i : Fin d, (j i : ℝ)) * (N : ℝ) =
                -((∑ i : Fin d, j i : ℕ) * N : ℕ) by push_cast; ring,
            Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_mul]]
        exact ((h1.trans_eq (mul_one_div B _).symm).trans
          (mul_le_mul_of_nonneg_left h2 hB0)).trans_eq (by ring)
      have hprod_le : ‖∏ i : Fin d, (φ (j i) (k i : ℝ) : ℂ)‖ ≤ M₀ ^ d := by
        rw [norm_prod]
        refine (Finset.prod_le_prod₀ (g := fun _ : Fin d ↦ M₀)
          (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_).trans_eq (by simp)
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hM₀ _ _
      rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one]
      exact (mul_le_mul hfc_le hprod_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hcard : ((mixedFreqBox j).card : ℝ) ≤ 5 ^ d * (2 : ℝ) ^ (∑ i : Fin d, (j i : ℝ)) := by
    rw [mixedFreqBox_def, Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (g := fun i : Fin d ↦ 5 * (2 : ℝ) ^ (j i))
      (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_).trans_eq ?_
    · rw [Int.card_Icc, show (2 ^ (j i + 1) : ℤ) + 1 - -(2 ^ (j i + 1) : ℤ) =
        ((4 * 2 ^ (j i) + 1 : ℕ) : ℤ) by push_cast; rw [pow_succ]; ring, Int.toNat_natCast]
      push_cast; linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := j i)]
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast (2 : ℝ), Nat.cast_sum]
  set U := M₀ ^ d * B * (2 : ℝ) ^ K * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N : ℝ))
  refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))).trans ?_
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  dsimp only [U]
  rw [← show (2 : ℝ) ^ (∑ i : Fin d, (j i : ℝ)) *
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N : ℝ)) =
      (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N - 1 : ℝ)) by
    rw [← Real.rpow_add two_pos]; congr 1; ring]; ring

/-- **Positive witness (smooth functions)**: every smooth periodic function on
`UnitAddTorus (Fin d)` belongs to `S^r_{p,q} B(𝕋^d)` for all `r : ℝ`, `p : ℝ≥0∞`, and `0 < q`. -/
theorem memMixedBesov_of_smooth {φ : ℕ → ℝ → ℝ} (hφ : IsDyadicUnityDecomp φ)
    (r : ℝ) (p : ℝ≥0∞) {q : ℝ≥0∞} (hq : 0 < q) {f : UnitAddTorus (Fin d) → ℝ}
    (hf : (fun x ↦ (f x : ℂ)) ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin d)) :
    MemMixedBesov φ r p q f := by
  have hf_cont : Continuous f := by
    rw [show f = fun x ↦ ((f x : ℂ)).re from funext fun _ ↦ rfl]
    exact Complex.continuous_re.comp (TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf)
  refine ⟨cont_int hf_cont, ?_⟩
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := hφ.exists_abs_le
  set N : ℕ := Nat.ceil (max r 0) + 2; set K : ℕ := d * N
  obtain ⟨B, hB⟩ := TauCeti.UnitAddTorus.exists_derivBound hf K
  have hB0 : 0 ≤ B := hB.nonneg
  have hdecay (k : Fin d → ℤ) :
      (1 + ‖k‖) ^ (d * N) * ‖mFourierCoeff (fun x ↦ (f x : ℂ)) k‖ ≤ 2 ^ (K + 1) * B :=
    TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hf).of_le (mod_cast le_top)) hB k
  set C₁ : ℝ := 5 ^ d * M₀ ^ d * (2 ^ (K + 1) * B) * (2 : ℝ) ^ K
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) univ = 1 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, measure_univ]
  have hblock_le (j : Fin d → ℕ) : mixedBesovBlockTerm φ r p f j ≤
      ENNReal.ofReal (C₁ * ∏ i : Fin d, ((2 : ℝ)⁻¹) ^ (j i)) := by
    have heLp : eLpNorm (mixedDyadicBlock φ j (fun z ↦ (f z : ℂ))) p volume ≤
        ENNReal.ofReal (C₁ * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N - 1 : ℝ))) := by
      simpa [hvol] using eLpNorm_le_of_ae_bound (μ := volume) (p := p)
        (continuous_mixedDyadicBlock φ j _).aestronglyMeasurable
        (Eventually.of_forall fun x ↦
          norm_mixedDyadicBlock_le_of_decay hφ hM₀ hM₀_pos (by positivity) hdecay j x)
    rw [mixedBesovBlockTerm_def]; refine (mul_le_mul_right heLp _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]; refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : (∑ i : Fin d, (j i : ℝ)) * r +
        -(∑ i : Fin d, (j i : ℝ)) * (N - 1 : ℝ) ≤ -(∑ i : Fin d, (j i : ℝ)) := by
      have hrN : r ≤ (N : ℝ) - 2 := by
        have h3 : (N : ℝ) = (Nat.ceil (max r 0) : ℝ) + 2 := by simp [N]
        linarith [le_max_left r 0, (Nat.le_ceil (max r 0) : max r 0 ≤ Nat.ceil (max r 0))]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin d) _ ↦
        (Nat.cast_nonneg (j i) : (0 : ℝ) ≤ j i)]
    have hprod_inv : ∏ i : Fin d, ((2 : ℝ)⁻¹) ^ (j i) =
        (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ))) := by
      simp_rw [show ∀ i : Fin d, ((2 : ℝ)⁻¹) ^ (j i) = (2 : ℝ) ^ (-(j i : ℝ)) from
        fun i ↦ by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]]
      rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
    rw [show (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * r) *
        (C₁ * (2 : ℝ) ^ (-(∑ i : Fin d, (j i : ℝ)) * (N - 1 : ℝ))) =
        C₁ * (2 : ℝ) ^ ((∑ i : Fin d, (j i : ℝ)) * r +
          -(∑ i : Fin d, (j i : ℝ)) * (N - 1 : ℝ)) by rw [Real.rpow_add two_pos]; ring, hprod_inv]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le) hC₁0
  by_cases hqt : q = ⊤
  · rw [hqt, mixedBesovENorm_top]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C₁)) (iSup_le fun j ↦ ?_)
    refine (hblock_le j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle1 : ∏ i : Fin d, ((2 : ℝ)⁻¹) ^ (j i) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun _ _ ↦ pow_le_one₀ (by positivity) (by norm_num)).trans_eq (by simp)
    nlinarith
  · rw [mixedBesovENorm_of_ne_top φ r p hqt]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
    set ρ : ℝ := ((2 : ℝ)⁻¹) ^ q.toReal
    have hgeom := hasSum_pi_geometric (d := d) (by positivity : 0 ≤ ρ)
      (Real.rpow_lt_one (by positivity) (by norm_num) hq0)
    have htsum_ne : (∑' j : Fin d → ℕ, (mixedBesovBlockTerm φ r p f j) ^ q.toReal) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (ENNReal.ofReal_ne_top (r := C₁ ^ q.toReal * (1 - ρ)⁻¹ ^ d)) ?_
      have hterm_q (j : Fin d → ℕ) : (mixedBesovBlockTerm φ r p f j) ^ q.toReal ≤
          ENNReal.ofReal (C₁ ^ q.toReal * ∏ i : Fin d, ρ ^ (j i)) := by
        refine (ENNReal.rpow_le_rpow (hblock_le j) hq0.le).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg hC₁0 (Finset.prod_nonneg fun _ _ ↦ by positivity)) hq0.le]; congr 1
        rw [Real.mul_rpow hC₁0 (Finset.prod_nonneg fun _ _ ↦ by positivity),
          prod_rpow_nonneg Finset.univ _ (fun _ _ ↦ by positivity)]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
            Real.rpow_mul (by positivity), Real.rpow_natCast]
      have hsum_r := hgeom.mul_left (C₁ ^ q.toReal)
      refine (tsum_le_tsum hterm_q).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
        hsum_r.summable, hsum_r.tsum_eq]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) htsum_ne

/-- Lacunary cosine series `∑_{m=0}^∞ 2^{-(m+1)} cos(2π · 2^{m+1} x)` on `UnitAddTorus (Fin 1)`,
giving a continuous function outside `S^2_{2,2} B(𝕋)` and `H^2_mix(𝕋)`. -/
def lacunaryCosine (x : UnitAddTorus (Fin 1)) : ℝ :=
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * (AddCircle.fourier ((2 ^ (m + 1) : ℕ) : ℤ) (x 0)).re

/-- Definitional unfolding of `UnitAddTorus.lacunaryCosine`. -/
theorem lacunaryCosine_def (x : UnitAddTorus (Fin 1)) : lacunaryCosine x =
    ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * (AddCircle.fourier ((2 ^ (m + 1) : ℕ) : ℤ) (x 0)).re := by
      rfl

private lemma summable_two_zpow_neg_succ : Summable (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) := by
  have h : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m + 1 : ℤ))) =
      fun m ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ m := funext fun m ↦ by
    rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_succ',
      mul_inv, inv_pow]
  rw [h]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- `lacunaryCosine` is continuous on `UnitAddTorus (Fin 1)`. -/
@[fun_prop]
theorem continuous_lacunaryCosine : Continuous lacunaryCosine := by
  refine continuous_tsum (fun m ↦ by fun_prop) summable_two_zpow_neg_succ fun m x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos two_pos _)]
  have hre : |(AddCircle.fourier ((2 ^ (m + 1) : ℕ) : ℤ) (x 0)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [AddCircle.fourier_apply, Circle.norm_coe])
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(m + 1 : ℤ))]

/-- `lacunaryCosine` is integrable on `UnitAddTorus (Fin 1)`. -/
theorem integrable_lacunaryCosine : Integrable lacunaryCosine volume :=
  cont_int continuous_lacunaryCosine

/-- Exact Fourier coefficient of `lacunaryCosine` at frequency `2^(m + 1)`. -/
theorem mFourierCoeff_lacunaryCosine_pow_two (m : ℕ) :
    mFourierCoeff (fun x : UnitAddTorus (Fin 1) ↦ (lacunaryCosine x : ℂ))
      (fun _ ↦ ((2 ^ (m + 1) : ℕ) : ℤ)) = ((2 : ℝ) ^ (-(m + 2 : ℤ)) : ℂ) := by
  let term : ℕ → C(UnitAddTorus (Fin 1), ℂ) := fun n ↦ ⟨fun x ↦ (((2 : ℝ) ^ (-(n + 1 : ℤ)) *
    (AddCircle.fourier ((2 ^ (n + 1) : ℕ) : ℤ) (x 0)).re : ℝ) : ℂ), by fun_prop⟩
  have hpt (n : ℕ) (x : UnitAddTorus (Fin 1)) :
      |(2 : ℝ) ^ (-(n + 1 : ℤ)) * (AddCircle.fourier ((2 ^ (n + 1) : ℕ) : ℤ) (x 0)).re| ≤
        (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    rw [abs_mul, abs_of_pos (zpow_pos two_pos _)]
    have hre := (Complex.abs_re_le_norm (AddCircle.fourier ((2 ^ (n + 1) : ℕ) : ℤ) (x 0))).trans_eq
      (by rw [AddCircle.fourier_apply, Circle.norm_coe])
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n + 1 : ℤ))]
  have hsum_term : Summable term := Summable.of_norm_bounded summable_two_zpow_neg_succ fun n ↦
    (ContinuousMap.norm_le _ (zpow_pos two_pos _).le).2 fun x ↦ by
      simpa [term, Complex.norm_real, Real.norm_eq_abs] using hpt n x
  have hval : (⟨fun x ↦ (lacunaryCosine x : ℂ), by fun_prop⟩ : C(UnitAddTorus (Fin 1), ℂ)) =
      ∑' n, term n := by
    ext x
    have hre_has : HasSum (fun n : ℕ ↦ (2 : ℝ) ^ (-(n + 1 : ℤ)) *
        (AddCircle.fourier ((2 ^ (n + 1) : ℕ) : ℤ) (x 0)).re) (lacunaryCosine x) :=
      (Summable.of_norm_bounded summable_two_zpow_neg_succ fun n ↦ hpt n x).hasSum
    exact (Complex.ofRealCLM.hasSum hre_has).unique
      ((ContinuousMap.evalCLM ℂ x).hasSum hsum_term.hasSum)
  let k : Fin 1 → ℤ := fun _ ↦ ((2 ^ (m + 1) : ℕ) : ℤ)
  have hL : HasSum (fun n ↦ mFourierCoeff (term n) k)
      (mFourierCoeff (fun x : UnitAddTorus (Fin 1) ↦ (lacunaryCosine x : ℂ)) k) := by
    have h := (mFourierCoeffCLM k).hasSum hsum_term.hasSum; rwa [← hval] at h
  have hterm_fc (n : ℕ) :
      mFourierCoeff (term n) k = if n = m then ((2 : ℝ) ^ (-(m + 2 : ℤ)) : ℂ) else 0 := by
    have hfun : (term n : UnitAddTorus (Fin 1) → ℂ) = ((2 : ℝ) ^ (-(n + 1 : ℤ)) / 2 : ℂ) •
        (⇑(mFourier (fun _ : Fin 1 ↦ ((2 ^ (n + 1) : ℕ) : ℤ))) +
          ⇑(mFourier (fun _ : Fin 1 ↦ -((2 ^ (n + 1) : ℕ) : ℤ)))) := by
      ext x
      simp only [term, ContinuousMap.coe_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        mFourier, Fin.prod_univ_one, AddCircle.fourier_neg, Complex.ofReal_mul]
      rw [show ∀ z : ℂ, (z.re : ℂ) = (z + conj z) / 2 from fun z ↦ by
        rw [Complex.add_conj]; push_cast; ring]; push_cast; ring
    rw [hfun, mFourierCoeff_smul,
      mFourierCoeff_add (cont_int (mFourier _).continuous) (cont_int (mFourier _).continuous),
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    have hneg_ne : k ≠ (fun _ : Fin 1 ↦ -((2 ^ (n + 1) : ℕ) : ℤ)) := fun heq ↦ by
      have h0 := congr_fun heq 0; dsimp only [k] at h0
      linarith [Nat.cast_pos (α := ℤ).mpr (show 0 < 2 ^ (n + 1) by positivity),
        Nat.cast_pos (α := ℤ).mpr (show 0 < 2 ^ (m + 1) by positivity)]
    rw [Pi.single_eq_of_ne hneg_ne, add_zero]
    by_cases hnm : n = m
    · subst hnm; rw [Pi.single_eq_same, ite_eq_left rfl, smul_eq_mul, mul_one]
      have hpow : ((2 : ℝ) ^ (-(n + 1 : ℤ))) / 2 = (2 : ℝ) ^ (-(n + 2 : ℤ)) := by
        rw [show -(n + 2 : ℤ) = -(n + 1 : ℤ) - 1 by omega, zpow_sub_one₀ two_ne_zero,
          div_eq_mul_inv]
      exact_mod_cast hpow
    · have hpos_ne : k ≠ (fun _ : Fin 1 ↦ ((2 ^ (n + 1) : ℕ) : ℤ)) := fun heq ↦ by
        have hinj := (Nat.pow_right_injective (by norm_num : 2 ≤ 2))
          (Int.ofNat.inj (congr_fun heq 0))
        omega
      rw [Pi.single_eq_of_ne hpos_ne, ite_eq_right hnm, smul_zero]
  simp_rw [hterm_fc] at hL; exact hL.unique (hasSum_ite_eq m ((2 : ℝ) ^ (-(m + 2 : ℤ)) : ℂ))

/-- **Negative witness**: `lacunaryCosine` is a continuous function on `UnitAddTorus (Fin 1)` that
does not belong to `S^2_{2,2} B(𝕋)` (with respect to `canonicalDyadicUnityDecomp`). -/
theorem not_memMixedBesov_lacunaryCosine :
    ¬ MemMixedBesov canonicalDyadicUnityDecomp 2 2 2 lacunaryCosine := by
  intro ⟨_, hfin⟩
  rw [mixedBesovENorm_of_ne_top _ _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)] at hfin
  set termSq : (Fin 1 → ℕ) → ℝ≥0∞ := fun j ↦
    (mixedBesovBlockTerm canonicalDyadicUnityDecomp 2 2 lacunaryCosine j) ^ (2 : ℝ)
  have hterm_ge (m : ℕ) : (1 : ℝ≥0∞) ≤ termSq (fun _ : Fin 1 ↦ m + 1) := by
    dsimp only [termSq]
    rw [mixedBesovBlockTerm_def, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      eLpNorm_two_mixedDyadicBlock_sq isDyadicUnityDecomp_canonical]
    have hk_le := le_tsum (f := fun k : Fin 1 → ℤ ↦ ENNReal.ofReal
        (‖mFourierCoeff (fun x ↦ (lacunaryCosine x : ℂ)) k‖ ^ 2 *
          ∏ i : Fin 1, (canonicalDyadicUnityDecomp (m + 1) (k i : ℝ)) ^ 2))
      (fun _ : Fin 1 ↦ ((2 ^ (m + 1) : ℕ) : ℤ))
    refine le_trans ?_ (mul_le_mul_right hk_le _)
    have hcoeff : ‖mFourierCoeff (fun x ↦ (lacunaryCosine x : ℂ))
        (fun _ ↦ ((2 ^ (m + 1) : ℕ) : ℤ))‖ = (2 : ℝ) ^ (-(m + 2 : ℤ)) := by
      rw [mFourierCoeff_lacunaryCosine_pow_two, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg zero_le_two]
    have hφ1 : canonicalDyadicUnityDecomp (m + 1) ((((2 ^ (m + 1) : ℕ) : ℤ) : ℝ)) = 1 := by
      push_cast; exact canonicalDyadicUnityDecomp_pow_two m
    simp only [hcoeff, Fin.prod_univ_one, hφ1, one_pow, mul_one]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg zero_le_two _) _),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_; simp only [Fin.sum_univ_one]
    rw [← Real.rpow_mul zero_le_two, ← Real.rpow_intCast, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    exact Real.one_le_rpow one_le_two (by push_cast; linarith)
  have htsum_top : ∑' j : Fin 1 → ℕ, termSq j = ⊤ := by
    rw [eq_top_iff]
    have hinj : Function.Injective (fun m : ℕ ↦ (fun _ : Fin 1 ↦ m + 1)) :=
      fun m₁ m₂ h ↦ by have h0 : m₁ + 1 = m₂ + 1 := congr_fun h 0; omega
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le
      ((tsum_le_tsum hterm_ge).trans (tsum_comp_le_tsum_of_injective hinj termSq))
  rw [ENNReal.toReal_ofNat, htsum_top, ENNReal.top_rpow_of_pos (by norm_num)] at hfin
  exact hfin rfl

end MixedBesovSpace

end UnitAddTorus
