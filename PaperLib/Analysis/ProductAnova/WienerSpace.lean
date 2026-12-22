module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Hilbert-Basis Wiener Algebras on Finite-Measure Spaces

Develops general Hilbert-basis Wiener spaces $\mathcal{A}(b) \subseteq L^2(\mu)$ of functions
with $\ell^1$-summable basis expansions, uniform boundedness and continuous-representative
embeddings under uniformly bounded continuous bases, full $L^1(\mu)$ characterization when the
basis span is uniformly dense in $C(\alpha, \mathbb{C})$, and a sharpness counterexample on the
unit circle showing that omitting continuity of the basis functions permits uniformly bounded
Hilbert-basis elements in the Wiener space without continuous representatives.

## Main declarations

* Hilbert-basis Wiener space (`MeasureTheory`): `basisCoeff`, `partialSumLp`, `modeSpanLp`,
  `wienerSubmodule`, `wienerNorm`, and their algebraic, isometric, and convergence APIs.
* Continuous representatives (`MeasureTheory`): `wienerBcfRep`, `toLp_wienerBcfRep`,
  `wienerBcfRep_ae_eq`, `norm_wienerBcfRep_le`, `norm_wienerBcfRep_apply_le`,
  `exists_continuous_ae_eq_of_mem_wienerSubmodule`, `wienerContinuousRep`,
  `toLp_wienerContinuousRep`, `wienerContinuousRep_ae_eq`, `norm_wienerContinuousRep_le`,
  `eq_wienerContinuousRep_of_toLp_eq`, `eq_wienerContinuousRep_of_ae_eq`.
* Full $L^1$ characterization (`MeasureTheory`): `wienerFunPred`, `wienerFunPred_iff`,
  `exists_continuous_ae_eq_of_wienerFunPred`, `memLp_two_of_wienerFunPred`,
  `wienerFunPred_iff_memLp_mem_wienerSubmodule`.
* Sharpness counterexample (`AddCircle`): `unitSignStep`, `unitSignMulEquiv`,
  `flippedFourierBasis`, `exists_bounded_ae_eq_flippedFourierBasis`,
  `flippedFourierBasis_zero_mem_wienerSubmodule`,
  `not_exists_continuous_ae_eq_flippedFourierBasis_zero`,
  `not_exists_continuousMap_toLp_eq_flippedFourierBasis_zero`.

## References

* Daniel Potts, Pascal Schröter, *ANOVA approximation with mixed tensor product basis on
  scattered points*, arXiv:2306.09174 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Hilbert-Basis Wiener Space on `L²(μ)` -/

namespace MeasureTheory

section HilbertWiener

variable {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))

/-- The `k`-th expansion coefficient of `f ∈ L²(μ)` with respect to the Hilbert basis `b`. -/
def basisCoeff (f : Lp ℂ 2 μ) (k : κ) : ℂ :=
  b.repr f k

theorem basisCoeff_def : basisCoeff b = fun f k ↦ b.repr f k := by ext f k; rw [basisCoeff]

@[simp, grind =]
theorem basisCoeff_apply (f : Lp ℂ 2 μ) (k : κ) : basisCoeff b f k = b.repr f k := by
  rw [basisCoeff]

/-- Each basis coefficient is the `L²(μ)` inner product against the corresponding basis vector. -/
theorem basisCoeff_eq_inner (f : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b f k = ⟪b k, f⟫_ℂ :=
  b.repr_apply_apply f k

/-- Integral formula for the `k`-th basis coefficient in `L²(μ)`. -/
theorem basisCoeff_eq_integral (f : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b f k = ∫ x, star ((b k : α → ℂ) x) * (f : α → ℂ) x ∂μ := by
  rw [basisCoeff_eq_inner, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [mul_comm]

theorem basisCoeff_add (f g : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b (f + g) k = basisCoeff b f k + basisCoeff b g k := by
  simp [map_add]

theorem basisCoeff_smul (c : ℂ) (f : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b (c • f) k = c * basisCoeff b f k := by
  simp [map_smul, smul_eq_mul]

theorem basisCoeff_zero (k : κ) : basisCoeff b 0 k = 0 := by
  simp

theorem basisCoeff_neg (f : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b (-f) k = -basisCoeff b f k := by
  simp

theorem basisCoeff_sub (f g : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b (f - g) k = basisCoeff b f k - basisCoeff b g k := by
  simp [map_sub]

theorem basisCoeff_basis_self (k : κ) : basisCoeff b (b k) k = 1 := by
  classical
  simp [HilbertBasis.repr_self, lp.single_apply]

theorem basisCoeff_basis_of_ne {j k : κ} (hjk : j ≠ k) :
    basisCoeff b (b j) k = 0 := by
  classical
  simp [HilbertBasis.repr_self, lp.single_apply, hjk.symm]

theorem basisCoeff_basis [DecidableEq κ] (j k : κ) :
    basisCoeff b (b j) k = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    exact basisCoeff_basis_self b j
  · exact basisCoeff_basis_of_ne b h

/-- Parseval's identity for the Hilbert-basis coefficients in `L²(μ)`. -/
theorem hasSum_sq_norm_basisCoeff (f : Lp ℂ 2 μ) :
    HasSum (fun k ↦ ‖basisCoeff b f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := lp.hasSum_norm h2 (b.repr f)
  have hnorm : ‖b.repr f‖ = ‖f‖ := b.repr.norm_map f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, hnorm] at hs
  exact hs

/-- The squared norms of the Hilbert-basis coefficients of `f ∈ L²(μ)` are summable. -/
theorem summable_sq_norm_basisCoeff (f : Lp ℂ 2 μ) :
    Summable (fun k ↦ ‖basisCoeff b f k‖ ^ 2) :=
  (hasSum_sq_norm_basisCoeff b f).summable

/-- Parseval's identity in `tsum` form: `∑' k, ‖basisCoeff b f k‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem tsum_sq_norm_basisCoeff (f : Lp ℂ 2 μ) :
    ∑' k, ‖basisCoeff b f k‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_sq_norm_basisCoeff b f).tsum_eq

/-- The unconditional basis expansion `f = ∑' k, basisCoeff b f k • b k` in `L²(μ)`. -/
theorem hasSum_basisCoeff_smul (f : Lp ℂ 2 μ) :
    HasSum (fun k ↦ basisCoeff b f k • b k) f :=
  b.hasSum_repr f

/-- The finite partial sum of `f ∈ L²(μ)` over a finite index set `I : Finset κ`. -/
def partialSumLp (I : Finset κ) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑ k ∈ I, basisCoeff b f k • b k

theorem partialSumLp_def (I : Finset κ) (f : Lp ℂ 2 μ) :
    partialSumLp b I f = ∑ k ∈ I, basisCoeff b f k • b k := by rw [partialSumLp]

@[simp]
theorem partialSumLp_empty (f : Lp ℂ 2 μ) : partialSumLp b ∅ f = 0 := by
  simp [partialSumLp]

theorem partialSumLp_add (I : Finset κ) (f g : Lp ℂ 2 μ) :
    partialSumLp b I (f + g) = partialSumLp b I f + partialSumLp b I g := by
  simp [partialSumLp, add_smul, Finset.sum_add_distrib]

theorem partialSumLp_smul (I : Finset κ) (c : ℂ) (f : Lp ℂ 2 μ) :
    partialSumLp b I (c • f) = c • partialSumLp b I f := by
  simp [partialSumLp, smul_smul, Finset.smul_sum]

@[simp]
theorem partialSumLp_zero (I : Finset κ) : partialSumLp b I 0 = 0 := by
  simp [partialSumLp]

theorem partialSumLp_neg (I : Finset κ) (f : Lp ℂ 2 μ) :
    partialSumLp b I (-f) = -partialSumLp b I f := by
  simpa using partialSumLp_smul b I (-1) f

theorem partialSumLp_sub (I : Finset κ) (f g : Lp ℂ 2 μ) :
    partialSumLp b I (f - g) = partialSumLp b I f - partialSumLp b I g := by
  simp only [sub_eq_add_neg, partialSumLp_add, partialSumLp_neg]

theorem basisCoeff_partialSumLp_of_mem {I : Finset κ} {f : Lp ℂ 2 μ} {k : κ} (hk : k ∈ I) :
    basisCoeff b (partialSumLp b I f) k = basisCoeff b f k := by
  rw [partialSumLp, basisCoeff_eq_inner, inner_sum]
  rw [Finset.sum_eq_single k]
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp
  · intro j _ hjk
    rw [inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
  · intro hk'
    exact absurd hk hk'

theorem basisCoeff_partialSumLp_of_notMem {I : Finset κ} {f : Lp ℂ 2 μ} {k : κ} (hk : k ∉ I) :
    basisCoeff b (partialSumLp b I f) k = 0 := by
  rw [partialSumLp, basisCoeff_eq_inner, inner_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : k ≠ j := fun h ↦ hk (h ▸ hj)
  rw [inner_smul_right, b.orthonormal.2 hjk, mul_zero]

theorem basisCoeff_partialSumLp [DecidableEq κ] (I : Finset κ) (f : Lp ℂ 2 μ) (k : κ) :
    basisCoeff b (partialSumLp b I f) k = if k ∈ I then basisCoeff b f k else 0 := by
  split_ifs with hk
  · exact basisCoeff_partialSumLp_of_mem b hk
  · exact basisCoeff_partialSumLp_of_notMem b hk

/-- Exact squared `L²(μ)` norm of the partial sum `partialSumLp b I f`. -/
theorem norm_partialSumLp_sq_eq (I : Finset κ) (f : Lp ℂ 2 μ) :
    ‖partialSumLp b I f‖ ^ 2 = ∑ k ∈ I, ‖basisCoeff b f k‖ ^ 2 := by
  rw [partialSumLp_def]
  have h := b.orthonormal.orthogonalFamily.norm_sum (fun k ↦ basisCoeff b f k) I
  simpa [LinearIsometry.toSpanSingleton_apply] using h

/-- Orthogonal projection contractivity: `‖partialSumLp b I f‖ ≤ ‖f‖`. -/
theorem norm_partialSumLp_le (I : Finset κ) (f : Lp ℂ 2 μ) :
    ‖partialSumLp b I f‖ ≤ ‖f‖ := by
  have hsq : ‖partialSumLp b I f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_partialSumLp_sq_eq, ← (hasSum_sq_norm_basisCoeff b f).tsum_eq]
    exact (summable_sq_norm_basisCoeff b f).sum_le_tsum I (fun _ _ ↦ sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The finite partial sums `partialSumLp b I f` converge unconditionally to `f` in `L²(μ)`. -/
theorem tendsto_partialSumLp (f : Lp ℂ 2 μ) :
    Tendsto (fun I : Finset κ ↦ partialSumLp b I f) atTop (𝓝 f) := by
  have h := hasSum_basisCoeff_smul b f
  rw [HasSum, SummationFilter.unconditional_filter] at h
  simpa only [partialSumLp_def] using h

/-- The `ℂ`-linear span of the basis vectors indexed by `I : Set κ` in `L²(μ)`. -/
def modeSpanLp (I : Set κ) : Submodule ℂ (Lp ℂ 2 μ) :=
  Submodule.span ℂ (b '' I)

theorem modeSpanLp_def (I : Set κ) :
    modeSpanLp b I = Submodule.span ℂ (b '' I) := by rw [modeSpanLp]

/-- Characterization of membership in `modeSpanLp b I` for a finite index set `I : Finset κ`. -/
theorem mem_modeSpanLp_finset_iff (I : Finset κ) (f : Lp ℂ 2 μ) :
    f ∈ modeSpanLp b (I : Set κ) ↔ ∃ c : κ → ℂ, f = ∑ k ∈ I, c k • b k := by
  classical
  constructor
  · intro hf
    rw [modeSpanLp_def] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro - ⟨k, hk, rfl⟩
      refine ⟨fun j ↦ if j = k then 1 else 0, ?_⟩
      simp [Finset.sum_ite_eq', Finset.mem_coe.mp hk]
    · exact ⟨fun _ ↦ 0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨fun k ↦ c₁ k + c₂ k, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a _ _ ⟨c, rfl⟩
      exact ⟨fun k ↦ a * c k, by simp [smul_smul, Finset.smul_sum]⟩
  · rintro ⟨c, rfl⟩
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨k, hk, rfl⟩

/-- The Hilbert-basis Wiener space `wienerSubmodule b ⊆ L²(μ)` consisting of classes whose
basis-coefficient norms are summable. -/
def wienerSubmodule : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {f : Lp ℂ 2 μ | Summable (fun k ↦ ‖b.repr f k‖)}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hf.add hg)
    simpa [map_add] using norm_add_le (b.repr f k) (b.repr g k)
  smul_mem' c {f} hf := by
    simpa [map_smul, norm_smul] using hf.mul_left ‖c‖

theorem wienerSubmodule_def :
    (wienerSubmodule b : Set (Lp ℂ 2 μ)) = {f : Lp ℂ 2 μ | Summable (fun k ↦ ‖b.repr f k‖)} := by
  unfold wienerSubmodule
  rfl

theorem mem_wienerSubmodule_iff (f : Lp ℂ 2 μ) :
    f ∈ wienerSubmodule b ↔ Summable (fun k ↦ ‖b.repr f k‖) :=
  Iff.rfl

theorem mem_wienerSubmodule_iff_basisCoeff (f : Lp ℂ 2 μ) :
    f ∈ wienerSubmodule b ↔ Summable (fun k ↦ ‖basisCoeff b f k‖) :=
  Iff.rfl

/-- Every basis vector belongs to the Wiener submodule. -/
theorem basis_mem_wienerSubmodule (k : κ) : b k ∈ wienerSubmodule b := by
  classical
  rw [mem_wienerSubmodule_iff]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  have hjk : j ≠ k := by simpa using hj
  rw [← basisCoeff_apply, basisCoeff_basis_of_ne b hjk.symm, norm_zero]

/-- Every finite mode span is contained in the Wiener submodule. -/
theorem modeSpanLp_le_wienerSubmodule (I : Finset κ) :
    modeSpanLp b (I : Set κ) ≤ wienerSubmodule b := by
  rw [modeSpanLp_def, Submodule.span_le]
  rintro - ⟨k, -, rfl⟩
  exact basis_mem_wienerSubmodule b k

/-- Every finite partial sum belongs to `wienerSubmodule b`. -/
theorem partialSumLp_mem_wienerSubmodule (I : Finset κ) (f : Lp ℂ 2 μ) :
    partialSumLp b I f ∈ wienerSubmodule b := by
  apply modeSpanLp_le_wienerSubmodule b I
  exact (mem_modeSpanLp_finset_iff b I _).mpr ⟨_, partialSumLp_def b I f⟩

/-- The Wiener `ℓ¹` norm `∑' k, ‖b.repr f k‖` on `L²(μ)` (meaningful when `f ∈ wienerSubmodule b`).
-/
def wienerNorm (f : Lp ℂ 2 μ) : ℝ :=
  ∑' k : κ, ‖b.repr f k‖

theorem wienerNorm_def (f : Lp ℂ 2 μ) :
    wienerNorm b f = ∑' k : κ, ‖b.repr f k‖ := by rw [wienerNorm]

theorem wienerNorm_nonneg (f : Lp ℂ 2 μ) : 0 ≤ wienerNorm b f := by
  rw [wienerNorm_def]
  exact tsum_nonneg fun _ ↦ norm_nonneg _

@[simp]
theorem wienerNorm_zero : wienerNorm b 0 = 0 := by
  simp [wienerNorm_def]

/-- On `wienerSubmodule b`, `wienerNorm b f = 0` characterizes `f = 0`. -/
theorem wienerNorm_eq_zero_iff {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    wienerNorm b f = 0 ↔ f = 0 := by
  rw [wienerNorm_def]
  constructor
  · intro h
    apply b.repr.injective
    ext k
    have hle : ‖b.repr f k‖ ≤ ∑' j : κ, ‖b.repr f j‖ :=
      ((mem_wienerSubmodule_iff b f).mp hf).le_tsum k fun _ _ ↦ norm_nonneg _
    have hk0 : ‖b.repr f k‖ = 0 := le_antisymm (h ▸ hle) (norm_nonneg _)
    simpa [norm_eq_zero] using hk0
  · rintro rfl
    simp

theorem wienerNorm_neg (f : Lp ℂ 2 μ) : wienerNorm b (-f) = wienerNorm b f := by
  simp [wienerNorm_def]

/-- Triangle inequality for `wienerNorm` on `wienerSubmodule b`. -/
theorem wienerNorm_add_le {f g : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b)
    (hg : g ∈ wienerSubmodule b) :
    wienerNorm b (f + g) ≤ wienerNorm b f + wienerNorm b g := by
  rw [wienerNorm_def, wienerNorm_def, wienerNorm_def, ← hf.tsum_add hg]
  exact ((wienerSubmodule b).add_mem hf hg).tsum_le_tsum
    (fun k ↦ by simpa [map_add] using norm_add_le (b.repr f k) (b.repr g k)) (hf.add hg)

theorem wienerNorm_smul (c : ℂ) (f : Lp ℂ 2 μ) :
    wienerNorm b (c • f) = ‖c‖ * wienerNorm b f := by
  simp [wienerNorm_def, map_smul, tsum_mul_left]

/-- Triangle inequality for differences under `wienerNorm` on `wienerSubmodule b`. -/
theorem wienerNorm_sub_le {f g : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b)
    (hg : g ∈ wienerSubmodule b) :
    wienerNorm b (f - g) ≤ wienerNorm b f + wienerNorm b g := by
  simpa only [sub_eq_add_neg, wienerNorm_neg] using
    wienerNorm_add_le b hf ((wienerSubmodule b).neg_mem hg)

@[simp]
theorem wienerNorm_basis (k : κ) : wienerNorm b (b k) = 1 := by
  classical
  rw [wienerNorm_def]
  have hsingle : (fun j : κ ↦ ‖b.repr (b k) j‖) = fun j : κ ↦ if j = k then (1 : ℝ) else 0 := by
    ext j
    rw [← basisCoeff_apply, basisCoeff_basis b k j]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk, Ne.symm hjk]
  rw [hsingle, tsum_ite_eq]

/-- Each basis coefficient is bounded in norm by `wienerNorm b f` for `f ∈ wienerSubmodule b`. -/
theorem norm_basisCoeff_le_wienerNorm {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) (k : κ) :
    ‖basisCoeff b f k‖ ≤ wienerNorm b f := by
  rw [wienerNorm_def, basisCoeff_apply]
  exact hf.le_tsum k fun _ _ ↦ norm_nonneg _

/-- On `wienerSubmodule b`, the `L²(μ)` norm is bounded by the Wiener `ℓ¹` norm. -/
theorem norm_le_wienerNorm {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    ‖f‖ ≤ wienerNorm b f := by
  have hsq : ‖f‖ ^ 2 ≤ wienerNorm b f ^ 2 := by
    rw [← (hasSum_sq_norm_basisCoeff b f).tsum_eq, sq]
    have hle : ∀ k, ‖basisCoeff b f k‖ ^ 2 ≤ wienerNorm b f * ‖b.repr f k‖ := fun k ↦ by
      rw [sq, basisCoeff_apply]
      exact mul_le_mul_of_nonneg_right
        (by simpa [basisCoeff_apply] using norm_basisCoeff_le_wienerNorm b hf k) (norm_nonneg _)
    have hsum : Summable (fun k ↦ wienerNorm b f * ‖b.repr f k‖) := hf.mul_left _
    refine ((summable_sq_norm_basisCoeff b f).tsum_le_tsum hle hsum).trans_eq ?_
    rw [tsum_mul_left, wienerNorm_def]
  exact (sq_le_sq₀ (norm_nonneg _) (wienerNorm_nonneg b f)).mp hsq

end HilbertWiener

/-! ### 2. Continuous Representatives under Uniform Boundedness -/

section BoundedContinuousRep

section BcfBasic

variable {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → (α →ᵇ ℂ))

/-- Absolute summability of the basis expansion in `α →ᵇ ℂ` for `f ∈ wienerSubmodule b`. -/
theorem summable_basisCoeff_smul_bcf {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    Summable (fun k ↦ basisCoeff b f k • φ k) := by
  refine .of_norm_bounded ((mem_wienerSubmodule_iff b f).mp hf |>.mul_left M) fun k ↦ ?_
  rw [norm_smul, basisCoeff_apply, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)

/-- The bounded continuous representative `∑' k, basisCoeff b f k • φ k` in `α →ᵇ ℂ`. -/
def wienerBcfRep (f : Lp ℂ 2 μ) : α →ᵇ ℂ :=
  ∑' k, basisCoeff b f k • φ k

theorem wienerBcfRep_def (f : Lp ℂ 2 μ) :
    wienerBcfRep b φ f = ∑' k, basisCoeff b f k • φ k := by
  rw [wienerBcfRep]

@[simp]
theorem wienerBcfRep_basis (k : κ) : wienerBcfRep b φ (b k) = φ k := by
  rw [wienerBcfRep_def, tsum_eq_single k]
  · rw [basisCoeff_basis_self, one_smul]
  · intro j hjk
    rw [basisCoeff_basis_of_ne b hjk.symm]
    exact zero_smul ℂ (φ j)

/-- Sup-norm bound `‖wienerBcfRep b φ f‖ ≤ M * wienerNorm b f` on `wienerSubmodule b`. -/
theorem norm_wienerBcfRep_le {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    ‖wienerBcfRep b φ f‖ ≤ M * wienerNorm b f := by
  rw [wienerBcfRep_def]
  have hle : ∀ k, ‖basisCoeff b f k • φ k‖ ≤ M * ‖b.repr f k‖ := fun k ↦ by
    rw [norm_smul, basisCoeff_apply, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
  have hm : Summable (fun k ↦ M * ‖b.repr f k‖) :=
    ((mem_wienerSubmodule_iff b f).mp hf).mul_left M
  refine (tsum_of_norm_bounded hm.hasSum hle).trans_eq ?_
  rw [tsum_mul_left, wienerNorm_def]

/-- Pointwise bound `‖wienerBcfRep b φ f x‖ ≤ M * wienerNorm b f` on `wienerSubmodule b`. -/
theorem norm_wienerBcfRep_apply_le {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) (x : α) :
    ‖wienerBcfRep b φ f x‖ ≤ M * wienerNorm b f :=
  (BoundedContinuousFunction.norm_coe_le_norm (wienerBcfRep b φ f) x).trans
    (norm_wienerBcfRep_le b φ hM hf)

end BcfBasic

section BcfLp

variable {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  (φ : κ → (α →ᵇ ℂ))

/-- Under a uniformly bounded continuous basis `φ`, `wienerBcfRep b φ f` represents `f` in `L²(μ)`
whenever `f ∈ wienerSubmodule b`. -/
theorem toLp_wienerBcfRep (hφ : ∀ k, b k = BoundedContinuousFunction.toLp 2 μ ℂ (φ k))
    {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M) {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    BoundedContinuousFunction.toLp 2 μ ℂ (wienerBcfRep b φ f) = f := by
  have hs : HasSum (fun k ↦ basisCoeff b f k • φ k) (wienerBcfRep b φ f) :=
    (summable_basisCoeff_smul_bcf b φ hM hf).hasSum
  have hsLp : HasSum (fun k ↦ basisCoeff b f k • b k)
      (BoundedContinuousFunction.toLp 2 μ ℂ (wienerBcfRep b φ f)) := by
    have hmap := (BoundedContinuousFunction.toLp 2 μ ℂ).hasSum hs
    simpa only [map_smul, ← hφ] using hmap
  exact hsLp.unique (hasSum_basisCoeff_smul b f)

/-- Almost-everywhere equality between `wienerBcfRep b φ f` and `f`. -/
theorem wienerBcfRep_ae_eq (hφ : ∀ k, b k = BoundedContinuousFunction.toLp 2 μ ℂ (φ k))
    {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M) {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    (wienerBcfRep b φ f : α → ℂ) =ᵐ[μ] f :=
  (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ (wienerBcfRep b φ f)).symm.trans
    (by rw [toLp_wienerBcfRep b φ hφ hM hf])

/-- Every element of `wienerSubmodule b` admits a continuous representative bounded everywhere by
`M * wienerNorm b f` when the basis vectors are uniformly bounded continuous functions. -/
theorem exists_continuous_ae_eq_of_mem_wienerSubmodule
    (hφ : ∀ k, b k = BoundedContinuousFunction.toLp 2 μ ℂ (φ k))
    {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M) {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    ∃ g : α → ℂ, Continuous g ∧ (∀ x, ‖g x‖ ≤ M * wienerNorm b f) ∧ (f : α → ℂ) =ᵐ[μ] g :=
  ⟨wienerBcfRep b φ f, (wienerBcfRep b φ f).continuous,
    norm_wienerBcfRep_apply_le b φ hM hf, (wienerBcfRep_ae_eq b φ hφ hM hf).symm⟩

end BcfLp

end BoundedContinuousRep

section CompactContinuousRep

section CompactRepDef

variable {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ))

/-- The continuous representative `∑' k, basisCoeff b f k • φ k` in `C(α, ℂ)`. -/
def wienerContinuousRep (f : Lp ℂ 2 μ) : C(α, ℂ) :=
  ∑' k, basisCoeff b f k • φ k

theorem wienerContinuousRep_def (f : Lp ℂ 2 μ) :
    wienerContinuousRep b φ f = ∑' k, basisCoeff b f k • φ k := by
  rw [wienerContinuousRep]

@[simp]
theorem wienerContinuousRep_basis (k : κ) : wienerContinuousRep b φ (b k) = φ k := by
  rw [wienerContinuousRep_def, tsum_eq_single k]
  · rw [basisCoeff_basis_self, one_smul]
  · intro j hjk
    rw [basisCoeff_basis_of_ne b hjk.symm]
    exact zero_smul ℂ (φ j)

end CompactRepDef

section CompactRepNorm

variable {α κ : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  {μ : Measure α} (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ))

/-- Absolute summability of the basis expansion in `C(α, ℂ)` on a compact space. -/
theorem summable_basisCoeff_smul_continuousMap {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    Summable (fun k ↦ basisCoeff b f k • φ k) := by
  refine .of_norm_bounded ((mem_wienerSubmodule_iff b f).mp hf |>.mul_left M) fun k ↦ ?_
  rw [norm_smul, basisCoeff_apply, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)

/-- Sup-norm bound `‖wienerContinuousRep b φ f‖ ≤ M * wienerNorm b f` on `wienerSubmodule b`. -/
theorem norm_wienerContinuousRep_le {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    ‖wienerContinuousRep b φ f‖ ≤ M * wienerNorm b f := by
  rw [wienerContinuousRep_def]
  have hle : ∀ k, ‖basisCoeff b f k • φ k‖ ≤ M * ‖b.repr f k‖ := fun k ↦ by
    rw [norm_smul, basisCoeff_apply, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
  have hm : Summable (fun k ↦ M * ‖b.repr f k‖) :=
    ((mem_wienerSubmodule_iff b f).mp hf).mul_left M
  refine (tsum_of_norm_bounded hm.hasSum hle).trans_eq ?_
  rw [tsum_mul_left, wienerNorm_def]

/-- Pointwise bound `‖wienerContinuousRep b φ f x‖ ≤ M * wienerNorm b f` on `wienerSubmodule b`.
-/
theorem norm_wienerContinuousRep_apply_le {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) (x : α) :
    ‖wienerContinuousRep b φ f x‖ ≤ M * wienerNorm b f :=
  (ContinuousMap.norm_coe_le_norm (wienerContinuousRep b φ f) x).trans
    (norm_wienerContinuousRep_le b φ hM hf)

end CompactRepNorm

section CompactRepLp

variable {α κ : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  (φ : κ → C(α, ℂ))

/-- Under a uniformly bounded continuous basis `φ` on a compact space, `wienerContinuousRep b φ f`
represents `f` in `L²(μ)` whenever `f ∈ wienerSubmodule b`. -/
theorem toLp_wienerContinuousRep (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k))
    {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M) {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    ContinuousMap.toLp 2 μ ℂ (wienerContinuousRep b φ f) = f := by
  have hs : HasSum (fun k ↦ basisCoeff b f k • φ k) (wienerContinuousRep b φ f) :=
    (summable_basisCoeff_smul_continuousMap b φ hM hf).hasSum
  have hsLp : HasSum (fun k ↦ basisCoeff b f k • b k)
      (ContinuousMap.toLp 2 μ ℂ (wienerContinuousRep b φ f)) := by
    have hmap := (ContinuousMap.toLp 2 μ ℂ).hasSum hs
    simpa only [map_smul, ← hφ] using hmap
  exact hsLp.unique (hasSum_basisCoeff_smul b f)

/-- Almost-everywhere equality between `wienerContinuousRep b φ f` and `f`. -/
theorem wienerContinuousRep_ae_eq (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k))
    {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M) {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) :
    (wienerContinuousRep b φ f : α → ℂ) =ᵐ[μ] f :=
  (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (wienerContinuousRep b φ f)).symm.trans
    (by rw [toLp_wienerContinuousRep b φ hφ hM hf])

/-- Uniqueness of the continuous representative when `μ` has full topological support. -/
theorem eq_wienerContinuousRep_of_toLp_eq [μ.IsOpenPosMeasure]
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) {g : C(α, ℂ)}
    (hg : ContinuousMap.toLp 2 μ ℂ g = f) :
    g = wienerContinuousRep b φ f :=
  ContinuousMap.toLp_injective μ (hg.trans (toLp_wienerContinuousRep b φ hφ hM hf).symm)

/-- Uniqueness of the continuous representative from a.e. equality under `IsOpenPosMeasure`. -/
theorem eq_wienerContinuousRep_of_ae_eq [μ.IsOpenPosMeasure]
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    {f : Lp ℂ 2 μ} (hf : f ∈ wienerSubmodule b) {g : C(α, ℂ)}
    (hg : (g : α → ℂ) =ᵐ[μ] f) :
    g = wienerContinuousRep b φ f := by
  ext x
  exact congr_fun
    ((g.continuous.ae_eq_iff_eq μ (wienerContinuousRep b φ f).continuous).mp
      (hg.trans (wienerContinuousRep_ae_eq b φ hφ hM hf).symm)) x

end CompactRepLp

end CompactContinuousRep

/-! ### 3. Full `L¹` Wiener Characterization under Uniform Density -/

section L1Characterization

section Predicate

variable {α κ : Type*} [TopologicalSpace α] [MeasurableSpace α]

/-- Function-level `L¹(μ)` Wiener predicate: `f` is integrable and its formal basis
coefficients `∫ x, star (φ k x) * f x ∂μ` are absolutely summable. -/
def wienerFunPred (μ : Measure α) (φ : κ → C(α, ℂ)) (f : α → ℂ) : Prop :=
  Integrable f μ ∧ Summable (fun k ↦ ‖∫ x, star (φ k x) * f x ∂μ‖)

theorem wienerFunPred_def (μ : Measure α) (φ : κ → C(α, ℂ)) (f : α → ℂ) :
    wienerFunPred μ φ f =
      (Integrable f μ ∧ Summable (fun k ↦ ‖∫ x, star (φ k x) * f x ∂μ‖)) := by
  unfold wienerFunPred
  rfl

@[simp, grind =]
theorem wienerFunPred_iff (μ : Measure α) (φ : κ → C(α, ℂ)) (f : α → ℂ) :
    wienerFunPred μ φ f ↔ Integrable f μ ∧ Summable (fun k ↦ ‖∫ x, star (φ k x) * f x ∂μ‖) :=
  Iff.rfl

end Predicate

section DenseHelper

variable {α κ : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} (φ : κ → C(α, ℂ))

private lemma integral_star_continuous_mul_sub_eq_zero_of_dense
    (hdense : Dense (Submodule.span ℂ (Set.range φ) : Set C(α, ℂ)))
    {d : α → ℂ} (hd : Integrable d μ)
    (hvanish : ∀ k, ∫ x, star (φ k x) * d x ∂μ = 0) (h : C(α, ℂ)) :
    ∫ x, star (h x) * d x ∂μ = 0 := by
  let Φ : C(α, ℂ) → ℂ := fun ψ ↦ ∫ x, star (ψ x) * d x ∂μ
  have hΦ_cont : Continuous Φ := by
    refine (LipschitzWith.of_dist_le_mul (K := (∫ x, ‖d x‖ ∂μ).toNNReal) fun ψ₁ ψ₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _),
      mul_comm]
    have hint (ψ : C(α, ℂ)) : Integrable (fun x ↦ star (ψ x) * d x) μ := by
      simpa only [mul_comm] using hd.mul_continuous_of_compactSpace (by fun_prop)
    rw [← integral_sub (hint ψ₁) (hint ψ₂)]
    have hnorm : ∫ x, ‖star (ψ₁ x) * d x - star (ψ₂ x) * d x‖ ∂μ ≤
        ‖ψ₁ - ψ₂‖ * ∫ x, ‖d x‖ ∂μ := by
      calc ∫ x, ‖star (ψ₁ x) * d x - star (ψ₂ x) * d x‖ ∂μ
          ≤ ∫ x, ‖ψ₁ - ψ₂‖ * ‖d x‖ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hd.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
            dsimp only
            rw [← sub_mul, norm_mul, ← star_sub, norm_star]
            exact mul_le_mul_of_nonneg_right ((ψ₁ - ψ₂).norm_coe_le_norm x) (norm_nonneg _)
        _ = ‖ψ₁ - ψ₂‖ * ∫ x, ‖d x‖ ∂μ := integral_const_mul _ _
    exact (norm_integral_le_integral_norm _).trans hnorm
  have hΦ_span : ∀ ψ ∈ Submodule.span ℂ (Set.range φ), Φ ψ = 0 := by
    intro ψ hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro - ⟨k, rfl⟩
      exact hvanish k
    · simp [Φ]
    · intro ψ₁ ψ₂ _ _ h₁ h₂
      have hint (u : C(α, ℂ)) : Integrable (fun x ↦ star (u x) * d x) μ := by
        simpa only [mul_comm] using hd.mul_continuous_of_compactSpace (by fun_prop)
      dsimp only [Φ] at h₁ h₂ ⊢
      simp only [FunLike.coe_add, Pi.add_apply, star_add, add_mul]
      rw [integral_add (hint ψ₁) (hint ψ₂), h₁, h₂, add_zero]
    · intro a ψ₁ _ h₁
      dsimp only [Φ] at h₁ ⊢
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul', mul_assoc,
        integral_const_mul, h₁, mul_zero]
  have hclosed : IsClosed {ψ : C(α, ℂ) | Φ ψ = 0} := isClosed_eq hΦ_cont continuous_const
  have huniv : (Set.univ : Set C(α, ℂ)) ⊆ {ψ : C(α, ℂ) | Φ ψ = 0} :=
    hdense.closure_eq ▸ hclosed.closure_subset_iff.mpr hΦ_span
  exact huniv (Set.mem_univ h)

end DenseHelper

section Equivalence

variable {α κ : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
  [HasOuterApproxClosed α] {μ : Measure α} [IsFiniteMeasure μ]
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) (φ : κ → C(α, ℂ))

/-- Full `L¹(μ)` Wiener-space characterization under uniform boundedness and uniform density:
if `f ∈ L¹(μ)` has absolutely summable basis coefficients, then `f` agrees a.e. with the
uniformly convergent continuous series `g = ∑' k, c k • φ k`, lies in `L²(μ)` and in
`wienerSubmodule b`, and `wienerContinuousRep b φ` recovers `g`. -/
theorem exists_continuous_ae_eq_of_wienerFunPred
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    (hdense : Dense (Submodule.span ℂ (Set.range φ) : Set C(α, ℂ)))
    {f : α → ℂ} (hf : wienerFunPred μ φ f) :
    ∃ (g : C(α, ℂ)) (hf2 : MemLp f 2 μ),
      f =ᵐ[μ] g ∧ hf2.toLp f ∈ wienerSubmodule b ∧ wienerContinuousRep b φ (hf2.toLp f) = g := by
  classical
  let c : κ → ℂ := fun k ↦ ∫ x, star (φ k x) * f x ∂μ
  have hc_summable : Summable (fun k ↦ ‖c k‖) := hf.2
  have hg_summable : Summable (fun k ↦ c k • φ k) := by
    refine .of_norm_bounded (hc_summable.mul_left M) fun k ↦ ?_
    rw [norm_smul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM k) (norm_nonneg _)
  let g : C(α, ℂ) := ∑' k, c k • φ k
  have hg_lp_sum : HasSum (fun k ↦ c k • b k) (ContinuousMap.toLp 2 μ ℂ g) := by
    have hmap := (ContinuousMap.toLp 2 μ ℂ).hasSum hg_summable.hasSum
    simpa only [map_smul, ← hφ] using hmap
  have hg_coeff : ∀ m, ⟪b m, ContinuousMap.toLp 2 μ ℂ g⟫_ℂ = c m := by
    intro m
    have hinner := (innerSL ℂ (b m)).hasSum hg_lp_sum
    simp only [innerSL_apply_apply] at hinner
    have hite : (fun k ↦ ⟪b m, c k • b k⟫_ℂ) = fun k ↦ if k = m then c m else 0 := by
      ext k
      rw [inner_smul_right]
      by_cases hkm : k = m
      · rw [hkm, ite_eq_left rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 m]
        simp
      · rw [ite_eq_right hkm, b.orthonormal.2 (Ne.symm hkm), mul_zero]
    rw [hite] at hinner
    exact ((hasSum_ite_eq m (c m)).unique hinner).symm
  have hg_int_eq : ∀ m, ∫ x, star (φ m x) * g x ∂μ = c m := by
    intro m
    calc ∫ x, star (φ m x) * g x ∂μ
        = ∫ x, g x * conj (φ m x) ∂μ := by simp [mul_comm]
      _ = ⟪ContinuousMap.toLp 2 μ ℂ (φ m), ContinuousMap.toLp 2 μ ℂ g⟫_ℂ :=
          (ContinuousMap.inner_toLp μ (φ m) g).symm
      _ = ⟪b m, ContinuousMap.toLp 2 μ ℂ g⟫_ℂ := by rw [hφ m]
      _ = c m := hg_coeff m
  have hd_vanish : ∀ m, ∫ x, star (φ m x) * (f x - g x) ∂μ = 0 := by
    intro m
    have hint_f : Integrable (fun x ↦ star (φ m x) * f x) μ := by
      simpa only [mul_comm] using hf.1.mul_continuous_of_compactSpace (by fun_prop)
    have hint_g : Integrable (fun x ↦ star (φ m x) * g x) μ := by
      simpa only [mul_comm] using (g.integrable μ).mul_continuous_of_compactSpace (by fun_prop)
    simp_rw [mul_sub]
    rw [integral_sub hint_f hint_g, hg_int_eq m, sub_self]
  have hd_int : Integrable (fun x ↦ f x - g x) μ := hf.1.sub (g.integrable μ)
  have hfg_ae : f =ᵐ[μ] g := by
    have hd_ae : (fun x ↦ f x - g x) =ᵐ[μ] 0 := by
      refine hd_int.ae_eq_zero_of_forall_integral_smul_eq_zero fun ψ ↦ ?_
      let h : C(α, ℂ) := ⟨fun x ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
      have hzero := integral_star_continuous_mul_sub_eq_zero_of_dense φ hdense hd_int hd_vanish h
      simpa [h, Complex.real_smul, Complex.star_def] using hzero
    filter_upwards [hd_ae] with x hx
    simpa [sub_eq_zero] using hx
  have hf2 : MemLp f 2 μ := (g.memLp μ ℂ).ae_eq hfg_ae.symm
  have hlp_eq : hf2.toLp f = ContinuousMap.toLp 2 μ ℂ g := by
    ext
    filter_upwards [hf2.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ g,
      hfg_ae] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hcoeff_eq : ∀ k, basisCoeff b (hf2.toLp f) k = c k := by
    intro k
    rw [hlp_eq, basisCoeff_eq_inner, hg_coeff k]
  have hmem : hf2.toLp f ∈ wienerSubmodule b := by
    rw [mem_wienerSubmodule_iff_basisCoeff]
    simpa only [hcoeff_eq] using hc_summable
  have hrep : wienerContinuousRep b φ (hf2.toLp f) = g := by
    rw [wienerContinuousRep_def]
    simp only [hcoeff_eq]
    rfl
  exact ⟨g, hf2, hfg_ae, hmem, hrep⟩

/-- Every function satisfying `wienerFunPred μ φ f` belongs to `L²(μ)`. -/
theorem memLp_two_of_wienerFunPred
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    (hdense : Dense (Submodule.span ℂ (Set.range φ) : Set C(α, ℂ)))
    {f : α → ℂ} (hf : wienerFunPred μ φ f) :
    MemLp f 2 μ :=
  (exists_continuous_ae_eq_of_wienerFunPred b φ hφ hM hdense hf).choose_spec.choose

/-- Full `L¹`-`L²` equivalence for the Wiener space under uniformly bounded, uniformly dense
continuous bases on a compact finite-measure space. -/
theorem wienerFunPred_iff_memLp_mem_wienerSubmodule
    (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) {M : ℝ} (hM : ∀ k, ‖φ k‖ ≤ M)
    (hdense : Dense (Submodule.span ℂ (Set.range φ) : Set C(α, ℂ))) (f : α → ℂ) :
    wienerFunPred μ φ f ↔ ∃ hf2 : MemLp f 2 μ, hf2.toLp f ∈ wienerSubmodule b := by
  constructor
  · intro hf
    obtain ⟨_, hf2, _, hmem, _⟩ := exists_continuous_ae_eq_of_wienerFunPred b φ hφ hM hdense hf
    exact ⟨hf2, hmem⟩
  · rintro ⟨hf2, hmem⟩
    refine ⟨hf2.integrable one_le_two, ?_⟩
    have hcoeff : ∀ k, ∫ x, star (φ k x) * f x ∂μ = basisCoeff b (hf2.toLp f) k := by
      intro k
      rw [basisCoeff_eq_integral, hφ k]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (φ k),
        hf2.coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂]
    simpa only [hcoeff] using (mem_wienerSubmodule_iff_basisCoeff b (hf2.toLp f)).mp hmem

end Equivalence

end L1Characterization

end MeasureTheory

/-! ### 4. Sharpness Counterexample on `AddCircle 1` -/

namespace AddCircle

open MeasureTheory

/-- The unimodular step function on `AddCircle 1` taking `+1` on `[0, 1/2)` and `-1` on
`[1/2, 1)`. -/
def unitSignStep : AddCircle (1 : ℝ) → ℂ :=
  AddCircle.liftIco 1 0 (fun x ↦ if x < 1 / 2 then (1 : ℂ) else -1)

theorem unitSignStep_def :
    unitSignStep = AddCircle.liftIco 1 0 (fun x ↦ if x < 1 / 2 then (1 : ℂ) else -1) := by
  rw [unitSignStep]

@[fun_prop]
theorem measurable_unitSignStep : Measurable unitSignStep := by
  rw [unitSignStep_def]
  have hprof : Measurable (fun x : ℝ ↦ if x < 1 / 2 then (1 : ℂ) else -1) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  exact hprof.comp (measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable)

theorem unitSignStep_norm_eq_one (x : AddCircle (1 : ℝ)) : ‖unitSignStep x‖ = 1 := by
  rw [unitSignStep_def]
  dsimp [AddCircle.liftIco, Set.domRestrict_def]
  split_ifs <;> simp

theorem unitSignStep_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    unitSignStep (x : AddCircle (1 : ℝ)) = if x < 1 / 2 then 1 else -1 := by
  rw [unitSignStep_def, AddCircle.liftIco_coe_apply (by simpa using hx)]

/-- `unitSignStep` belongs to `L^∞(haarAddCircle)`. -/
theorem memLp_top_unitSignStep : MemLp unitSignStep ∞ haarAddCircle := by
  refine memLp_top_of_bound measurable_unitSignStep.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [unitSignStep_norm_eq_one x]

private def unitSignLinfty : Lp ℂ ∞ (@haarAddCircle 1 ⟨one_pos⟩) :=
  memLp_top_unitSignStep.toLp unitSignStep

private lemma coeFn_unitSignLinfty :
    (unitSignLinfty : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] unitSignStep := by
  rw [unitSignLinfty]
  exact memLp_top_unitSignStep.coeFn_toLp

private lemma star_unitSignLinfty_mul : star unitSignLinfty * unitSignLinfty = 1 := by
  ext
  filter_upwards [Lp.coeFn_mul (star unitSignLinfty) unitSignLinfty,
    Lp.coeFn_star unitSignLinfty, coeFn_unitSignLinfty,
    Lp.coeFn_one (E := ℂ) (μ := (@haarAddCircle 1 ⟨one_pos⟩))] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.mul_apply, h₂, Pi.star_apply, h₃, h₄, Pi.one_apply, unitSignStep_def]
  dsimp [AddCircle.liftIco, Set.domRestrict_def]
  split_ifs <;> simp

private lemma unitSignLinfty_mul_star : unitSignLinfty * star unitSignLinfty = 1 := by
  rw [mul_comm, star_unitSignLinfty_mul]

private lemma mul_op_comp_eq_id {u v : Lp ℂ ∞ (@haarAddCircle 1 ⟨one_pos⟩)} (huv : u * v = 1) :
    (Lp.multiplicationOperator (E := ℂ) (p := 2) u).toLinearMap.comp
      (Lp.multiplicationOperator (E := ℂ) (p := 2) v).toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun f ↦ ?_
  have hcomp := Lp.multiplicationOperator_comp_multiplicationOperator (E := ℂ) (p := 2) u v
  rw [huv] at hcomp
  have h1 : Lp.multiplicationOperator (E := ℂ) (p := 2) (1 : Lp ℂ ∞ (@haarAddCircle 1 ⟨one_pos⟩)) =
      ContinuousLinearMap.id ℂ _ := by
    simpa only [map_one, one_smul] using Lp.multiplicationOperator_algebraMap
      (E := ℂ) (p := 2) (μ := @haarAddCircle 1 ⟨one_pos⟩) (1 : ℂ)
  change Lp.multiplicationOperator (E := ℂ) (p := 2) u
      (Lp.multiplicationOperator (E := ℂ) (p := 2) v f) = f
  rw [← ContinuousLinearMap.comp_apply, hcomp, h1, ContinuousLinearMap.id_apply]

/-- Unitary multiplication by `unitSignStep` as a `LinearIsometryEquiv` on
`Lp ℂ 2 haarAddCircle`. -/
def unitSignMulEquiv :
    Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩) ≃ₗᵢ[ℂ] Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩) where
  toLinearEquiv :=
    LinearEquiv.ofLinearMap
      (Lp.multiplicationOperator (E := ℂ) unitSignLinfty).toLinearMap
      (Lp.multiplicationOperator (E := ℂ) (star unitSignLinfty)).toLinearMap
      (mul_op_comp_eq_id unitSignLinfty_mul_star)
      (mul_op_comp_eq_id star_unitSignLinfty_mul)
  norm_map' f := by
    refine Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one ?_ f
    filter_upwards [coeFn_unitSignLinfty] with x hx
    rw [hx, unitSignStep_norm_eq_one]

theorem unitSignMulEquiv_def (f : Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩)) :
    unitSignMulEquiv f =
      Lp.multiplicationOperator (E := ℂ) (memLp_top_unitSignStep.toLp unitSignStep) f := by
  unfold unitSignMulEquiv
  rfl

theorem unitSignMulEquiv_symm_def (f : Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩)) :
    unitSignMulEquiv.symm f =
      Lp.multiplicationOperator (E := ℂ) (star (memLp_top_unitSignStep.toLp unitSignStep)) f := by
  unfold unitSignMulEquiv
  rfl

theorem unitSignMulEquiv_ae (f : Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩)) :
    (unitSignMulEquiv f : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ unitSignStep x * (f : AddCircle (1 : ℝ) → ℂ) x := by
  filter_upwards [Lp.multiplicationOperator_ae unitSignLinfty f,
    coeFn_unitSignLinfty] with x h₁ h₂
  change (Lp.multiplicationOperator (E := ℂ) unitSignLinfty f : AddCircle (1 : ℝ) → ℂ) x = _
  rw [h₁, h₂, smul_eq_mul]

theorem unitSignMulEquiv_symm_ae (f : Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩)) :
    (unitSignMulEquiv.symm f : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ star (unitSignStep x) * (f : AddCircle (1 : ℝ) → ℂ) x := by
  filter_upwards [Lp.multiplicationOperator_ae (star unitSignLinfty) f,
    Lp.coeFn_star unitSignLinfty, coeFn_unitSignLinfty] with x h₁ h₂ h₃
  change (Lp.multiplicationOperator (E := ℂ) (star unitSignLinfty) f :
    AddCircle (1 : ℝ) → ℂ) x = _
  rw [h₁, h₂, Pi.star_apply, h₃, smul_eq_mul]

/-- The Fourier Hilbert basis twisted by the discontinuous unimodular multiplier `unitSignStep`. -/
def flippedFourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (@haarAddCircle 1 ⟨one_pos⟩)) :=
  fourierBasis.mapₗᵢ unitSignMulEquiv

theorem flippedFourierBasis_def :
    flippedFourierBasis = fourierBasis.mapₗᵢ unitSignMulEquiv := by rw [flippedFourierBasis]

theorem flippedFourierBasis_apply_ae (k : ℤ) :
    (flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle]
      fun x ↦ unitSignStep x * fourier k x := by
  rw [flippedFourierBasis_def, HilbertBasis.mapₗᵢ_apply]
  filter_upwards [unitSignMulEquiv_ae (fourierBasis k),
    coeFn_fourierLp (T := 1) 2 k] with x h₁ h₂
  rw [h₁, coe_fourierBasis, h₂]

/-- Every element of `flippedFourierBasis` has a measurable representative bounded pointwise by `1`.
-/
theorem exists_bounded_ae_eq_flippedFourierBasis (k : ℤ) :
    ∃ ψ : AddCircle (1 : ℝ) → ℂ, Measurable ψ ∧ (∀ x, ‖ψ x‖ ≤ 1) ∧
      (flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] ψ := by
  refine ⟨fun x ↦ unitSignStep x * fourier k x,
    measurable_unitSignStep.mul (fourier (T := 1) k).continuous.measurable, fun x ↦ ?_,
    flippedFourierBasis_apply_ae k⟩
  rw [norm_mul, unitSignStep_norm_eq_one, one_mul, fourier_apply, Circle.norm_coe]

/-- Every element of `flippedFourierBasis` is bounded in norm by `1` almost everywhere. -/
theorem ae_norm_flippedFourierBasis_le_one (k : ℤ) :
    ∀ᵐ x ∂(@haarAddCircle 1 ⟨one_pos⟩),
      ‖(flippedFourierBasis k : AddCircle (1 : ℝ) → ℂ) x‖ ≤ 1 := by
  filter_upwards [flippedFourierBasis_apply_ae k] with x hx
  rw [hx, norm_mul, unitSignStep_norm_eq_one, one_mul, fourier_apply, Circle.norm_coe]

/-- The zero mode `flippedFourierBasis 0` belongs to its own Wiener submodule with norm `1`. -/
theorem flippedFourierBasis_zero_mem_wienerSubmodule :
    flippedFourierBasis 0 ∈ wienerSubmodule flippedFourierBasis :=
  basis_mem_wienerSubmodule flippedFourierBasis 0

theorem wienerNorm_flippedFourierBasis_zero :
    wienerNorm flippedFourierBasis (flippedFourierBasis 0) = 1 :=
  wienerNorm_basis flippedFourierBasis 0

private lemma eqOn_coe_Ioo_of_ae_eq_unitSignStep {g : AddCircle (1 : ℝ) → ℂ}
    (hg : Continuous g) (hae : g =ᵐ[haarAddCircle] unitSignStep)
    {a b : ℝ} {c : ℂ}
    (hval : ∀ x ∈ Set.Ioo a b, unitSignStep (x : AddCircle (1 : ℝ)) = c) :
    ∀ x ∈ Set.Ioo a b, g (x : AddCircle (1 : ℝ)) = c := by
  let U : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a b
  have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hU_ae : g =ᵐ[haarAddCircle.restrict U] fun _ ↦ c := by
    have hae' : g =ᵐ[haarAddCircle.restrict U] unitSignStep := ae_restrict_of_ae hae
    filter_upwards [hae', ae_restrict_mem hU_open.measurableSet] with y hy hyU
    rcases hyU with ⟨x, hx, rfl⟩
    exact hy.trans (hval x hx)
  have hEqOn := MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := (@haarAddCircle 1 ⟨one_pos⟩))
    hU_ae hU_open hg.continuousOn continuousOn_const
  intro x hx
  exact hEqOn ⟨x, hx, rfl⟩

/-- `flippedFourierBasis 0` admits no continuous `a.e.` representative on `AddCircle 1`, proving
that the continuity hypothesis on the basis functions in the Wiener continuous-representative
theorem cannot be dropped even when every basis element is uniformly bounded by `1`. -/
theorem not_exists_continuous_ae_eq_flippedFourierBasis_zero :
    ¬ ∃ g : AddCircle (1 : ℝ) → ℂ, Continuous g ∧
      (flippedFourierBasis 0 : AddCircle (1 : ℝ) → ℂ) =ᵐ[haarAddCircle] g := by
  rintro ⟨g, hg, hfg⟩
  have hunit : g =ᵐ[haarAddCircle] unitSignStep := by
    filter_upwards [hfg, flippedFourierBasis_apply_ae 0] with x hx₁ hx₂
    rw [← hx₁, hx₂, fourier_zero, mul_one]
  have hleft : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), g (x : AddCircle (1 : ℝ)) = 1 := by
    refine eqOn_coe_Ioo_of_ae_eq_unitSignStep hg hunit fun x hx ↦ ?_
    rw [unitSignStep_coe_of_mem_Ico ⟨hx.1.le, hx.2.trans (by norm_num)⟩, ite_eq_left hx.2]
  have hright : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) 1, g (x : AddCircle (1 : ℝ)) = -1 := by
    refine eqOn_coe_Ioo_of_ae_eq_unitSignStep hg hunit fun x hx ↦ ?_
    rw [unitSignStep_coe_of_mem_Ico ⟨(by linarith [hx.1]), hx.2⟩,
      ite_eq_right (not_lt.mpr hx.1.le)]
  have hcomp : Continuous fun x : ℝ ↦ g (x : AddCircle (1 : ℝ)) :=
    hg.comp (AddCircle.continuous_mk' 1)
  have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlt (n : ℕ) : (1 : ℝ) / ((n : ℝ) + 3) < 1 / 2 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hg0 : g (0 : AddCircle (1 : ℝ)) = 1 := by
    have hlim := (hcomp.tendsto 0).comp ht0
    have hconst : (fun n : ℕ ↦ g ((1 / ((n : ℝ) + 3) : ℝ) : AddCircle (1 : ℝ))) = fun _ ↦ 1 := by
      ext n
      exact hleft _ ⟨by positivity, hlt n⟩
    rw [Function.comp_def, hconst] at hlim
    simpa [AddCircle.coe_zero] using tendsto_nhds_unique hlim tendsto_const_nhds
  have ht1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 3)) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub ht0
  have hg1 : g (0 : AddCircle (1 : ℝ)) = -1 := by
    have hlim := (hcomp.tendsto 1).comp ht1
    have hconst :
        (fun n : ℕ ↦ g ((1 - 1 / ((n : ℝ) + 3) : ℝ) : AddCircle (1 : ℝ))) = fun _ ↦ -1 := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
      exact hright _ ⟨by linarith [hlt n], by linarith⟩
    rw [Function.comp_def, hconst] at hlim
    rw [AddCircle.coe_period 1] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have : (1 : ℂ) = -1 := hg0.symm.trans hg1
  norm_num at this

/-- `flippedFourierBasis 0` is not in the range of `ContinuousMap.toLp 2 haarAddCircle ℂ`. -/
theorem not_exists_continuousMap_toLp_eq_flippedFourierBasis_zero :
    ¬ ∃ g : C(AddCircle (1 : ℝ), ℂ),
      ContinuousMap.toLp 2 haarAddCircle ℂ g = flippedFourierBasis 0 := by
  rintro ⟨g, hg⟩
  apply not_exists_continuous_ae_eq_flippedFourierBasis_zero
  refine ⟨g, g.continuous, ?_⟩
  rw [← hg]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle g

end AddCircle
