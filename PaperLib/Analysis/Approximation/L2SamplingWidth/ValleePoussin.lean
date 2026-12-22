module

public import PaperLib.Analysis.Approximation.UniversalDiscretization.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Tensor de la Vallée Poussin Operators, Stechkin Shelling, and Torus `L_q` Interpolation

This module develops three reusable harmonic-analysis and sparse-recovery ingredients on the
multidimensional unit additive torus `UnitAddTorus ι`:

1. **Tensor de la Vallée Poussin weights, kernels, and convolutions**: `deLaValleePoussinWeight`,
   `deLaValleePoussinKernel`, and `deLaValleePoussinConv`, built coordinatewise from the
   one-dimensional de la Vallée Poussin kernel `2 F_{2M} - F_M`, together with their `L¹` norm
   bound `3 ^ |ι|`, trigonometric-polynomial reproduction on `[-M, M]^ι`, and near-best uniform
   approximation inequality.
2. **Multivariate Fourier orthonormal system & Stechkin shelling recovery**: verification that
   `mFourier` on any finite frequency set `S` forms a uniformly bounded orthonormal system, and
   the `ℓ²` / `ℓ¹` Stechkin shelling recovery estimate for trigonometric polynomials under
   `4m`-sparse `L²` universal sampling discretization.
3. **`L²` + `L^∞` → `L^q` interpolation** on `UnitAddTorus ι` (`enorm_toLp_le_of_l2_linfty`)
   for `2 ≤ q ≤ ∞`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped ENNReal BigOperators ComplexConjugate MeasureTheory
open MeasureTheory Filter UnitAddTorus

namespace PaperLib.UnitAddTorus

variable {ι : Type*} [Fintype ι]

/-! ### Part 1: Tensor de la Vallée Poussin Weights, Kernels, and Convolution -/

private def bartlett1D (N : ℕ) (n : ℤ) : ℝ :=
  if n.natAbs < N then 1 - (n.natAbs : ℝ) / (N : ℕ) else 0

private lemma bartlett1D_of_lt {N : ℕ} {n : ℤ} (hn : n.natAbs < N) :
    bartlett1D N n = 1 - (n.natAbs : ℝ) / (N : ℕ) := by
  simp only [bartlett1D, hn, ↓reduceIte]

private lemma bartlett1D_of_le {N : ℕ} {n : ℤ} (hn : N ≤ n.natAbs) :
    bartlett1D N n = 0 := by
  simp only [bartlett1D, not_lt_of_ge hn, ↓reduceIte]

private lemma bartlett1D_nonneg (N : ℕ) (n : ℤ) : 0 ≤ bartlett1D N n := by
  unfold bartlett1D
  split_ifs with h
  · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hle : (n.natAbs : ℝ) ≤ N := by exact_mod_cast (le_of_lt h)
    have : (n.natAbs : ℝ) / N ≤ 1 := (div_le_one hN).mpr hle
    linarith
  · exact le_rfl

private def fejer1D (N : ℕ) (t : UnitAddCircle) : ℝ :=
  (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t‖ ^ 2

private lemma fejer1D_nonneg (N : ℕ) (t : UnitAddCircle) : 0 ≤ fejer1D N t := by
  unfold fejer1D
  positivity

private lemma continuous_fejer1D (N : ℕ) : Continuous (fejer1D N) := by
  unfold fejer1D
  have hsum : Continuous fun t : UnitAddCircle ↦
      ∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t :=
    continuous_finsetSum (Finset.range N) fun m _ ↦ (AddCircle.fourier (m : ℤ)).continuous
  exact continuous_const.mul ((continuous_pow 2).comp hsum.norm)

private lemma integrable_fejer1D (N : ℕ) :
    Integrable (fejer1D N) (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  (continuous_fejer1D N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma card_diag_range (N : ℕ) (k : ℤ) :
    ((Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
        (Finset.range N ×ˢ Finset.range N)).card : ℝ) =
      (N : ℝ) * bartlett1D N k := by
  by_cases hk : k.natAbs < N
  · rw [bartlett1D_of_lt hk]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hcard : (Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
        (Finset.range N ×ˢ Finset.range N)).card = N - k.natAbs := by
      by_cases h0 : 0 ≤ k
      · have hk_eq : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg h0
        have hbij : (Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
            (Finset.range N ×ˢ Finset.range N)).card = (Finset.range (N - k.natAbs)).card := by
          refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
            (fun b hb ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
            exact Prod.ext (by omega) h
          · rw [Finset.mem_range] at hb
            refine ⟨(b + k.natAbs, b), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        rw [hbij, Finset.card_range]
      · have hk_eq : -(k.natAbs : ℤ) = k := by omega
        have hbij : (Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
            (Finset.range N ×ˢ Finset.range N)).card = (Finset.range (N - k.natAbs)).card := by
          refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
            (fun a ha ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
            omega
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
            exact Prod.ext h (by omega)
          · rw [Finset.mem_range] at ha
            refine ⟨(a, a + k.natAbs), ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
        rw [hbij, Finset.card_range]
    rw [hcard, Nat.cast_sub (le_of_lt hk)]
    field_simp [hNpos.ne']
  · rw [bartlett1D_of_le (not_lt.mp hk), mul_zero]
    have hempty : Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
        (Finset.range N ×ˢ Finset.range N) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      omega
    simp [hempty]

private lemma ofReal_fejer1D_eq_sum_bartlett1D (N : ℕ) (t : UnitAddCircle) :
    (fejer1D N t : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (bartlett1D N k : ℂ) * AddCircle.fourier k t := by
  by_cases hN0 : N = 0
  · subst hN0
    simp [fejer1D, bartlett1D]
  · have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    unfold fejer1D
    push_cast
    set z : ℂ := ∑ m ∈ Finset.range N, AddCircle.fourier (m : ℤ) t
    have hnorm_sq : ((‖z‖ : ℂ) ^ 2) = z * conj z := by
      rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hconj : conj z = ∑ b ∈ Finset.range N, AddCircle.fourier (-(b : ℤ)) t := by
      simp only [z, map_sum, AddCircle.fourier_neg]
    have hmul : z * conj z =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, AddCircle.fourier ((p.1 : ℤ) - p.2) t := by
      rw [hconj, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [sub_eq_add_neg, AddCircle.fourier_add]
    have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        (p.1 : ℤ) - p.2 ∈ Finset.Icc (-(N : ℤ)) N := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      omega
    have hgroup :
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, AddCircle.fourier ((p.1 : ℤ) - p.2) t =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
            (((Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
                (Finset.range N ×ˢ Finset.range N)).card : ℝ) : ℂ) *
              AddCircle.fourier k t := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcongr : ∀ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - p.2 = k)
          (Finset.range N ×ˢ Finset.range N),
            AddCircle.fourier ((p.1 : ℤ) - p.2) t = AddCircle.fourier k t := by
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      norm_cast
    rw [hnorm_sq, hmul, hgroup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [card_diag_range N k]
    push_cast
    field_simp [hN_ne]

private lemma integral_fourier_haarAddCircle (k : ℤ) :
    ∫ t : UnitAddCircle, AddCircle.fourier k t ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := (1 : ℝ))) 0 k
  have hinner : inner ℂ (AddCircle.fourierLp (T := (1 : ℝ)) 2 0)
      (AddCircle.fourierLp (T := (1 : ℝ)) 2 k) =
      ∫ t : UnitAddCircle, AddCircle.fourier k t ∂AddCircle.haarAddCircle := by
    rw [L2.inner_def]
    refine integral_congr_ae (μ := AddCircle.haarAddCircle) ?_
    filter_upwards [AddCircle.coeFn_fourierLp (T := (1 : ℝ)) 2 0,
      AddCircle.coeFn_fourierLp (T := (1 : ℝ)) 2 k] with t h0 hk
    simp only [h0, hk, RCLike.inner_apply, AddCircle.fourier_zero, map_one, mul_one]
  rw [← hinner, horth]
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, Ne.symm hk]

private lemma integral_fejer1D {N : ℕ} (hN : 1 ≤ N) :
    ∫ t : UnitAddCircle, fejer1D N t ∂AddCircle.haarAddCircle = 1 := by
  have hcomplex : ((∫ t : UnitAddCircle, fejer1D N t ∂AddCircle.haarAddCircle : ℝ) : ℂ) = 1 := by
    rw [show ((∫ t : UnitAddCircle, fejer1D N t ∂AddCircle.haarAddCircle : ℝ) : ℂ) =
        ∫ t : UnitAddCircle, (fejer1D N t : ℂ) ∂AddCircle.haarAddCircle from
      (integral_ofReal (𝕜 := ℂ) (μ := AddCircle.haarAddCircle) (f := fejer1D N)).symm]
    simp_rw [ofReal_fejer1D_eq_sum_bartlett1D]
    rw [integral_finsetSum _ fun k _ ↦
      ((AddCircle.fourier k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _]
    have hterm (k : ℤ) :
        ∫ t : UnitAddCircle, (bartlett1D N k : ℂ) * AddCircle.fourier k t ∂AddCircle.haarAddCircle =
          if k = 0 then (bartlett1D N 0 : ℂ) else 0 := by
      rw [integral_const_mul, integral_fourier_haarAddCircle]
      split_ifs with hk <;> simp [hk]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) N := by simp
    have h0lt : (0 : ℤ).natAbs < N := by omega
    simp only [h0mem, ↓reduceIte, bartlett1D_of_lt h0lt]
    simp
  exact_mod_cast hcomplex

private def dlvpWeight1D (M : ℕ) (n : ℤ) : ℝ :=
  2 * bartlett1D (2 * M) n - bartlett1D M n

private lemma dlvpWeight1D_eq_one {M : ℕ} (hM : 1 ≤ M) {n : ℤ} (hn : n.natAbs ≤ M) :
    dlvpWeight1D M n = 1 := by
  unfold dlvpWeight1D
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2lt : n.natAbs < 2 * M := by omega
  rw [bartlett1D_of_lt h2lt]
  by_cases hlt : n.natAbs < M
  · rw [bartlett1D_of_lt hlt]
    push_cast
    field_simp [hM0]
    ring
  · have heq : n.natAbs = M := by omega
    rw [bartlett1D_of_le (by omega : M ≤ n.natAbs), heq]
    push_cast
    field_simp [hM0]
    ring

private lemma dlvpWeight1D_eq_zero {M : ℕ} {n : ℤ} (hn : 2 * M ≤ n.natAbs) :
    dlvpWeight1D M n = 0 := by
  unfold dlvpWeight1D
  rw [bartlett1D_of_le hn, bartlett1D_of_le (by omega : M ≤ n.natAbs)]
  ring

private lemma dlvpWeight1D_nonneg {M : ℕ} (hM : 1 ≤ M) (n : ℤ) :
    0 ≤ dlvpWeight1D M n := by
  by_cases h1 : n.natAbs ≤ M
  · rw [dlvpWeight1D_eq_one hM h1]; positivity
  · by_cases h2 : 2 * M ≤ n.natAbs
    · rw [dlvpWeight1D_eq_zero h2]
    · unfold dlvpWeight1D
      rw [bartlett1D_of_le (by omega : M ≤ n.natAbs), sub_zero]
      exact mul_nonneg (by positivity) (bartlett1D_nonneg (2 * M) n)

private lemma dlvpWeight1D_le_one {M : ℕ} (hM : 1 ≤ M) (n : ℤ) :
    dlvpWeight1D M n ≤ 1 := by
  by_cases h1 : n.natAbs ≤ M
  · rw [dlvpWeight1D_eq_one hM h1]
  · by_cases h2 : 2 * M ≤ n.natAbs
    · rw [dlvpWeight1D_eq_zero h2]; positivity
    · unfold dlvpWeight1D
      have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      rw [bartlett1D_of_lt (by omega : n.natAbs < 2 * M),
        bartlett1D_of_le (by omega : M ≤ n.natAbs), sub_zero]
      have hle : (M : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast (by omega : M ≤ n.natAbs)
      rw [show (2 * (1 - (n.natAbs : ℝ) / ((2 * M : ℕ) : ℝ))) = 2 - (n.natAbs : ℝ) / M by
        push_cast; field_simp [hM0.ne']]
      have hdiv : (1 : ℝ) ≤ (n.natAbs : ℝ) / M := (one_le_div hM0).mpr hle
      linarith

/-- Tensor de la Vallée Poussin Fourier multiplier weight on `ι → ℤ` of order `M`, defined as the
coordinatewise product of `2 * w_{2M} - w_M` where `w_N(n) = max(0, 1 - |n| / N)` for `N > 0`
(and `0` for `N = 0`). -/
def deLaValleePoussinWeight (M : ℕ) (k : ι → ℤ) : ℝ :=
  ∏ i : ι,
    (2 * (if (k i).natAbs < 2 * M then 1 - ((k i).natAbs : ℝ) / (2 * M : ℕ) else 0) -
      (if (k i).natAbs < M then 1 - ((k i).natAbs : ℝ) / (M : ℕ) else 0))

/-- Definitional unfolding of `deLaValleePoussinWeight`. -/
theorem deLaValleePoussinWeight_def (M : ℕ) (k : ι → ℤ) :
    deLaValleePoussinWeight M k =
      ∏ i : ι,
        (2 * (if (k i).natAbs < 2 * M then 1 - ((k i).natAbs : ℝ) / (2 * M : ℕ) else 0) -
          (if (k i).natAbs < M then 1 - ((k i).natAbs : ℝ) / (M : ℕ) else 0)) := by
  rfl

/-- For `1 ≤ M`, every tensor de la Vallée Poussin weight is nonnegative. -/
theorem deLaValleePoussinWeight_nonneg {M : ℕ} (hM : 1 ≤ M) (k : ι → ℤ) :
    0 ≤ deLaValleePoussinWeight M k :=
  Finset.prod_nonneg fun i _ ↦ dlvpWeight1D_nonneg hM (k i)

/-- For `1 ≤ M`, every tensor de la Vallée Poussin weight is at most `1`. -/
theorem deLaValleePoussinWeight_le_one {M : ℕ} (hM : 1 ≤ M) (k : ι → ℤ) :
    deLaValleePoussinWeight M k ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ dlvpWeight1D_nonneg hM (k i))
    (fun i _ ↦ dlvpWeight1D_le_one hM (k i))

/-- On the frequency cube `[-M, M]^ι`, the tensor de la Vallée Poussin weight equals `1`. -/
theorem deLaValleePoussinWeight_eq_one_of_abs_le {M : ℕ} (hM : 1 ≤ M) {k : ι → ℤ}
    (hk : ∀ i, -(M : ℤ) ≤ k i ∧ k i ≤ M) :
    deLaValleePoussinWeight M k = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ dlvpWeight1D_eq_one hM ?_
  have ⟨hlo, hhi⟩ := hk i
  omega

/-- Outside the open frequency cube `(-2M, 2M)^ι`, the tensor de la Vallée Poussin weight
vanishes. -/
theorem deLaValleePoussinWeight_eq_zero_of_exists_ge {M : ℕ} {k : ι → ℤ}
    (hk : ∃ i, 2 * M ≤ (k i).natAbs) :
    deLaValleePoussinWeight M k = 0 := by
  rcases hk with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (dlvpWeight1D_eq_zero hi)

/-- Tensor de la Vallée Poussin kernel on `UnitAddTorus ι` of order `M`, defined as the
coordinatewise product of `2 * F_{2M} - F_M` where `F_N(t) = N⁻¹ * ‖∑_{m < N} fourier m t‖^2`
is the one-dimensional Fejér kernel. -/
def deLaValleePoussinKernel (M : ℕ) (x : UnitAddTorus ι) : ℝ :=
  ∏ i : ι,
    (2 * (((2 * M : ℕ) : ℝ)⁻¹ *
        ‖∑ m ∈ Finset.range (2 * M), AddCircle.fourier (m : ℤ) (x i)‖ ^ 2) -
      ((M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M, AddCircle.fourier (m : ℤ) (x i)‖ ^ 2))

/-- Definitional unfolding of `deLaValleePoussinKernel`. -/
theorem deLaValleePoussinKernel_def (M : ℕ) (x : UnitAddTorus ι) :
    deLaValleePoussinKernel M x =
      ∏ i : ι,
        (2 * (((2 * M : ℕ) : ℝ)⁻¹ *
            ‖∑ m ∈ Finset.range (2 * M), AddCircle.fourier (m : ℤ) (x i)‖ ^ 2) -
          ((M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M, AddCircle.fourier (m : ℤ) (x i)‖ ^ 2)) := by
  rfl

/-- The tensor de la Vallée Poussin kernel is continuous on `UnitAddTorus ι`. -/
theorem continuous_deLaValleePoussinKernel (M : ℕ) :
    Continuous (deLaValleePoussinKernel (ι := ι) M) := by
  change Continuous fun x : UnitAddTorus ι ↦
    ∏ i : ι, (2 * fejer1D (2 * M) (x i) - fejer1D M (x i))
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hpi : Continuous fun x : UnitAddTorus ι ↦ x i := continuous_apply i
  have h1 := (continuous_fejer1D (2 * M)).comp hpi
  have h2 := (continuous_fejer1D M).comp hpi
  exact (continuous_const.mul h1).sub h2

private lemma integral_fintype_prod_torus (f : ι → UnitAddCircle → ℝ) :
    ∫ x : UnitAddTorus ι, ∏ i : ι, f i (x i) =
      ∏ i : ι, ∫ t : UnitAddCircle, f i t ∂AddCircle.haarAddCircle := by
  have hvol : (volume : Measure (UnitAddTorus ι)) =
      Measure.pi fun _ : ι ↦ AddCircle.haarAddCircle :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  rw [hvol]
  exact MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : ι ↦ AddCircle.haarAddCircle) f

/-- The `L¹` norm of the tensor de la Vallée Poussin kernel of order `M ≥ 1` on `UnitAddTorus ι`
is bounded by `3 ^ Fintype.card ι`. -/
theorem integral_abs_deLaValleePoussinKernel_le {M : ℕ} (hM : 1 ≤ M) :
    ∫ x : UnitAddTorus ι, |deLaValleePoussinKernel M x| ≤ (3 : ℝ) ^ Fintype.card ι := by
  have habs : ∀ x : UnitAddTorus ι,
      |deLaValleePoussinKernel M x| =
        ∏ i : ι, |2 * fejer1D (2 * M) (x i) - fejer1D M (x i)| := by
    intro x
    change |∏ i : ι, (2 * fejer1D (2 * M) (x i) - fejer1D M (x i))| = _
    rw [Finset.abs_prod]
  simp_rw [habs]
  rw [integral_fintype_prod_torus (fun _ t ↦ |2 * fejer1D (2 * M) t - fejer1D M t|)]
  have h1d : ∫ t : UnitAddCircle,
      |2 * fejer1D (2 * M) t - fejer1D M t| ∂AddCircle.haarAddCircle ≤ 3 := by
    have hpt : ∀ t : UnitAddCircle,
        |2 * fejer1D (2 * M) t - fejer1D M t| ≤ 2 * fejer1D (2 * M) t + fejer1D M t := by
      intro t
      have h1 := fejer1D_nonneg (2 * M) t
      have h2 := fejer1D_nonneg M t
      calc |2 * fejer1D (2 * M) t - fejer1D M t|
          ≤ |2 * fejer1D (2 * M) t| + |fejer1D M t| := abs_sub _ _
        _ = 2 * fejer1D (2 * M) t + fejer1D M t := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg h2]
    have hint1 : Integrable (fun t : UnitAddCircle ↦ |2 * fejer1D (2 * M) t - fejer1D M t|)
        (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
      (((integrable_fejer1D (2 * M)).const_mul 2).sub (integrable_fejer1D M)).norm
    have hint2 : Integrable (fun t : UnitAddCircle ↦ 2 * fejer1D (2 * M) t + fejer1D M t)
        (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
      ((integrable_fejer1D (2 * M)).const_mul 2).add (integrable_fejer1D M)
    calc ∫ t : UnitAddCircle,
          |2 * fejer1D (2 * M) t - fejer1D M t| ∂AddCircle.haarAddCircle
        ≤ ∫ t : UnitAddCircle,
            (2 * fejer1D (2 * M) t + fejer1D M t) ∂AddCircle.haarAddCircle :=
          integral_mono hint1 hint2 hpt
      _ = 2 * (∫ t : UnitAddCircle, fejer1D (2 * M) t ∂AddCircle.haarAddCircle) +
            ∫ t : UnitAddCircle, fejer1D M t ∂AddCircle.haarAddCircle := by
          rw [integral_add ((integrable_fejer1D (2 * M)).const_mul 2) (integrable_fejer1D M),
            integral_const_mul]
      _ = 3 := by
          rw [integral_fejer1D (by omega : 1 ≤ 2 * M), integral_fejer1D hM]
          norm_num
  calc ∏ _ : ι, ∫ t : UnitAddCircle,
          |2 * fejer1D (2 * M) t - fejer1D M t| ∂AddCircle.haarAddCircle
      ≤ ∏ _ : ι, (3 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun _ _ ↦ h1d)
    _ = (3 : ℝ) ^ Fintype.card ι := by simp

private lemma ofReal_dlvp1D_eq_sum (M : ℕ) (t : UnitAddCircle) :
    ((2 * fejer1D (2 * M) t - fejer1D M t : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M),
        ((dlvpWeight1D M k : ℝ) : ℂ) * AddCircle.fourier k t := by
  push_cast
  rw [ofReal_fejer1D_eq_sum_bartlett1D (2 * M) t, ofReal_fejer1D_eq_sum_bartlett1D M t]
  have hcast : Finset.Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ) =
      Finset.Icc (-(2 * M : ℤ)) (2 * M) := by
    push_cast; rfl
  rw [hcast]
  have hsub : Finset.Icc (-(M : ℤ)) M ⊆ Finset.Icc (-(2 * M : ℤ)) (2 * M) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hsum2 :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (bartlett1D M k : ℂ) * AddCircle.fourier k t =
        ∑ k ∈ Finset.Icc (-(2 * M : ℤ)) (2 * M), (bartlett1D M k : ℂ) * AddCircle.fourier k t := by
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have hge : M ≤ k.natAbs := by omega
    simp [bartlett1D_of_le hge]
  rw [hsum2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold dlvpWeight1D
  push_cast
  ring

/-- Fourier expansion of the tensor de la Vallée Poussin kernel over `[-2M, 2M]^ι`. -/
theorem ofReal_deLaValleePoussinKernel_eq_sum [DecidableEq ι] (M : ℕ) (x : UnitAddTorus ι) :
    (deLaValleePoussinKernel M x : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(2 * M : ℤ)) (2 * M)),
        (deLaValleePoussinWeight M k : ℂ) * mFourier k x := by
  change ((∏ i : ι, (2 * fejer1D (2 * M) (x i) - fejer1D M (x i)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_prod]
  simp_rw [ofReal_dlvp1D_eq_sum]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod]
  rfl

/-- Convolution of a complex-valued function on `UnitAddTorus ι` with the tensor de la Vallée
Poussin kernel of order `M`. -/
def deLaValleePoussinConv (M : ℕ) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) : ℂ :=
  ∫ y : UnitAddTorus ι, (deLaValleePoussinKernel M y : ℂ) * f (x - y)

/-- Definitional unfolding of `deLaValleePoussinConv`. -/
theorem deLaValleePoussinConv_def (M : ℕ) (f : UnitAddTorus ι → ℂ) (x : UnitAddTorus ι) :
    deLaValleePoussinConv M f x =
      ∫ y : UnitAddTorus ι, (deLaValleePoussinKernel M y : ℂ) * f (x - y) := by
  rfl

/-- Convolution of the zero function with the tensor de la Vallée Poussin kernel vanishes. -/
@[simp]
theorem deLaValleePoussinConv_zero (M : ℕ) (x : UnitAddTorus ι) :
    deLaValleePoussinConv M (0 : UnitAddTorus ι → ℂ) x = 0 := by
  simp [deLaValleePoussinConv_def]

private lemma deLaValleePoussinConv_eq_integral_sub (M : ℕ) (f : UnitAddTorus ι → ℂ)
    (x : UnitAddTorus ι) :
    deLaValleePoussinConv M f x =
      ∫ y : UnitAddTorus ι, (deLaValleePoussinKernel M (x - y) : ℂ) * f y := by
  rw [deLaValleePoussinConv_def]
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun y : UnitAddTorus ι ↦ (deLaValleePoussinKernel M (x - y) : ℂ) * f y) volume x
  simpa only [sub_sub_cancel] using h

private lemma mFourier_apply_sub (k : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier k (x - y) = mFourier k x * mFourier (-k) y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [AddCircle.fourier_apply, sub_eq_add_neg, smul_add, smul_neg, neg_smul,
    AddCircle.toCircle_add, Circle.coe_mul]

/-- Trigonometric-polynomial representation of `deLaValleePoussinConv M f` for any integrable
function `f : UnitAddTorus ι → ℂ`. -/
theorem deLaValleePoussinConv_eq_sum [DecidableEq ι] {f : UnitAddTorus ι → ℂ}
    (hf : MeasureTheory.Integrable f) (M : ℕ) (x : UnitAddTorus ι) :
    deLaValleePoussinConv M f x =
      ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(2 * M : ℤ)) (2 * M)),
        (deLaValleePoussinWeight M k : ℂ) * mFourierCoeff f k * mFourier k x := by
  rw [deLaValleePoussinConv_eq_integral_sub]
  have hexpand (y : UnitAddTorus ι) :
      (deLaValleePoussinKernel M (x - y) : ℂ) * f y =
        ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(2 * M : ℤ)) (2 * M)),
          ((deLaValleePoussinWeight M k : ℂ) * mFourier k x) * (mFourier (-k) y * f y) := by
    rw [ofReal_deLaValleePoussinKernel_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mFourier_apply_sub]
    ring
  simp_rw [hexpand]
  have hint (k : ι → ℤ) :
      Integrable fun y : UnitAddTorus ι ↦
        ((deLaValleePoussinWeight M k : ℂ) * mFourier k x) * (mFourier (-k) y * f y) := by
    have hmode : Integrable fun y : UnitAddTorus ι ↦ mFourier (-k) y * f y :=
      hf.bdd_mul (mFourier (-k)).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          calc ‖mFourier (-k) y‖ ≤ ‖mFourier (-k)‖ := ContinuousMap.norm_coe_le_norm _ _
            _ = 1 := mFourier_norm)
    exact hmode.const_mul _
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  have hcoeff : ∫ y : UnitAddTorus ι, mFourier (-k) y * f y = mFourierCoeff f k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    rfl
  rw [hcoeff]
  ring

/-- Uniform operator-norm bound `‖V_M f‖_∞ ≤ 3 ^ |ι| * ‖f‖_∞` for the tensor de la Vallée Poussin
convolution on continuous functions. -/
theorem norm_deLaValleePoussinConv_le {f : C(UnitAddTorus ι, ℂ)} {M : ℕ} (hM : 1 ≤ M)
    (x : UnitAddTorus ι) :
    ‖deLaValleePoussinConv M f x‖ ≤ (3 : ℝ) ^ Fintype.card ι * ‖f‖ := by
  rw [deLaValleePoussinConv_def]
  have hint1 : Integrable fun y : UnitAddTorus ι ↦
      ‖(deLaValleePoussinKernel M y : ℂ) * f (x - y)‖ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact (((Complex.continuous_ofReal.comp (continuous_deLaValleePoussinKernel M)).mul
      (f.continuous.comp (continuous_const.sub continuous_id)))).norm
  have hint2 : Integrable fun y : UnitAddTorus ι ↦ |deLaValleePoussinKernel M y| * ‖f‖ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact ((continuous_deLaValleePoussinKernel M).abs).mul continuous_const
  calc ‖∫ y : UnitAddTorus ι, (deLaValleePoussinKernel M y : ℂ) * f (x - y)‖
      ≤ ∫ y : UnitAddTorus ι, ‖(deLaValleePoussinKernel M y : ℂ) * f (x - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : UnitAddTorus ι, |deLaValleePoussinKernel M y| * ‖f‖ := by
        refine integral_mono hint1 hint2 fun y ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f (x - y)) (abs_nonneg _)
    _ = (∫ y : UnitAddTorus ι, |deLaValleePoussinKernel M y|) * ‖f‖ := integral_mul_const _ _
    _ ≤ (3 : ℝ) ^ Fintype.card ι * ‖f‖ :=
        mul_le_mul_of_nonneg_right (integral_abs_deLaValleePoussinKernel_le hM) (norm_nonneg f)

private lemma mFourierCoeff_mFourier_eq_ite (j k : ι → ℤ) :
    mFourierCoeff (mFourier j) k = if j = k then 1 else 0 := by
  have h1 : mFourierCoeff (mFourier j) k = mFourierCoeff (mFourierLp 2 j) k :=
    (mFourierCoeff_toLp (f := mFourier j) k).symm
  rw [h1, ← mFourierBasis_repr]
  have h2 : mFourierLp 2 j = mFourierBasis j := (congrFun coe_mFourierBasis j).symm
  rw [h2, mFourierBasis.repr_self, lp.single_apply, Pi.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma mFourierCoeff_finsetSum_trig (J : Finset (ι → ℤ))
    (c : (ι → ℤ) → ℂ) (k : ι → ℤ) :
    mFourierCoeff (fun y : UnitAddTorus ι ↦ ∑ j ∈ J, c j * mFourier j y) k =
      if k ∈ J then c k else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hfun : ∀ y : UnitAddTorus ι,
      mFourier (-k) y • (∑ j ∈ J, c j * mFourier j y) =
        ∑ j ∈ J, c j * (mFourier (-k) y • mFourier j y) := by
    intro y
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul]; ring
  simp_rw [hfun]
  have hint (j : ι → ℤ) :
      Integrable fun y : UnitAddTorus ι ↦ c j * (mFourier (-k) y • mFourier j y) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul ((mFourier (-k)).continuous.smul (mFourier j).continuous)
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  have hterm (j : ι → ℤ) :
      ∫ y : UnitAddTorus ι, c j * (mFourier (-k) y • mFourier j y) =
        if j = k then c j else 0 := by
    rw [integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      mFourierCoeff_mFourier_eq_ite]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- The tensor de la Vallée Poussin operator reproduces every trigonometric polynomial with
frequencies in `[-M, M]^ι`. -/
theorem deLaValleePoussinConv_trigSum_eq [DecidableEq ι] {M : ℕ} (hM : 1 ≤ M)
    (c : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) :
    deLaValleePoussinConv M
        (fun y ↦ ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(M : ℤ)) M),
          c k * mFourier k y) x =
      ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(M : ℤ)) M), c k * mFourier k x := by
  set IM := Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(M : ℤ)) M)
  set I2M := Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(2 * M : ℤ)) (2 * M))
  have hint : Integrable fun y : UnitAddTorus ι ↦ ∑ k ∈ IM, c k * mFourier k y := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (mFourier k).continuous
  rw [deLaValleePoussinConv_eq_sum hint M x]
  simp_rw [mFourierCoeff_finsetSum_trig]
  have hsub : IM ⊆ I2M := by
    intro k hk
    simp only [IM, I2M, Fintype.mem_piFinset, Finset.mem_Icc] at hk ⊢
    intro i
    have ⟨h1, h2⟩ := hk i
    omega
  rw [← Finset.sum_subset hsub (fun k _ hk ↦ by simp [hk])]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_bd : ∀ i, -(M : ℤ) ≤ k i ∧ k i ≤ M := by
    intro i
    exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
  simp only [hk, ↓reduceIte, deLaValleePoussinWeight_eq_one_of_abs_le hM hk_bd,
    Complex.ofReal_one, one_mul]

/-- Near-best uniform approximation by tensor de la Vallée Poussin convolution: for any
continuous function `f` and any trigonometric polynomial `P` of degree at most `M` per coordinate,
`‖f x - V_M f x‖ ≤ (1 + 3 ^ |ι|) * ‖f - P‖`. -/
theorem norm_sub_deLaValleePoussinConv_le [DecidableEq ι] {M : ℕ} (hM : 1 ≤ M)
    (f : C(UnitAddTorus ι, ℂ)) (c : (ι → ℤ) → ℂ) (x : UnitAddTorus ι) :
    ‖f x - deLaValleePoussinConv M f x‖ ≤
      (1 + (3 : ℝ) ^ Fintype.card ι) *
        ‖f - ∑ k ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(M : ℤ)) M),
          c k • mFourier k‖ := by
  set IM := Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-(M : ℤ)) M)
  set P : C(UnitAddTorus ι, ℂ) := ∑ k ∈ IM, c k • mFourier k
  have hP_eval : ∀ y : UnitAddTorus ι, P y = ∑ k ∈ IM, c k * mFourier k y := by
    intro y
    simp [P]
  have hVP : deLaValleePoussinConv M P x = P x := by
    rw [show (P : UnitAddTorus ι → ℂ) = fun y ↦ ∑ k ∈ IM, c k * mFourier k y from funext hP_eval,
      deLaValleePoussinConv_trigSum_eq hM c x]
  have hVsub : deLaValleePoussinConv M (f - P) x =
      deLaValleePoussinConv M f x - deLaValleePoussinConv M P x := by
    simp only [deLaValleePoussinConv_def, FunLike.coe_sub, Pi.sub_apply, mul_sub]
    have hintf : Integrable fun y : UnitAddTorus ι ↦
        (deLaValleePoussinKernel M y : ℂ) * f (x - y) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (Complex.continuous_ofReal.comp (continuous_deLaValleePoussinKernel M)).mul
        (f.continuous.comp (continuous_const.sub continuous_id))
    have hintP : Integrable fun y : UnitAddTorus ι ↦
        (deLaValleePoussinKernel M y : ℂ) * P (x - y) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (Complex.continuous_ofReal.comp (continuous_deLaValleePoussinKernel M)).mul
        (P.continuous.comp (continuous_const.sub continuous_id))
    exact integral_sub hintf hintP
  have hdiff : f x - deLaValleePoussinConv M f x =
      (f - P) x - deLaValleePoussinConv M (f - P) x := by
    rw [hVsub, hVP, sub_apply]
    ring
  rw [hdiff]
  calc ‖(f - P) x - deLaValleePoussinConv M (f - P) x‖
      ≤ ‖(f - P) x‖ + ‖deLaValleePoussinConv M (f - P) x‖ := norm_sub_le _ _
    _ ≤ ‖f - P‖ + (3 : ℝ) ^ Fintype.card ι * ‖f - P‖ :=
        add_le_add (ContinuousMap.norm_coe_le_norm (f - P) x)
          (norm_deLaValleePoussinConv_le hM x)
    _ = (1 + (3 : ℝ) ^ Fintype.card ι) * ‖f - P‖ := by ring

/-! ### Part 2: `mFourier` Orthonormal System & Stechkin Shelling Recovery -/

/-- On any finite frequency set `S`, the multivariate Fourier characters form a uniformly
bounded system (bounded pointwise by `1`). -/
theorem mFourier_isUniformlyBoundedSystem (S : Finset (ι → ℤ)) :
    MeasureTheory.IsUniformlyBoundedSystem
      (fun (k : S) (x : UnitAddTorus ι) ↦ mFourier k.val x) := by
  rw [MeasureTheory.isUniformlyBoundedSystem_iff]
  intro k x
  calc ‖mFourier k.val x‖ ≤ ‖mFourier k.val‖ := ContinuousMap.norm_coe_le_norm _ _
    _ = 1 := mFourier_norm

/-- On any finite frequency set `S`, the multivariate Fourier characters form an orthonormal
system in `L²(UnitAddTorus ι)`. -/
theorem mFourier_isOrthonormalSystem (S : Finset (ι → ℤ)) :
    MeasureTheory.IsOrthonormalSystem
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus ι))
      (fun (k : S) (x : UnitAddTorus ι) ↦ mFourier k.val x) := by
  rw [MeasureTheory.isOrthonormalSystem_iff]
  intro J a
  have hvol_eq : (volume : Measure (UnitAddTorus ι)) =
      @volume (UnitAddTorus ι) (@MeasureSpace.pi ι _ _ fun _ ↦ instMeasureSpaceUnitAddCircle) :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  rw [hvol_eq]
  set μ : Measure (UnitAddTorus ι) :=
    @volume (UnitAddTorus ι) (@MeasureSpace.pi ι _ _ fun _ ↦ instMeasureSpaceUnitAddCircle)
  set F := ∑ j ∈ J, a j • mFourierLp (d := ι) 2 j.val
  have hF_ae : (F : UnitAddTorus ι → ℂ) =ᵐ[μ]
      ∑ j ∈ J, a j • fun x : UnitAddTorus ι ↦ mFourier j.val x := by
    have h1 := Lp.coeFn_finsetSum J (fun j ↦ a j • mFourierLp (d := ι) 2 j.val)
    have h2 : ∀ j ∈ J,
        (⇑(a j • mFourierLp (d := ι) 2 j.val) : UnitAddTorus ι → ℂ) =ᵐ[μ]
          a j • fun x : UnitAddTorus ι ↦ mFourier j.val x := by
      intro j _
      filter_upwards [Lp.coeFn_smul (a j) (mFourierLp (d := ι) 2 j.val),
        coeFn_mFourierLp (d := ι) 2 j.val] with x hx1 hx2
      simp only [hx1, Pi.smul_apply, hx2]
    refine h1.trans ?_
    have h3 : ∀ᵐ x ∂μ, ∀ j ∈ J,
        (⇑(a j • mFourierLp (d := ι) 2 j.val) : UnitAddTorus ι → ℂ) x =
          (a j • fun x : UnitAddTorus ι ↦ mFourier j.val x) x :=
      (ae_ball_iff J.countable_toSet).mpr h2
    filter_upwards [h3] with x hx
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl hx
  have hlp : MeasureTheory.lpNorm (∑ j ∈ J, a j • fun x : UnitAddTorus ι ↦ mFourier j.val x) 2
      μ = ‖F‖ := by
    rw [MeasureTheory.lpNorm, MeasureTheory.eLpNorm_congr_ae hF_ae.symm, Lp.norm_def]
  rw [hlp]
  have horth : Orthonormal ℂ (fun j : S ↦ mFourierLp (d := ι) 2 j.val) :=
    orthonormal_mFourier.comp Subtype.val Subtype.val_injective
  rw [orthonormal_iff_ite] at horth
  have hinner : ‖F‖ ^ 2 = (∑ j ∈ J, ‖a j‖ ^ 2 : ℝ) := by
    have hre : ((‖F‖ ^ 2 : ℝ) : ℂ) = inner ℂ F F := by
      push_cast; exact (inner_self_eq_norm_sq_to_K F).symm
    have hcalc : inner ℂ F F = ∑ j ∈ J, ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [F, sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, mul_one, Complex.mul_conj', Complex.ofReal_pow]
      · intro k _ hkj
        simp [hkj]
      · intro hj'; exact absurd hj hj'
    exact_mod_cast hre.trans hcalc
  exact hinner

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma stechkin_block_bound {α : Type*} (Bprev Bcurr : Finset α) {w : α → ℝ}
    (hw : ∀ k, 0 ≤ w k) {M : ℕ} (hM : 1 ≤ M)
    (hprev : Bcurr.Nonempty → Bprev.card = M)
    (hcurr : Bcurr.card ≤ M)
    (hord : ∀ k ∈ Bcurr, ∀ k' ∈ Bprev, w k ≤ w k') :
    Real.sqrt (∑ k ∈ Bcurr, w k ^ 2) ≤ (1 / Real.sqrt M) * ∑ k' ∈ Bprev, w k' := by
  by_cases hne : Bcurr.Nonempty
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hcard_prev : (Bprev.card : ℝ) = M := by exact_mod_cast hprev hne
    have hcard_curr : (Bcurr.card : ℝ) ≤ M := by exact_mod_cast hcurr
    have hpt : ∀ k ∈ Bcurr, w k ≤ (∑ k' ∈ Bprev, w k') / M := by
      intro k hk
      rw [le_div_iff₀ hMpos]
      calc w k * M = ∑ _k' ∈ Bprev, w k := by rw [Finset.sum_const, nsmul_eq_mul, hcard_prev]; ring
        _ ≤ ∑ k' ∈ Bprev, w k' := Finset.sum_le_sum fun k' hk' ↦ hord k hk k' hk'
    have hsq : ∑ k ∈ Bcurr, w k ^ 2 ≤ (1 / (M : ℝ)) * (∑ k' ∈ Bprev, w k') ^ 2 := by
      have h1 : ∑ k ∈ Bcurr, w k ^ 2 ≤ ∑ _k ∈ Bcurr, ((∑ k' ∈ Bprev, w k') / M) ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (hw k) (hpt k hk) 2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 : (Bcurr.card : ℝ) * ((∑ k' ∈ Bprev, w k') / M) ^ 2 ≤
          (M : ℝ) * ((∑ k' ∈ Bprev, w k') / M) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_curr (sq_nonneg _)
      have h3 : (M : ℝ) * ((∑ k' ∈ Bprev, w k') / M) ^ 2 =
          (1 / (M : ℝ)) * (∑ k' ∈ Bprev, w k') ^ 2 := by
        field_simp [hMpos.ne']
      linarith
    have hsum_nonneg : 0 ≤ ∑ k' ∈ Bprev, w k' := Finset.sum_nonneg fun k' _ ↦ hw k'
    calc Real.sqrt (∑ k ∈ Bcurr, w k ^ 2)
        ≤ Real.sqrt ((1 / (M : ℝ)) * (∑ k' ∈ Bprev, w k') ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 / (M : ℝ)) * Real.sqrt ((∑ k' ∈ Bprev, w k') ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = (1 / Real.sqrt M) * ∑ k' ∈ Bprev, w k' := by
          rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 1), Real.sqrt_one,
            Real.sqrt_sq hsum_nonneg]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, Real.sqrt_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k' _ ↦ hw k')

private lemma best_tail_le {S : Type*} [Fintype S] [DecidableEq S]
    {N M : ℕ} (hM : 1 ≤ M) (e : Fin N ≃ S) {w : S → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hmono : ∀ i j : Fin N, i ≤ j → w (e j) ≤ w (e i))
    {T₀ : Finset S} (hT₀ : T₀.card ≤ M) :
    let B0 : Finset S := (Finset.univ.filter fun i : Fin N ↦ i.val < M).map e.toEmbedding
    ∑ k ∈ B0ᶜ, w k ≤ ∑ k ∈ T₀ᶜ, w k := by
  intro B0
  by_cases hNM : N ≤ M
  · have hB0_univ : B0 = Finset.univ := by
      ext k
      simp only [B0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply, iff_true]
      exact ⟨e.symm k, lt_of_lt_of_le (e.symm k).isLt hNM, e.apply_symm_apply k⟩
    rw [hB0_univ, Finset.compl_univ, Finset.sum_empty]
    exact Finset.sum_nonneg fun k _ ↦ hw k
  · push Not at hNM
    have hB0_card : B0.card = M := by
      rw [Finset.card_map]
      have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < M).card = (Finset.range M).card := by
        refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ?_)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · exact ⟨⟨a, lt_trans (Finset.mem_range.mp ha) hNM⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
      rw [hbij, Finset.card_range]
    set i0 : Fin N := ⟨M - 1, by omega⟩
    set t : ℝ := w (e i0)
    have hge_t : ∀ k ∈ B0, t ≤ w k := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      have hi_lt : i.val < M := (Finset.mem_filter.mp hi).2
      exact hmono i i0 (show i.val ≤ M - 1 by omega)
    have hle_t : ∀ k ∉ B0, w k ≤ t := by
      intro k hk
      have hge : M ≤ (e.symm k).val := by
        by_contra hlt
        push Not at hlt
        apply hk
        exact Finset.mem_map.mpr ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          e.apply_symm_apply k⟩
      have hle' : i0 ≤ e.symm k := show M - 1 ≤ (e.symm k).val by omega
      simpa only [e.apply_symm_apply] using hmono i0 (e.symm k) hle'
    have hcard_sdiff : (T₀ \ B0).card ≤ (B0 \ T₀).card := by
      have h1 := Finset.card_sdiff_add_card_inter T₀ B0
      have h2 := Finset.card_sdiff_add_card_inter B0 T₀
      rw [Finset.inter_comm] at h2
      omega
    have ht_nonneg : 0 ≤ t := hw (e i0)
    have hdiff_le : ∑ k ∈ T₀ \ B0, w k ≤ ∑ k ∈ B0 \ T₀, w k := by
      calc ∑ k ∈ T₀ \ B0, w k
          ≤ ∑ _k ∈ T₀ \ B0, t :=
            Finset.sum_le_sum fun k hk ↦ hle_t k (Finset.mem_sdiff.mp hk).2
        _ = (T₀ \ B0).card * t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B0 \ T₀).card * t :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff) ht_nonneg
        _ = ∑ _k ∈ B0 \ T₀, t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ B0 \ T₀, w k :=
            Finset.sum_le_sum fun k hk ↦ hge_t k (Finset.mem_sdiff.mp hk).1
    have hsum_le : ∑ k ∈ T₀, w k ≤ ∑ k ∈ B0, w k := by
      have h1 : ∑ k ∈ T₀ \ B0, w k + ∑ k ∈ T₀ ∩ B0, w k = ∑ k ∈ T₀, w k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₀ B0), Finset.sdiff_union_inter]
      have h2 : ∑ k ∈ B0 \ T₀, w k + ∑ k ∈ B0 ∩ T₀, w k = ∑ k ∈ B0, w k := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B0 T₀), Finset.sdiff_union_inter]
      rw [Finset.inter_comm] at h2
      linarith
    have htot1 := Finset.sum_add_sum_compl B0 w
    have htot2 := Finset.sum_add_sum_compl T₀ w
    linarith

private lemma sparse_trigPoly_mem_sparseSet (S : Finset (ι → ℤ)) (c : S → ℂ)
    {J : Finset S} {u : ℕ} (hJ : J.card ≤ u) :
    (fun x : UnitAddTorus ι ↦ ∑ k ∈ J, c k * mFourier k.val x) ∈
      MeasureTheory.sparseSet (fun (k : S) (x : UnitAddTorus ι) ↦ mFourier k.val x) u := by
  rw [MeasureTheory.mem_sparseSet_iff]
  refine ⟨J, hJ, ?_⟩
  have hfun : (fun x : UnitAddTorus ι ↦ ∑ k ∈ J, c k * mFourier k.val x) =
      ∑ k ∈ J, c k • fun x : UnitAddTorus ι ↦ mFourier k.val x := by
    ext x
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hfun]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ (c k) (MeasureTheory.mem_subspaceOfSupport_of_mem hk)

private lemma stechkin_l2_l1_algebra {m : ℕ} (hm : 1 ≤ m)
    {η s_err T u0_l2 l2_all l1_S0 l1_compl : ℝ}
    (hη : 0 ≤ η) (hs_err : 0 ≤ s_err)
    (hT_le : T ≤ s_err / Real.sqrt ((2 * m : ℕ) : ℝ))
    (hu0 : u0_l2 ≤ Real.sqrt 2 * η + Real.sqrt 3 * T)
    (hl2 : l2_all ≤ u0_l2 + T)
    (hl1_S0 : l1_S0 ≤ 2 * Real.sqrt m * u0_l2)
    (hl1_compl : l1_compl ≤ s_err) :
    l2_all ≤ 2 * (η + s_err / Real.sqrt m) ∧
    l1_S0 + l1_compl ≤ 4 * Real.sqrt m * (η + s_err / Real.sqrt m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsqrtM : Real.sqrt ((2 * m : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt m := by
    rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring, Real.sqrt_mul (by positivity)]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconst_l2 : (Real.sqrt 3 + 1) / Real.sqrt 2 ≤ 2 := by
    rw [div_le_iff₀ hsqrt2_pos]
    have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hsq : (Real.sqrt 3 + 1) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      nlinarith
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  have hT_div : T ≤ (1 / Real.sqrt 2) * (s_err / Real.sqrt m) := by
    rw [hsqrtM] at hT_le
    calc T ≤ s_err / (Real.sqrt 2 * Real.sqrt m) := hT_le
      _ = (1 / Real.sqrt 2) * (s_err / Real.sqrt m) := by ring
  have hres1 : l2_all ≤ 2 * (η + s_err / Real.sqrt m) := by
    have h1 : l2_all ≤
      Real.sqrt 2 * η + ((Real.sqrt 3 + 1) / Real.sqrt 2) * (s_err / Real.sqrt m) :=
      calc l2_all ≤ Real.sqrt 2 * η + (Real.sqrt 3 + 1) * T := by linarith
        _ ≤ Real.sqrt 2 * η + (Real.sqrt 3 + 1) * ((1 / Real.sqrt 2) * (s_err / Real.sqrt m)) := by
            nlinarith [Real.sqrt_nonneg 3]
        _ = Real.sqrt 2 * η + ((Real.sqrt 3 + 1) / Real.sqrt 2) * (s_err / Real.sqrt m) := by ring
    have ht1 : Real.sqrt 2 * η ≤ 2 * η := mul_le_mul_of_nonneg_right hsqrt2_le hη
    have ht2 : ((Real.sqrt 3 + 1) / Real.sqrt 2) * (s_err / Real.sqrt m) ≤
        2 * (s_err / Real.sqrt m) :=
      mul_le_mul_of_nonneg_right hconst_l2 (div_nonneg hs_err hsqrtm_pos.le)
    linarith
  have hres2 : l1_S0 + l1_compl ≤ 4 * Real.sqrt m * (η + s_err / Real.sqrt m) := by
    have hsqrt6_le : Real.sqrt 6 ≤ 3 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have h23 : 2 * Real.sqrt 3 / Real.sqrt 2 = Real.sqrt 6 := by
      rw [div_eq_iff hsqrt2_pos.ne']
      have h62 : Real.sqrt 6 * Real.sqrt 2 = Real.sqrt 12 := by
        rw [← Real.sqrt_mul (by positivity)]; norm_num
      rw [h62, show (12 : ℝ) = 4 * 3 by norm_num, Real.sqrt_mul (by positivity), hsqrt4]
    have hcoeff_s :
        2 * Real.sqrt m * (Real.sqrt 3 * (s_err / Real.sqrt ((2 * m : ℕ) : ℝ))) =
          Real.sqrt 6 * s_err := by
      rw [hsqrtM]
      calc 2 * Real.sqrt m * (Real.sqrt 3 * (s_err / (Real.sqrt 2 * Real.sqrt m)))
          = (2 * Real.sqrt 3 / Real.sqrt 2) * s_err * (Real.sqrt m / Real.sqrt m) := by ring
        _ = Real.sqrt 6 * s_err := by rw [h23, div_self hsqrtm_pos.ne', mul_one]
    have hS0_bd : l1_S0 ≤ 2 * Real.sqrt 2 * Real.sqrt m * η + Real.sqrt 6 * s_err := by
      calc l1_S0 ≤ 2 * Real.sqrt m * (Real.sqrt 2 * η + Real.sqrt 3 * T) :=
            hl1_S0.trans (mul_le_mul_of_nonneg_left hu0 (by positivity))
        _ ≤ 2 * Real.sqrt m * (Real.sqrt 2 * η +
          Real.sqrt 3 * (s_err / Real.sqrt ((2 * m : ℕ) : ℝ))) := by
            gcongr
        _ = 2 * Real.sqrt 2 * Real.sqrt m * η +
              2 * Real.sqrt m * (Real.sqrt 3 * (s_err / Real.sqrt ((2 * m : ℕ) : ℝ))) := by ring
        _ = 2 * Real.sqrt 2 * Real.sqrt m * η + Real.sqrt 6 * s_err := by rw [hcoeff_s]
    have hcancel : 4 * Real.sqrt m * (η + s_err / Real.sqrt m) =
        4 * Real.sqrt m * η + 4 * s_err := by
      field_simp [hsqrtm_pos.ne']
    rw [hcancel]
    have ht1 : 2 * Real.sqrt 2 * Real.sqrt m * η ≤ 4 * Real.sqrt m * η := by
      have h4 : 2 * Real.sqrt 2 ≤ 4 := by linarith
      calc 2 * Real.sqrt 2 * Real.sqrt m * η = (2 * Real.sqrt 2) * (Real.sqrt m * η) := by ring
        _ ≤ 4 * (Real.sqrt m * η) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = 4 * Real.sqrt m * η := by ring
    have ht2 : (Real.sqrt 6 + 1) * s_err ≤ 4 * s_err := by nlinarith
    linarith
  exact ⟨hres1, hres2⟩

private lemma stechkin_shell_sum_le {S : Type*} [Fintype S] [DecidableEq S]
    {N M : ℕ} (hM : 1 ≤ M) (e : Fin N ≃ S) {w : S → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hmono : ∀ i j : Fin N, i ≤ j → w (e j) ≤ w (e i))
    {s_err : ℝ}
    (htail_B0 :
      ∑ k ∈ ((Finset.univ.filter fun i : Fin N ↦ i.val < M).map e.toEmbedding)ᶜ, w k ≤ s_err) :
    let B : ℕ → Finset S := fun r ↦
      (Finset.univ.filter fun i : Fin N ↦ r * M ≤ i.val ∧ i.val < (r + 1) * M).map e.toEmbedding
    ∑ r ∈ Finset.Ico 2 (N + 2), Real.sqrt (∑ k ∈ B r, w k ^ 2) ≤ s_err / Real.sqrt M := by
  intro B
  have hB0_eq : B 0 = (Finset.univ.filter fun i : Fin N ↦ i.val < M).map e.toEmbedding := by
    ext k; simp [B]
  have hB_card_le : ∀ r, (B r).card ≤ M := by
    intro r
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun i : Fin N ↦ r * M ≤ i.val ∧ i.val < (r + 1) * M).card ≤
        (Finset.Ico (r * M) ((r + 1) * M)).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ i.val) (fun i hi ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext h)
      exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
    simpa [Nat.card_Ico, add_mul] using hbij
  have hB_disj : Set.PairwiseDisjoint (↑(Finset.range (N + 2))) B := by
    intro r₁ _ r₂ _ hne
    change Disjoint (B r₁) (B r₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rcases Finset.mem_map.mp hk₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hk₂ with ⟨i₂, hi₂, heq⟩
    have hi_eq : i₁ = i₂ := e.injective heq.symm
    subst hi_eq
    have ⟨ha₁, hb₁⟩ := (Finset.mem_filter.mp hi₁).2
    have ⟨ha₂, hb₂⟩ := (Finset.mem_filter.mp hi₂).2
    have hdiv₁ : i₁.val / M = r₁ := Nat.div_eq_of_lt_le ha₁ hb₁
    have hdiv₂ : i₁.val / M = r₂ := Nat.div_eq_of_lt_le ha₂ hb₂
    exact hne (hdiv₁.symm.trans hdiv₂)
  have hshell_l2 : ∀ r ∈ Finset.Ico 2 (N + 2),
      Real.sqrt (∑ k ∈ B r, w k ^ 2) ≤ (1 / Real.sqrt M) * ∑ k' ∈ B (r - 1), w k' := by
    intro r hr
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
    refine stechkin_block_bound (B (r - 1)) (B r) hw hM ?_ (hB_card_le r) ?_
    · intro hne
      rcases hne with ⟨k, hk⟩
      rcases Finset.mem_map.mp hk with ⟨i, hi, _⟩
      have hi_ge : r * M ≤ i.val := (Finset.mem_filter.mp hi).2.1
      have hrm_le : r * M ≤ N := le_trans hi_ge (Nat.le_of_lt i.isLt)
      rw [Finset.card_map]
      have hbij :
          (Finset.univ.filter fun j : Fin N ↦
              (r - 1) * M ≤ j.val ∧ j.val < (r - 1 + 1) * M).card =
            (Finset.Ico ((r - 1) * M) (r * M)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun a ha ↦ ?_)
        · have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h2
          exact Finset.mem_Ico.mpr ⟨h1, h2⟩
        · have ⟨h1, h2⟩ := Finset.mem_Ico.mp ha
          refine ⟨⟨a, lt_of_lt_of_le h2 hrm_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, rfl⟩
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact h2
      rw [hbij, Nat.card_Ico]
      have : (r - 1) * M + M = r * M := by
        rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    · intro k hk k' hk'
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hk' with ⟨j, hj, rfl⟩
      have hi_ge : r * M ≤ i.val := (Finset.mem_filter.mp hi).2.1
      have hj_lt : j.val < (r - 1 + 1) * M := (Finset.mem_filter.mp hj).2.2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hj_lt
      exact hmono j i (show j.val ≤ i.val by omega)
  have h1 : ∑ r ∈ Finset.Ico 2 (N + 2), Real.sqrt (∑ k ∈ B r, w k ^ 2) ≤
      (1 / Real.sqrt M) * ∑ r ∈ Finset.Ico 2 (N + 2), ∑ k' ∈ B (r - 1), w k' := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hshell_l2
  have hshift : ∑ r ∈ Finset.Ico 2 (N + 2), ∑ k' ∈ B (r - 1), w k' =
      ∑ r ∈ Finset.Ico 1 (N + 1), ∑ k' ∈ B r, w k' := by
    refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
    · have ⟨h1, h2⟩ := Finset.mem_Ico.mp hr
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have h1 := (Finset.mem_Ico.mp hr₁).1
      have h2 := (Finset.mem_Ico.mp hr₂).1
      omega
    · have ⟨h1, h2⟩ := Finset.mem_Ico.mp hb
      exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsub_compl : (Finset.Ico 1 (N + 1)).biUnion B ⊆ (B 0)ᶜ := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨r, hr, hkr⟩
    rw [Finset.mem_compl]
    have hdisj : Disjoint (B r) (B 0) :=
      hB_disj (Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hr).2; omega))
        (Finset.mem_range.mpr (by omega))
        (by have := (Finset.mem_Ico.mp hr).1; omega)
    exact Finset.disjoint_left.mp hdisj hkr
  have hsum_compl : ∑ r ∈ Finset.Ico 1 (N + 1), ∑ k' ∈ B r, w k' ≤ ∑ k' ∈ (B 0)ᶜ, w k' := by
    rw [← Finset.sum_biUnion (hB_disj.subset fun r hr ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hr).2; omega))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_compl fun _ _ _ ↦ hw _
  calc ∑ r ∈ Finset.Ico 2 (N + 2), Real.sqrt (∑ k ∈ B r, w k ^ 2)
      ≤ (1 / Real.sqrt M) * ∑ r ∈ Finset.Ico 2 (N + 2), ∑ k' ∈ B (r - 1), w k' := h1
    _ = (1 / Real.sqrt M) * ∑ r ∈ Finset.Ico 1 (N + 1), ∑ k' ∈ B r, w k' := by rw [hshift]
    _ ≤ (1 / Real.sqrt M) * ∑ k' ∈ (B 0)ᶜ, w k' :=
        mul_le_mul_of_nonneg_left hsum_compl (by positivity)
    _ ≤ (1 / Real.sqrt M) * s_err := by
        rw [hB0_eq]; exact mul_le_mul_of_nonneg_left htail_B0 (by positivity)
    _ = s_err / Real.sqrt M := by ring

/-- **Stechkin Shelling Recovery Theorem** on `UnitAddTorus ι`: if the point set `pts` provides
a `4m`-sparse `L²` universal sampling discretization for the Fourier system on `S`, then any
trigonometric polynomial with coefficients `c : S → ℂ`, small empirical `L²` norm at `pts`, and
small best `2m`-term `ℓ¹` tail satisfies explicit `ℓ²` and `ℓ¹` coefficient bounds. -/
theorem trigPoly_l2_and_l1_le_of_isSparseLpUniversalDiscretization
    (S : Finset (ι → ℤ)) {n m : ℕ} (hm : 1 ≤ m)
    {pts : Fin n → UnitAddTorus ι}
    (hdisc : MeasureTheory.IsSparseLpUniversalDiscretization
      (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus ι)) 2
      (fun (k : S) (x : UnitAddTorus ι) ↦ mFourier k.val x) (4 * m) pts)
    (c : S → ℂ) {η s_err : ℝ} (hη : 0 ≤ η) (hs_err : 0 ≤ s_err)
    (hsamp : (1 / (n : ℝ)) * ∑ j : Fin n, ‖∑ k : S, c k * mFourier k.val (pts j)‖ ^ 2 ≤ η ^ 2)
    (htail : ∃ T₀ : Finset S, T₀.card ≤ 2 * m ∧ ∑ k ∈ T₀ᶜ, ‖c k‖ ≤ s_err) :
    Real.sqrt (∑ k : S, ‖c k‖ ^ 2) ≤ 2 * (η + s_err / Real.sqrt m) ∧
    ∑ k : S, ‖c k‖ ≤ 4 * Real.sqrt m * (η + s_err / Real.sqrt m) := by
  classical
  by_cases hSempty : S = ∅
  · subst hSempty
    have : IsEmpty ({k : ι → ℤ // k ∈ (∅ : Finset (ι → ℤ))}) :=
      ⟨fun x ↦ Finset.notMem_empty x.val x.property⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.sqrt_zero]
    exact ⟨by positivity, by positivity⟩
  set N := Fintype.card S
  have hNpos : 0 < N := by
    change 0 < Fintype.card S
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hSempty)
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  set D : S → UnitAddTorus ι → ℂ := fun k x ↦ mFourier k.val x
  have horth : MeasureTheory.IsOrthonormalSystem (volume : Measure (UnitAddTorus ι)) D :=
    mFourier_isOrthonormalSystem S
  rcases MeasureTheory.isSparseLpUniversalDiscretization_iff.mp hdisc with ⟨hn0, hdisc_bd⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  set M := 2 * m
  have hM1 : 1 ≤ M := by omega
  let e0 : Fin N ≃ S := (Fintype.equivFin S).symm
  let σ : Equiv.Perm (Fin N) := Tuple.sort (fun i : Fin N ↦ OrderDual.toDual ‖c (e0 i)‖)
  let e : Fin N ≃ S := σ.trans e0
  have hmono : ∀ i j : Fin N, i ≤ j → ‖c (e j)‖ ≤ ‖c (e i)‖ := fun i j hij ↦
    Tuple.monotone_sort (fun i : Fin N ↦ OrderDual.toDual ‖c (e0 i)‖) hij
  let B : ℕ → Finset S := fun r ↦
    (Finset.univ.filter fun i : Fin N ↦ r * M ≤ i.val ∧ i.val < (r + 1) * M).map e.toEmbedding
  let S0 : Finset S := (Finset.univ.filter fun i : Fin N ↦ i.val < 2 * M).map e.toEmbedding
  let R : Finset ℕ := Finset.Ico 2 (N + 2)
  have hB_card_le : ∀ r, (B r).card ≤ M := by
    intro r
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun i : Fin N ↦ r * M ≤ i.val ∧ i.val < (r + 1) * M).card ≤
        (Finset.Ico (r * M) ((r + 1) * M)).card :=
      Finset.card_le_card_of_injOn (fun i ↦ i.val)
        (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    simpa [Nat.card_Ico, add_mul] using hbij
  have hS0_card_le : S0.card ≤ 4 * m := by
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < 2 * M).card ≤
        (Finset.range (2 * M)).card :=
      Finset.card_le_card_of_injOn (fun i ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Finset.card_range] at hbij
    omega
  have hB_disj_R : Set.PairwiseDisjoint (↑R) B := by
    intro r₁ _ r₂ _ hne
    change Disjoint (B r₁) (B r₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rcases Finset.mem_map.mp hk₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_map.mp hk₂ with ⟨i₂, hi₂, heq⟩
    have hi_eq : i₁ = i₂ := e.injective heq.symm
    subst hi_eq
    have ⟨ha₁, hb₁⟩ := (Finset.mem_filter.mp hi₁).2
    have ⟨ha₂, hb₂⟩ := (Finset.mem_filter.mp hi₂).2
    have hdiv₁ : i₁.val / M = r₁ := Nat.div_eq_of_lt_le ha₁ hb₁
    have hdiv₂ : i₁.val / M = r₂ := Nat.div_eq_of_lt_le ha₂ hb₂
    exact hne (hdiv₁.symm.trans hdiv₂)
  have hS0_disj_R : Disjoint S0 (R.biUnion B) := by
    rw [Finset.disjoint_left]
    intro k hk0 hkR
    rcases Finset.mem_map.mp hk0 with ⟨i, hi, rfl⟩
    rcases Finset.mem_biUnion.mp hkR with ⟨r, hr, hkr⟩
    rcases Finset.mem_map.mp hkr with ⟨j, hj, heq⟩
    have hij : j = i := e.injective heq
    subst hij
    have hi_lt : j.val < 2 * M := (Finset.mem_filter.mp hi).2
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
    have hj_ge : r * M ≤ j.val := (Finset.mem_filter.mp hj).2.1
    have : 2 * M ≤ r * M := Nat.mul_le_mul_right M hr2
    omega
  have huniv_eq : (Finset.univ : Finset S) = S0 ∪ R.biUnion B := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff]
    set i := e.symm k
    by_cases hlt : i.val < 2 * M
    · left
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        e.apply_symm_apply k⟩
    · right
      refine ⟨i.val / M, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by omega)
      · have : i.val / M ≤ i.val := Nat.div_le_self _ _
        omega
      · refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          e.apply_symm_apply k⟩
        · exact Nat.div_mul_le_self i.val M
        · rw [add_mul, one_mul]
          exact Nat.lt_div_mul_add (by omega : 0 < M)
  let v : (UnitAddTorus ι → ℂ) →ₗ[ℂ] WithLp 2 (Fin n → ℂ) :=
    { toFun := fun g ↦ WithLp.toLp 2
        (fun j : Fin n ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * g (pts j))
      map_add' := fun g₁ g₂ ↦ by ext j; simp [mul_add]
      map_smul' := fun a g ↦ by ext j; simp [mul_left_comm] }
  have hv_norm_sq : ∀ g : UnitAddTorus ι → ℂ,
      ‖v g‖ ^ 2 = (1 / (n : ℝ)) * ∑ j : Fin n, ‖g (pts j)‖ ^ 2 := by
    intro g
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ j : Fin n, ‖v g j‖ ^ 2 = (1 / (n : ℝ)) * ‖g (pts j)‖ ^ 2 := by
      intro j
      change ‖(((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * g (pts j)‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow,
        inv_pow, Real.sq_sqrt hn_pos.le, one_div]
    simp_rw [hterm, ← Finset.mul_sum]
  let poly : Finset S → UnitAddTorus ι → ℂ := fun J x ↦ ∑ k ∈ J, c k * D k x
  have hpoly_disc : ∀ {J : Finset S}, J.card ≤ 4 * m →
      (1 / 2 : ℝ) * ∑ k ∈ J, ‖c k‖ ^ 2 ≤ ‖v (poly J)‖ ^ 2 ∧
      ‖v (poly J)‖ ^ 2 ≤ (3 / 2 : ℝ) * ∑ k ∈ J, ‖c k‖ ^ 2 := by
    intro J hJ
    have hmem : poly J ∈ MeasureTheory.sparseSet D (4 * m) :=
      sparse_trigPoly_mem_sparseSet S c hJ
    have ⟨hlo, hhi⟩ := hdisc_bd (poly J) hmem
    have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hfun : poly J = ∑ k ∈ J, c k • D k := by
      ext x; simp [poly, Finset.sum_apply, smul_eq_mul]
    have hl2 : MeasureTheory.lpNorm (poly J) 2 volume ^ 2 = ∑ k ∈ J, ‖c k‖ ^ 2 := by
      rw [hfun]; exact MeasureTheory.isOrthonormalSystem_iff.mp horth J c
    rw [hof2] at hlo hhi
    simp only [Real.rpow_two] at hlo hhi
    rw [hl2] at hlo hhi
    rw [hv_norm_sq (poly J)]
    exact ⟨hlo, hhi⟩
  have htail_B0 :
      ∑ k ∈ ((Finset.univ.filter fun i : Fin N ↦ i.val < M).map e.toEmbedding)ᶜ, ‖c k‖ ≤
        s_err := by
    rcases htail with ⟨T₀, hT₀_card, hT₀_sum⟩
    exact (best_tail_le hM1 e (fun k ↦ norm_nonneg (c k)) hmono hT₀_card).trans hT₀_sum
  set T : ℝ := ∑ r ∈ R, Real.sqrt (∑ k ∈ B r, ‖c k‖ ^ 2)
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hT_le : T ≤ s_err / Real.sqrt M :=
    stechkin_shell_sum_le hM1 e (fun k ↦ norm_nonneg (c k)) hmono htail_B0
  have hpoly_decomp : poly Finset.univ = poly S0 + ∑ r ∈ R, poly (B r) := by
    ext x
    simp only [poly, Pi.add_apply, Finset.sum_apply]
    rw [huniv_eq, Finset.sum_union hS0_disj_R, Finset.sum_biUnion hB_disj_R]
  have hv_S0_eq : v (poly S0) = v (poly Finset.univ) - ∑ r ∈ R, v (poly (B r)) := by
    have h := congrArg v hpoly_decomp
    rw [map_add, map_sum] at h
    exact eq_sub_of_add_eq h.symm
  have hv_univ : ‖v (poly Finset.univ)‖ ≤ η := by
    have hsq : ‖v (poly Finset.univ)‖ ^ 2 ≤ η ^ 2 := by rw [hv_norm_sq]; exact hsamp
    nlinarith [norm_nonneg (v (poly Finset.univ))]
  have hv_Br : ∀ r ∈ R,
      ‖v (poly (B r))‖ ≤ Real.sqrt (3 / 2) * Real.sqrt (∑ k ∈ B r, ‖c k‖ ^ 2) := by
    intro r _
    have hhi := (hpoly_disc (le_trans (hB_card_le r) (by omega))).2
    calc ‖v (poly (B r))‖ = Real.sqrt (‖v (poly (B r))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((3 / 2 : ℝ) * ∑ k ∈ B r, ‖c k‖ ^ 2) := Real.sqrt_le_sqrt hhi
      _ = Real.sqrt (3 / 2) * Real.sqrt (∑ k ∈ B r, ‖c k‖ ^ 2) := Real.sqrt_mul (by positivity) _
  have hv_S0_le : ‖v (poly S0)‖ ≤ η + Real.sqrt (3 / 2) * T := by
    calc ‖v (poly S0)‖
        = ‖v (poly Finset.univ) - ∑ r ∈ R, v (poly (B r))‖ := by rw [hv_S0_eq]
      _ ≤ ‖v (poly Finset.univ)‖ + ‖∑ r ∈ R, v (poly (B r))‖ := norm_sub_le _ _
      _ ≤ η + ∑ r ∈ R, ‖v (poly (B r))‖ := add_le_add hv_univ (norm_sum_le _ _)
      _ ≤ η + ∑ r ∈ R, Real.sqrt (3 / 2) * Real.sqrt (∑ k ∈ B r, ‖c k‖ ^ 2) := by
          gcongr with r hr; exact hv_Br r hr
      _ = η + Real.sqrt (3 / 2) * T := by rw [← Finset.mul_sum]
  have hS0_l2 : Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) ≤ Real.sqrt 2 * η + Real.sqrt 3 * T := by
    have hsq : ∑ k ∈ S0, ‖c k‖ ^ 2 ≤ 2 * ‖v (poly S0)‖ ^ 2 := by
      linarith [(hpoly_disc hS0_card_le).1]
    have h23 : Real.sqrt 2 * Real.sqrt (3 / 2) = Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by positivity)]; norm_num
    calc Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2)
        ≤ Real.sqrt (2 * ‖v (poly S0)‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * ‖v (poly S0)‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt 2 * (η + Real.sqrt (3 / 2) * T) :=
          mul_le_mul_of_nonneg_left hv_S0_le (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * η + Real.sqrt 3 * T := by rw [mul_add, ← mul_assoc, h23]
  have hl2_comb : Real.sqrt (∑ k : S, ‖c k‖ ^ 2) ≤ Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) + T := by
    have hsum_sq_split : ∑ k : S, ‖c k‖ ^ 2 =
        (∑ k ∈ S0, ‖c k‖ ^ 2) + ∑ r ∈ R, ∑ k ∈ B r, ‖c k‖ ^ 2 := by
      rw [huniv_eq, Finset.sum_union hS0_disj_R, Finset.sum_biUnion hB_disj_R]
    have htail_sq : ∑ r ∈ R, ∑ k ∈ B r, ‖c k‖ ^ 2 ≤ T ^ 2 := by
      have hrewrite : ∑ r ∈ R, ∑ k ∈ B r, ‖c k‖ ^ 2 =
          ∑ r ∈ R, (Real.sqrt (∑ k ∈ B r, ‖c k‖ ^ 2)) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
      rw [hrewrite]
      exact sum_sq_le_sq_sum R fun r _ ↦ Real.sqrt_nonneg _
    have hsq_le : ∑ k : S, ‖c k‖ ^ 2 ≤ (Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) + T) ^ 2 := by
      rw [hsum_sq_split, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      nlinarith [Real.sqrt_nonneg (∑ k ∈ S0, ‖c k‖ ^ 2)]
    calc Real.sqrt (∑ k : S, ‖c k‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) + T) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) + T :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hT_nonneg)
  have hS0_l1 : ∑ k ∈ S0, ‖c k‖ ≤ 2 * Real.sqrt m * Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) := by
    have hcs_sq : (∑ k ∈ S0, ‖c k‖) ^ 2 ≤ (S0.card : ℝ) * ∑ k ∈ S0, ‖c k‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard_le : (S0.card : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hS0_card_le
    have hsq_le : (∑ k ∈ S0, ‖c k‖) ^ 2 ≤ (4 * (m : ℝ)) * ∑ k ∈ S0, ‖c k‖ ^ 2 :=
      hcs_sq.trans (mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc ∑ k ∈ S0, ‖c k‖
        = Real.sqrt ((∑ k ∈ S0, ‖c k‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm
      _ ≤ Real.sqrt ((4 * (m : ℝ)) * ∑ k ∈ S0, ‖c k‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (4 * (m : ℝ)) * Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = 2 * Real.sqrt m * Real.sqrt (∑ k ∈ S0, ‖c k‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), hsqrt4]
  have hS0c_le : ∑ k ∈ S0ᶜ, ‖c k‖ ≤ s_err := by
    have hsub : ((Finset.univ.filter fun i : Fin N ↦ i.val < M).map e.toEmbedding) ⊆ S0 := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨i, hi, rfl⟩
      have hi_lt : i.val < M := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.mpr hsub)
      fun _ _ _ ↦ norm_nonneg _).trans htail_B0
  have hsplit_l1 : ∑ k : S, ‖c k‖ = (∑ k ∈ S0, ‖c k‖) + ∑ k ∈ S0ᶜ, ‖c k‖ :=
    (Finset.sum_add_sum_compl S0 (fun k ↦ ‖c k‖)).symm
  rw [hsplit_l1]
  exact stechkin_l2_l1_algebra hm hη hs_err hT_le hS0_l2 hl2_comb hS0_l1 hS0c_le

/-! ### Part 3: `L²` + `L^∞` → `L^q` Interpolation on `UnitAddTorus ι` -/

/-- `L²` + `L^∞` → `L^q` interpolation on `UnitAddTorus ι` for `2 ≤ q ≤ ∞`: if `‖g‖_{L²} ≤ A`
and `‖g‖_{L^∞} ≤ √m_val * A` with `m_val ≥ 1` and `A ≥ 0`, then
`‖g‖_{L^q} ≤ m_val ^ (1/2 - 1/q) * A` (with `1/∞ := 0`). -/
theorem enorm_toLp_le_of_l2_linfty
    (g : C(UnitAddTorus ι, ℂ)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q)
    {A m_val : ℝ} (hA : 0 ≤ A) (hm : 1 ≤ m_val)
    (hl2 : MeasureTheory.eLpNorm (g : UnitAddTorus ι → ℂ) 2 MeasureTheory.volume ≤
      ENNReal.ofReal A)
    (hlinf : ∀ x : UnitAddTorus ι, ‖g x‖ ≤ Real.sqrt m_val * A) :
    let p : ℝ := if q = ⊤ then 0 else 1 / q.toReal
    ‖ContinuousMap.toLp q (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus ι)) ℂ g‖ₑ ≤
      ENNReal.ofReal (m_val ^ (1 / 2 - p) * A) := by
  intro p
  have hm_pos : 0 < m_val := by linarith
  have htoLp_eq :
      ‖ContinuousMap.toLp q (volume : Measure (UnitAddTorus ι)) ℂ g‖ₑ =
        MeasureTheory.eLpNorm (g : UnitAddTorus ι → ℂ) q volume := by
    rw [Lp.eNorm_def]
    exact MeasureTheory.eLpNorm_congr_ae (ContinuousMap.coeFn_toLp volume g)
  rw [htoLp_eq]
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hg0 : (g : UnitAddTorus ι → ℂ) = 0 := by
      ext x
      have hx := hlinf x
      simp only [mul_zero] at hx
      exact norm_le_zero_iff.mp hx
    rw [hg0, MeasureTheory.eLpNorm_zero]
    exact bot_le
  · by_cases hqtop : q = ⊤
    · subst hqtop
      have hp0 : p = 0 := by simp [p]
      rw [hp0, sub_zero, ← Real.sqrt_eq_rpow]
      have hbound : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)),
          ‖(g : UnitAddTorus ι → ℂ) x‖ ≤ Real.sqrt m_val * A :=
        Filter.Eventually.of_forall hlinf
      simpa using MeasureTheory.eLpNorm_le_of_ae_bound g.continuous.aestronglyMeasurable hbound
    · have hp_eq : p = 1 / q.toReal := by simp [p, hqtop]
      have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hq)
      have hr2 : (2 : ℝ) ≤ q.toReal := by
        have h := ENNReal.toReal_mono hqtop hq
        simpa using h
      have hr_pos : 0 < q.toReal := by linarith
      have hr2_nonneg : 0 ≤ q.toReal - 2 := by linarith
      have hq_def : MeasureTheory.eLpNorm (g : UnitAddTorus ι → ℂ) q volume =
          (∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
        MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
          g.continuous.aestronglyMeasurable
      have h2_def : MeasureTheory.eLpNorm (g : UnitAddTorus ι → ℂ) 2 volume =
          (∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa using MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          g.continuous.aestronglyMeasurable
      have hl2_sq : ∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (A ^ (2 : ℝ)) := by
        have h1 : (MeasureTheory.eLpNorm (g : UnitAddTorus ι → ℂ) 2 volume) ^ (2 : ℝ) ≤
            (ENNReal.ofReal A) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hl2 (by positivity)
        rw [h2_def, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
          ENNReal.rpow_one] at h1
        rwa [ENNReal.ofReal_rpow_of_nonneg hA_pos.le (by positivity)] at h1
      have hlinf_e : ∀ x : UnitAddTorus ι,
          ‖g x‖ₑ ≤ ENNReal.ofReal (Real.sqrt m_val * A) := fun x ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hlinf x)
      have hpt : ∀ x : UnitAddTorus ι,
          ‖g x‖ₑ ^ q.toReal ≤
            ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((Real.sqrt m_val * A) ^ (q.toReal - 2)) := by
        intro x
        calc ‖g x‖ₑ ^ q.toReal
            = ‖g x‖ₑ ^ ((2 : ℝ) + (q.toReal - 2)) := by congr 1; ring
          _ = ‖g x‖ₑ ^ (2 : ℝ) * ‖g x‖ₑ ^ (q.toReal - 2) :=
              ENNReal.rpow_add_of_nonneg (2 : ℝ) (q.toReal - 2) (by positivity) hr2_nonneg
          _ ≤ ‖g x‖ₑ ^ (2 : ℝ) * (ENNReal.ofReal (Real.sqrt m_val * A)) ^ (q.toReal - 2) := by
              gcongr; exact hlinf_e x
          _ = ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((Real.sqrt m_val * A) ^ (q.toReal - 2)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr2_nonneg]
      have hint_le : ∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ q.toReal ≤
          ENNReal.ofReal (A ^ (2 : ℝ) * (Real.sqrt m_val * A) ^ (q.toReal - 2)) := by
        calc ∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ q.toReal
            ≤ ∫⁻ x : UnitAddTorus ι,
                ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((Real.sqrt m_val * A) ^ (q.toReal - 2)) :=
              lintegral_mono hpt
          _ = (∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ (2 : ℝ)) *
                ENNReal.ofReal ((Real.sqrt m_val * A) ^ (q.toReal - 2)) :=
              lintegral_mul_const _ (g.continuous.eNorm.measurable.pow_const _)
          _ ≤ ENNReal.ofReal (A ^ (2 : ℝ)) *
                ENNReal.ofReal ((Real.sqrt m_val * A) ^ (q.toReal - 2)) := by gcongr
          _ = ENNReal.ofReal (A ^ (2 : ℝ) * (Real.sqrt m_val * A) ^ (q.toReal - 2)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      rw [hq_def, hp_eq]
      calc (∫⁻ x : UnitAddTorus ι, ‖g x‖ₑ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (ENNReal.ofReal (A ^ (2 : ℝ) * (Real.sqrt m_val * A) ^ (q.toReal - 2))) ^
              (1 / q.toReal) :=
            ENNReal.rpow_le_rpow hint_le (by positivity)
        _ = ENNReal.ofReal
              ((A ^ (2 : ℝ) * (Real.sqrt m_val * A) ^ (q.toReal - 2)) ^ (1 / q.toReal)) :=
            (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity))
        _ = ENNReal.ofReal (m_val ^ (1 / 2 - 1 / q.toReal) * A) := by
            congr 1
            rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hA_pos.le,
              ← Real.rpow_mul hm_pos.le, ← mul_assoc, mul_comm (A ^ (2 : ℝ)),
              mul_assoc, ← Real.rpow_add hA_pos, show (2 : ℝ) + (q.toReal - 2) = q.toReal by ring,
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hA_pos.le]
            have hexp1 : 1 / 2 * (q.toReal - 2) * (1 / q.toReal) = 1 / 2 - 1 / q.toReal := by
              field_simp [hr_pos.ne']
            have hexp2 : q.toReal * (1 / q.toReal) = 1 := by field_simp [hr_pos.ne']
            rw [hexp1, hexp2, Real.rpow_one]

end PaperLib.UnitAddTorus

end
