module

public import PaperLib.Analysis.TorusSobolev.Fractional

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Fejer
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Real-Order Periodic Sobolev Spaces on the Unit Torus: Embedding and Smoothness

Supercritical Sobolev embedding $H^s(\mathbb{T}^d) \hookrightarrow C^k(\mathbb{T}^d)$ for
$s > d/2 + k$, sharpness at the critical threshold $s = d/2 + k$ ($d \ge 1$), and exact
characterization of smooth functions
$C^\infty(\mathbb{T}^d) = \bigcap_{s \in \mathbb{R}} H^s(\mathbb{T}^d)$
on `UnitAddTorus d = (ℝ / ℤ)^d` (`[Fintype d]`).

## Main declarations

* `UnitAddTorus.summable_torusBracketSq_rpow_neg`: lattice summability of
  `torusBracketSq k ^ (-r)` for `(Fintype.card d : ℝ) / 2 < r`.
* `UnitAddTorus.summable_one_add_norm_pow_mul_norm_mFourierCoeff`,
  `UnitAddTorus.tsum_one_add_norm_pow_mul_norm_mFourierCoeff_le`: absolute polynomial Fourier
  summability and explicit Cauchy–Schwarz bound for `(k : ℝ) + (Fintype.card d : ℝ) / 2 < s`.
* `UnitAddTorus.sobolevRep`, `UnitAddTorus.sobolevRep_def`, `UnitAddTorus.sobolevRep_apply`,
  `UnitAddTorus.sobolevRep_add`, `UnitAddTorus.sobolevRep_smul`,
  `UnitAddTorus.continuous_sobolevRep`, `UnitAddTorus.mFourierCoeff_sobolevRep`,
  `UnitAddTorus.sobolevRep_ae_eq`, `UnitAddTorus.norm_sobolevRep_le`,
  `UnitAddTorus.contDiff_sobolevRep_lift`, `UnitAddTorus.exists_contDiff_eq_ae_of_memFracSobolev`,
  `UnitAddTorus.exists_norm_iteratedFDeriv_sobolevRep_le`,
  `UnitAddTorus.FracSobolev.toContinuousMapCLM`,
  `UnitAddTorus.FracSobolev.toContinuousMapCLM_apply`,
  `UnitAddTorus.FracSobolev.toContinuousMapCLM_ae_eq`,
  `UnitAddTorus.FracSobolev.toContinuousMapCLM_injective`,
  `UnitAddTorus.FracSobolev.norm_toContinuousMapCLM_le`: canonical Fourier representative
  $u_{\mathrm{rep}}$, $C^k$ periodic lift regularity, uniform derivative bounds, and the
  continuous injective embedding `FracSobolev d s →L[ℂ] C(UnitAddTorus d, ℂ)`.
* `UnitAddTorus.exists_memFracSobolev_critical_not_ae_contDiff`,
  `UnitAddTorus.exists_memFracSobolev_half_card_not_ae_continuous`,
  `UnitAddTorus.exists_memFracSobolev_one_finTwo_not_ae_continuous`: sharpness counterexamples at
  the critical order $s = d/2 + k$ (`Nonempty d`).
* `UnitAddTorus.exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev`,
  `UnitAddTorus.exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev_nat`,
  `UnitAddTorus.mem_smoothFunctions_iff_forall_memFracSobolev_coeff`: exact characterization of
  `TauCeti.UnitAddTorus.smoothFunctions d` via all real (or integer) Sobolev orders.

## References

* Sally Zhu, Zhenhao Li, *On the Smoothness and Regularity of the Chess Billiard Flow and the
  Poincaré Problem*, arXiv:2210.13384 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

namespace UnitAddTorus

/-! ### 1. Internal `Lp` Fourier Helpers and Series Cauchy–Schwarz -/

section Helpers

variable {d : Type*} [Fintype d]

private theorem mFourierCoeff_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : UnitAddTorus d → E} (h : f =ᵐ[volume] g) (k : d → ℤ) :
    mFourierCoeff f k = mFourierCoeff g k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

private theorem mFourierCoeff_add_lp (f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_add f g)]
  exact mFourierCoeff_add
    ((Lp.memLp f).integrable one_le_two) ((Lp.memLp g).integrable one_le_two) k

private theorem mFourierCoeff_smul_lp (c : ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (k : d → ℤ) : mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [mFourierCoeff_congr_ae (Lp.coeFn_smul c f), mFourierCoeff_smul, smul_eq_mul]

private theorem summable_and_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {a b : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha : Summable fun i ↦ a i ^ 2) (hb : Summable fun i ↦ b i ^ 2) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hbound : ∀ S : Finset ι,
      ∑ i ∈ S, a i * b i ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := fun S ↦ by
    refine (Real.sum_mul_le_sqrt_mul_sqrt S a b).trans ?_
    gcongr
    · exact ha.sum_le_tsum S fun _ _ ↦ sq_nonneg _
    · exact hb.sum_le_tsum S fun _ _ ↦ sq_nonneg _
  exact ⟨summable_of_sum_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) hbound,
    Real.tsum_le_of_sum_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i)) hbound⟩

end Helpers

/-! ### 2. Supercritical Lattice Summability and Absolute Fourier Bounds -/

section LatticeSummability

variable {d : Type*} [Fintype d]

/-- **Lattice summability of inverse Sobolev weights**: for `(Fintype.card d : ℝ) / 2 < r`,
`∑' k : d → ℤ, torusBracketSq k ^ (-r)` converges. -/
theorem summable_torusBracketSq_rpow_neg {r : ℝ} (hr : (Fintype.card d : ℝ) / 2 < r) :
    Summable fun k : d → ℤ ↦ torusBracketSq k ^ (-r) := by
  have hcard : -(2 * r) < -(Fintype.card d : ℝ) := by linarith
  have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hr
  refine Summable.of_norm_bounded_eventually (TauCeti.summable_pi_int_norm_rpow (-(2 * r)) hcard) ?_
  filter_upwards [(Set.finite_singleton (0 : d → ℤ)).compl_mem_cofinite] with k hk
  have hnpos : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hbr : ‖k‖ ^ (2 : ℕ) ≤ torusBracketSq k :=
    (le_add_of_nonneg_left zero_le_one).trans (one_add_norm_sq_le_torusBracketSq k)
  rw [Real.norm_of_nonneg (torusBracketSq_rpow_nonneg (-r) k)]
  refine (Real.rpow_le_rpow_of_nonpos (pow_pos hnpos 2) hbr (by linarith)).trans_eq ?_
  rw [← Real.rpow_natCast ‖k‖ 2, ← Real.rpow_mul hnpos.le]
  congr 1; ring

private theorem one_add_norm_pow_le_rpow_torusBracketSq (k : ℕ) (n : d → ℤ) :
    (1 + ‖n‖) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * torusBracketSq n ^ ((k : ℝ) / 2) := by
  have hsq : (1 + ‖n‖) ^ 2 ≤ 2 * torusBracketSq n := by
    have h1 : (1 + ‖n‖) ^ 2 ≤ 2 * (1 + ‖n‖ ^ 2) := by
      nlinarith [sq_nonneg (‖n‖ - 1)]
    exact h1.trans (mul_le_mul_of_nonneg_left (one_add_norm_sq_le_torusBracketSq n) zero_le_two)
  have hpow : ((1 + ‖n‖) ^ 2) ^ ((k : ℝ) / 2) ≤ (2 * torusBracketSq n) ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) hsq (by positivity)
  have hleft : ((1 + ‖n‖) ^ 2) ^ ((k : ℝ) / 2) = (1 + ‖n‖) ^ k := by
    rw [← Real.rpow_natCast (1 + ‖n‖) 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) := by norm_num; ring
    rw [hexp, Real.rpow_natCast]
  rw [hleft, Real.mul_rpow zero_le_two (torusBracketSq_pos n).le] at hpow
  exact hpow

private theorem one_add_norm_pow_mul_norm_le {s : ℝ} {k : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (n : d → ℤ) :
    (1 + ‖n‖) ^ k * ‖mFourierCoeff f n‖ ≤
      (2 : ℝ) ^ ((k : ℝ) / 2) *
        (torusBracketSq n ^ (-((s - k) / 2)) *
          (torusBracketSq n ^ (s / 2) * ‖mFourierCoeff f n‖)) := by
  have hpow := one_add_norm_pow_le_rpow_torusBracketSq k n
  have hbr : torusBracketSq n ^ ((k : ℝ) / 2) =
      torusBracketSq n ^ (-((s - k) / 2)) * torusBracketSq n ^ (s / 2) := by
    rw [← torusBracketSq_rpow_add]
    congr 1; ring
  calc (1 + ‖n‖) ^ k * ‖mFourierCoeff f n‖
      ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * torusBracketSq n ^ ((k : ℝ) / 2) * ‖mFourierCoeff f n‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = (2 : ℝ) ^ ((k : ℝ) / 2) *
          (torusBracketSq n ^ (-((s - k) / 2)) *
            (torusBracketSq n ^ (s / 2) * ‖mFourierCoeff f n‖)) := by
        rw [hbr]; ring

/-- **Absolute polynomial Fourier summability** in the supercritical regime
`(k : ℝ) + (Fintype.card d : ℝ) / 2 < s`. -/
theorem summable_one_add_norm_pow_mul_norm_mFourierCoeff {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) :
    Summable fun n : d → ℤ ↦ (1 + ‖n‖) ^ k * ‖mFourierCoeff f n‖ := by
  have hsumA : Summable fun n : d → ℤ ↦ (torusBracketSq n ^ (-((s - k) / 2))) ^ 2 := by
    refine (summable_torusBracketSq_rpow_neg (d := d) (r := s - k) (by linarith)).congr fun n ↦ ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos n).le]
    congr 1; ring
  have hsumB : Summable fun n : d → ℤ ↦ (torusBracketSq n ^ (s / 2) * ‖mFourierCoeff f n‖) ^ 2 := by
    refine ((memFracSobolev_iff s f).1 hf).congr fun n ↦ ?_
    rw [mul_pow, ← Real.rpow_two (torusBracketSq n ^ _),
      ← Real.rpow_mul (torusBracketSq_pos n).le]
    congr 2; ring
  have hcs := (summable_and_tsum_mul_le_sqrt_mul_sqrt
    (fun n ↦ torusBracketSq_rpow_nonneg (-((s - k) / 2)) n)
    (fun n ↦ mul_nonneg (torusBracketSq_rpow_nonneg (s / 2) n) (norm_nonneg _))
    hsumA hsumB).1
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ one_add_norm_pow_mul_norm_le f n) (hcs.mul_left ((2 : ℝ) ^ ((k : ℝ) / 2)))

/-- **Cauchy–Schwarz polynomial Fourier bound**: for `u : FracSobolev d s` with
`(k : ℝ) + (Fintype.card d : ℝ) / 2 < s`,
`∑' n, (1 + ‖n‖) ^ k * ‖mFourierCoeff u.val n‖ ≤ 2 ^ (k / 2) * M ^ (1 / 2) * ‖u‖`, where
`M = ∑' n, torusBracketSq n ^ (-(s - k))`. -/
theorem tsum_one_add_norm_pow_mul_norm_mFourierCoeff_le {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s) (u : FracSobolev d s) :
    ∑' n : d → ℤ, (1 + ‖n‖) ^ k * ‖mFourierCoeff u.val n‖ ≤
      (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-(s - k))) *
        ‖u‖ := by
  let a : (d → ℤ) → ℝ := fun n ↦ torusBracketSq n ^ (-((s - k) / 2))
  let b : (d → ℤ) → ℝ := fun n ↦ torusBracketSq n ^ (s / 2) * ‖mFourierCoeff u.val n‖
  have ha_sq : (fun n ↦ a n ^ 2) = fun n ↦ torusBracketSq n ^ (-(s - k)) := funext fun n ↦ by
    dsimp only [a]
    rw [← Real.rpow_two, ← Real.rpow_mul (torusBracketSq_pos n).le]
    congr 1; ring
  have hb_sq : (fun n ↦ b n ^ 2) = fun n ↦ torusBracketSq n ^ s * ‖mFourierCoeff u.val n‖ ^ 2 :=
    funext fun n ↦ by
      dsimp only [b]
      rw [mul_pow, ← Real.rpow_two (torusBracketSq n ^ _),
        ← Real.rpow_mul (torusBracketSq_pos n).le]
      congr 2; ring
  have hsumA : Summable fun n ↦ a n ^ 2 := by
    rw [ha_sq]; exact summable_torusBracketSq_rpow_neg (by linarith)
  have hsumB : Summable fun n ↦ b n ^ 2 := by
    rw [hb_sq]; exact (memFracSobolev_iff s u.val).1 u.mem
  obtain ⟨hsum_ab, hcs⟩ := summable_and_tsum_mul_le_sqrt_mul_sqrt
    (fun n ↦ torusBracketSq_rpow_nonneg _ n)
    (fun n ↦ mul_nonneg (torusBracketSq_rpow_nonneg _ n) (norm_nonneg _)) hsumA hsumB
  have hsum_lhs := summable_one_add_norm_pow_mul_norm_mFourierCoeff hs u.mem
  have hle : ∑' n : d → ℤ, (1 + ‖n‖) ^ k * ‖mFourierCoeff u.val n‖ ≤
      (2 : ℝ) ^ ((k : ℝ) / 2) * ∑' n : d → ℤ, a n * b n := by
    rw [← tsum_mul_left]
    exact hsum_lhs.tsum_le_tsum (fun n ↦ one_add_norm_pow_mul_norm_le u.val n)
      (hsum_ab.mul_left _)
  have hsqrtB : Real.sqrt (∑' n : d → ℤ, b n ^ 2) = ‖u‖ := by
    rw [hb_sq, (FracSobolev.hasSum_norm_sq u).tsum_eq, Real.sqrt_sq (norm_nonneg u)]
  calc ∑' n : d → ℤ, (1 + ‖n‖) ^ k * ‖mFourierCoeff u.val n‖
      ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * ∑' n : d → ℤ, a n * b n := hle
    _ ≤ (2 : ℝ) ^ ((k : ℝ) / 2) *
          (Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (2 : ℝ) ^ ((k : ℝ) / 2) * Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-(s - k))) *
          ‖u‖ := by
        rw [ha_sq, hsqrtB]; ring

end LatticeSummability

/-! ### 3. Canonical Fourier Representative `sobolevRep` and $C^k$ Embedding -/

section Representative

variable {d : Type*} [Fintype d]

/-- **Canonical Fourier representative** of `f : Lp ℂ 2 volume` on `UnitAddTorus d`, defined by
its Fourier series `∑' n : d → ℤ, mFourierCoeff f n * mFourier n z`. -/
def sobolevRep (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (z : UnitAddTorus d) : ℂ :=
  ∑' n : d → ℤ, mFourierCoeff f n * mFourier n z

/-- Definitional unfolding of `sobolevRep`. -/
theorem sobolevRep_def (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    sobolevRep f = fun z ↦ ∑' n : d → ℤ, mFourierCoeff f n * mFourier n z := by rfl

/-- Evaluation formula for `sobolevRep`. -/
@[simp, grind =]
theorem sobolevRep_apply (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) (z : UnitAddTorus d) :
    sobolevRep f z = ∑' n : d → ℤ, mFourierCoeff f n * mFourier n z := by rfl

private theorem summable_norm_mFourierCoeff_of_memFracSobolev {s : ℝ}
    (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) :
    Summable fun n : d → ℤ ↦ ‖mFourierCoeff f n‖ := by
  have hs0 : ((0 : ℕ) : ℝ) + (Fintype.card d : ℝ) / 2 < s := by simpa using hs
  simpa only [pow_zero, one_mul] using summable_one_add_norm_pow_mul_norm_mFourierCoeff hs0 hf

private theorem summable_sobolevRep_term {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f)
    (z : UnitAddTorus d) :
    Summable fun n : d → ℤ ↦ mFourierCoeff f n * mFourier n z := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_mFourier_apply, mul_one] using
    summable_norm_mFourierCoeff_of_memFracSobolev hs hf

/-- Additivity of `sobolevRep` for supercritical Sobolev functions. -/
theorem sobolevRep_add {s₁ s₂ : ℝ} (hs₁ : (Fintype.card d : ℝ) / 2 < s₁)
    (hs₂ : (Fintype.card d : ℝ) / 2 < s₂)
    {f g : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : MemFracSobolev s₁ f) (hg : MemFracSobolev s₂ g) (z : UnitAddTorus d) :
    sobolevRep (f + g) z = sobolevRep f z + sobolevRep g z := by
  rw [sobolevRep_apply, sobolevRep_apply, sobolevRep_apply]
  have hterm : (fun n : d → ℤ ↦ mFourierCoeff (f + g) n * mFourier n z) =
      fun n ↦ mFourierCoeff f n * mFourier n z + mFourierCoeff g n * mFourier n z :=
    funext fun n ↦ by rw [mFourierCoeff_add_lp, add_mul]
  rw [hterm]
  exact (summable_sobolevRep_term hs₁ hf z).tsum_add (summable_sobolevRep_term hs₂ hg z)

/-- Complex scalar homogeneity of `sobolevRep`. -/
theorem sobolevRep_smul (c : ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d)))
    (z : UnitAddTorus d) : sobolevRep (c • f) z = c * sobolevRep f z := by
  rw [sobolevRep_apply, sobolevRep_apply]
  have hterm : (fun n : d → ℤ ↦ mFourierCoeff (c • f) n * mFourier n z) =
      fun n ↦ c * (mFourierCoeff f n * mFourier n z) := funext fun n ↦ by
    rw [mFourierCoeff_smul_lp, mul_assoc]
  rw [hterm, tsum_mul_left]

/-- Continuity of `sobolevRep f` when `MemFracSobolev s f` holds with
`(Fintype.card d : ℝ) / 2 < s`. -/
theorem continuous_sobolevRep {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) :
    Continuous (sobolevRep f) := by
  rw [sobolevRep_def]
  refine continuous_tsum (fun n ↦ continuous_const.mul (mFourier n).continuous)
    (summable_norm_mFourierCoeff_of_memFracSobolev hs hf) fun n z ↦ ?_
  rw [norm_mul, norm_mFourier_apply, mul_one]

/-- The Fourier coefficients of `sobolevRep f` agree with those of `f`. -/
theorem mFourierCoeff_sobolevRep {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) (n : d → ℤ) :
    mFourierCoeff (sobolevRep f) n = mFourierCoeff f n := by
  simpa only [sobolevRep_def, smul_eq_mul] using
    TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
      (summable_norm_mFourierCoeff_of_memFracSobolev hs hf) n

/-- Almost-everywhere equality `(f : UnitAddTorus d → ℂ) =ᵐ[volume] sobolevRep f` when
`MemFracSobolev s f` holds with `(Fintype.card d : ℝ) / 2 < s`. -/
theorem sobolevRep_ae_eq {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) :
    ∀ᵐ z, f z = sobolevRep f z := by
  let g : C(UnitAddTorus d, ℂ) := ⟨sobolevRep f, continuous_sobolevRep hs hf⟩
  let G : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) := ContinuousMap.toLp 2 volume ℂ g
  have hG_ae : (G : UnitAddTorus d → ℂ) =ᵐ[volume] sobolevRep f :=
    ContinuousMap.coeFn_toLp volume g
  have heq : f = G := eq_of_mFourierCoeff_eq fun n ↦ by
    rw [mFourierCoeff_congr_ae hG_ae n, mFourierCoeff_sobolevRep hs hf n]
  have hcoe : (f : UnitAddTorus d → ℂ) =ᵐ[volume] (G : UnitAddTorus d → ℂ) := by rw [heq]
  exact hcoe.trans hG_ae

/-- Pointwise supremum bound on `sobolevRep u.val` for `u : FracSobolev d s` with
`(Fintype.card d : ℝ) / 2 < s`. -/
theorem norm_sobolevRep_le {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u : FracSobolev d s) (z : UnitAddTorus d) :
    ‖sobolevRep u.val z‖ ≤
      Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-s)) * ‖u‖ := by
  have hs0 : ((0 : ℕ) : ℝ) + (Fintype.card d : ℝ) / 2 < s := by simpa using hs
  have hcs := tsum_one_add_norm_pow_mul_norm_mFourierCoeff_le hs0 u
  simp only [Nat.cast_zero, zero_div, Real.rpow_zero, pow_zero, one_mul, sub_zero] at hcs
  rw [sobolevRep_apply]
  have hsum_norm : Summable fun n : d → ℤ ↦ ‖mFourierCoeff u.val n * mFourier n z‖ := by
    simpa only [norm_mul, norm_mFourier_apply, mul_one] using
      summable_norm_mFourierCoeff_of_memFracSobolev hs u.mem
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  simpa only [norm_mul, norm_mFourier_apply, mul_one] using hcs

private theorem norm_iteratedFDeriv_mFourierCoeff_mul_mFourier_le (c : ℂ) (n : d → ℤ)
    {j k : ℕ} (hj : j ≤ k) (x : d → ℝ) :
    ‖iteratedFDeriv ℝ j (fun y : d → ℝ ↦ c * mFourier n fun i ↦ (y i : UnitAddCircle)) x‖ ≤
      (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * ((1 + ‖n‖) ^ k * ‖c‖) := by
  have hsum_abs : ∑ i : d, |(n i : ℝ)| ≤ (Fintype.card d + 1 : ℝ) * (1 + ‖n‖) := by
    calc ∑ i : d, |(n i : ℝ)|
        ≤ ∑ _i : d, ‖n‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
      _ = (Fintype.card d : ℝ) * ‖n‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card d + 1 : ℝ) * (1 + ‖n‖) := by
          gcongr <;> linarith [norm_nonneg n]
  have hcd : ContDiffAt ℝ j (fun y : d → ℝ ↦ mFourier n fun i ↦ (y i : UnitAddCircle)) x :=
    (TauCeti.UnitAddTorus.contDiff_mFourier_coe n).contDiffAt.of_le (mod_cast le_top)
  change ‖iteratedFDeriv ℝ j
      (fun y : d → ℝ ↦ c • mFourier n fun i ↦ (y i : UnitAddCircle)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul]
  have hterm : ‖iteratedFDeriv ℝ j
      (fun y : d → ℝ ↦ mFourier n fun i ↦ (y i : UnitAddCircle)) x‖ ≤
      (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * (1 + ‖n‖) ^ k := by
    refine (TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le n j x).trans ?_
    calc (2 * Real.pi * ∑ i : d, |(n i : ℝ)|) ^ j
        ≤ (2 * Real.pi * ((Fintype.card d + 1 : ℝ) * (1 + ‖n‖))) ^ j := by
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hsum_abs (by positivity)) j
      _ = (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * (1 + ‖n‖) ^ j := by
          rw [← mul_assoc, mul_pow]
      _ ≤ (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * (1 + ‖n‖) ^ k := by
          gcongr; exact le_add_of_nonneg_right (norm_nonneg n)
  calc ‖c‖ * ‖iteratedFDeriv ℝ j
        (fun y : d → ℝ ↦ mFourier n fun i ↦ (y i : UnitAddCircle)) x‖
      ≤ ‖c‖ * ((2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * (1 + ‖n‖) ^ k) :=
        mul_le_mul_of_nonneg_left hterm (norm_nonneg _)
    _ = (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * ((1 + ‖n‖) ^ k * ‖c‖) := by ring

/-- **$C^k$ regularity of the periodic lift** of `sobolevRep f` when `MemFracSobolev s f` holds
with `(k : ℝ) + (Fintype.card d : ℝ) / 2 < s`. -/
theorem contDiff_sobolevRep_lift {s : ℝ} {k : ℕ} (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) :
    ContDiff ℝ k fun x : d → ℝ ↦ sobolevRep f fun i ↦ (x i : UnitAddCircle) := by
  simp_rw [sobolevRep_apply]
  have hsum := summable_one_add_norm_pow_mul_norm_mFourierCoeff hs hf
  refine contDiff_tsum (fun n ↦ ((TauCeti.UnitAddTorus.contDiff_mFourier_coe n).const_smul
    (mFourierCoeff f n)).of_le (mod_cast le_top))
    (v := fun j n ↦ (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j *
      ((1 + ‖n‖) ^ k * ‖mFourierCoeff f n‖))
    (fun j _ ↦ hsum.mul_left _) ?_
  intro j n x hj
  exact norm_iteratedFDeriv_mFourierCoeff_mul_mFourier_le (mFourierCoeff f n) n
    (by exact_mod_cast hj) x

/-- Existence of a representative `g` with `C^k` periodic lift agreeing almost everywhere with `f`
whenever `MemFracSobolev s f` holds with `(k : ℝ) + (Fintype.card d : ℝ) / 2 < s`. -/
theorem exists_contDiff_eq_ae_of_memFracSobolev {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s)
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))} (hf : MemFracSobolev s f) :
    ∃ g : UnitAddTorus d → ℂ,
      (ContDiff ℝ k fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle)) ∧
      ∀ᵐ z, f z = g z :=
  ⟨sobolevRep f, contDiff_sobolevRep_lift hs hf,
    sobolevRep_ae_eq (lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg k)) hs) hf⟩

/-- **Uniform $C^k$ derivative bounds**: for `(k : ℝ) + (Fintype.card d : ℝ) / 2 < s` and every
`j ≤ k`, there exists `C > 0` independent of `u : FracSobolev d s` such that
`‖iteratedFDeriv ℝ j (fun y ↦ sobolevRep u.val ...) x‖ ≤ C * ‖u‖`. -/
theorem exists_norm_iteratedFDeriv_sobolevRep_le {s : ℝ} {k : ℕ}
    (hs : (k : ℝ) + (Fintype.card d : ℝ) / 2 < s) :
    ∀ j ≤ k, ∃ C > 0, ∀ (u : FracSobolev d s) (x : d → ℝ),
      ‖iteratedFDeriv ℝ j
        (fun y : d → ℝ ↦ sobolevRep u.val fun i ↦ (y i : UnitAddCircle)) x‖ ≤ C * ‖u‖ := by
  intro j hj
  have hM_sum : Summable fun n : d → ℤ ↦ torusBracketSq n ^ (-(s - k)) :=
    summable_torusBracketSq_rpow_neg (by linarith)
  have hM_ge1 : 1 ≤ ∑' n : d → ℤ, torusBracketSq n ^ (-(s - k)) := by
    have h0 := hM_sum.le_tsum (0 : d → ℤ) fun _ _ ↦ torusBracketSq_rpow_nonneg _ _
    simpa only [torusBracketSq_zero, Real.one_rpow] using h0
  let C : ℝ := (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j * (2 : ℝ) ^ ((k : ℝ) / 2) *
    Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-(s - k)))
  have hC_pos : 0 < C := by
    have hsqrt_pos : 0 < Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-(s - k))) :=
      Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hM_ge1)
    have hbase_pos : 0 < 2 * Real.pi * (Fintype.card d + 1 : ℝ) := by positivity
    positivity
  refine ⟨C, hC_pos, fun u x ↦ ?_⟩
  have hsum_u := summable_one_add_norm_pow_mul_norm_mFourierCoeff hs u.mem
  have htsum_eq : (fun y : d → ℝ ↦ sobolevRep u.val fun i ↦ (y i : UnitAddCircle)) =
      fun y ↦ ∑' n : d → ℤ, mFourierCoeff u.val n • mFourier n fun i ↦ (y i : UnitAddCircle) :=
    funext fun y ↦ by simp only [sobolevRep_apply, smul_eq_mul]
  rw [htsum_eq, iteratedFDeriv_tsum_apply (N := k)
    (fun n ↦ ((TauCeti.UnitAddTorus.contDiff_mFourier_coe n).const_smul
      (mFourierCoeff u.val n)).of_le (mod_cast le_top))
    (fun m _ ↦ hsum_u.mul_left _)
    (fun m n y hm ↦ norm_iteratedFDeriv_mFourierCoeff_mul_mFourier_le (mFourierCoeff u.val n) n
      (by exact_mod_cast hm) y)
    (by exact_mod_cast hj) x]
  have hnorm_sum : Summable fun n : d → ℤ ↦
      ‖iteratedFDeriv ℝ j (fun y : d → ℝ ↦
        mFourierCoeff u.val n • mFourier n fun i ↦ (y i : UnitAddCircle)) x‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_iteratedFDeriv_mFourierCoeff_mul_mFourier_le (mFourierCoeff u.val n) n hj x)
      (hsum_u.mul_left _)
  calc ‖∑' n : d → ℤ, iteratedFDeriv ℝ j (fun y : d → ℝ ↦
          mFourierCoeff u.val n • mFourier n fun i ↦ (y i : UnitAddCircle)) x‖
      ≤ ∑' n : d → ℤ, ‖iteratedFDeriv ℝ j (fun y : d → ℝ ↦
          mFourierCoeff u.val n • mFourier n fun i ↦ (y i : UnitAddCircle)) x‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : d → ℤ, (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j *
          ((1 + ‖n‖) ^ k * ‖mFourierCoeff u.val n‖) :=
        hnorm_sum.tsum_le_tsum
          (fun n ↦ norm_iteratedFDeriv_mFourierCoeff_mul_mFourier_le (mFourierCoeff u.val n) n hj x)
          (hsum_u.mul_left _)
    _ = (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j *
          ∑' n : d → ℤ, (1 + ‖n‖) ^ k * ‖mFourierCoeff u.val n‖ := tsum_mul_left
    _ ≤ (2 * Real.pi * (Fintype.card d + 1 : ℝ)) ^ j *
          ((2 : ℝ) ^ ((k : ℝ) / 2) *
            Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-(s - k))) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (tsum_one_add_norm_pow_mul_norm_mFourierCoeff_le hs u)
          (by positivity)
    _ = C * ‖u‖ := by dsimp only [C]; ring

namespace FracSobolev

/-- Continuous injective complex-linear embedding `FracSobolev d s →L[ℂ] C(UnitAddTorus d, ℂ)`
for supercritical Sobolev order `(Fintype.card d : ℝ) / 2 < s`. -/
def toContinuousMapCLM {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    FracSobolev d s →L[ℂ] C(UnitAddTorus d, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨sobolevRep u.val, continuous_sobolevRep hs u.mem⟩
      map_add' := fun u v ↦ ContinuousMap.ext fun z ↦ by
        simp only [ContinuousMap.coe_mk, add_apply, val_add]
        exact sobolevRep_add hs hs u.mem v.mem z
      map_smul' := fun c u ↦ ContinuousMap.ext fun z ↦ by
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, smul_apply, smul_eq_mul,
          val_smul]
        exact sobolevRep_smul c u.val z }
    (Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-s))) fun u ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))]
      intro z
      exact norm_sobolevRep_le hs u z

/-- Pointwise evaluation formula for `FracSobolev.toContinuousMapCLM`. -/
@[simp, grind =]
theorem toContinuousMapCLM_apply {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u : FracSobolev d s) (z : UnitAddTorus d) :
    toContinuousMapCLM hs u z = sobolevRep u.val z := by rfl

/-- Almost-everywhere equality `(u.val : UnitAddTorus d → ℂ) =ᵐ[volume] toContinuousMapCLM hs u`. -/
theorem toContinuousMapCLM_ae_eq {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s)
    (u : FracSobolev d s) :
    ∀ᵐ z, u.val z = toContinuousMapCLM hs u z :=
  sobolevRep_ae_eq hs u.mem

/-- Injectivity of `FracSobolev.toContinuousMapCLM`. -/
theorem toContinuousMapCLM_injective {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    Function.Injective (toContinuousMapCLM (d := d) hs) := by
  intro u v huv
  apply FracSobolev.ext
  apply Lp.ext
  filter_upwards [toContinuousMapCLM_ae_eq hs u, toContinuousMapCLM_ae_eq hs v] with z hu hv
  rw [hu, hv, huv]

/-- Operator-norm bound `‖toContinuousMapCLM hs‖ ≤ √(∑' n, torusBracketSq n ^ (-s))`. -/
theorem norm_toContinuousMapCLM_le {s : ℝ} (hs : (Fintype.card d : ℝ) / 2 < s) :
    ‖toContinuousMapCLM (d := d) hs‖ ≤
      Real.sqrt (∑' n : d → ℤ, torusBracketSq n ^ (-s)) := by
  dsimp only [toContinuousMapCLM]
  exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end FracSobolev

end Representative

/-! ### 4. Critical Threshold Sharpness Counterexample ($s = d/2 + k$) -/

section CriticalCounterexample

private theorem ofReal_fejerKernel1D_eq {N : ℕ} (hN : 0 < N) (t : UnitAddCircle) :
    ((TauCeti.fejerKernel N t : ℝ) : ℂ) =
      ∑ n ∈ Finset.Ioo (-(N : ℤ)) N,
        (((N - n.natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ) * AddCircle.fourier (-n) t := by
  have hsum := TauCeti.sum_Icc_max_sub_abs_mul_fourier (T := (1 : ℝ)) (M := N) (K := N) le_rfl t
  have hIoo : ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      ((max (0 : ℝ) ((N : ℝ) - |(n : ℝ)|) : ℝ) : ℂ) * AddCircle.fourier n t =
      ∑ n ∈ Finset.Ioo (-(N : ℤ)) N,
        ((N - n.natAbs : ℕ) : ℂ) * AddCircle.fourier (-n) t := by
    have hsub : Finset.Ioo (-(N : ℤ)) N ⊆ Finset.Icc (-(N : ℤ)) N := Finset.Ioo_subset_Icc_self
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn ⊢; omega)
        (fun n hn ↦ by rw [Finset.mem_Ioo] at hn ⊢; omega)
        (fun n _ ↦ neg_neg n) (fun n _ ↦ neg_neg n) fun n hn ↦ ?_
      rw [Finset.mem_Ioo] at hn
      have hle : n.natAbs ≤ N := by omega
      have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [habs, max_eq_right (sub_nonneg.2 (Nat.cast_le.2 hle)), ← Nat.cast_sub hle,
        Int.natAbs_neg, neg_neg]
      push_cast; rfl
    · intro n hn hnot
      rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioo] at hnot
      have habs : |(n : ℝ)| = (N : ℝ) := by
        rcases (show n = -(N : ℤ) ∨ n = N by omega) with rfl | rfl <;>
          simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
      simp [habs]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [hIoo] at hsum
  have hdiv := congrArg ((N : ℂ)⁻¹ * ·) hsum.symm
  rw [← mul_assoc, inv_mul_cancel₀ hN0, one_mul, Finset.mul_sum] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; ring

private def fejerKernel {d : Type*} [Fintype d] (N : ℕ) (z : UnitAddTorus d) : ℝ :=
  ∏ i : d, TauCeti.fejerKernel N (z i)

private theorem fejerKernel_nonneg {d : Type*} [Fintype d] (N : ℕ) (z : UnitAddTorus d) :
    0 ≤ fejerKernel N z :=
  Finset.prod_nonneg fun i _ ↦ TauCeti.fejerKernel_nonneg N (z i)

private theorem continuous_fejerKernel {d : Type*} [Fintype d] (N : ℕ) :
    Continuous (fejerKernel (d := d) N) := by
  have := TauCeti.continuous_fejerKernel (T := (1 : ℝ)) N
  change Continuous fun z : UnitAddTorus d ↦ ∏ i : d, TauCeti.fejerKernel N (z i)
  fun_prop

private theorem ofReal_fejerKernel_eq {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ}
    (hN : 0 < N) (z : UnitAddTorus d) :
    ((fejerKernel N z : ℝ) : ℂ) =
      ∑ m ∈ Fintype.piFinset (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N),
        (∏ i : d, (((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ)) * mFourier (-m) z := by
  dsimp only [fejerKernel]
  push_cast
  simp_rw [ofReal_fejerKernel1D_eq hN]
  rw [Finset.prod_univ_sum (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N)
    (fun i n ↦ (((N - n.natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ) * AddCircle.fourier (-n) (z i))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  rfl

private theorem integral_mul_fejerKernel {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ}
    (hN : 0 < N) {h : UnitAddTorus d → ℂ} (hh : Continuous h) :
    ∫ z : UnitAddTorus d, h z * (fejerKernel N z : ℂ) =
      ∑ m ∈ Fintype.piFinset (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N),
        (∏ i : d, (((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ)) * mFourierCoeff h m := by
  let box := Fintype.piFinset (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N)
  have hfun : (fun z : UnitAddTorus d ↦ h z * (fejerKernel N z : ℂ)) =
      fun z ↦ ∑ m ∈ box,
        (∏ i : d, (((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ)) * (mFourier (-m) z • h z) := by
    funext z
    rw [ofReal_fejerKernel_eq hN z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul]; ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  · intro m _
    exact (continuous_const.mul
      ((mFourier (-m)).continuous.smul hh)).integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem integral_fejerKernel {d : Type*} [Fintype d] {N : ℕ}
    (hN : 0 < N) : ∫ z : UnitAddTorus d, fejerKernel N z = 1 := by
  classical
  have hint : Integrable (fejerKernel (d := d) N) :=
    (continuous_fejerKernel N).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc := integral_mul_fejerKernel (d := d) hN (h := fun _ ↦ (1 : ℂ)) continuous_const
  have hzero_mem : (0 : d → ℤ) ∈ Fintype.piFinset (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N) := by
    rw [Fintype.mem_piFinset]
    intro i; rw [Finset.mem_Ioo]; simp [hN]
  have hconst_eq : (fun _ : UnitAddTorus d ↦ (1 : ℂ)) = ⇑(mFourier (0 : d → ℤ)) := by
    ext z; simp [mFourier_zero]
  have hrhs : ∑ m ∈ Fintype.piFinset (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N),
      (∏ i : d, (((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ)) *
        mFourierCoeff (fun _ : UnitAddTorus d ↦ (1 : ℂ)) m = 1 := by
    rw [Finset.sum_eq_single (0 : d → ℤ)]
    · have h1 : mFourierCoeff (fun _ : UnitAddTorus d ↦ (1 : ℂ)) 0 = 1 := by
        rw [hconst_eq, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]; simp
      simp [h1, hN.ne']
    · intro m _ hm
      have h1 : mFourierCoeff (fun _ : UnitAddTorus d ↦ (1 : ℂ)) m = 0 := by
        rw [hconst_eq, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_of_ne hm]
      simp [h1]
    · intro habs; exact False.elim (habs hzero_mem)
  rw [hrhs] at hc
  have hre := congrArg Complex.re hc
  have hcomm : (∫ z : UnitAddTorus d, (1 : ℂ) * (fejerKernel N z : ℂ)).re =
      ∫ z : UnitAddTorus d, fejerKernel N z := by
    have hcomp := (Complex.reCLM.integral_comp_comm
      (Complex.ofRealCLM.integrable_comp hint)).symm
    simpa only [one_mul, Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
      using hcomp
  rwa [hcomm, Complex.one_re] at hre

private theorem norm_integral_mul_fejerKernel_le {d : Type*} [Fintype d] {N : ℕ}
    (hN : 0 < N) {h : UnitAddTorus d → ℂ} (hh : Continuous h) {B : ℝ}
    (hB : ∀ z, ‖h z‖ ≤ B) :
    ‖∫ z : UnitAddTorus d, h z * (fejerKernel N z : ℂ)‖ ≤ B := by
  have hint_norm : Integrable (fun z : UnitAddTorus d ↦ ‖h z * (fejerKernel N z : ℂ)‖) :=
    (hh.mul (continuous_ofReal.comp
      (continuous_fejerKernel N))).norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_B : Integrable (fun z : UnitAddTorus d ↦ B * fejerKernel N z) :=
    (continuous_const.mul (continuous_fejerKernel N)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc ‖∫ z : UnitAddTorus d, h z * (fejerKernel N z : ℂ)‖
      ≤ ∫ z : UnitAddTorus d, ‖h z * (fejerKernel N z : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : UnitAddTorus d, B * fejerKernel N z := by
        refine integral_mono hint_norm hint_B fun z ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg N z)]
        exact mul_le_mul_of_nonneg_right (hB z) (fejerKernel_nonneg N z)
    _ = B * ∫ z : UnitAddTorus d, fejerKernel N z := integral_const_mul B _
    _ = B := by rw [integral_fejerKernel hN, mul_one]

private def dyadicShell {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (j : ℕ) :
    Finset (d → ℤ) :=
  (Fintype.piFinset fun _ : d ↦ Finset.Ico (0 : ℤ) (2 ^ (j + 1))).filter
    fun m ↦ (2 ^ j : ℤ) ≤ m i₀ ∧ ∀ i : d, m i ≤ m i₀

private theorem mem_dyadicShell_iff {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (j : ℕ)
    (m : d → ℤ) :
    m ∈ dyadicShell i₀ j ↔
      (2 ^ j : ℤ) ≤ m i₀ ∧ m i₀ < 2 ^ (j + 1) ∧ ∀ i : d, 0 ≤ m i ∧ m i ≤ m i₀ := by
  simp only [dyadicShell, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ico]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, (h1 i₀).2, fun i ↦ ⟨(h1 i).1, h3 i⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ ⟨(h3 i).1, (h3 i).2.trans_lt h2⟩, h1, fun i ↦ (h3 i).2⟩⟩

private theorem dyadicShell_log_eq {d : Type*} [Fintype d] [DecidableEq d] {i₀ : d} {j : ℕ}
    {m : d → ℤ} (hm : m ∈ dyadicShell i₀ j) : Nat.log 2 (m i₀).natAbs = j := by
  rw [mem_dyadicShell_iff] at hm
  have h0 : 0 ≤ m i₀ := le_trans (by positivity) hm.1
  have h1 : 2 ^ j ≤ (m i₀).natAbs := by
    exact_mod_cast (Int.natAbs_of_nonneg h0).symm ▸ hm.1
  have h2 : (m i₀).natAbs < 2 ^ (j + 1) := by
    exact_mod_cast (Int.natAbs_of_nonneg h0).symm ▸ hm.2.1
  have hpos : (m i₀).natAbs ≠ 0 := by
    have hpow : 0 < 2 ^ j := pow_pos zero_lt_two j
    omega
  rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hpos⟩)]
  exact ⟨h1, h2⟩

private theorem card_dyadicShell_ge {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (j : ℕ) :
    2 ^ (j * Fintype.card d) ≤ (dyadicShell i₀ j).card := by
  let sub : Finset (d → ℤ) := Fintype.piFinset fun i : d ↦
    if i = i₀ then Finset.Ico (2 ^ j : ℤ) (2 ^ (j + 1)) else Finset.Ico (0 : ℤ) (2 ^ j)
  have hsub : sub ⊆ dyadicShell i₀ j := by
    intro m hm
    rw [Fintype.mem_piFinset] at hm
    rw [mem_dyadicShell_iff]
    have hm0 := hm i₀
    simp only [↓reduceIte, Finset.mem_Ico] at hm0
    refine ⟨hm0.1, hm0.2, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; exact ⟨(by positivity : (0 : ℤ) ≤ 2 ^ j).trans hm0.1, le_rfl⟩
    · have hmi := hm i
      simp only [hi, ↓reduceIte, Finset.mem_Ico] at hmi
      exact ⟨hmi.1, hmi.2.le.trans hm0.1⟩
  have hcard : sub.card = 2 ^ (j * Fintype.card d) := by
    dsimp only [sub]
    rw [Fintype.card_piFinset]
    have hfac (i : d) : (if i = i₀ then Finset.Ico ((2 : ℤ) ^ j) (2 ^ (j + 1))
        else Finset.Ico (0 : ℤ) (2 ^ j)).card = 2 ^ j := by
      split_ifs
      · rw [Int.card_Ico, pow_succ', two_mul, add_sub_cancel_right]
        exact_mod_cast Int.toNat_natCast (2 ^ j)
      · rw [Int.card_Ico, sub_zero]
        exact_mod_cast Int.toNat_natCast (2 ^ j)
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, ← pow_mul]
  exact hcard ▸ Finset.card_le_card hsub

private theorem card_dyadicShell_le {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (j : ℕ) :
    (dyadicShell i₀ j).card ≤ 2 ^ Fintype.card d * 2 ^ (j * Fintype.card d) := by
  have hsub : dyadicShell i₀ j ⊆ Fintype.piFinset fun _ : d ↦ Finset.Ico (0 : ℤ) (2 ^ (j + 1)) :=
    Finset.filter_subset _ _
  have hcard : (Fintype.piFinset fun _ : d ↦ Finset.Ico (0 : ℤ) (2 ^ (j + 1))).card =
      2 ^ Fintype.card d * 2 ^ (j * Fintype.card d) := by
    rw [Fintype.card_piFinset]
    have hfac : (Finset.Ico (0 : ℤ) (2 ^ (j + 1))).card = 2 * 2 ^ j := by
      rw [Int.card_Ico, sub_zero, pow_succ']
      exact_mod_cast Int.toNat_natCast (2 * 2 ^ j)
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul]
  exact (Finset.card_le_card hsub).trans_eq hcard

private theorem torusBracketSq_le_of_mem_dyadicShell {d : Type*} [Fintype d] [DecidableEq d]
    (i₀ : d) (j : ℕ) {m : d → ℤ} (hm : m ∈ dyadicShell i₀ j) :
    torusBracketSq m ≤ (4 * (Fintype.card d : ℝ) + 1) * (4 : ℝ) ^ j := by
  rw [mem_dyadicShell_iff] at hm
  rw [torusBracketSq_apply]
  have hterm (i : d) : (m i : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ j := by
    have h0 : (0 : ℝ) ≤ m i := by exact_mod_cast (hm.2.2 i).1
    have hlt : (m i : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      have hle : m i ≤ 2 ^ (j + 1) := (hm.2.2 i).2.trans hm.2.1.le
      exact_mod_cast hle
    have hsq := pow_le_pow_left₀ h0 hlt 2
    refine hsq.trans_eq ?_
    rw [← pow_mul, mul_comm (j + 1) 2, mul_add, pow_add, pow_mul]
    norm_num; ring
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  calc 1 + ∑ i : d, (m i : ℝ) ^ 2
      ≤ (4 : ℝ) ^ j + ∑ _i : d, (4 * (4 : ℝ) ^ j) :=
        add_le_add h1 (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = (4 * (Fintype.card d : ℝ) + 1) * (4 : ℝ) ^ j := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private def critCoeffReal {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (k : ℕ)
    (m : d → ℤ) : ℝ :=
  let j := Nat.log 2 (m i₀).natAbs
  if m ∈ dyadicShell i₀ j then
    (2 : ℝ) ^ (-((j * (Fintype.card d + k) : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹
  else 0

private theorem critCoeffReal_nonneg {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (k : ℕ)
    (m : d → ℤ) : 0 ≤ critCoeffReal i₀ k m := by
  dsimp only [critCoeffReal]; split_ifs <;> positivity

private theorem critCoeffReal_eq_of_mem_dyadicShell {d : Type*} [Fintype d] [DecidableEq d]
    {i₀ : d} {k j : ℕ} {m : d → ℤ} (hm : m ∈ dyadicShell i₀ j) :
    critCoeffReal i₀ k m =
      (2 : ℝ) ^ (-((j * (Fintype.card d + k) : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹ := by
  dsimp only [critCoeffReal]
  rw [dyadicShell_log_eq hm]
  simp only [hm, ↓reduceIte]

private theorem dyadicShell_pairwiseDisjoint {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d)
    (S : Set ℕ) : S.PairwiseDisjoint (dyadicShell i₀) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro m hm1 hm2
  exact hne ((dyadicShell_log_eq hm1).symm.trans (dyadicShell_log_eq hm2))

private theorem summable_critCoeff {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (k : ℕ) :
    Summable fun m : d → ℤ ↦
      torusBracketSq m ^ ((Fintype.card d : ℝ) / 2 + k) * ‖(critCoeffReal i₀ k m : ℂ)‖ ^ 2 := by
  let d_card : ℕ := Fintype.card d
  let s : ℝ := (d_card : ℝ) / 2 + k
  let jOf : (d → ℤ) → ℕ := fun m ↦ Nat.log 2 (m i₀).natAbs
  let a : (d → ℤ) → ℝ := fun m ↦ torusBracketSq m ^ s * ‖(critCoeffReal i₀ k m : ℂ)‖ ^ 2
  have ha_nonneg (m : d → ℤ) : 0 ≤ a m := mul_nonneg (torusBracketSq_rpow_nonneg s m) (sq_nonneg _)
  have hs_nonneg : 0 ≤ s := by dsimp only [s]; positivity
  have ha_shell_sum (j : ℕ) :
      ∑ m ∈ dyadicShell i₀ j, a m ≤
        (2 : ℝ) ^ d_card * (4 * (d_card : ℝ) + 1) ^ s * ((j : ℝ) + 1) ^ (-2 : ℝ) := by
    have hterm {m : d → ℤ} (hm : m ∈ dyadicShell i₀ j) :
        a m ≤ (4 * (d_card : ℝ) + 1) ^ s * (2 : ℝ) ^ (-(j * d_card : ℤ) : ℝ) *
          ((j : ℝ) + 1) ^ (-2 : ℝ) := by
      have hbr : torusBracketSq m ^ s ≤
          (4 * (d_card : ℝ) + 1) ^ s * (2 : ℝ) ^ ((j * (d_card + 2 * k) : ℕ) : ℝ) := by
        refine (Real.rpow_le_rpow (torusBracketSq_pos m).le
          (torusBracketSq_le_of_mem_dyadicShell i₀ j hm) hs_nonneg).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (4 : ℝ) j, ← Real.rpow_mul (by norm_num)]
        have h4 : (4 : ℝ) ^ ((j : ℝ) * s) = (2 : ℝ) ^ ((j * (d_card + 2 * k) : ℕ) : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          congr 1; dsimp only [s]; push_cast; ring
        rw [h4]
      have hcnorm : ‖(critCoeffReal i₀ k m : ℂ)‖ ^ 2 =
          (2 : ℝ) ^ (-((2 * j * (d_card + k) : ℕ) : ℝ)) * ((j : ℝ) + 1) ^ (-2 : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (critCoeffReal_nonneg i₀ k m),
          critCoeffReal_eq_of_mem_dyadicShell hm, mul_pow, ← Real.rpow_two ((2 : ℝ) ^ _),
          ← Real.rpow_mul zero_le_two, ← Real.rpow_neg_one ((j : ℝ) + 1),
          ← Real.rpow_two (((j : ℝ) + 1) ^ (-1 : ℝ)), ← Real.rpow_mul (by positivity)]
        congr 2 <;> [push_cast; norm_num]; ring
      calc a m
          = torusBracketSq m ^ s * ‖(critCoeffReal i₀ k m : ℂ)‖ ^ 2 := rfl
        _ ≤ ((4 * (d_card : ℝ) + 1) ^ s * (2 : ℝ) ^ ((j * (d_card + 2 * k) : ℕ) : ℝ)) *
              ((2 : ℝ) ^ (-((2 * j * (d_card + k) : ℕ) : ℝ)) * ((j : ℝ) + 1) ^ (-2 : ℝ)) :=
            mul_le_mul hbr hcnorm.le (sq_nonneg _) (by positivity)
        _ = (4 * (d_card : ℝ) + 1) ^ s *
              ((2 : ℝ) ^ ((j * (d_card + 2 * k) : ℕ) : ℝ) *
                (2 : ℝ) ^ (-((2 * j * (d_card + k) : ℕ) : ℝ))) *
              ((j : ℝ) + 1) ^ (-2 : ℝ) := by ring
        _ = (4 * (d_card : ℝ) + 1) ^ s * (2 : ℝ) ^ (-(j * d_card : ℤ) : ℝ) *
              ((j : ℝ) + 1) ^ (-2 : ℝ) := by
            have hexp : ((j * (d_card + 2 * k) : ℕ) : ℝ) + -((2 * j * (d_card + k) : ℕ) : ℝ) =
                (-(j * d_card : ℤ) : ℝ) := by push_cast; ring
            rw [← Real.rpow_add zero_lt_two, hexp]
    calc ∑ m ∈ dyadicShell i₀ j, a m
        ≤ ∑ _m ∈ dyadicShell i₀ j, (4 * (d_card : ℝ) + 1) ^ s *
            (2 : ℝ) ^ (-(j * d_card : ℤ) : ℝ) * ((j : ℝ) + 1) ^ (-2 : ℝ) :=
          Finset.sum_le_sum fun m hm ↦ hterm hm
      _ = ((dyadicShell i₀ j).card : ℝ) *
            ((4 * (d_card : ℝ) + 1) ^ s * (2 : ℝ) ^ (-(j * d_card : ℤ) : ℝ) *
              ((j : ℝ) + 1) ^ (-2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ d_card * (2 : ℝ) ^ (j * d_card)) *
            ((4 * (d_card : ℝ) + 1) ^ s * (2 : ℝ) ^ (-(j * d_card : ℤ) : ℝ) *
              ((j : ℝ) + 1) ^ (-2 : ℝ)) := by
          gcongr; exact_mod_cast card_dyadicShell_le i₀ j
      _ = (2 : ℝ) ^ d_card * (4 * (d_card : ℝ) + 1) ^ s *
            (((2 : ℝ) ^ ((j * d_card : ℕ) : ℝ) * (2 : ℝ) ^ (-(j * d_card : ℤ) : ℝ))) *
            ((j : ℝ) + 1) ^ (-2 : ℝ) := by rw [Real.rpow_natCast]; ring
      _ = (2 : ℝ) ^ d_card * (4 * (d_card : ℝ) + 1) ^ s * ((j : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add zero_lt_two]; simp
  have hsum_inv_sq : Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-2 : ℝ) := by
    have h1 := ((Real.summable_nat_rpow (p := (-2 : ℝ))).2 (by norm_num)).comp_injective
      Nat.succ_injective
    exact h1.congr fun j ↦ by simp [Function.comp_apply, Nat.cast_succ]
  let C₀ : ℝ := (2 : ℝ) ^ d_card * (4 * (d_card : ℝ) + 1) ^ s
  refine summable_of_sum_le (c := C₀ * ∑' j : ℕ, ((j : ℝ) + 1) ^ (-2 : ℝ)) ha_nonneg fun S ↦ ?_
  let J : ℕ := S.sup jOf + 1
  let S' : Finset (d → ℤ) := S.filter fun m ↦ m ∈ dyadicShell i₀ (jOf m)
  have hS_eq : ∑ m ∈ S, a m = ∑ m ∈ S', a m := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun m ↦ m ∈ dyadicShell i₀ (jOf m))]
    have hzero : ∑ m ∈ S.filter (fun m ↦ m ∉ dyadicShell i₀ (jOf m)), a m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_filter] at hm; simp [a, critCoeffReal, jOf, hm.2]
    rw [hzero, add_zero]
  have hS'_sub : S' ⊆ (Finset.range J).biUnion (dyadicShell i₀) := fun m hm ↦ by
    rw [Finset.mem_filter] at hm; rw [Finset.mem_biUnion]
    exact ⟨jOf m, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hm.1)), hm.2⟩
  calc ∑ m ∈ S, a m
      = ∑ m ∈ S', a m := hS_eq
    _ ≤ ∑ m ∈ (Finset.range J).biUnion (dyadicShell i₀), a m :=
        Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ ↦ ha_nonneg _
    _ = ∑ j ∈ Finset.range J, ∑ m ∈ dyadicShell i₀ j, a m :=
        Finset.sum_biUnion (dyadicShell_pairwiseDisjoint i₀ (Finset.range J))
    _ ≤ ∑ j ∈ Finset.range J, C₀ * ((j : ℝ) + 1) ^ (-2 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ ha_shell_sum j
    _ = C₀ * ∑ j ∈ Finset.range J, ((j : ℝ) + 1) ^ (-2 : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ C₀ * ∑' j : ℕ, ((j : ℝ) + 1) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (hsum_inv_sq.sum_le_tsum (Finset.range J) fun _ _ ↦ by positivity) (by positivity)

private theorem dyadicShell_fejer_sum_ge {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d)
    (k J j : ℕ) (hj : j ≤ J) :
    ((2 : ℝ)⁻¹) ^ Fintype.card d * (1 / ((j : ℝ) + 1)) ≤
      ∑ m ∈ dyadicShell i₀ j,
        (∏ i : d, ((2 ^ (J + 2) - (m i).natAbs : ℕ) : ℝ) / ((2 ^ (J + 2) : ℕ) : ℝ)) *
          ((m i₀ : ℝ) ^ k * critCoeffReal i₀ k m) := by
  let d_card : ℕ := Fintype.card d
  let N : ℕ := 2 ^ (J + 2)
  have hwt {m : d → ℤ} (hm : m ∈ dyadicShell i₀ j) :
      ((2 : ℝ)⁻¹) ^ d_card ≤ ∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) := by
    have hfac (i : d) : (2 : ℝ)⁻¹ ≤ ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) := by
      rw [mem_dyadicShell_iff] at hm
      have h0 := (hm.2.2 i).1
      have h1lt : m i < 2 ^ (j + 1) := (hm.2.2 i).2.trans_lt hm.2.1
      have h2le : (2 : ℤ) ^ (j + 1) ≤ 2 ^ (J + 1) := pow_right_mono₀ (by norm_num) (by omega)
      have hmi_lt : (m i).natAbs < 2 ^ (J + 1) := by
        exact_mod_cast (Int.natAbs_of_nonneg h0).symm ▸ h1lt.trans_le h2le
      have hN_eq : N = 2 * 2 ^ (J + 1) := by dsimp only [N]; rw [pow_succ']
      have hle_sub : 2 ^ (J + 1) ≤ N - (m i).natAbs := by omega
      have hN_r : (N : ℝ) / 2 = (2 ^ (J + 1) : ℕ) := by
        dsimp only [N]; rw [pow_succ']; push_cast; ring
      have hle_r : (N : ℝ) / 2 ≤ ((N - (m i).natAbs : ℕ) : ℝ) := by
        rw [hN_r]; exact_mod_cast hle_sub
      rw [inv_eq_one_div, div_le_div_iff₀ zero_lt_two (by positivity : (0 : ℝ) < N)]
      linarith
    calc ((2 : ℝ)⁻¹) ^ d_card
        = ∏ _i : d, (2 : ℝ)⁻¹ := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) := by gcongr with i; exact hfac i
  have hterm {m : d → ℤ} (hm : m ∈ dyadicShell i₀ j) :
      ((2 : ℝ)⁻¹) ^ d_card * ((2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹) ≤
        (∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ)) *
          ((m i₀ : ℝ) ^ k * critCoeffReal i₀ k m) := by
    have hm0 : (2 : ℝ) ^ j ≤ (m i₀ : ℝ) := by
      exact_mod_cast (mem_dyadicShell_iff i₀ j m).1 hm |>.1
    have hmk : (2 : ℝ) ^ (j * k) ≤ (m i₀ : ℝ) ^ k := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hm0 k
    have hcore : (2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹ ≤
        (m i₀ : ℝ) ^ k * critCoeffReal i₀ k m := by
      rw [critCoeffReal_eq_of_mem_dyadicShell hm]
      have hpow_eq : (2 : ℝ) ^ (j * k) * (2 : ℝ) ^ (-((j * (d_card + k) : ℕ) : ℝ)) =
          (2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (j * k), ← Real.rpow_add zero_lt_two]
        congr 1; push_cast; ring
      calc (2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹
          = (2 : ℝ) ^ (j * k) *
              ((2 : ℝ) ^ (-((j * (d_card + k) : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹) := by
              rw [← mul_assoc, hpow_eq]
        _ ≤ (m i₀ : ℝ) ^ k *
              ((2 : ℝ) ^ (-((j * (d_card + k) : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹) :=
            mul_le_mul_of_nonneg_right hmk (by positivity)
    exact mul_le_mul (hwt hm) hcore (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hcancel : (2 : ℝ) ^ ((j * d_card : ℕ) : ℝ) * (2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
  calc ((2 : ℝ)⁻¹) ^ d_card * (1 / ((j : ℝ) + 1))
      = ((2 : ℝ) ^ (j * d_card) : ℝ) *
          (((2 : ℝ)⁻¹) ^ d_card * ((2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (j * d_card)]
          calc ((2 : ℝ)⁻¹) ^ d_card * (1 / ((j : ℝ) + 1))
              = ((2 : ℝ)⁻¹) ^ d_card *
                  ((2 : ℝ) ^ ((j * d_card : ℕ) : ℝ) * (2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ))) *
                  ((j : ℝ) + 1)⁻¹ := by rw [hcancel, mul_one, one_div]
            _ = _ := by ring
    _ ≤ ((dyadicShell i₀ j).card : ℝ) *
          (((2 : ℝ)⁻¹) ^ d_card * ((2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹)) := by
        gcongr; exact_mod_cast card_dyadicShell_ge i₀ j
    _ = ∑ _m ∈ dyadicShell i₀ j,
          (((2 : ℝ)⁻¹) ^ d_card * ((2 : ℝ) ^ (-((j * d_card : ℕ) : ℝ)) * ((j : ℝ) + 1)⁻¹)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ dyadicShell i₀ j,
          (∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ)) *
            ((m i₀ : ℝ) ^ k * critCoeffReal i₀ k m) :=
        Finset.sum_le_sum fun m hm ↦ hterm hm

private theorem crit_fejer_lower_bound {d : Type*} [Fintype d] [DecidableEq d] (i₀ : d) (k : ℕ)
    {h : UnitAddTorus d → ℂ} (hh_cont : Continuous h) {B : ℝ} (hB : ∀ z, ‖h z‖ ≤ B)
    (hh_coeff : ∀ m : d → ℤ,
      mFourierCoeff h m = (2 * Real.pi * Complex.I) ^ k *
        ((m i₀ : ℂ) ^ k * (critCoeffReal i₀ k m : ℂ))) (J : ℕ) :
    (2 * Real.pi) ^ k * ((2 : ℝ)⁻¹) ^ Fintype.card d *
      ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) + 1) ≤ B := by
  let d_card : ℕ := Fintype.card d
  let N : ℕ := 2 ^ (J + 2)
  have hN : 0 < N := by positivity
  let box := Fintype.piFinset (fun _ : d ↦ Finset.Ioo (-(N : ℤ)) N)
  have hint_eq := integral_mul_fejerKernel (d := d) hN hh_cont
  have hint_le := norm_integral_mul_fejerKernel_le (d := d) hN hh_cont hB
  rw [hint_eq] at hint_le
  let realSum : ℝ := ∑ m ∈ box,
    (∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ)) * ((m i₀ : ℝ) ^ k * critCoeffReal i₀ k m)
  have hrhs_eq : ∑ m ∈ box,
      (∏ i : d, (((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ) : ℂ)) * mFourierCoeff h m =
      (2 * Real.pi * Complex.I) ^ k * (realSum : ℂ) := by
    dsimp only [realSum]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hh_coeff m]; push_cast; ring
  have hreal_term_nonneg (m : d → ℤ) :
      0 ≤ (∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ)) *
        ((m i₀ : ℝ) ^ k * critCoeffReal i₀ k m) := by
    refine mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) ?_
    by_cases hm_in : m ∈ dyadicShell i₀ (Nat.log 2 (m i₀).natAbs)
    · have hmi0 : 0 ≤ m i₀ := (mem_dyadicShell_iff i₀ _ m).1 hm_in |>.2.2 i₀ |>.1
      exact mul_nonneg (pow_nonneg (by exact_mod_cast hmi0) k) (critCoeffReal_nonneg i₀ k m)
    · have hc0 : critCoeffReal i₀ k m = 0 := by
        dsimp only [critCoeffReal]; simp only [hm_in, ↓reduceIte]
      rw [hc0, mul_zero]
  have hrealSum_nonneg : 0 ≤ realSum := Finset.sum_nonneg fun m _ ↦ hreal_term_nonneg m
  have hpi_norm : ‖(2 * Real.pi * Complex.I) ^ k‖ = (2 * Real.pi) ^ k := by
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one]
  rw [hrhs_eq, norm_mul, hpi_norm, Complex.norm_real,
    Real.norm_of_nonneg hrealSum_nonneg] at hint_le
  have hshell_sub {j : ℕ} (hj : j ∈ Finset.range (J + 1)) : dyadicShell i₀ j ⊆ box := by
    intro m hm
    rw [mem_dyadicShell_iff] at hm
    rw [Finset.mem_range] at hj
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ioo]
    have hpow_le : (2 : ℤ) ^ (j + 1) ≤ 2 ^ (J + 1) := pow_right_mono₀ (by norm_num) (by omega)
    have hN_gt : (2 : ℤ) ^ (J + 1) < N := by
      dsimp only [N]
      exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : J + 1 < J + 2)
    exact ⟨by linarith [(hm.2.2 i).1, (by positivity : (0 : ℤ) < N)],
      ((hm.2.2 i).2.trans_lt hm.2.1).trans_le hpow_le |>.trans hN_gt⟩
  have hbi : (Finset.range (J + 1)).biUnion (dyadicShell i₀) ⊆ box :=
    Finset.biUnion_subset.2 fun _ hj ↦ hshell_sub hj
  have h1 : ∑ j ∈ Finset.range (J + 1), ∑ m ∈ dyadicShell i₀ j,
        (∏ i : d, ((N - (m i).natAbs : ℕ) : ℝ) / (N : ℝ)) *
          ((m i₀ : ℝ) ^ k * critCoeffReal i₀ k m) ≤ realSum := by
    rw [← Finset.sum_biUnion (dyadicShell_pairwiseDisjoint i₀ (Finset.range (J + 1)))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hbi fun m _ _ ↦ hreal_term_nonneg m
  have hlower : ((2 : ℝ)⁻¹) ^ d_card * ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) + 1) ≤
      realSum := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans h1
    simpa only [d_card, N] using
      dyadicShell_fejer_sum_ge i₀ k J j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  calc (2 * Real.pi) ^ k * ((2 : ℝ)⁻¹) ^ Fintype.card d *
        ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) + 1)
      = (2 * Real.pi) ^ k *
          (((2 : ℝ)⁻¹) ^ d_card * ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) + 1)) := by ring
    _ ≤ (2 * Real.pi) ^ k * realSum := mul_le_mul_of_nonneg_left hlower (by positivity)
    _ ≤ B := hint_le

/-- **Critical Sobolev threshold counterexample**: for any nonempty finite dimension `d` and any
`k : ℕ`, there exists `u : FracSobolev d ((Fintype.card d : ℝ) / 2 + k)` that agrees almost
everywhere with no function whose periodic lift is `C^k`. -/
theorem exists_memFracSobolev_critical_not_ae_contDiff {d : Type*} [Fintype d] [Nonempty d]
    (k : ℕ) :
    ∃ u : FracSobolev d ((Fintype.card d : ℝ) / 2 + k),
      ¬ ∃ g : UnitAddTorus d → ℂ,
        (ContDiff ℝ k fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle)) ∧
          ∀ᵐ z, u.val z = g z := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let s : ℝ := (Fintype.card d : ℝ) / 2 + k
  let c : (d → ℤ) → ℂ := fun m ↦ (critCoeffReal i₀ k m : ℂ)
  have hs_nonneg : 0 ≤ s := by dsimp only [s]; positivity
  let u : FracSobolev d s :=
    FracSobolev.ofCoefficientsOfNonneg hs_nonneg c (summable_critCoeff i₀ k)
  refine ⟨u, ?_⟩
  rintro ⟨g, hg_cd, hg_ae⟩
  obtain ⟨h, hh_cont, hh_lift⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq_iteratedFDeriv
    g (hg_cd.continuous_iteratedFDeriv le_rfl) fun _ : Fin k ↦ Pi.single i₀ (1 : ℝ)
  have hh_coeff (m : d → ℤ) :
      mFourierCoeff h m = (2 * Real.pi * Complex.I) ^ k * ((m i₀ : ℂ) ^ k * c m) := by
    have hprod := TauCeti.UnitAddTorus.mFourierCoeff_eq_prod_smul_of_iteratedFDeriv hg_cd
      (fun _ : Fin k ↦ Pi.single i₀ (1 : ℝ)) hh_lift m
    have hsum_dir : ∑ j : d, (m j : ℂ) * (((Pi.single i₀ (1 : ℝ) : d → ℝ) j : ℝ) : ℂ) = m i₀ := by
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
    rw [hsum_dir, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hprod
    have hgm : mFourierCoeff g m = c m := by
      rw [← mFourierCoeff_congr_ae hg_ae m, FracSobolev.mFourierCoeff_ofCoefficientsOfNonneg]
    rw [hprod, hgm, mul_pow]
    ring
  let B : ℝ := ‖(⟨h, hh_cont⟩ : C(UnitAddTorus d, ℂ))‖
  have hB : ∀ z, ‖h z‖ ≤ B := fun z ↦ ContinuousMap.norm_coe_le_norm ⟨h, hh_cont⟩ z
  have htend : Tendsto (fun J : ℕ ↦ (2 * Real.pi) ^ k * ((2 : ℝ)⁻¹) ^ Fintype.card d *
      ∑ j ∈ Finset.range (J + 1), 1 / ((j : ℝ) + 1)) atTop atTop := by
    refine Filter.Tendsto.const_mul_atTop (by positivity) ?_
    exact Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨J, hJ⟩ := (htend.eventually_gt_atTop B).exists
  exact not_le_of_gt hJ (crit_fejer_lower_bound i₀ k hh_cont hB hh_coeff J)

/-- **Critical $H^{d/2}$ sharpness**: for any nonempty finite dimension `d`, there exists
`u : FracSobolev d ((Fintype.card d : ℝ) / 2)` admitting no continuous representative on
`UnitAddTorus d`. -/
theorem exists_memFracSobolev_half_card_not_ae_continuous {d : Type*} [Fintype d] [Nonempty d] :
    ∃ u : FracSobolev d ((Fintype.card d : ℝ) / 2),
      ¬ ∃ g : UnitAddTorus d → ℂ, Continuous g ∧ ∀ᵐ z, u.val z = g z := by
  obtain ⟨u, hu⟩ := exists_memFracSobolev_critical_not_ae_contDiff (d := d) 0
  let v : FracSobolev d ((Fintype.card d : ℝ) / 2) :=
    FracSobolev.toLower (by simp only [Nat.cast_zero, add_zero, le_refl]) u
  refine ⟨v, ?_⟩
  rintro ⟨g, hg_cont, hg_ae⟩
  refine hu ⟨g, ?_, by simpa only [v, FracSobolev.val_toLower] using hg_ae⟩
  rw [Nat.cast_zero, contDiff_zero]
  exact hg_cont.comp (continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i))

/-- **Concrete $H^1(\mathbb{T}^2)$ sharpness**: on `UnitAddTorus (Fin 2)`, there exists
`u : FracSobolev (Fin 2) 1` admitting no continuous representative. -/
theorem exists_memFracSobolev_one_finTwo_not_ae_continuous :
    ∃ u : FracSobolev (Fin 2) 1,
      ¬ ∃ g : UnitAddTorus (Fin 2) → ℂ, Continuous g ∧ ∀ᵐ z, u.val z = g z := by
  obtain ⟨u, hu⟩ := exists_memFracSobolev_half_card_not_ae_continuous (d := Fin 2)
  let v : FracSobolev (Fin 2) 1 :=
    FracSobolev.toLower (by simp only [Fintype.card_fin]; norm_num) u
  exact ⟨v, fun ⟨g, hg_cont, hg_ae⟩ ↦
    hu ⟨g, hg_cont, by simpa only [v, FracSobolev.val_toLower] using hg_ae⟩⟩

end CriticalCounterexample

/-! ### 5. Exact Characterization of $C^\infty(\mathbb{T}^d)$ -/

section SmoothCharacterization

variable {d : Type*} [Fintype d]

/-- **Characterization of smooth functions via integer Sobolev orders**: an `L²` function `f` on
`UnitAddTorus d` agrees almost everywhere with a member of `TauCeti.UnitAddTorus.smoothFunctions d`
if and only if `MemFracSobolev (m : ℝ) f` holds for every `m : ℕ`. -/
theorem exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev_nat
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∃ g ∈ TauCeti.UnitAddTorus.smoothFunctions d, ∀ᵐ z, f z = g z) ↔
      ∀ m : ℕ, MemFracSobolev (m : ℝ) f := by
  constructor
  · rintro ⟨g, hg_smooth, hg_ae⟩ m
    exact memFracSobolev_nat_of_contDiff_ae
      ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hg_smooth).of_le (mod_cast le_top)) hg_ae
  · intro hm
    let K : ℕ := Fintype.card d + 1
    have hK : (Fintype.card d : ℝ) / 2 < (K : ℝ) := by
      dsimp only [K]; push_cast
      linarith [show (0 : ℝ) ≤ Fintype.card d from Nat.cast_nonneg _]
    refine ⟨sobolevRep f, TauCeti.UnitAddTorus.mem_smoothFunctions.2 ?_, sobolevRep_ae_eq hK (hm K)⟩
    rw [contDiff_infty]
    intro k
    have hk : (k : ℝ) + (Fintype.card d : ℝ) / 2 < ((K + k : ℕ) : ℝ) := by
      dsimp only [K]; push_cast
      linarith [show (0 : ℝ) ≤ Fintype.card d from Nat.cast_nonneg _]
    exact contDiff_sobolevRep_lift hk (hm (K + k))

/-- **Characterization of smooth functions via all real Sobolev orders**: an `L²` function `f` on
`UnitAddTorus d` agrees almost everywhere with a member of `TauCeti.UnitAddTorus.smoothFunctions d`
if and only if `MemFracSobolev s f` holds for every `s : ℝ`. -/
theorem exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
    (∃ g ∈ TauCeti.UnitAddTorus.smoothFunctions d, ∀ᵐ z, f z = g z) ↔
      ∀ s : ℝ, MemFracSobolev s f := by
  refine ⟨?_, fun hs ↦ (exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev_nat f).2
    fun m ↦ hs (m : ℝ)⟩
  rintro ⟨g, hg_smooth, hg_ae⟩ s
  obtain ⟨m, hm⟩ := exists_nat_ge s
  exact ((exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev_nat f).1
    ⟨g, hg_smooth, hg_ae⟩ m).of_le hm

/-- **Fourier-coefficient characterization of smooth functions**: a sequence `c : (d → ℤ) → ℂ` is
the Fourier coefficient sequence of a function in `TauCeti.UnitAddTorus.smoothFunctions d` if and
only if `∑' n, torusBracketSq n ^ s * ‖c n‖ ^ 2` converges for every `s : ℝ`. -/
theorem mem_smoothFunctions_iff_forall_memFracSobolev_coeff (c : (d → ℤ) → ℂ) :
    (∃ g ∈ TauCeti.UnitAddTorus.smoothFunctions d, ∀ n, mFourierCoeff g n = c n) ↔
      ∀ s : ℝ, Summable fun n : d → ℤ ↦ torusBracketSq n ^ s * ‖c n‖ ^ 2 := by
  constructor
  · rintro ⟨g, hg_smooth, hgc⟩ s
    let G : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
      ((TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hg_smooth).memLp_of_hasCompactSupport
        (.of_compactSpace _)).toLp g
    have hmem := (memFracSobolev_iff s G).1 (memFracSobolev_of_smoothFunctions s hg_smooth)
    refine hmem.congr fun n ↦ ?_
    rw [mFourierCoeff_congr_ae (MemLp.coeFn_toLp _) n, hgc n]
  · intro hc
    have h0 := hc 0
    have hl2 : Summable fun n : d → ℤ ↦ ‖c n‖ ^ 2 := by
      simpa only [Real.rpow_zero, one_mul] using h0
    let u : FracSobolev d 0 := FracSobolev.ofCoefficients c h0 hl2
    have hall : ∀ s : ℝ, MemFracSobolev s u.val := fun s ↦ by
      rw [memFracSobolev_iff]
      refine (hc s).congr fun n ↦ ?_
      rw [FracSobolev.mFourierCoeff_ofCoefficients]
    obtain ⟨g, hg_smooth, hg_ae⟩ :=
      (exists_smoothFunctions_ae_eq_iff_forall_memFracSobolev u.val).2 hall
    refine ⟨g, hg_smooth, fun n ↦ ?_⟩
    rw [← mFourierCoeff_congr_ae hg_ae n, FracSobolev.mFourierCoeff_ofCoefficients]

end SmoothCharacterization

end UnitAddTorus
