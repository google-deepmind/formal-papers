module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Symmetry
public import PaperLib.Analysis.WalshFourier.Basic

import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Paley's Walsh–Dirichlet Kernel Identity and Dyadic-XOR Averaging

This module develops Paley's binary-digit expansion of the Walsh–Dirichlet kernel on `[0, 1)`,
the dyadic-block decomposition and $L^2$ increment estimate for bounded functions, and the
averaged squared Dirichlet kernel bound reduced to $m$-independent dyadic-XOR pairings.

## Main declarations

* `MeasureTheory.walshFunDirichletKernel_eq_paley`: Paley's binary-digit representation of
  $D_k(x, y)$ for $k < 2^m$ and $x, y \in [0, 1)$.
* `MeasureTheory.walshDyadicDiff`: the $r$-th dyadic partial-sum increment
  $\Delta_r g = S_{2^{r+1}}(g) - S_{2^r}(g)$, with measurability and integrability lemmas.
* `MeasureTheory.walshCoeff_rademacherFun_mul_walshDyadicDiff`,
  `MeasureTheory.walshFunPartialSum_two_pow_add`: dyadic-block coefficient shift and partial-sum
  factorization $S_{2^r + v}(g; x) = S_{2^r}(g; x) + r_{r+1}(x) S_v(r_{r+1} \Delta_r g; x)$.
* `MeasureTheory.abs_walshFunPartialSum_two_pow_le_of_ae_le`,
  `MeasureTheory.inv_two_pow_mul_sum_sq_walshFunPartialSum_le_of_ae_le`: uniform bound
  $|S_{2^r}(g; x)| \le B$ and mean-square decomposition for essentially bounded functions.
* `MeasureTheory.inv_two_pow_mul_sum_integral_sq_walshDyadicDiff_le`,
  `MeasureTheory.sum_range_sum_Ico_walshCoeff_sq_le`: dyadic-block $L^2$ increment average bound
  and Bessel-type dyadic frequency-block bound for $g \in L^2([0, 1))$.
* `MeasureTheory.abs_inv_two_pow_sum_walshFunDirichletKernel_mul_le`: averaged squared Dirichlet
  kernel bound on $[0, 1)$.
* `MeasureTheory.dyadicXor1D_mul_two_pow_eq`, `MeasureTheory.walshPairingShift`,
  `MeasureTheory.walshPairingMap`: $m$-independent dyadic-XOR pairing involution and its
  measure-preservation and dyadic-interval preimage API.
* `MeasureTheory.mem_filter_dyadicBlock_iff`,
  `MeasureTheory.inv_two_pow_sum_sq_walshFunPartialSum_le_pairing`: dyadic-block containment
  characterization and reduction of $2^{-m} \sum_{k < 2^m} S_k(b; x)^2$ to dyadic-XOR pairings.

## References

* Ushangi Goginava, *de la Vallée Poussin Means of Walsh-Fourier Expansions*, arXiv:2605.05135
  (2026) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open PaperLib.MeasureTheory
open scoped ENNReal

namespace MeasureTheory

section PaleyKernel

private lemma rademacherFun_eq_one_or_neg_one (i : ℕ) (t : ℝ) :
    rademacherFun i t = 1 ∨ rademacherFun i t = -1 :=
  (abs_eq zero_le_one).1 (abs_rademacherFun i t)

private lemma add_two_pow_div_two_pow_mod_two {m k' j : ℕ} (hj : j < m) :
    ((2 ^ m + k') / 2 ^ j) % 2 = (k' / 2 ^ j) % 2 := by
  have hpow : 2 ^ m = 2 ^ j * (2 ^ (m - 1 - j) * 2) := by
    rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
  rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]; omega

/-- **Paley's identity** for the Walsh–Dirichlet kernel: for `k < 2 ^ m` and `x, y ∈ [0, 1)`,
`D_k(x, y)` expands in terms of the binary digits of `k`, Rademacher functions, and dyadic blocks
`dyadicBlock j x`. -/
theorem walshFunDirichletKernel_eq_paley {m k : ℕ} (hk : k < 2 ^ m)
    {x y : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    walshFunDirichletKernel k x y =
      walshFun k x * walshFun k y *
        ∑ j ∈ Finset.range m,
          (((k / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x * rademacherFun (j + 1) y *
            ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y) := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | succ m ih =>
    by_cases hkm : k < 2 ^ m
    · rw [Finset.sum_range_succ, Nat.div_eq_of_lt hkm, Nat.zero_mod, Nat.cast_zero]
      simp only [zero_mul, add_zero]; exact ih hkm
    · obtain ⟨k', hk', rfl⟩ : ∃ k' < 2 ^ m, k = 2 ^ m + k' :=
        ⟨k - 2 ^ m, by rw [pow_succ'] at hk; omega, by omega⟩
      have hsplit : walshFunDirichletKernel (2 ^ m + k') x y =
          (2 : ℝ) ^ m * (dyadicBlock m x).indicator 1 y +
            rademacherFun (m + 1) x * rademacherFun (m + 1) y * walshFunDirichletKernel k' x y := by
        rw [walshFunDirichletKernel_def, Finset.sum_range_add, ← walshFunDirichletKernel_def,
          walshFunDirichletKernel_two_pow m hx hy]
        have hind : (dyadicBlock m x).indicator (fun _ ↦ (2 : ℝ) ^ m) y =
            (2 : ℝ) ^ m * (dyadicBlock m x).indicator 1 y := by
          by_cases hym : y ∈ dyadicBlock m x <;> simp [hym]
        rw [hind]; congr 1; rw [walshFunDirichletKernel_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hu' : u < 2 ^ m := (Finset.mem_range.1 hu).trans hk'
        rw [walshFun_mul_rademacherFun_eq hu', walshFun_mul_rademacherFun_eq hu']; ring
      have hrhs_low :
          ∑ j ∈ Finset.range m, ((((2 ^ m + k') / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x *
              rademacherFun (j + 1) y * ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y) =
          ∑ j ∈ Finset.range m, (((k' / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x *
              rademacherFun (j + 1) y * ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [add_two_pow_div_two_pow_mod_two (Finset.mem_range.1 hj)]
      have hdiv_m : (2 ^ m + k') / 2 ^ m = 1 := by
        rw [Nat.add_div_left _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hk']
      have hrad_block :
          walshFun k' x * walshFun k' y * (dyadicBlock m x).indicator 1 y =
            (dyadicBlock m x).indicator 1 y := by
        by_cases hym : y ∈ dyadicBlock m x
        · have hagree := (mem_dyadicBlock_iff_rademacherFun hx hy).1 hym
          have hweq : walshFun k' x = walshFun k' y := by
            rw [walshFun_eq_prod_range hk', walshFun_eq_prod_range hk']
            exact Finset.prod_congr rfl fun r hr ↦ by rw [hagree r (Finset.mem_range.1 hr)]
          rw [Set.indicator_of_mem hym, Pi.one_apply, mul_one, hweq, ← sq, walshFun_sq]
        · simp [hym]
      rw [hsplit, ih hk', Finset.sum_range_succ, hrhs_low, hdiv_m,
        walshFun_mul_rademacherFun_eq hk', walshFun_mul_rademacherFun_eq hk']
      simp only [Nat.one_mod, Nat.cast_one, one_mul, mul_add]
      have hrx : rademacherFun (m + 1) x * rademacherFun (m + 1) x = 1 := by
        rw [← sq, rademacherFun_sq]
      have hry : rademacherFun (m + 1) y * rademacherFun (m + 1) y = 1 := by
        rw [← sq, rademacherFun_sq]
      calc (2 : ℝ) ^ m * (dyadicBlock m x).indicator 1 y +
            rademacherFun (m + 1) x * rademacherFun (m + 1) y * (walshFun k' x * walshFun k' y *
              ∑ j ∈ Finset.range m, (((k' / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x *
                rademacherFun (j + 1) y * ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y))
          = (rademacherFun (m + 1) x * walshFun k' x) *
              (rademacherFun (m + 1) y * walshFun k' y) * ∑ j ∈ Finset.range m,
                (((k' / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x *
                  rademacherFun (j + 1) y * ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y) +
              (rademacherFun (m + 1) x * rademacherFun (m + 1) x) *
                (rademacherFun (m + 1) y * rademacherFun (m + 1) y) *
                (walshFun k' x * walshFun k' y * (dyadicBlock m x).indicator 1 y) *
                (2 : ℝ) ^ m := by rw [hrx, hry, hrad_block]; ring
        _ = _ := by ring

end PaleyKernel

section DyadicBlockDecomposition

/-- The `r`-th dyadic partial-sum increment `Δ_r g = S_{2^(r+1)}(g) - S_{2^r}(g)`. -/
def walshDyadicDiff (g : ℝ → ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  walshFunPartialSum g (2 ^ (r + 1)) x - walshFunPartialSum g (2 ^ r) x

theorem walshDyadicDiff_def (g : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    walshDyadicDiff g r x =
      walshFunPartialSum g (2 ^ (r + 1)) x - walshFunPartialSum g (2 ^ r) x := by
  unfold walshDyadicDiff; rfl

@[simp, grind =] theorem walshDyadicDiff_zero_fun (r : ℕ) (x : ℝ) :
    walshDyadicDiff (fun _ ↦ 0) r x = 0 := by simp [walshDyadicDiff_def]

@[fun_prop] theorem measurable_walshDyadicDiff (g : ℝ → ℝ) (r : ℕ) :
    Measurable (walshDyadicDiff g r) := by
  rw [funext (walshDyadicDiff_def g r)]
  exact (measurable_walshFunPartialSum g _).sub (measurable_walshFunPartialSum g _)

/-- Every dyadic partial-sum increment `walshDyadicDiff g r` is integrable on `[0, 1)`. -/
theorem integrableOn_walshDyadicDiff (g : ℝ → ℝ) (r : ℕ) :
    IntegrableOn (walshDyadicDiff g r) (Set.Ico (0 : ℝ) 1) volume := by
  rw [funext (walshDyadicDiff_def g r)]
  exact (integrableOn_walshFunPartialSum g _).sub (integrableOn_walshFunPartialSum g _)

/-- Coefficient shift for a dyadic increment: for `u < 2 ^ r`, the `u`-th Walsh–Fourier
coefficient of `r_{r + 1} * Δ_r g` equals `walshCoeff g (2 ^ r + u)`. -/
theorem walshCoeff_rademacherFun_mul_walshDyadicDiff (g : ℝ → ℝ) {r u : ℕ} (hu : u < 2 ^ r) :
    walshCoeff (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) u =
      walshCoeff g (2 ^ r + u) := by
  have heq : (fun y ↦ (rademacherFun (r + 1) y * walshDyadicDiff g r y) * walshFun u y) =
      fun y ↦ walshDyadicDiff g r y * walshFun (2 ^ r + u) y := by
    ext y; rw [walshFun_mul_rademacherFun_eq hu]; ring
  rw [walshCoeff_def, heq, ← walshCoeff_def, funext (walshDyadicDiff_def g r),
    walshCoeff_sub (integrableOn_walshFunPartialSum g _) (integrableOn_walshFunPartialSum g _),
    walshCoeff_walshFunPartialSum, walshCoeff_walshFunPartialSum]
  have hlt1 : 2 ^ r + u < 2 ^ (r + 1) := by rw [pow_succ']; omega
  have hlt2 : ¬ 2 ^ r + u < 2 ^ r := by omega
  simp [hlt1, hlt2]

/-- Dyadic block decomposition of Walsh partial sums: for `v ≤ 2 ^ r`,
`S_{2^r + v}(g; x) = S_{2^r}(g; x) + r_{r + 1}(x) * S_v(r_{r + 1} * Δ_r g; x)`. -/
theorem walshFunPartialSum_two_pow_add (g : ℝ → ℝ) {r v : ℕ} (hv : v ≤ 2 ^ r) (x : ℝ) :
    walshFunPartialSum g (2 ^ r + v) x =
      walshFunPartialSum g (2 ^ r) x + rademacherFun (r + 1) x *
        walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x := by
  rw [walshFunPartialSum_def, walshFunPartialSum_def, walshFunPartialSum_def, Finset.sum_range_add,
    Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_lt : u < 2 ^ r := (Finset.mem_range.1 hu).trans_le hv
  rw [walshCoeff_rademacherFun_mul_walshDyadicDiff g hu_lt, walshFun_mul_rademacherFun_eq hu_lt]
  ring

/-- Uniform bound on `2 ^ r`-th Walsh partial sums: if `|g| ≤ B` a.e. on `[0, 1)`, then
`|S_{2^r}(g; x)| ≤ B` for every `x ∈ [0, 1)` and `r : ℕ`. -/
theorem abs_walshFunPartialSum_two_pow_le_of_ae_le {g : ℝ → ℝ} {B : ℝ}
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume)
    (hgB : ∀ᵐ y ∂volume.restrict (Set.Ico (0 : ℝ) 1), |g y| ≤ B)
    (r : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |walshFunPartialSum g (2 ^ r) x| ≤ B := by
  rw [walshFunPartialSum_two_pow_eq_setAverage hg r hx, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)]
  have hvol_ne : volume (dyadicBlock r x) ≠ ⊤ := by
    rw [volume_dyadicBlock]; exact ENNReal.ofReal_ne_top
  have hle1 : |∫ y in dyadicBlock r x, g y| ≤ ∫ y in dyadicBlock r x, |g y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
  have hle2 : ∫ y in dyadicBlock r x, |g y| ≤ ∫ _ in dyadicBlock r x, B :=
    integral_mono_ae (hg.mono_set (dyadicBlock_subset_Ico hx)).norm
      (integrableOn_const (hs := hvol_ne))
      (ae_restrict_of_ae_restrict_of_subset (dyadicBlock_subset_Ico hx) hgB)
  have hint_B : ∫ _ in dyadicBlock r x, B = ((2 : ℝ) ^ r)⁻¹ * B := by
    rw [setIntegral_const, smul_eq_mul, volume_real_dyadicBlock]
  calc (2 : ℝ) ^ r * |∫ y in dyadicBlock r x, g y|
      ≤ (2 : ℝ) ^ r * (((2 : ℝ) ^ r)⁻¹ * B) :=
        mul_le_mul_of_nonneg_left (hle1.trans (hle2.trans_eq hint_B)) (by positivity)
    _ = B := by field_simp

private lemma sum_range_two_pow (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 ^ m), f k =
      f 0 + ∑ r ∈ Finset.range m, ∑ v ∈ Finset.range (2 ^ r), f (2 ^ r + v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_two_pow_le (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ', two_mul]; linarith

/-- Mean-square decomposition of Walsh partial sums of an essentially bounded function `g` on
`[0, 1)`. -/
theorem inv_two_pow_mul_sum_sq_walshFunPartialSum_le_of_ae_le {g : ℝ → ℝ} {B : ℝ}
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume)
    (hgB : ∀ᵐ y ∂volume.restrict (Set.Ico (0 : ℝ) 1), |g y| ≤ B)
    (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum g k x ^ 2 ≤
      2 * B ^ 2 +
        2 * ∑ r ∈ Finset.range m, ((2 : ℝ) ^ r)⁻¹ *
          ∑ v ∈ Finset.range (2 ^ r),
            walshFunPartialSum
              (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 := by
  rw [sum_range_two_pow (fun k ↦ walshFunPartialSum g k x ^ 2) m,
    walshFunPartialSum_zero_index, zero_pow two_ne_zero, zero_add]
  have hblock : ∀ r ∈ Finset.range m,
      ∑ v ∈ Finset.range (2 ^ r), walshFunPartialSum g (2 ^ r + v) x ^ 2 ≤
        (2 : ℝ) ^ r * (2 * B ^ 2) + 2 * ∑ v ∈ Finset.range (2 ^ r),
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 := by
    intro r _
    have hmain_sq : walshFunPartialSum g (2 ^ r) x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (walshFunPartialSum g (2 ^ r) x)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_walshFunPartialSum_two_pow_le_of_ae_le hg hgB r hx) 2
    have hterm : ∀ v ∈ Finset.range (2 ^ r), walshFunPartialSum g (2 ^ r + v) x ^ 2 ≤
        2 * B ^ 2 + 2 * walshFunPartialSum
          (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 := fun v hv ↦ by
      rw [walshFunPartialSum_two_pow_add g (Finset.mem_range.1 hv).le x]
      have hsq_rad : (rademacherFun (r + 1) x * walshFunPartialSum
            (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x) ^ 2 =
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 := by
        rw [mul_pow, rademacherFun_sq, one_mul]
      nlinarith [sq_nonneg (walshFunPartialSum g (2 ^ r) x - rademacherFun (r + 1) x *
        walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x)]
    calc ∑ v ∈ Finset.range (2 ^ r), walshFunPartialSum g (2 ^ r + v) x ^ 2
        ≤ ∑ v ∈ Finset.range (2 ^ r), (2 * B ^ 2 + 2 * walshFunPartialSum
            (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ r * (2 * B ^ 2) + 2 * ∑ v ∈ Finset.range (2 ^ r),
            walshFunPartialSum
              (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hB_part : ((2 : ℝ) ^ m)⁻¹ * ∑ r ∈ Finset.range m, (2 : ℝ) ^ r * (2 * B ^ 2) ≤
      2 * B ^ 2 := by
    rw [← Finset.sum_mul]
    calc ((2 : ℝ) ^ m)⁻¹ * ((∑ r ∈ Finset.range m, (2 : ℝ) ^ r) * (2 * B ^ 2))
        ≤ ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (2 * B ^ 2)) := by
          gcongr; exact sum_range_two_pow_le m
      _ = 2 * B ^ 2 := by field_simp
  have hinc_part :
      ∑ r ∈ Finset.range m, ((2 : ℝ) ^ m)⁻¹ * ∑ v ∈ Finset.range (2 ^ r),
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 ≤
        ∑ r ∈ Finset.range m, ((2 : ℝ) ^ r)⁻¹ * ∑ v ∈ Finset.range (2 ^ r),
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 :=
    Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hr).le))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ r ∈ Finset.range m,
          ∑ v ∈ Finset.range (2 ^ r), walshFunPartialSum g (2 ^ r + v) x ^ 2
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ r ∈ Finset.range m, ((2 : ℝ) ^ r * (2 * B ^ 2) +
          2 * ∑ v ∈ Finset.range (2 ^ r),
            walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock) (by positivity)
    _ = ((2 : ℝ) ^ m)⁻¹ * ∑ r ∈ Finset.range m, (2 : ℝ) ^ r * (2 * B ^ 2) +
          2 * ∑ r ∈ Finset.range m, ((2 : ℝ) ^ m)⁻¹ * ∑ v ∈ Finset.range (2 ^ r),
            walshFunPartialSum
              (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 := by
        simp_rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]; ring_nf
    _ ≤ _ := by linarith

/-- `L²` bound on the dyadic-block increment averages:
`2^{-r} ∑_{v < 2^r} ∫_0^1 |S_v(r_{r+1} Δ_r g; x)|^2 dx ≤ ∑_{k ∈ [2^r, 2^{r+1})} ĝ(k)^2`. -/
theorem inv_two_pow_mul_sum_integral_sq_walshDyadicDiff_le (g : ℝ → ℝ) (r : ℕ) :
    ((2 : ℝ) ^ r)⁻¹ * ∑ v ∈ Finset.range (2 ^ r), ∫ x in Set.Ico (0 : ℝ) 1,
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 ≤
      ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff g k ^ 2 := by
  have hsum_ico : ∑ u ∈ Finset.range (2 ^ r), walshCoeff g (2 ^ r + u) ^ 2 =
      ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff g k ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 ^ (r + 1) - 2 ^ r = 2 ^ r by rw [pow_succ']; omega]
  have hterm : ∀ v ∈ Finset.range (2 ^ r), ∫ x in Set.Ico (0 : ℝ) 1,
        walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2 ≤
      ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff g k ^ 2 := fun v hv ↦ by
    rw [integral_sq_walshFunPartialSum]
    calc ∑ u ∈ Finset.range v,
          walshCoeff (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) u ^ 2
        ≤ ∑ u ∈ Finset.range (2 ^ r),
            walshCoeff (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) u ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.mem_range.1 hv).le)
            fun _ _ _ ↦ sq_nonneg _
      _ = ∑ u ∈ Finset.range (2 ^ r), walshCoeff g (2 ^ r + u) ^ 2 :=
          Finset.sum_congr rfl fun u hu ↦ by
            rw [walshCoeff_rademacherFun_mul_walshDyadicDiff g (Finset.mem_range.1 hu)]
      _ = _ := hsum_ico
  calc ((2 : ℝ) ^ r)⁻¹ * ∑ v ∈ Finset.range (2 ^ r), ∫ x in Set.Ico (0 : ℝ) 1,
          walshFunPartialSum (fun y ↦ rademacherFun (r + 1) y * walshDyadicDiff g r y) v x ^ 2
      ≤ ((2 : ℝ) ^ r)⁻¹ * ∑ _ ∈ Finset.range (2 ^ r),
          ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff g k ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = _ := by simp

/-- Bessel-type bound for dyadic frequency blocks `[2^r, 2^{r+1})` when `g ∈ L²([0, 1))`. -/
theorem sum_range_sum_Ico_walshCoeff_sq_le {g : ℝ → ℝ}
    (hg : MemLp g 2 unitIntervalVolume) (m : ℕ) :
    ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff g k ^ 2 ≤
      ∫ x in Set.Ico (0 : ℝ) 1, g x ^ 2 := by
  have heq : ∑ r ∈ Finset.range m, ∑ k ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), walshCoeff g k ^ 2 =
      ∑ k ∈ Finset.Ico 1 (2 ^ m), walshCoeff g k ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_consecutive _ Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))]
  rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun _ _ _ ↦ sq_nonneg _).trans
    (bessel_walshCoeff_le hg (2 ^ m))

end DyadicBlockDecomposition

section AveragedKernelAndPairing

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) zero_le_one).trans_eq
      (one_mul 1)

private lemma sum_prod_ite_binary (m : ℕ) (a₀ a₁ : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ m),
        ∏ r ∈ Finset.range m, (if (k / 2 ^ r) % 2 = 0 then a₀ r else a₁ r) =
      ∏ r ∈ Finset.range m, (a₀ r + a₁ r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add, Finset.prod_range_succ, ← ih]
    have hlow : ∑ k ∈ Finset.range (2 ^ m),
        ∏ r ∈ Finset.range (m + 1), (if (k / 2 ^ r) % 2 = 0 then a₀ r else a₁ r) =
        (∑ k ∈ Finset.range (2 ^ m),
          ∏ r ∈ Finset.range m, (if (k / 2 ^ r) % 2 = 0 then a₀ r else a₁ r)) * a₀ m := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_range_succ, Nat.div_eq_of_lt (Finset.mem_range.1 hk), Nat.zero_mod]; simp
    have hhigh : ∑ k ∈ Finset.range (2 ^ m),
        ∏ r ∈ Finset.range (m + 1), (if ((2 ^ m + k) / 2 ^ r) % 2 = 0 then a₀ r else a₁ r) =
        (∑ k ∈ Finset.range (2 ^ m),
          ∏ r ∈ Finset.range m, (if (k / 2 ^ r) % 2 = 0 then a₀ r else a₁ r)) * a₁ m := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_range_succ, Nat.add_div_left _ (Nat.two_pow_pos m),
        Nat.div_eq_of_lt (Finset.mem_range.1 hk), zero_add]
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte]
      congr 1
      exact Finset.prod_congr rfl fun r hr ↦ by
        rw [add_two_pow_div_two_pow_mod_two (Finset.mem_range.1 hr)]
    rw [hlow, hhigh, ← mul_add]

/-- Averaged squared Walsh–Dirichlet kernel bound on `[0, 1)`. -/
theorem abs_inv_two_pow_sum_walshFunDirichletKernel_mul_le (m : ℕ) {x y z : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    |((2 : ℝ) ^ m)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ m), walshFunDirichletKernel k x y * walshFunDirichletKernel k x z| ≤
      ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m,
        (2 : ℝ) ^ (j + ℓ) *
          ((dyadicBlock j x).indicator 1 y * (dyadicBlock ℓ x).indicator 1 z) *
          ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
            (if rademacherFun (r + 1) y = rademacherFun (r + 1) z then (1 : ℝ) else 0) := by
  let ε : ℕ → ℝ := fun r ↦ rademacherFun (r + 1) y * rademacherFun (r + 1) z
  let S : ℕ → ℕ → ℝ := fun j ℓ ↦
    rademacherFun (j + 1) x * rademacherFun (j + 1) y *
      rademacherFun (ℓ + 1) x * rademacherFun (ℓ + 1) z
  let B : ℕ → ℕ → ℝ := fun j ℓ ↦
    (2 : ℝ) ^ (j + ℓ) * ((dyadicBlock j x).indicator 1 y * (dyadicBlock ℓ x).indicator 1 z)
  have hS_abs : ∀ j ℓ, |S j ℓ| = 1 := fun j ℓ ↦ by
    simp only [S, abs_mul, abs_rademacherFun, mul_one]
  have hB_nonneg : ∀ j ℓ, 0 ≤ B j ℓ := fun j ↦ fun ℓ ↦ mul_nonneg (by positivity)
    (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hprod_k : ∀ k < 2 ^ m, walshFunDirichletKernel k x y * walshFunDirichletKernel k x z =
      ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, S j ℓ * B j ℓ * ∏ r ∈ Finset.range m,
        (if (k / 2 ^ r) % 2 = 0 then (if r = j ∨ r = ℓ then (0 : ℝ) else 1) else ε r) := by
    intro k hk
    rw [walshFunDirichletKernel_eq_paley hk hx hy, walshFunDirichletKernel_eq_paley hk hx hz]
    have hwf : (walshFun k x * walshFun k y) * (walshFun k x * walshFun k z) =
        ∏ r ∈ Finset.range m, ε r ^ ((k / 2 ^ r) % 2) := by
      have hsq : walshFun k x * walshFun k x = 1 := by rw [← sq, walshFun_sq]
      calc (walshFun k x * walshFun k y) * (walshFun k x * walshFun k z)
          = (walshFun k x * walshFun k x) * (walshFun k y * walshFun k z) := by ring
        _ = (∏ r ∈ Finset.range m, rademacherFun (r + 1) y ^ ((k / 2 ^ r) % 2)) *
              (∏ r ∈ Finset.range m, rademacherFun (r + 1) z ^ ((k / 2 ^ r) % 2)) := by
            rw [hsq, one_mul, walshFun_eq_prod_range hk, walshFun_eq_prod_range hk]
        _ = ∏ r ∈ Finset.range m, ε r ^ ((k / 2 ^ r) % 2) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun r _ ↦ by simp only [ε, mul_pow]
    have hrearr :
        (walshFun k x * walshFun k y *
          ∑ j ∈ Finset.range m, (((k / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x *
            rademacherFun (j + 1) y * ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y)) *
        (walshFun k x * walshFun k z *
          ∑ ℓ ∈ Finset.range m, (((k / 2 ^ ℓ) % 2 : ℕ) : ℝ) * rademacherFun (ℓ + 1) x *
            rademacherFun (ℓ + 1) z * ((2 : ℝ) ^ ℓ * (dyadicBlock ℓ x).indicator 1 z)) =
        ((∑ j ∈ Finset.range m, (((k / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x *
            rademacherFun (j + 1) y * ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y)) *
          (∑ ℓ ∈ Finset.range m, (((k / 2 ^ ℓ) % 2 : ℕ) : ℝ) * rademacherFun (ℓ + 1) x *
            rademacherFun (ℓ + 1) z * ((2 : ℝ) ^ ℓ * (dyadicBlock ℓ x).indicator 1 z))) *
          ((walshFun k x * walshFun k y) * (walshFun k x * walshFun k z)) := by ring
    rw [hrearr, hwf, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hterm_eq :
        ((((k / 2 ^ j) % 2 : ℕ) : ℝ) * rademacherFun (j + 1) x * rademacherFun (j + 1) y *
            ((2 : ℝ) ^ j * (dyadicBlock j x).indicator 1 y)) *
          ((((k / 2 ^ ℓ) % 2 : ℕ) : ℝ) * rademacherFun (ℓ + 1) x * rademacherFun (ℓ + 1) z *
            ((2 : ℝ) ^ ℓ * (dyadicBlock ℓ x).indicator 1 z)) *
          ∏ r ∈ Finset.range m, ε r ^ ((k / 2 ^ r) % 2) =
        S j ℓ * B j ℓ * ((((k / 2 ^ j) % 2 : ℕ) : ℝ) * (((k / 2 ^ ℓ) % 2 : ℕ) : ℝ) *
          ∏ r ∈ Finset.range m, ε r ^ ((k / 2 ^ r) % 2)) := by
      simp only [S, B, pow_add]; ring
    rw [hterm_eq]; congr 1
    have hprod_eq :
        ∏ r ∈ Finset.range m,
            (if (k / 2 ^ r) % 2 = 0 then (if r = j ∨ r = ℓ then (0 : ℝ) else 1) else ε r) =
          ∏ r ∈ Finset.range m,
            ((if r = j then (((k / 2 ^ r) % 2 : ℕ) : ℝ) else 1) *
             ((if r = ℓ then (((k / 2 ^ r) % 2 : ℕ) : ℝ) else 1) * ε r ^ ((k / 2 ^ r) % 2))) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ r) with hr0 | hr1
      · by_cases hrj : r = j <;> by_cases hrℓ : r = ℓ
        · subst hrj; subst hrℓ; simp [hr0]
        · subst hrj; simp [hr0, hrℓ]
        · subst hrℓ; simp [hr0]
        · simp [hr0, hrj, hrℓ]
      · by_cases hrj : r = j <;> by_cases hrℓ : r = ℓ
        · subst hrj; subst hrℓ; simp [hr1]
        · subst hrj; simp [hr1, hrℓ]
        · subst hrℓ; simp [hr1]
        · simp [hr1, hrj, hrℓ]
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hj_p : ∏ r ∈ Finset.range m, (if r = j then (((k / 2 ^ r) % 2 : ℕ) : ℝ) else 1) =
        (((k / 2 ^ j) % 2 : ℕ) : ℝ) := by simp [Finset.mem_range.1 hj]
    have hℓ_p : ∏ r ∈ Finset.range m, (if r = ℓ then (((k / 2 ^ r) % 2 : ℕ) : ℝ) else 1) =
        (((k / 2 ^ ℓ) % 2 : ℕ) : ℝ) := by simp [Finset.mem_range.1 hℓ]
    rw [hj_p, hℓ_p, mul_assoc]
  have hsum_k :
      ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
          walshFunDirichletKernel k x y * walshFunDirichletKernel k x z =
        ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, S j ℓ * B j ℓ * (((2 : ℝ) ^ m)⁻¹ *
          ∏ r ∈ Finset.range m, ((if r = j ∨ r = ℓ then (0 : ℝ) else 1) + ε r)) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hprod_k k (Finset.mem_range.1 hk), Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range (2 ^ m)) (t := Finset.range m)]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hfact : ∑ k ∈ Finset.range (2 ^ m), S j ℓ * B j ℓ * ∏ r ∈ Finset.range m,
          (if (k / 2 ^ r) % 2 = 0 then (if r = j ∨ r = ℓ then (0 : ℝ) else 1) else ε r) =
        S j ℓ * B j ℓ * ∑ k ∈ Finset.range (2 ^ m), ∏ r ∈ Finset.range m,
          (if (k / 2 ^ r) % 2 = 0 then (if r = j ∨ r = ℓ then (0 : ℝ) else 1) else ε r) := by
      rw [← Finset.mul_sum]
    rw [hfact, sum_prod_ite_binary]; ring
  rw [hsum_k]
  calc |∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, S j ℓ * B j ℓ * (((2 : ℝ) ^ m)⁻¹ *
          ∏ r ∈ Finset.range m, ((if r = j ∨ r = ℓ then (0 : ℝ) else 1) + ε r))|
      ≤ ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, |S j ℓ * B j ℓ * (((2 : ℝ) ^ m)⁻¹ *
          ∏ r ∈ Finset.range m, ((if r = j ∨ r = ℓ then (0 : ℝ) else 1) + ε r))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, B j ℓ *
          ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
            (if rademacherFun (r + 1) y = rademacherFun (r + 1) z then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
        rw [abs_mul, abs_mul, hS_abs, one_mul, abs_of_nonneg (hB_nonneg j ℓ), abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹)]
        refine mul_le_mul_of_nonneg_left ?_ (hB_nonneg j ℓ)
        have htwo_pow : ((2 : ℝ) ^ m)⁻¹ = ∏ _ ∈ Finset.range m, |(2 : ℝ)⁻¹| := by
          simp [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
        rw [htwo_pow, Finset.abs_prod, ← Finset.prod_mul_distrib,
          ← Finset.prod_filter_mul_prod_filter_not (Finset.range m) (fun r ↦ r ≠ j ∧ r ≠ ℓ)]
        have hbad : ∏ r ∈ (Finset.range m).filter (fun r ↦ ¬(r ≠ j ∧ r ≠ ℓ)),
            |(2 : ℝ)⁻¹| * |((if r = j ∨ r = ℓ then (0 : ℝ) else 1) + ε r)| ≤ 1 := by
          refine prod_le_one_of_nonneg _ _ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
          have hor : r = j ∨ r = ℓ := by have := (Finset.mem_filter.1 hr).2; tauto
          have hε : |ε r| = 1 := by simp [ε]
          simp [hor, hε]; norm_num
        have hgood : ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
            |(2 : ℝ)⁻¹| * |((if r = j ∨ r = ℓ then (0 : ℝ) else 1) + ε r)| =
            ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
              (if rademacherFun (r + 1) y = rademacherFun (r + 1) z then (1 : ℝ) else 0) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : ¬(r = j ∨ r = ℓ) := by have := (Finset.mem_filter.1 hr).2; tauto
          simp only [hne, ↓reduceIte]
          rcases rademacherFun_eq_one_or_neg_one (r + 1) y with hy1 | hy1 <;>
            rcases rademacherFun_eq_one_or_neg_one (r + 1) z with hz1 | hz1 <;>
            simp [ε, hy1, hz1] <;> norm_num
        rw [hgood]
        exact mul_le_of_le_one_right
          (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hbad

private lemma xor_two_mul_add_pow_local (j r m' d : ℕ) (hr : r < 2 ^ d) :
    (j * 2 ^ d + r) ^^^ (m' * 2 ^ d) = (j ^^^ m') * 2 ^ d + r := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < d
  · have hmod (q : ℕ) : (q * 2 ^ d + r).testBit i = r.testBit i := by
      rw [Nat.mul_comm q (2 ^ d), Nat.testBit_two_pow_mul_add q hr i,
        ite_eq_left_of_eq_true _ _ (eq_true hi)]
    have hm : (m' * 2 ^ d).testBit i = false := by simp [Nat.testBit_mul_two_pow, hi]
    simp [Nat.testBit_xor, hmod j, hmod (j ^^^ m'), hm]
  · have hge : d ≤ i := Nat.le_of_not_lt hi
    have hdiv (q : ℕ) : (q * 2 ^ d + r).testBit i = q.testBit (i - d) := by
      rw [Nat.mul_comm q (2 ^ d), Nat.testBit_two_pow_mul_add q hr i,
        ite_eq_right_of_eq_false _ _ (eq_false hi)]
    rw [Nat.testBit_xor, hdiv j, hdiv (j ^^^ m'), Nat.testBit_mul_two_pow,
      decide_eq_true hge, Bool.true_and, Nat.testBit_xor]

private lemma floor_mul_two_pow_sub_local {ℓ s : ℕ} (hs : s ≤ ℓ) {x : ℝ} (hx : 0 ≤ x) :
    ⌊x * (2 : ℝ) ^ s⌋₊ = ⌊x * (2 : ℝ) ^ ℓ⌋₊ / 2 ^ (ℓ - s) := by
  set q := ⌊x * (2 : ℝ) ^ s⌋₊; set j := ⌊x * (2 : ℝ) ^ ℓ⌋₊
  have hpow : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ s * (2 : ℝ) ^ (ℓ - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  have hL : q * 2 ^ (ℓ - s) ≤ j := (Nat.le_floor_iff (mul_nonneg hx (by positivity))).mpr (by
    push_cast; rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hx (by positivity))) (by positivity))
  have hR : j < (q + 1) * 2 ^ (ℓ - s) := by
    have hR_real : (j : ℝ) < (((q + 1) * 2 ^ (ℓ - s) : ℕ) : ℝ) := by
      refine (Nat.floor_le (mul_nonneg hx (by positivity))).trans_lt ?_
      push_cast; rw [hpow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)
    exact_mod_cast hR_real
  have h1 : q ≤ j / 2 ^ (ℓ - s) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hL
  have h2 : j / 2 ^ (ℓ - s) < q + 1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hR
  omega

/-- Shift-scaling invariance of `dyadicXor1D`: if `t ≤ m`, then shifting at resolution `m` by
`M * 2 ^ (m - t)` agrees everywhere with shifting at resolution `t` by `M`. -/
theorem dyadicXor1D_mul_two_pow_eq {t m : ℕ} (htm : t ≤ m) (M : ℕ) (x : ℝ) :
    dyadicXor1D m (M * 2 ^ (m - t)) x = dyadicXor1D t M x := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · rw [dyadicXor1D_def, dyadicXor1D_def]; simp only [hx, ↓reduceIte]
    set d := m - t
    have hm_eq : m = t + d := (Nat.add_sub_of_le htm).symm
    have hmod : (M * 2 ^ d) % 2 ^ m = (M % 2 ^ t) * 2 ^ d := by
      rw [hm_eq, pow_add, Nat.mul_mod_mul_right]
    have hq_eq : ⌊x * (2 : ℝ) ^ m⌋₊ / 2 ^ d = ⌊x * (2 : ℝ) ^ t⌋₊ :=
      (floor_mul_two_pow_sub_local htm hx.1).symm
    set q := ⌊x * (2 : ℝ) ^ t⌋₊; set k := ⌊x * (2 : ℝ) ^ m⌋₊; set r := k % 2 ^ d
    have hk_eq : q * 2 ^ d + r = k := by
      rw [← hq_eq, mul_comm]; exact Nat.div_add_mod k (2 ^ d)
    have hxor : k ^^^ ((M * 2 ^ d) % 2 ^ m) = (q ^^^ (M % 2 ^ t)) * 2 ^ d + r := by
      rw [hmod, ← hk_eq]
      exact xor_two_mul_add_pow_local q r (M % 2 ^ t) d (Nat.mod_lt k (Nat.two_pow_pos d))
    rw [hxor, ← hk_eq]; push_cast
    have h2pow : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (-(t : ℤ)) := by
      rw [hm_eq, Nat.cast_add, neg_add, zpow_add₀ two_ne_zero, zpow_neg, zpow_neg,
        zpow_natCast, zpow_natCast]; field_simp
    rw [show (((q ^^^ (M % 2 ^ t) : ℕ) : ℝ) * (2 : ℝ) ^ d + (r : ℝ) -
        ((q : ℝ) * (2 : ℝ) ^ d + (r : ℝ))) * (2 : ℝ) ^ (-(m : ℤ)) =
        (((q ^^^ (M % 2 ^ t) : ℕ) : ℝ) - (q : ℝ)) * ((2 : ℝ) ^ d * (2 : ℝ) ^ (-(m : ℤ))) by ring,
      h2pow]
  · rw [dyadicXor1D_of_notMem hx, dyadicXor1D_of_notMem hx]

/-- Binary pairing shift `s(j, ℓ, a, c) = (a * 2^(ℓ - j)) ⊕ c` at resolution `ℓ + 1`. -/
def walshPairingShift (j ℓ : ℕ) (a c : Bool) : ℕ :=
  (if a then 2 ^ (ℓ - j) else 0) ^^^ (if c then 1 else 0)

theorem walshPairingShift_def (j ℓ : ℕ) (a c : Bool) :
    walshPairingShift j ℓ a c = (if a then 2 ^ (ℓ - j) else 0) ^^^ (if c then 1 else 0) := by
  unfold walshPairingShift; rfl

@[simp, grind =] theorem walshPairingShift_false_false (j ℓ : ℕ) :
    walshPairingShift j ℓ false false = 0 := by simp [walshPairingShift_def]

@[simp, grind =] theorem walshPairingShift_false_true (j ℓ : ℕ) :
    walshPairingShift j ℓ false true = 1 := by simp [walshPairingShift_def]

/-- `walshPairingShift j ℓ a c < 2 ^ (ℓ + 1)` for all `j, ℓ : ℕ` and `a, c : Bool`. -/
theorem walshPairingShift_lt_two_pow_succ (j ℓ : ℕ) (a c : Bool) :
    walshPairingShift j ℓ a c < 2 ^ (ℓ + 1) := by
  rw [walshPairingShift_def]; refine Nat.xor_lt_two_pow ?_ ?_
  · cases a
    · simp
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.sub_le ℓ j))
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self ℓ))
  · cases c
    · simp
    · exact one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero ℓ)

/-- The `m`-independent dyadic-XOR pairing involution
`dyadicXor1D (ℓ + 1) (walshPairingShift j ℓ a c)` on `[0, 1)`. -/
def walshPairingMap (j ℓ : ℕ) (a c : Bool) : ℝ → ℝ :=
  dyadicXor1D (ℓ + 1) (walshPairingShift j ℓ a c)

theorem walshPairingMap_def (j ℓ : ℕ) (a c : Bool) :
    walshPairingMap j ℓ a c = dyadicXor1D (ℓ + 1) (walshPairingShift j ℓ a c) := by
  unfold walshPairingMap; rfl

/-- `walshPairingMap j ℓ a c` is an involution on `ℝ`. -/
theorem walshPairingMap_involutive (j ℓ : ℕ) (a c : Bool) :
    Function.Involutive (walshPairingMap j ℓ a c) := by
  rw [walshPairingMap_def]; exact dyadicXor1D_involutive _ _

@[simp] theorem walshPairingMap_walshPairingMap (j ℓ : ℕ) (a c : Bool) (x : ℝ) :
    walshPairingMap j ℓ a c (walshPairingMap j ℓ a c x) = x :=
  walshPairingMap_involutive j ℓ a c x

@[fun_prop] theorem measurable_walshPairingMap (j ℓ : ℕ) (a c : Bool) :
    Measurable (walshPairingMap j ℓ a c) := by
  rw [walshPairingMap_def]; exact measurable_dyadicXor1D _ _

/-- `walshPairingMap j ℓ a c` preserves Lebesgue measure restricted to `[0, 1)`. -/
theorem measurePreserving_walshPairingMap_Ico (j ℓ : ℕ) (a c : Bool) :
    MeasurePreserving (walshPairingMap j ℓ a c)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rw [walshPairingMap_def]; exact measurePreserving_dyadicXor1D_Ico _ _

/-- Membership invariance of `[0, 1)` under `walshPairingMap j ℓ a c`. -/
theorem walshPairingMap_mem_Ico_iff (j ℓ : ℕ) (a c : Bool) {x : ℝ} :
    walshPairingMap j ℓ a c x ∈ Set.Ico (0 : ℝ) 1 ↔ x ∈ Set.Ico (0 : ℝ) 1 := by
  rw [walshPairingMap_def]; exact dyadicXor1D_mem_Ico_iff _ _

private lemma xor_mul_two_pow (u v d : ℕ) :
    (u ^^^ v) * 2 ^ d = (u * 2 ^ d) ^^^ (v * 2 ^ d) := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < d
  · have hnd : ¬ d ≤ i := by omega
    simp [Nat.testBit_mul_two_pow, Nat.testBit_xor, hnd]
  · have hge : d ≤ i := Nat.le_of_not_lt hi
    simp [Nat.testBit_mul_two_pow, Nat.testBit_xor, hge]

private lemma xor_div_two_pow_local (a b r : ℕ) :
    (a ^^^ b) / 2 ^ r = (a / 2 ^ r) ^^^ (b / 2 ^ r) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two_pow, Nat.testBit_xor]

private lemma walshPairingMap_eq_dyadicXor1D_of_le {j ℓ m : ℕ} (hjℓ : j ≤ ℓ)
    (hℓm : ℓ + 1 ≤ m) (a c : Bool) (x : ℝ) :
    walshPairingMap j ℓ a c x =
      dyadicXor1D m
        ((if a then 2 ^ (m - 1 - j) else 0) ^^^ (if c then 2 ^ (m - 1 - ℓ) else 0)) x := by
  rw [walshPairingMap_def, ← dyadicXor1D_mul_two_pow_eq hℓm (walshPairingShift j ℓ a c) x,
    walshPairingShift_def, xor_mul_two_pow]
  congr 2
  · cases a
    · simp
    · simp only [↓reduceIte, ← pow_add]; congr 1; omega
  · cases c
    · simp
    · simp only [↓reduceIte, one_mul]; congr 1; omega

/-- Preimage of a fine dyadic interval of level `m ≥ ℓ + 1` under `walshPairingMap j ℓ a c`. -/
theorem walshPairingMap_preimage_dyadicInterval1D_of_le
    {j ℓ m k : ℕ} (hjℓ : j ≤ ℓ) (hℓm : ℓ + 1 ≤ m) (hk : k < 2 ^ m) (a c : Bool) :
    walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k : ℤ) =
      dyadicInterval1D (m : ℤ)
        (((k ^^^ ((if a then 2 ^ (m - 1 - j) else 0) ^^^
          (if c then 2 ^ (m - 1 - ℓ) else 0))) : ℕ) : ℤ) := by
  have hshift_lt :
      (if a then 2 ^ (m - 1 - j) else 0) ^^^ (if c then 2 ^ (m - 1 - ℓ) else 0) < 2 ^ m :=
    Nat.xor_lt_two_pow (by cases a <;> [simp; exact Nat.pow_lt_pow_right (by omega) (by omega)])
      (by cases c <;> [simp; exact Nat.pow_lt_pow_right (by omega) (by omega)])
  have hfn : walshPairingMap j ℓ a c =
      dyadicXor1D m
        ((if a then 2 ^ (m - 1 - j) else 0) ^^^ (if c then 2 ^ (m - 1 - ℓ) else 0)) :=
    funext fun x ↦ walshPairingMap_eq_dyadicXor1D_of_le hjℓ hℓm a c x
  rw [hfn, dyadicXor1D_preimage_dyadicInterval1D le_rfl hk, Nat.sub_self, pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt hshift_lt]

private lemma dyadicXor1D_preimage_dyadicInterval1D_of_lt {L m s : ℕ} (hs : s ≤ L)
    (hm : m % 2 ^ L < 2 ^ (L - s)) (p : ℤ) :
    dyadicXor1D L m ⁻¹' dyadicInterval1D (s : ℤ) p = dyadicInterval1D (s : ℤ) p := by
  by_cases hrange : 0 ≤ p ∧ p < (2 : ℤ) ^ s
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hrange.1
    rw [dyadicXor1D_preimage_dyadicInterval1D hs (by exact_mod_cast hrange.2),
      Nat.div_eq_of_lt hm, Nat.xor_zero]
  · have hdisj : ∀ y ∈ Set.Ico (0 : ℝ) 1, y ∉ dyadicInterval1D (s : ℤ) p := fun y hy hyI ↦ by
      rw [mem_dyadicInterval1D] at hyI
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := zpow_pos two_pos _
      by_cases hp0 : 0 ≤ p
      · have hps : (2 : ℝ) ^ s ≤ (p : ℝ) := by
          exact_mod_cast not_lt.1 fun h ↦ hrange ⟨hp0, h⟩
        have h1 : (1 : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := by
          calc (1 : ℝ) = (2 : ℝ) ^ s * (2 : ℝ) ^ (-(s : ℤ)) := by
                rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
            _ ≤ (p : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := mul_le_mul_of_nonneg_right hps hpos.le
        linarith [hy.2, hyI.1]
      · have hp1 : (p : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hp0)
        linarith [hy.1, hyI.2, mul_nonpos_of_nonpos_of_nonneg hp1 hpos.le]
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
    · simp [Set.mem_preimage, hdisj x hx, hdisj _ ((dyadicXor1D_mem_Ico_iff L m).2 hx)]
    · simp [Set.mem_preimage, dyadicXor1D_of_notMem hx]

/-- Coarse dyadic intervals of level `s ≤ min j ℓ` are setwise invariant under
`walshPairingMap j ℓ a c`. -/
theorem walshPairingMap_preimage_dyadicInterval1D_of_le_level
    {j ℓ s : ℕ} (hsj : s ≤ j) (hsℓ : s ≤ ℓ) (p : ℤ) (a c : Bool) :
    walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (s : ℤ) p = dyadicInterval1D (s : ℤ) p := by
  rw [walshPairingMap_def]
  refine dyadicXor1D_preimage_dyadicInterval1D_of_lt (Nat.le_succ_of_le hsℓ) ?_ p
  rw [Nat.mod_eq_of_lt (walshPairingShift_lt_two_pow_succ j ℓ a c), walshPairingShift_def]
  refine Nat.xor_lt_two_pow ?_ ?_
  · cases a
    · simp
    · have := Nat.sub_le_sub_left hsj ℓ; exact Nat.pow_lt_pow_right (by omega) (by omega)
  · cases c
    · simp
    · exact one_lt_pow₀ (by norm_num) (by omega)

/-- When `a = false`, `walshPairingMap j ℓ false c` fixes every level-`ℓ` dyadic interval
setwise. -/
theorem walshPairingMap_false_preimage_dyadicInterval1D (j ℓ : ℕ) (p : ℤ) (c : Bool) :
    walshPairingMap j ℓ false c ⁻¹' dyadicInterval1D (ℓ : ℤ) p = dyadicInterval1D (ℓ : ℤ) p := by
  rw [walshPairingMap_def]
  refine dyadicXor1D_preimage_dyadicInterval1D_of_lt (Nat.le_succ ℓ) ?_ p
  rw [Nat.mod_eq_of_lt (walshPairingShift_lt_two_pow_succ j ℓ false c), walshPairingShift_def]
  cases c <;> simp

/-- For `j ≤ ℓ`, `walshPairingMap j ℓ true false = dyadicXor1D (j + 1) 1`. -/
theorem walshPairingMap_true_false_eq {j ℓ : ℕ} (hjℓ : j ≤ ℓ) :
    walshPairingMap j ℓ true false = dyadicXor1D (j + 1) 1 := by
  ext x; rw [walshPairingMap_def, walshPairingShift_def]; simp only [↓reduceIte]
  have hsub : ℓ + 1 - (j + 1) = ℓ - j := by omega
  simpa [hsub] using dyadicXor1D_mul_two_pow_eq (Nat.succ_le_succ hjℓ) 1 x

private lemma floor_dyadicXor1D_mul_two_pow_local {L m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊dyadicXor1D L m x * (2 : ℝ) ^ L⌋₊ = ⌊x * (2 : ℝ) ^ L⌋₊ ^^^ (m % 2 ^ L) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  refine (Nat.floor_eq_iff (mul_nonneg ((dyadicXor1D_mem_Ico_iff L m).2 hx).1 h2pos.le)).2 ?_
  rw [dyadicXor1D_def]; simp only [hx, ↓reduceIte]
  have hkL : (⌊x * (2 : ℝ) ^ L⌋₊ : ℝ) ≤ x * (2 : ℝ) ^ L :=
    Nat.floor_le (mul_nonneg hx.1 h2pos.le)
  have hkR : x * (2 : ℝ) ^ L < (⌊x * (2 : ℝ) ^ L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2z : (2 : ℝ) ^ (-(L : ℤ)) * (2 : ℝ) ^ L = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ h2pos.ne']
  rw [add_mul, mul_assoc, h2z, mul_one]; constructor <;> linarith

/-- Composition law for `dyadicXor1D` at the same resolution `L`. -/
theorem dyadicXor1D_dyadicXor1D_eq (L m₁ m₂ : ℕ) (x : ℝ) :
    dyadicXor1D L m₂ (dyadicXor1D L m₁ x) =
      dyadicXor1D L ((m₁ % 2 ^ L) ^^^ (m₂ % 2 ^ L)) x := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · have hx1 : dyadicXor1D L m₁ x ∈ Set.Ico (0 : ℝ) 1 := (dyadicXor1D_mem_Ico_iff L m₁).2 hx
    have hfl := floor_dyadicXor1D_mul_two_pow_local (L := L) (m := m₁) hx
    have hm_lt : (m₁ % 2 ^ L) ^^^ (m₂ % 2 ^ L) < 2 ^ L :=
      Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos L)) (Nat.mod_lt _ (Nat.two_pow_pos L))
    rw [dyadicXor1D_def L m₂]; simp only [hx1, ↓reduceIte, hfl]
    rw [dyadicXor1D_def L m₁]; simp only [hx, ↓reduceIte]
    rw [dyadicXor1D_def L ((m₁ % 2 ^ L) ^^^ (m₂ % 2 ^ L))]; simp only [hx, ↓reduceIte]
    rw [Nat.mod_eq_of_lt hm_lt, Nat.xor_assoc]; ring
  · have hx1 : dyadicXor1D L m₁ x ∉ Set.Ico (0 : ℝ) 1 := by rwa [dyadicXor1D_mem_Ico_iff]
    rw [dyadicXor1D_of_notMem hx1, dyadicXor1D_of_notMem hx, dyadicXor1D_of_notMem hx]

/-- For `j ≤ ℓ`, `walshPairingMap j ℓ true true` factors as
`dyadicXor1D (ℓ + 1) 1 ∘ dyadicXor1D (j + 1) 1`. -/
theorem walshPairingMap_true_true_eq {j ℓ : ℕ} (hjℓ : j ≤ ℓ) (x : ℝ) :
    walshPairingMap j ℓ true true x = dyadicXor1D (ℓ + 1) 1 (dyadicXor1D (j + 1) 1 x) := by
  rw [← walshPairingMap_true_false_eq hjℓ, walshPairingMap_def, walshPairingMap_def,
    dyadicXor1D_dyadicXor1D_eq]
  have h1 : walshPairingShift j ℓ true false < 2 ^ (ℓ + 1) :=
    walshPairingShift_lt_two_pow_succ j ℓ true false
  have h2 : (1 : ℕ) < 2 ^ (ℓ + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero ℓ)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, walshPairingShift_def, walshPairingShift_def]
  simp

private lemma dyadicBlock_eq_dyadicInterval1D (ℓ : ℕ) (x : ℝ) :
    dyadicBlock ℓ x = dyadicInterval1D (ℓ : ℤ) (⌊(2 : ℝ) ^ ℓ * x⌋₊ : ℤ) := by
  rw [dyadicBlock_def, dyadicIco_def, dyadicInterval1D_def, Int.cast_natCast, zpow_neg,
    zpow_natCast, div_eq_mul_inv, div_eq_mul_inv]

/-- For `j < ℓ` and `x ∈ [0, 1)`, `walshPairingMap j ℓ true c ⁻¹' dyadicBlock ℓ x` equals the
level-`ℓ` shifted block `dyadicXor1D ℓ (2 ^ (ℓ - 1 - j)) ⁻¹' dyadicBlock ℓ x`. -/
theorem walshPairingMap_true_preimage_dyadicBlock_of_lt {j ℓ : ℕ} (hjℓ : j < ℓ) (c : Bool)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    walshPairingMap j ℓ true c ⁻¹' dyadicBlock ℓ x =
      dyadicXor1D ℓ (2 ^ (ℓ - 1 - j)) ⁻¹' dyadicBlock ℓ x := by
  have hp : ⌊(2 : ℝ) ^ ℓ * x⌋₊ < 2 ^ ℓ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    rw [Nat.floor_lt (mul_nonneg hpos.le hx.1)]
    exact_mod_cast mul_lt_of_lt_one_right hpos hx.2
  rw [dyadicBlock_eq_dyadicInterval1D, walshPairingMap_def,
    dyadicXor1D_preimage_dyadicInterval1D (Nat.le_succ ℓ) hp,
    dyadicXor1D_preimage_dyadicInterval1D le_rfl hp]
  have hL : (walshPairingShift j ℓ true c % 2 ^ (ℓ + 1)) / 2 ^ (ℓ + 1 - ℓ) = 2 ^ (ℓ - 1 - j) := by
    rw [Nat.mod_eq_of_lt (walshPairingShift_lt_two_pow_succ j ℓ true c), walshPairingShift_def]
    simp only [↓reduceIte, show ℓ + 1 - ℓ = 1 by omega]
    rw [xor_div_two_pow_local, show 2 ^ (ℓ - j) = 2 ^ (ℓ - 1 - j) * 2 ^ 1 by
      rw [← pow_add]; congr 1; omega, Nat.mul_div_cancel _ (by norm_num)]
    have hc0 : (if c then 1 else 0) / 2 ^ 1 = 0 := by cases c <;> simp
    rw [hc0, Nat.xor_zero]
  have hR : (2 ^ (ℓ - 1 - j) % 2 ^ ℓ) / 2 ^ (ℓ - ℓ) = 2 ^ (ℓ - 1 - j) := by
    rw [Nat.sub_self, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega))]
  rw [hL, hR]

/-- For `ℓ ≤ m`, `k < 2 ^ m`, and `x ∈ [0, 1)`, `k / 2 ^ (m - ℓ) = ⌊2 ^ ℓ * x⌋₊` if and only
if the level-`m` dyadic interval `dyadicInterval1D m k` is contained in `dyadicBlock ℓ x`. -/
theorem mem_filter_dyadicBlock_iff {ℓ m k : ℕ} (hℓm : ℓ ≤ m) (hk : k < 2 ^ m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊ ↔
      dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ dyadicBlock ℓ x := by
  have hsubIco : dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ Set.Ico (0 : ℝ) 1 :=
    dyadicInterval1D_subset_Ico (Int.natCast_nonneg k) (by exact_mod_cast hk)
  have hz₀ : (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicInterval1D (m : ℤ) (k : ℤ) := by
    rw [mem_dyadicInterval1D]
    exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) (zpow_pos two_pos _)⟩
  have hfl_m : ∀ z ∈ dyadicInterval1D (m : ℤ) (k : ℤ), ⌊z * (2 : ℝ) ^ m⌋₊ = k := fun z hz ↦ by
    rw [mem_dyadicInterval1D] at hz
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hL : (k : ℝ) ≤ z * (2 : ℝ) ^ m := by
      have h := mul_le_mul_of_nonneg_right hz.1 h2pos.le
      rwa [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2pos.ne', mul_one] at h
    have hR : z * (2 : ℝ) ^ m < (k : ℝ) + 1 := by
      have h := mul_lt_mul_of_pos_right hz.2 h2pos
      rwa [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2pos.ne', mul_one] at h
    exact (Nat.floor_eq_iff (mul_nonneg (hsubIco hz).1 h2pos.le)).2 ⟨hL, hR⟩
  constructor
  · intro hdiv z hz; rw [mem_dyadicBlock_iff hx]; refine ⟨hsubIco hz, ?_⟩
    rw [mul_comm ((2 : ℝ) ^ ℓ) z, floor_mul_two_pow_sub_local hℓm (hsubIco hz).1,
      hfl_m z hz, hdiv]
  · intro hsub
    have hz₀_blk := (mem_dyadicBlock_iff hx).1 (hsub hz₀)
    have h1 := floor_mul_two_pow_sub_local hℓm (hsubIco hz₀).1
    rw [hfl_m _ hz₀, mul_comm _ ((2 : ℝ) ^ ℓ), hz₀_blk.2] at h1
    exact h1.symm

private lemma setIntegral_Ico_eq_sum_dyadicInterval1D {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume) (m : ℕ) :
    ∫ w in Set.Ico (0 : ℝ) 1, f w =
      ∑ k ∈ Finset.range (2 ^ m), ∫ w in dyadicInterval1D (m : ℤ) (k : ℤ), f w := by
  have haux : ∀ K : ℕ, K ≤ 2 ^ m → ∫ w in Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m), f w =
      ∑ k ∈ Finset.range K, ∫ w in dyadicInterval1D (m : ℤ) (k : ℤ), f w := by
    intro K hK
    induction K with
    | zero => simp
    | succ K ih =>
      have hle1 : (0 : ℝ) ≤ (K : ℝ) / 2 ^ m := by positivity
      have hle2 : (K : ℝ) / 2 ^ m ≤ ((K : ℝ) + 1) / 2 ^ m := by gcongr; linarith
      have hunion : Set.Ico (0 : ℝ) (((K + 1 : ℕ) : ℝ) / 2 ^ m) =
          Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m) ∪ dyadicInterval1D (m : ℤ) (K : ℤ) := by
        rw [dyadicInterval1D_def, Int.cast_natCast, zpow_neg, zpow_natCast,
          ← div_eq_mul_inv, ← div_eq_mul_inv]
        push_cast; exact (Set.Ico_union_Ico_eq_Ico hle1 hle2).symm
      have hdisj : Disjoint (Set.Ico (0 : ℝ) ((K : ℝ) / 2 ^ m))
          (dyadicInterval1D (m : ℤ) (K : ℤ)) := by
        rw [dyadicInterval1D_def, Int.cast_natCast, zpow_neg, zpow_natCast,
          ← div_eq_mul_inv, ← div_eq_mul_inv]
        exact Set.Ico_disjoint_Ico_same
      have hK_lt : K < 2 ^ m := by omega
      rw [hunion, setIntegral_union hdisj (measurableSet_dyadicInterval1D _ _)
        (hf.mono_set (Set.Ico_subset_Ico_right ((div_le_one (by positivity)).2
          (by exact_mod_cast hK_lt.le))))
        (hf.mono_set (dyadicInterval1D_subset_Ico (Int.natCast_nonneg K)
          (by exact_mod_cast hK_lt))),
        ih (by omega), Finset.sum_range_succ]
  have h := haux (2 ^ m) le_rfl
  rwa [show ((2 ^ m : ℕ) : ℝ) / (2 : ℝ) ^ m = 1 by push_cast; exact div_self (by positivity)] at h

private lemma rademacherFun_on_dyadicInterval1D {m k r : ℕ} {t : ℝ}
    (ht : t ∈ dyadicInterval1D (m : ℤ) (k : ℤ)) (hr : r < m) :
    rademacherFun (r + 1) t = (-1 : ℝ) ^ (k / 2 ^ (m - 1 - r)) := by
  have h : dyadicInterval1D (m : ℤ) (k : ℤ) = dyadicIco m k := by
    rw [dyadicInterval1D_def, dyadicIco_def, Int.cast_natCast, zpow_neg, zpow_natCast,
      div_eq_mul_inv, div_eq_mul_inv]
  rw [h] at ht; exact rademacherFun_on_dyadicIco ht hr

private lemma indicator_dyadicBlock_on_dyadicInterval1D {d m k : ℕ} (hdm : d ≤ m)
    (hk : k < 2 ^ m) {x w : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hw : w ∈ dyadicInterval1D (m : ℤ) (k : ℤ)) :
    (dyadicBlock d x).indicator (1 : ℝ → ℝ) w =
      if k / 2 ^ (m - d) = ⌊(2 : ℝ) ^ d * x⌋₊ then 1 else 0 := by
  have hsub_iff := mem_filter_dyadicBlock_iff hdm hk hx
  by_cases hkdiv : k / 2 ^ (m - d) = ⌊(2 : ℝ) ^ d * x⌋₊
  · simp [hkdiv, hsub_iff.1 hkdiv hw]
  · have hw_nmem : w ∉ dyadicBlock d x := fun hwb ↦ hkdiv (hsub_iff.2 fun z hz ↦ by
      have hsub_eq : dyadicInterval1D (m : ℤ) (k : ℤ) ⊆ dyadicBlock d x ∨
          Disjoint (dyadicInterval1D (m : ℤ) (k : ℤ)) (dyadicBlock d x) := by
        rw [dyadicBlock_eq_dyadicInterval1D]
        exact dyadicInterval1D_subset_or_disjoint (by exact_mod_cast hdm)
      rcases hsub_eq with hsub | hdisj
      · exact hsub hz
      · exact absurd hwb (Set.disjoint_left.1 hdisj hw))
    simp [hkdiv, hw_nmem]

private lemma sum_range_sum_range_le_two_mul {F : ℕ → ℕ → ℝ} (m : ℕ)
    (hnonneg : ∀ j ℓ, 0 ≤ F j ℓ) (hsymm : ∀ j ℓ, F j ℓ = F ℓ j) :
    ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, F j ℓ ≤
      2 * ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1), F j ℓ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun j ↦ ∑ ℓ ∈ Finset.range (m + 1), F j ℓ)]
    have hL : ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range (m + 1), F j ℓ =
        (∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, F j ℓ) +
          ∑ j ∈ Finset.range m, F j m := by
      simp_rw [Finset.sum_range_succ (fun ℓ ↦ F _ ℓ), Finset.sum_add_distrib]
    have hR : ∑ ℓ ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (ℓ + 1), F j ℓ =
        (∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1), F j ℓ) +
          (∑ j ∈ Finset.range m, F j m + F m m) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j ↦ F j m)]
    have hcross : ∑ ℓ ∈ Finset.range (m + 1), F m ℓ = ∑ j ∈ Finset.range m, F j m + F m m := by
      rw [Finset.sum_range_succ]
      exact congrArg (· + F m m) (Finset.sum_congr rfl fun j _ ↦ hsymm m j)
    rw [hL, hR, hcross]; linarith [hnonneg m m]

private lemma neg_one_pow_eq_iff_mod_two (a b : ℕ) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b ↔ a % 2 = b % 2 := by
  have hpow : ∀ n : ℕ, (-1 : ℝ) ^ n = if n % 2 = 0 then 1 else -1 := fun n ↦ by
    rw [← Nat.div_add_mod n 2, pow_add, pow_mul]; norm_num
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  rw [hpow, hpow]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb] <;> norm_num

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq α] (t : Finset β)
    (φ : β → α) {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) :
    ∑ a ∈ t.image φ, g a ≤ ∑ b ∈ t, g (φ b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert b t hbt ih =>
    rw [Finset.image_insert, Finset.sum_insert hbt]
    by_cases hmem : φ b ∈ t.image φ
    · rw [Finset.insert_eq_of_mem hmem]; linarith [hg (φ b)]
    · rw [Finset.sum_insert hmem]; linarith

private lemma exists_bool_xor_shift_eq {j ℓ m k₁ k₂ : ℕ} (hjℓ : j ≤ ℓ) (hℓm : ℓ + 1 ≤ m)
    (hk₁ : k₁ < 2 ^ m) (hk₂ : k₂ < 2 ^ m)
    (hagree : ∀ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
      (k₁ / 2 ^ (m - 1 - r)) % 2 = (k₂ / 2 ^ (m - 1 - r)) % 2) :
    ∃ a c : Bool,
      k₁ = k₂ ^^^ ((if a then 2 ^ (m - 1 - j) else 0) ^^^ (if c then 2 ^ (m - 1 - ℓ) else 0)) := by
  let ij := m - 1 - j; let iℓ := m - 1 - ℓ
  let c : Bool := xor (k₁.testBit iℓ) (k₂.testBit iℓ)
  let a : Bool := if j = ℓ then false else xor (k₁.testBit ij) (k₂.testBit ij)
  refine ⟨a, c, Nat.eq_of_testBit_eq fun i ↦ ?_⟩
  have hbit : ∀ q i, q.testBit i = decide ((q / 2 ^ i) % 2 = 1) := fun q i ↦ by
    rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, zero_add]
  have hpow2 : ∀ d i, (2 ^ d : ℕ).testBit i = decide (d = i) := fun d i ↦ by
    rw [Nat.testBit_two_pow, eq_comm]
  have hite_bit : ∀ (b : Bool) d i, d ≠ i → (if b then 2 ^ d else 0).testBit i = false :=
    fun b d i h ↦ by cases b <;> simp [hpow2, h]
  rw [Nat.testBit_xor, Nat.testBit_xor]
  by_cases him : m ≤ i
  · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le hk₁ (Nat.pow_le_pow_right (by omega) him)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hk₂ (Nat.pow_le_pow_right (by omega) him)),
      hite_bit a (m - 1 - j) i (by omega), hite_bit c (m - 1 - ℓ) i (by omega)]
  · have him_lt : i < m := Nat.lt_of_not_le him
    by_cases hiℓ : i = iℓ
    · subst hiℓ
      have ha0 : (if a then 2 ^ (m - 1 - j) else 0).testBit iℓ = false := by
        by_cases hje : j = ℓ <;> [simp [a, hje]; exact hite_bit _ _ _ (by dsimp [iℓ]; omega)]
      have hc1 : (if c then 2 ^ (m - 1 - ℓ) else 0).testBit iℓ = c := by
        change (if c then 2 ^ iℓ else 0).testBit iℓ = c; cases c <;> simp [hpow2]
      rw [ha0, hc1, Bool.false_xor]; dsimp [c]; cases k₁.testBit iℓ <;> cases k₂.testBit iℓ <;> rfl
    · by_cases hij : i = ij
      · subst hij
        have hne_jl : j ≠ ℓ := fun h ↦ hiℓ (by dsimp [ij, iℓ]; rw [h])
        have ha1 : (if a then 2 ^ (m - 1 - j) else 0).testBit ij =
            xor (k₁.testBit ij) (k₂.testBit ij) := by
          change (if a then 2 ^ ij else 0).testBit ij = _; simp only [a, hne_jl, ↓reduceIte]
          cases xor (k₁.testBit ij) (k₂.testBit ij) <;> simp [hpow2]
        rw [ha1, hite_bit c (m - 1 - ℓ) ij (Ne.symm hiℓ), Bool.xor_false]
        cases k₁.testBit ij <;> cases k₂.testBit ij <;> rfl
      · have hr_mem : m - 1 - i ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ) := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, fun h ↦ hij (by dsimp [ij]; omega), fun h ↦ hiℓ (by dsimp [iℓ]; omega)⟩
        have hdiv := hagree (m - 1 - i) hr_mem
        rw [show m - 1 - (m - 1 - i) = i by omega] at hdiv
        simp [hbit k₁ i, hbit k₂ i, hdiv, hite_bit a (m - 1 - j) i (Ne.symm hij),
          hite_bit c (m - 1 - ℓ) i (Ne.symm hiℓ)]

private noncomputable def kernelPairMajorant (m : ℕ) (x : ℝ) (j ℓ : ℕ) (y z : ℝ) : ℝ :=
  (2 : ℝ) ^ (j + ℓ) * ((dyadicBlock j x).indicator 1 y * (dyadicBlock ℓ x).indicator 1 z) *
    ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
      (if rademacherFun (r + 1) y = rademacherFun (r + 1) z then (1 : ℝ) else 0)

private noncomputable def kernelPairStep (m : ℕ) (x : ℝ) (j ℓ k₁ : ℕ) (z : ℝ) : ℝ :=
  (2 : ℝ) ^ (j + ℓ) *
    ((if k₁ / 2 ^ (m - j) = ⌊(2 : ℝ) ^ j * x⌋₊ then (1 : ℝ) else 0) *
      (dyadicBlock ℓ x).indicator 1 z) *
    ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
      (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = rademacherFun (r + 1) z then (1 : ℝ) else 0)

private noncomputable def kernelPairMatrix (m : ℕ) (x : ℝ) (j ℓ k₁ k₂ : ℕ) : ℝ :=
  (2 : ℝ) ^ (j + ℓ) *
    ((if k₁ / 2 ^ (m - j) = ⌊(2 : ℝ) ^ j * x⌋₊ then (1 : ℝ) else 0) *
      (if k₂ / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊ then (1 : ℝ) else 0)) *
    ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
      (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = (-1 : ℝ) ^ (k₂ / 2 ^ (m - 1 - r)) then (1 : ℝ) else 0)

private lemma abs_kernel_prod_le {C a b : ℝ} (hC : 0 ≤ C) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ r ∈ s, |f r| ≤ 1) :
    |C * (a * b) * ∏ r ∈ s, f r| ≤ C := by
  rw [abs_mul, abs_mul, abs_of_nonneg hC, abs_mul, Finset.abs_prod]
  have h1 : ∏ r ∈ s, |f r| ≤ 1 := prod_le_one_of_nonneg s _ (fun _ _ ↦ abs_nonneg _) hf
  calc C * (|a| * |b|) * ∏ r ∈ s, |f r| ≤ C * (1 * 1) * 1 := by gcongr
    _ = C := by ring

private lemma abs_ite_one_zero_le_one (p : Prop) [Decidable p] :
    |if p then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num

private lemma abs_indicator_one_le_one (s : Set ℝ) (y : ℝ) :
    |s.indicator (1 : ℝ → ℝ) y| ≤ 1 := by by_cases hy : y ∈ s <;> simp [hy]

private lemma integrableOn_kernelPairStep {b : ℝ → ℝ}
    (hb : IntegrableOn b (Set.Ico (0 : ℝ) 1) volume) (m : ℕ) (x : ℝ) (j ℓ k₁ : ℕ) :
    IntegrableOn (fun z ↦ |b z| * kernelPairStep m x j ℓ k₁ z) (Set.Ico (0 : ℝ) 1) volume := by
  have hmeas : Measurable (kernelPairStep m x j ℓ k₁) := by
    refine (measurable_const.mul (measurable_const.mul
      (measurable_const.indicator (measurableSet_dyadicBlock ℓ x)))).mul
      (Finset.measurable_prod _ fun r _ ↦ ?_)
    have heq : {z : ℝ | (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = rademacherFun (r + 1) z} =
        rademacherFun (r + 1) ⁻¹' {(-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r))} := by ext z; simp [eq_comm]
    exact Measurable.ite (heq ▸ (measurable_rademacherFun (r + 1)) (measurableSet_singleton _))
      measurable_const measurable_const
  refine (hb.norm.const_mul ((2 : ℝ) ^ (j + ℓ))).mono' (hb.1.norm.mul hmeas.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs, mul_comm ((2 : ℝ) ^ (j + ℓ))]
  exact mul_le_mul_of_nonneg_left (abs_kernel_prod_le (by positivity) (abs_ite_one_zero_le_one _)
    (abs_indicator_one_le_one _ _) fun _ _ ↦ abs_ite_one_zero_le_one _) (abs_nonneg _)

private lemma integrableOn_kernelPairMajorant_y {b : ℝ → ℝ}
    (hb : IntegrableOn b (Set.Ico (0 : ℝ) 1) volume) (m : ℕ) (x : ℝ) (j ℓ : ℕ) (z : ℝ) :
    IntegrableOn (fun y ↦ |b y| * |b z| * kernelPairMajorant m x j ℓ y z)
      (Set.Ico (0 : ℝ) 1) volume := by
  have hmeas : Measurable (fun y ↦ kernelPairMajorant m x j ℓ y z) :=
    ((measurable_const.mul ((measurable_const.indicator
      (measurableSet_dyadicBlock j x)).mul measurable_const)).mul
      (Finset.measurable_prod _ fun r _ ↦ Measurable.ite
        ((measurable_rademacherFun (r + 1)) (measurableSet_singleton _))
        measurable_const measurable_const))
  refine (hb.norm.const_mul ((2 : ℝ) ^ (j + ℓ) * |b z|)).mono'
    ((hb.1.norm.mul measurable_const.aestronglyMeasurable).mul hmeas.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  have hle : |kernelPairMajorant m x j ℓ y z| ≤ (2 : ℝ) ^ (j + ℓ) :=
    abs_kernel_prod_le (by positivity) (abs_indicator_one_le_one _ _)
      (abs_indicator_one_le_one _ _) fun _ _ ↦ abs_ite_one_zero_le_one _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_abs, Real.norm_eq_abs]
  calc |b y| * |b z| * |kernelPairMajorant m x j ℓ y z|
      ≤ |b y| * |b z| * (2 : ℝ) ^ (j + ℓ) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (2 : ℝ) ^ (j + ℓ) * |b z| * |b y| := by ring

private lemma inner_kernelPairMajorant_eq {b : ℝ → ℝ}
    (hb : IntegrableOn b (Set.Ico (0 : ℝ) 1) volume) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) {j ℓ : ℕ} (hj : j < m) (z : ℝ) :
    (∫ y in Set.Ico (0 : ℝ) 1, |b y| * |b z| * kernelPairMajorant m x j ℓ y z) =
      ∑ k₁ ∈ Finset.range (2 ^ m), (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) *
        (|b z| * kernelPairStep m x j ℓ k₁ z) := by
  rw [setIntegral_Ico_eq_sum_dyadicInterval1D (integrableOn_kernelPairMajorant_y hb m x j ℓ z) m]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have hcongr : Set.EqOn (fun y ↦ |b y| * |b z| * kernelPairMajorant m x j ℓ y z)
      (fun y ↦ (|b z| * kernelPairStep m x j ℓ k₁ z) * |b y|)
      (dyadicInterval1D (m : ℤ) (k₁ : ℤ)) := fun y hy ↦ by
    have hy_blk := indicator_dyadicBlock_on_dyadicInterval1D hj.le (Finset.mem_range.1 hk₁) hx hy
    have hrad : ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
          (if rademacherFun (r + 1) y = rademacherFun (r + 1) z then (1 : ℝ) else 0) =
        ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
          (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = rademacherFun (r + 1) z then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun r hr ↦ by
        rw [rademacherFun_on_dyadicInterval1D hy (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]
    dsimp only [kernelPairMajorant, kernelPairStep]; rw [hy_blk, hrad]; ring
  rw [setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _) hcongr, integral_const_mul,
    mul_comm]

private lemma inv_two_pow_sum_sq_le_kernelPairMatrix {b : ℝ → ℝ}
    (hb : IntegrableOn b (Set.Ico (0 : ℝ) 1) volume) (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum b k x ^ 2 ≤
      ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m,
        ∑ k₂ ∈ Finset.range (2 ^ m), ∑ k₁ ∈ Finset.range (2 ^ m),
          kernelPairMatrix m x j ℓ k₁ k₂ * (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) := by
  have hint_bD : ∀ k : ℕ,
      IntegrableOn (fun y ↦ b y * walshFunDirichletKernel k x y)
        (Set.Ico (0 : ℝ) 1) volume := fun k ↦
    (hb.norm.const_mul (k : ℝ)).mono'
      (hb.1.mul (measurable_walshFunDirichletKernel_right k x).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (k : ℝ)]
        exact mul_le_mul_of_nonneg_left (abs_walshFunDirichletKernel_le k x y) (abs_nonneg _))
  have hint_inner : ∀ k z,
      IntegrableOn (fun y ↦
          (b y * walshFunDirichletKernel k x y) * (b z * walshFunDirichletKernel k x z))
        (Set.Ico (0 : ℝ) 1) volume := fun k z ↦ (hint_bD k).mul_const _
  have hint_outer : ∀ k, IntegrableOn (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1,
      (b y * walshFunDirichletKernel k x y) * (b z * walshFunDirichletKernel k x z))
      (Set.Ico (0 : ℝ) 1) volume := fun k ↦ by
    have heq : (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1,
          (b y * walshFunDirichletKernel k x y) * (b z * walshFunDirichletKernel k x z)) =
        fun z ↦ (∫ y in Set.Ico (0 : ℝ) 1, b y * walshFunDirichletKernel k x y) *
          (b z * walshFunDirichletKernel k x z) := by ext z; rw [integral_mul_const]
    rw [heq]; exact (hint_bD k).const_mul _
  have hsq : ∀ k, walshFunPartialSum b k x ^ 2 = ∫ z in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
      (b y * walshFunDirichletKernel k x y) * (b z * walshFunDirichletKernel k x z) := fun k ↦ by
    rw [sq, walshFunPartialSum_eq_integral_dirichletKernel hb k x, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ico fun z _ ↦ by rw [← integral_mul_const]
  have hk_sum_eq : ∀ z y, b y * b z * (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
      walshFunDirichletKernel k x y * walshFunDirichletKernel k x z) = ((2 : ℝ) ^ m)⁻¹ *
      ∑ k ∈ Finset.range (2 ^ m), (b y * walshFunDirichletKernel k x y) *
        (b z * walshFunDirichletKernel k x z) := fun z y ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hlhs_eq : ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum b k x ^ 2 =
      ∫ z in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, b y * b z * (((2 : ℝ) ^ m)⁻¹ *
        ∑ k ∈ Finset.range (2 ^ m),
          walshFunDirichletKernel k x y * walshFunDirichletKernel k x z) := by
    simp_rw [hsq]
    rw [← integral_finsetSum _ fun k _ ↦ hint_outer k, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun z _ ↦ ?_
    rw [← integral_finsetSum _ fun k _ ↦ hint_inner k z, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ico fun y _ ↦ (hk_sum_eq z y).symm
  have hint_z : ∀ j ∈ Finset.range m, ∀ ℓ ∈ Finset.range m,
      IntegrableOn (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1,
        |b y| * |b z| * kernelPairMajorant m x j ℓ y z) (Set.Ico (0 : ℝ) 1) volume := fun j hj ℓ _ ↦
    (integrable_finsetSum _ fun k₁ _ ↦
      (integrableOn_kernelPairStep hb m x j ℓ k₁).const_mul _).congr
      (ae_restrict_of_forall_mem measurableSet_Ico fun z _ ↦
        (inner_kernelPairMajorant_eq hb m hx (Finset.mem_range.1 hj) z).symm)
  have hsum_y_eq : (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1, ∑ j ∈ Finset.range m,
        ∑ ℓ ∈ Finset.range m, |b y| * |b z| * kernelPairMajorant m x j ℓ y z) =
      fun z ↦ ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m,
        ∫ y in Set.Ico (0 : ℝ) 1, |b y| * |b z| * kernelPairMajorant m x j ℓ y z := by
    ext z
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun ℓ _ ↦
      integrableOn_kernelPairMajorant_y hb m x j ℓ z]
    exact Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum _ fun ℓ _ ↦ integrableOn_kernelPairMajorant_y hb m x j ℓ z
  have hint_outer_sum : IntegrableOn (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1,
        ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m,
          |b y| * |b z| * kernelPairMajorant m x j ℓ y z) (Set.Ico (0 : ℝ) 1) volume := by
    rw [hsum_y_eq]
    exact integrable_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun ℓ hℓ ↦ hint_z j hj ℓ hℓ
  have hint_k_lhs : IntegrableOn (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1,
        b y * b z * (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
          walshFunDirichletKernel k x y * walshFunDirichletKernel k x z))
        (Set.Ico (0 : ℝ) 1) volume := by
    have heq : (fun z ↦ ∫ y in Set.Ico (0 : ℝ) 1, b y * b z * (((2 : ℝ) ^ m)⁻¹ *
          ∑ k ∈ Finset.range (2 ^ m),
            walshFunDirichletKernel k x y * walshFunDirichletKernel k x z)) =
        fun z ↦ ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), ∫ y in Set.Ico (0 : ℝ) 1,
          (b y * walshFunDirichletKernel k x y) * (b z * walshFunDirichletKernel k x z) := by
      ext z; simp_rw [hk_sum_eq z]
      rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint_inner k z]
    rw [heq]; exact (integrable_finsetSum _ fun k _ ↦ hint_outer k).const_mul _
  have hdbl_eq : ∀ j ∈ Finset.range m, ∀ ℓ ∈ Finset.range m,
      (∫ z in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1,
          |b y| * |b z| * kernelPairMajorant m x j ℓ y z) =
        ∑ k₂ ∈ Finset.range (2 ^ m), ∑ k₁ ∈ Finset.range (2 ^ m),
          kernelPairMatrix m x j ℓ k₁ k₂ * (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) := fun j hj ℓ hℓ ↦ by
    rw [setIntegral_congr_fun measurableSet_Ico fun z _ ↦
        inner_kernelPairMajorant_eq hb m hx (Finset.mem_range.1 hj) z,
      integral_finsetSum _ fun k₁ _ ↦ (integrableOn_kernelPairStep hb m x j ℓ k₁).const_mul _,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [setIntegral_Ico_eq_sum_dyadicInterval1D
      ((integrableOn_kernelPairStep hb m x j ℓ k₁).const_mul _) m]
    refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
    have hcongr : Set.EqOn
        (fun z ↦ (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) *
          (|b z| * kernelPairStep m x j ℓ k₁ z))
        (fun z ↦ (kernelPairMatrix m x j ℓ k₁ k₂ *
          ∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) * |b z|)
        (dyadicInterval1D (m : ℤ) (k₂ : ℤ)) := fun z hz ↦ by
      have hz_blk := indicator_dyadicBlock_on_dyadicInterval1D
        (Finset.mem_range.1 hℓ).le (Finset.mem_range.1 hk₂) hx hz
      have hrad : ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
            (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = rademacherFun (r + 1) z then (1 : ℝ) else 0) =
          ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
            (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = (-1 : ℝ) ^ (k₂ / 2 ^ (m - 1 - r))
              then (1 : ℝ) else 0) :=
        Finset.prod_congr rfl fun r hr ↦ by
          rw [rademacherFun_on_dyadicInterval1D hz (Finset.mem_range.1 (Finset.mem_filter.1 hr).1)]
      dsimp only [kernelPairStep, kernelPairMatrix]; rw [hz_blk, hrad]; ring
    rw [setIntegral_congr_fun (measurableSet_dyadicInterval1D _ _) hcongr, integral_const_mul]; ring
  rw [hlhs_eq]
  calc ∫ z in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, b y * b z * (((2 : ℝ) ^ m)⁻¹ *
          ∑ k ∈ Finset.range (2 ^ m), walshFunDirichletKernel k x y * walshFunDirichletKernel k x z)
      ≤ ∫ z in Set.Ico (0 : ℝ) 1, ∫ y in Set.Ico (0 : ℝ) 1, ∑ j ∈ Finset.range m,
          ∑ ℓ ∈ Finset.range m, |b y| * |b z| * kernelPairMajorant m x j ℓ y z := by
        refine setIntegral_mono_on hint_k_lhs hint_outer_sum measurableSet_Ico fun z hz ↦ ?_
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ico fun y hy ↦ ?_
        · simp_rw [hk_sum_eq z]; exact (integrable_finsetSum _ fun k _ ↦ hint_inner k z).const_mul _
        · exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun ℓ _ ↦
            integrableOn_kernelPairMajorant_y hb m x j ℓ z
        · calc b y * b z * (((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
                  walshFunDirichletKernel k x y * walshFunDirichletKernel k x z)
              ≤ |b y| * |b z| * |((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m),
                  walshFunDirichletKernel k x y * walshFunDirichletKernel k x z| := by
                simpa only [abs_mul] using le_abs_self (b y * b z * (((2 : ℝ) ^ m)⁻¹ *
                  ∑ k ∈ Finset.range (2 ^ m),
                    walshFunDirichletKernel k x y * walshFunDirichletKernel k x z))
            _ ≤ |b y| * |b z| * ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m,
                  kernelPairMajorant m x j ℓ y z :=
                mul_le_mul_of_nonneg_left
                  (abs_inv_two_pow_sum_walshFunDirichletKernel_mul_le m hx hy hz)
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m,
                  |b y| * |b z| * kernelPairMajorant m x j ℓ y z := by simp_rw [Finset.mul_sum]
    _ = _ := by
        rw [setIntegral_congr_fun measurableSet_Ico fun z _ ↦ congrFun hsum_y_eq z,
          integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun ℓ hℓ ↦ hint_z j hj ℓ hℓ]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [integral_finsetSum _ fun ℓ hℓ ↦ hint_z j hj ℓ hℓ]
        exact Finset.sum_congr rfl fun ℓ hℓ ↦ hdbl_eq j hj ℓ hℓ

private lemma kernelPairMatrix_sum_le_pairing {b : ℝ → ℝ} (m : ℕ) (x : ℝ)
    {j ℓ : ℕ} (hjℓ : j ≤ ℓ) (hℓm : ℓ + 1 ≤ m) :
    (∑ k₂ ∈ Finset.range (2 ^ m), ∑ k₁ ∈ Finset.range (2 ^ m),
        kernelPairMatrix m x j ℓ k₁ k₂ * (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
          (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|)) ≤
      ∑ a : Bool, ∑ c : Bool, (2 : ℝ) ^ (j + ℓ) *
        ∑ k₂ ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
          (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b y|) := by
  let S : Bool × Bool → ℕ := fun p ↦
    (if p.1 then 2 ^ (m - 1 - j) else 0) ^^^ (if p.2 then 2 ^ (m - 1 - ℓ) else 0)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m))
    (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊)]
  have hzero_k₂ :
      ∑ k₂ ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬(k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊)),
        ∑ k₁ ∈ Finset.range (2 ^ m), kernelPairMatrix m x j ℓ k₁ k₂ *
          (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
          (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) = 0 :=
    Finset.sum_eq_zero fun k₂ hk₂ ↦ Finset.sum_eq_zero fun k₁ _ ↦ by
      simp [kernelPairMatrix, (Finset.mem_filter.1 hk₂).2]
  rw [hzero_k₂, add_zero]
  have hinner_k₂ :
      ∀ k₂ ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
        ∑ k₁ ∈ Finset.range (2 ^ m), kernelPairMatrix m x j ℓ k₁ k₂ *
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) ≤
          (2 : ℝ) ^ (j + ℓ) * ∑ a : Bool, ∑ c : Bool,
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b y|) := by
    intro k₂ hk₂
    have hk₂_lt : k₂ < 2 ^ m := Finset.mem_range.1 (Finset.mem_filter.1 hk₂).1
    let P : ℕ → Prop := fun k₁ ↦ ∀ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
      (k₁ / 2 ^ (m - 1 - r)) % 2 = (k₂ / 2 ^ (m - 1 - r)) % 2
    let good := (Finset.range (2 ^ m)).filter P
    have hsplit_k₁ : ∑ k₁ ∈ Finset.range (2 ^ m), kernelPairMatrix m x j ℓ k₁ k₂ *
          (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
          (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) =
        ∑ k₁ ∈ good, kernelPairMatrix m x j ℓ k₁ k₂ *
          (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
          (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ m)) P]
      have hzero : ∑ k₁ ∈ (Finset.range (2 ^ m)).filter (fun k₁ ↦ ¬P k₁),
          kernelPairMatrix m x j ℓ k₁ k₂ * (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) = 0 := by
        refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
        have hnotP := (Finset.mem_filter.1 hk₁).2
        dsimp [P] at hnotP; push Not at hnotP
        rcases hnotP with ⟨r, hr, hne⟩
        have hpow_ne : (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) ≠ (-1 : ℝ) ^ (k₂ / 2 ^ (m - 1 - r)) :=
          mt (neg_one_pow_eq_iff_mod_two _ _).1 hne
        have hprod0 : ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
            (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = (-1 : ℝ) ^ (k₂ / 2 ^ (m - 1 - r))
              then (1 : ℝ) else 0) = 0 :=
          Finset.prod_eq_zero hr (ite_eq_right_iff.2 fun h ↦ absurd h hpow_ne)
        simp [kernelPairMatrix, hprod0]
      rw [hzero, add_zero]
    have hC_le : ∀ k₁, kernelPairMatrix m x j ℓ k₁ k₂ ≤ (2 : ℝ) ^ (j + ℓ) := fun k₁ ↦
      (le_abs_self _).trans <| abs_kernel_prod_le (C := (2 : ℝ) ^ (j + ℓ)) (by positivity)
        (abs_ite_one_zero_le_one _) (abs_ite_one_zero_le_one _)
        fun _ _ ↦ abs_ite_one_zero_le_one _
    have hsub_img : good ⊆ (Finset.univ : Finset (Bool × Bool)).image (fun p ↦ k₂ ^^^ S p) := by
      intro k₁ hk₁; rw [Finset.mem_filter, Finset.mem_range] at hk₁
      obtain ⟨a, c, rfl⟩ := exists_bool_xor_shift_eq hjℓ hℓm hk₁.1 hk₂_lt hk₁.2
      exact Finset.mem_image.2 ⟨(a, c), Finset.mem_univ _, rfl⟩
    have hnn_g : ∀ k₁ : ℕ, 0 ≤ (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
        (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) := fun k₁ ↦
      mul_nonneg
        (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun _ _ ↦ abs_nonneg _)
        (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun _ _ ↦ abs_nonneg _)
    calc ∑ k₁ ∈ Finset.range (2 ^ m), kernelPairMatrix m x j ℓ k₁ k₂ *
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|)
        = ∑ k₁ ∈ good, kernelPairMatrix m x j ℓ k₁ k₂ *
            ((∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|)) := by
          rw [hsplit_k₁]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (2 : ℝ) ^ (j + ℓ) * ∑ k₁ ∈ good,
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k₁ _ ↦ mul_le_mul_of_nonneg_right (hC_le k₁) (hnn_g k₁)
      _ ≤ (2 : ℝ) ^ (j + ℓ) *
            ∑ k₁ ∈ (Finset.univ : Finset (Bool × Bool)).image (fun p ↦ k₂ ^^^ S p),
              (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
                (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ hnn_g _) (by positivity)
      _ ≤ (2 : ℝ) ^ (j + ℓ) * ∑ p : Bool × Bool,
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in dyadicInterval1D (m : ℤ) (((k₂ ^^^ S p) : ℕ) : ℤ), |b y|) :=
          mul_le_mul_of_nonneg_left (sum_image_le_of_nonneg _ _ hnn_g) (by positivity)
      _ = (2 : ℝ) ^ (j + ℓ) * ∑ a : Bool, ∑ c : Bool,
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b y|) := by
          congr 1; rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [walshPairingMap_preimage_dyadicInterval1D_of_le hjℓ hℓm hk₂_lt a c]
  calc ∑ k₂ ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
          ∑ k₁ ∈ Finset.range (2 ^ m), kernelPairMatrix m x j ℓ k₁ k₂ *
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
            (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|)
      ≤ ∑ k₂ ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
          (2 : ℝ) ^ (j + ℓ) * ∑ a : Bool, ∑ c : Bool,
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b y|) :=
        Finset.sum_le_sum hinner_k₂
    _ = ∑ a : Bool, ∑ c : Bool, (2 : ℝ) ^ (j + ℓ) *
          ∑ k₂ ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
            (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
              (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b y|) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- Reduction of the mean-square Walsh partial sum `2^{-m} ∑_{k < 2^m} S_k(b; x)^2` to
$m$-independent dyadic-XOR pairings on level-`m` intervals inside `dyadicBlock ℓ x`. -/
theorem inv_two_pow_sum_sq_walshFunPartialSum_le_pairing {b : ℝ → ℝ}
    (hb : IntegrableOn b (Set.Ico (0 : ℝ) 1) volume) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum b k x ^ 2 ≤
      2 * ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1), ∑ a : Bool, ∑ c : Bool,
        (2 : ℝ) ^ (j + ℓ) *
          ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ k / 2 ^ (m - ℓ) = ⌊(2 : ℝ) ^ ℓ * x⌋₊),
            (∫ z in dyadicInterval1D (m : ℤ) (k : ℤ), |b z|) *
              (∫ y in walshPairingMap j ℓ a c ⁻¹' dyadicInterval1D (m : ℤ) (k : ℤ), |b y|) := by
  let F : ℕ → ℕ → ℝ := fun j ℓ ↦
    ∑ k₂ ∈ Finset.range (2 ^ m), ∑ k₁ ∈ Finset.range (2 ^ m),
      kernelPairMatrix m x j ℓ k₁ k₂ *
        (∫ z in dyadicInterval1D (m : ℤ) (k₂ : ℤ), |b z|) *
        (∫ y in dyadicInterval1D (m : ℤ) (k₁ : ℤ), |b y|)
  have hF_nonneg : ∀ j ℓ, 0 ≤ F j ℓ := fun j ℓ ↦
    Finset.sum_nonneg fun k₂ _ ↦ Finset.sum_nonneg fun k₁ _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
        (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
        (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun _ _ ↦ abs_nonneg _))
        (setIntegral_nonneg (measurableSet_dyadicInterval1D _ _) fun _ _ ↦ abs_nonneg _)
  have hF_symm : ∀ j ℓ, F j ℓ = F ℓ j := fun j ℓ ↦ by
    dsimp only [F]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hflt : (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ) =
        (Finset.range m).filter (fun r ↦ r ≠ ℓ ∧ r ≠ j) := by
      ext r; simp only [Finset.mem_filter, and_comm]
    have hprod : ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ j ∧ r ≠ ℓ),
          (if (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r)) = (-1 : ℝ) ^ (k₂ / 2 ^ (m - 1 - r))
            then (1 : ℝ) else 0) =
        ∏ r ∈ (Finset.range m).filter (fun r ↦ r ≠ ℓ ∧ r ≠ j),
          (if (-1 : ℝ) ^ (k₂ / 2 ^ (m - 1 - r)) = (-1 : ℝ) ^ (k₁ / 2 ^ (m - 1 - r))
            then (1 : ℝ) else 0) := by
      rw [hflt]; exact Finset.prod_congr rfl fun r _ ↦ by simp only [eq_comm]
    dsimp only [kernelPairMatrix]; rw [hprod, add_comm j ℓ]; ring
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ k ∈ Finset.range (2 ^ m), walshFunPartialSum b k x ^ 2
      ≤ ∑ j ∈ Finset.range m, ∑ ℓ ∈ Finset.range m, F j ℓ :=
        inv_two_pow_sum_sq_le_kernelPairMatrix hb m hx
    _ ≤ 2 * ∑ ℓ ∈ Finset.range m, ∑ j ∈ Finset.range (ℓ + 1), F j ℓ :=
        sum_range_sum_range_le_two_mul m hF_nonneg hF_symm
    _ ≤ _ := by
        gcongr with ℓ hℓ j hj
        exact kernelPairMatrix_sum_le_pairing m x
          (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (Finset.mem_range.1 hℓ)

end AveragedKernelAndPairing

section Witnesses

/-- Positive witness: `walshDyadicDiff (walshFun (2 ^ r)) r` recovers `rademacherFun (r + 1)`
everywhere. -/
theorem walshDyadicDiff_walshFun_two_pow (r : ℕ) (x : ℝ) :
    walshDyadicDiff (walshFun (2 ^ r)) r x = rademacherFun (r + 1) x := by
  rw [walshDyadicDiff_def, walshFunPartialSum_def, walshFunPartialSum_def]
  have h1 : ∀ n, ∑ k ∈ Finset.range n, walshCoeff (walshFun (2 ^ r)) k * walshFun k x =
      if 2 ^ r < n then walshFun (2 ^ r) x else 0 := fun n ↦ by
    simp_rw [walshCoeff_walshFun]
    by_cases hn : 2 ^ r < n
    · simp only [hn, ↓reduceIte]
      rw [Finset.sum_eq_single (2 ^ r) (fun k _ hk ↦ by simp [Ne.symm hk])
        (fun h ↦ absurd (Finset.mem_range.2 hn) h)]; simp
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show 2 ^ r ≠ k from fun h ↦ hn (h ▸ Finset.mem_range.1 hk)]
  have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r)
  rw [h1 (2 ^ (r + 1)), h1 (2 ^ r)]; simp [hlt, walshFun_two_pow]

/-- Positive witness: `walshPairingMap 0 1 true false 0 = 1 / 2`, showing the pairing maps are
nontrivial involutions on `[0, 1)`. -/
theorem walshPairingMap_zero_one_true_false_zero :
    walshPairingMap 0 1 true false (0 : ℝ) = 1 / 2 := by
  rw [walshPairingMap_true_false_eq (Nat.zero_le 1), dyadicXor1D_def]
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  simp only [h0, ↓reduceIte]; norm_num

/-- Negative/sharpness witness: the uniform bound `|S_{2^r}(g; x)| ≤ B` fails at non-dyadic
partial-sum indices `n = 3`, for `g = w_0 + w_1 + w_2 - w_3` satisfying `|g(x)| = 2` everywhere
yet `|S_3(g; 0)| = 3 > 2`. -/
theorem exists_abs_walshFunPartialSum_gt_of_ae_le :
    ∃ (g : ℝ → ℝ) (B : ℝ), IntegrableOn g (Set.Ico (0 : ℝ) 1) volume ∧
      (∀ x, |g x| ≤ B) ∧ B < |walshFunPartialSum g 3 0| := by
  let g : ℝ → ℝ := fun x ↦ walshFun 0 x + walshFun 1 x + walshFun 2 x - walshFun 3 x
  have hint_w : ∀ k, IntegrableOn (walshFun k) (Set.Ico (0 : ℝ) 1) volume := fun k ↦
    (integrableOn_const (C := (1 : ℝ))
        (hs := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mono'
      (measurable_walshFun k).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_walshFun])
  have hbound : ∀ x, |g x| ≤ 2 := fun x ↦ by
    have hw1 : walshFun 1 x = rademacherFun 1 x := by simpa using walshFun_two_pow 0 x
    have hw2 : walshFun 2 x = rademacherFun 2 x := by simpa using walshFun_two_pow 1 x
    dsimp [g]; rw [walshFun_zero, hw1, hw2, walshFun_three]
    rcases rademacherFun_eq_one_or_neg_one 1 x with h1 | h1 <;>
      rcases rademacherFun_eq_one_or_neg_one 2 x with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hrad0 : ∀ i, rademacherFun i 0 = 1 := fun i ↦ by
    rw [rademacherFun_def, mul_zero, Int.floor_zero, zpow_zero]
  have hw0 : ∀ k, walshFun k 0 = 1 := fun k ↦ by
    rw [walshFun_def]; exact Finset.prod_eq_one fun i _ ↦ by rw [hrad0 (i + 1), one_pow]
  have hps : walshFunPartialSum g 3 0 = 3 := by
    have hcoeff : ∀ k < 3, walshCoeff g k = 1 := fun k hk ↦ by
      dsimp only [g]
      rw [walshCoeff_sub (f := fun x ↦ walshFun 0 x + walshFun 1 x + walshFun 2 x)
          (g := walshFun 3) (((hint_w 0).add (hint_w 1)).add (hint_w 2)) (hint_w 3),
        walshCoeff_add (f := fun x ↦ walshFun 0 x + walshFun 1 x) (g := walshFun 2)
          ((hint_w 0).add (hint_w 1)) (hint_w 2),
        walshCoeff_add (f := walshFun 0) (g := walshFun 1) (hint_w 0) (hint_w 1),
        walshCoeff_walshFun, walshCoeff_walshFun, walshCoeff_walshFun, walshCoeff_walshFun]
      interval_cases k <;> norm_num
    rw [walshFunPartialSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hcoeff 0 (by omega), hcoeff 1 (by omega), hcoeff 2 (by omega), hw0 0, hw0 1, hw0 2]; norm_num
  refine ⟨g, 2, (((hint_w 0).add (hint_w 1)).add (hint_w 2)).sub (hint_w 3), hbound, ?_⟩
  rw [hps]; norm_num

/-- Negative/sharpness witness: invariance of `dyadicInterval1D s p` under
`walshPairingMap j ℓ a c` fails when `s > j`. -/
theorem walshPairingMap_zero_one_not_invariant_level_one :
    walshPairingMap 0 1 true false ⁻¹' dyadicInterval1D 1 0 ≠ dyadicInterval1D 1 0 := by
  intro h
  have h0_mem : (0 : ℝ) ∈ dyadicInterval1D 1 0 := by rw [mem_dyadicInterval1D]; norm_num
  rw [← h, Set.mem_preimage, walshPairingMap_zero_one_true_false_zero, mem_dyadicInterval1D]
    at h0_mem
  norm_num at h0_mem

end Witnesses

end MeasureTheory
