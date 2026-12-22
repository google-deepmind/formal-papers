module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.TailMixing

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Diamond–Vaaler Law for Trimmed Continued-Fraction Partial-Quotient Sums

This module formalizes the Diamond–Vaaler strong law of large numbers (1986) for trimmed regular
continued-fraction partial-quotient sums `trimmedPartQuotSum x K` (`S_K^{\mathrm{trim}}(x)`),
obtained by removing one occurrence of the maximum partial quotient among `a_1(x), …, a_K(x)`:

1. **Trimmed partial-quotient sum API**: definition of `GenContFract.trimmedPartQuotSum`, boundary
   evaluations at `K = 0` and `K = 1`, fractional-part and integer-translation invariance, and the
   erased-maximum representation `exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase`.
2. **Two-digit $\psi$-mixing and $L^2(\mu_1)$ concentration along geometric grids**: combining
   exponential $\psi$-mixing of `digitSigmaAlgebra` (`12 * (23 / 24) ^ k`, valid even at gap `0`)
   with the single-digit tail bound `gaussMeasure_real_cfDigit_ge_le_four` shows via the first
   Borel–Cantelli lemma that along any rational-step geometric grid `N_m = ⌊(1 + 1 / (q + 1)) ^ m⌋₊`
   and truncation scale `M_m = ⌊N_m * (log N_m) ^ (3 / 4)⌋₊`, `gaussMeasure`-almost surely at most
   one digit in `1..N_{m+1}` exceeds `M_m` for all sufficiently large `m`. Decomposing the
   truncated partial-quotient sums into finite cylinder-indicator sums gives the exact logarithmic
   mean `log M_m / log 2 + O(1)` and $L^2(\mu_1)$ variance `O(N_m M_m + N_m (log M_m) ^ 2)`,
   yielding `gaussMeasure`-almost-everywhere convergence to `1` after normalizing by
   `K * log K / log 2`.
3. **Measure transfer to `[0, 1)` and `ℝ`**: absolute continuity
   `volume.restrict (Ico 0 1) ≪ gaussMeasure` transfers the full-measure law to Lebesgue-almost
   every `x ∈ [0, 1)`, and `1`-periodicity (`trimmedPartQuotSum_fract`) extends it to
   Lebesgue-almost every `x ∈ ℝ`.
4. **Sharpness of maximum-digit trimming**: by the Borel–Bernstein theorem applied to
   `φ(k) = C * k * log (k + 2)`, the untrimmed partial-quotient sum satisfies
   `limsup_{K → ∞} (∑_{l=1}^K a_l(x)) / (K * log K) = +∞` for Lebesgue-almost every `x ∈ [0, 1)`,
   and therefore fails to converge after normalization by `K * log K / log 2`.

## Main declarations

- `GenContFract.trimmedPartQuotSum`, `GenContFract.trimmedPartQuotSum_def`,
  `GenContFract.trimmedPartQuotSum_zero`, `GenContFract.trimmedPartQuotSum_one`,
  `GenContFract.trimmedPartQuotSum_fract`, `GenContFract.trimmedPartQuotSum_add_int`,
  `GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase`: trimmed partial-quotient sum and
  structural properties.
- `GenContFract.ae_gaussMeasure_tendsto_trimmedPartQuotSum_div`,
  `GenContFract.ae_restrict_Ico_tendsto_trimmedPartQuotSum_div`,
  `GenContFract.ae_volume_tendsto_trimmedPartQuotSum_div`: Diamond–Vaaler almost-everywhere strong
  law under `gaussMeasure`, `volume.restrict (Ico 0 1)`, and `volume` on `ℝ`.
- `GenContFract.ae_restrict_Ico_frequently_sum_cfPartQuotNat_ge`,
  `GenContFract.ae_restrict_Ico_not_tendsto_sum_cfPartQuotNat_div`: divergence of untrimmed
  partial-quotient sums at scale `K * log K`.

## References

* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### 1. Trimmed Partial-Quotient Sums and Structural Properties -/

section TrimmedPartQuotSum

/-- Trimmed continued-fraction partial-quotient sum
`S_K^{\mathrm{trim}}(x) = (∑ l ∈ Finset.Icc 1 K, a_l(x)) - max_{1 ≤ l ≤ K} a_l(x)`,
obtained by deleting one occurrence of the maximum partial quotient among `a_1(x), …, a_K(x)`
(with `trimmedPartQuotSum x 0 = 0`). -/
noncomputable def trimmedPartQuotSum (x : ℝ) (K : ℕ) : ℕ :=
  (∑ l ∈ Finset.Icc 1 K, Dynamics.cfPartQuotNat x l) -
    (Finset.Icc 1 K).sup (Dynamics.cfPartQuotNat x)

/-- Definitional unfolding of `GenContFract.trimmedPartQuotSum`. -/
theorem trimmedPartQuotSum_def (x : ℝ) (K : ℕ) :
    trimmedPartQuotSum x K =
      (∑ l ∈ Finset.Icc 1 K, Dynamics.cfPartQuotNat x l) -
        (Finset.Icc 1 K).sup (Dynamics.cfPartQuotNat x) := by rfl

/-- At horizon `0`, `trimmedPartQuotSum x 0 = 0`. -/
@[simp, grind =]
theorem trimmedPartQuotSum_zero (x : ℝ) : trimmedPartQuotSum x 0 = 0 := by
  simp [trimmedPartQuotSum_def]

/-- At horizon `1`, `trimmedPartQuotSum x 1 = 0` since the unique partial quotient is removed. -/
@[simp, grind =]
theorem trimmedPartQuotSum_one (x : ℝ) : trimmedPartQuotSum x 1 = 0 := by
  simp [trimmedPartQuotSum_def]

private lemma cfPartQuotNat_eq_cfDigit_fract (x : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    Dynamics.cfPartQuotNat x l = cfDigit (Int.fract x) l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [Dynamics.cfPartQuotNat_succ, cfDigit_succ]

private lemma cfPartQuotNat_eq_cfDigit_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {l : ℕ}
    (hl : 1 ≤ l) : Dynamics.cfPartQuotNat x l = cfDigit x l := by
  rw [cfPartQuotNat_eq_cfDigit_fract x hl, Int.fract_eq_self.mpr hx]

/-- Fractional-part invariance `trimmedPartQuotSum (Int.fract x) K = trimmedPartQuotSum x K`. -/
@[simp, grind =]
theorem trimmedPartQuotSum_fract (x : ℝ) (K : ℕ) :
    trimmedPartQuotSum (Int.fract x) K = trimmedPartQuotSum x K := by
  rw [trimmedPartQuotSum_def, trimmedPartQuotSum_def]
  have hcongr : ∀ l ∈ Finset.Icc 1 K,
      Dynamics.cfPartQuotNat (Int.fract x) l = Dynamics.cfPartQuotNat x l := fun l hl ↦ by
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    rw [cfPartQuotNat_eq_cfDigit_fract _ hl1, cfPartQuotNat_eq_cfDigit_fract x hl1, Int.fract_fract]
  rw [Finset.sum_congr rfl hcongr, Finset.sup_congr rfl hcongr]

/-- Integer-translation invariance `trimmedPartQuotSum (x + m) K = trimmedPartQuotSum x K`. -/
@[simp, grind =]
theorem trimmedPartQuotSum_add_int (x : ℝ) (m : ℤ) (K : ℕ) :
    trimmedPartQuotSum (x + (m : ℝ)) K = trimmedPartQuotSum x K := by
  rw [← trimmedPartQuotSum_fract (x + (m : ℝ)), Int.fract_add_intCast, trimmedPartQuotSum_fract]

/-- For every `1 ≤ K`, there exists an index `l₀ ∈ Finset.Icc 1 K` achieving the maximum partial
quotient on `1..K` such that `trimmedPartQuotSum x K` equals the sum over
`(Finset.Icc 1 K).erase l₀`. -/
theorem exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase (x : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ l₀ ∈ Finset.Icc 1 K,
      (∀ l ∈ Finset.Icc 1 K, Dynamics.cfPartQuotNat x l ≤ Dynamics.cfPartQuotNat x l₀) ∧
        trimmedPartQuotSum x K =
          ∑ l ∈ (Finset.Icc 1 K).erase l₀, Dynamics.cfPartQuotNat x l := by
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 K)
    (Dynamics.cfPartQuotNat x) (Finset.nonempty_Icc.mpr hK)
  refine ⟨l₀, hl₀, hmax, ?_⟩
  have hsup : (Finset.Icc 1 K).sup (Dynamics.cfPartQuotNat x) = Dynamics.cfPartQuotNat x l₀ :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup hl₀)
  rw [trimmedPartQuotSum_def, hsup,
    ← Finset.sum_erase_add (Finset.Icc 1 K) (Dynamics.cfPartQuotNat x) hl₀, Nat.add_sub_cancel]

end TrimmedPartQuotSum

/-! ### 2. Two-Digit $\psi$-Mixing and Truncated Moment / Variance Estimates -/

section MixingAndMoments

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, f d = ∑ k ∈ Finset.range M, f (k + 1) := by
  refine Finset.sum_bij (fun d _ ↦ d - 1) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
    (fun k hk ↦ ?_) (fun d hd ↦ ?_)
  · rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
  · rw [Finset.mem_Icc] at hd₁ hd₂; omega
  · rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Icc] at hd; congr 1; omega

private lemma log_one_add_ge_div {u : ℝ} (hu : 0 < u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv, show (1 + u)⁻¹ - 1 = -(u / (1 + u)) by field_simp [h1u.ne']; ring] at hinv
  linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using log_one_add_ge_div one_pos

private lemma cfDigit_eq_cfDigit_iterate_one (x : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    cfDigit x j = cfDigit (gaussMap^[j - 1] x) 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj; simp

private lemma gaussMeasure_compl_Ico : gaussMeasure (Ico (0 : ℝ) 1)ᶜ = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))
  by_cases hx1 : x = 1
  · exact Or.inr hx1
  · exact Or.inl fun hIcc ↦ hx ⟨hIcc.1, lt_of_le_of_ne hIcc.2 hx1⟩

private lemma gaussMeasure_real_inter_Ico (S : Set ℝ) :
    gaussMeasure.real (S ∩ Ico 0 1) = gaussMeasure.real S := by
  have hdiff : gaussMeasure (S \ Ico 0 1) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) gaussMeasure_compl_Ico
  have hadd := measure_inter_add_sdiff S (μ := gaussMeasure)
    (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  rw [hdiff, add_zero] at hadd
  simp [measureReal_def, hadd]

private lemma gaussMeasure_real_cfDigit_eq {l d : ℕ} (hl : 1 ≤ l) (hd : 1 ≤ d) :
    gaussMeasure.real {x : ℝ | cfDigit x l = d} =
      Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) / Real.log 2 := by
  have hpre : {x : ℝ | cfDigit x l = d} = gaussMap^[l - 1] ⁻¹' {y : ℝ | cfDigit y 1 = d} := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, cfDigit_eq_cfDigit_iterate_one x hl]
  have hm1 : MeasurableSet {y : ℝ | cfDigit y 1 = d} :=
    (measurableSet_singleton d).preimage (measurable_cfDigit 1)
  rw [hpre, (measurePreserving_iterate_gaussMap (l - 1)).measureReal_preimage hm1.nullMeasurableSet,
    gaussMeasure_def, ← genGaussMeasure_real_inter_Icc, ← gaussMeasure_def]
  have hset : {y : ℝ | cfDigit y 1 = d} ∩ Icc 0 1 =
      {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit ((gaussMap : ℝ → ℝ)^[0] y) = (d : ℤ)} := by
    ext y; simp only [mem_inter_iff, mem_ofPred_eq, Function.iterate_zero_apply, cfDigit_succ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨by rw [h2]; rfl, h1⟩⟩
  rw [hset, gaussMeasure_real_gaussDigit_iterate_eq 0 hd]

private lemma gaussMeasure_real_setOf_le_cfDigit {j M : ℕ} (hj : 1 ≤ j) (hM : 1 ≤ M) :
    gaussMeasure.real {x : ℝ | M ≤ cfDigit x j} ≤ 4 / (M : ℝ) := by
  rw [← gaussMeasure_real_inter_Ico]
  have hset : {x : ℝ | M ≤ cfDigit x j} ∩ Ico 0 1 =
      {x ∈ Ico (0 : ℝ) 1 | (M : ℝ) ≤ (cfDigit x j : ℝ)} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, Nat.cast_le, and_comm]
  rw [hset]
  exact gaussMeasure_real_cfDigit_ge_le_four hj (Nat.cast_pos.mpr hM)

private lemma abs_gaussMeasure_real_cfDigit_pair_sub_le {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (S T : Set ℕ) :
    |gaussMeasure.real ({x : ℝ | cfDigit x i ∈ S} ∩ {x : ℝ | cfDigit x j ∈ T}) -
        gaussMeasure.real {x : ℝ | cfDigit x i ∈ S} *
          gaussMeasure.real {x : ℝ | cfDigit x j ∈ T}| ≤
      12 * (23 / 24 : ℝ) ^ (j - 1 - i) *
        gaussMeasure.real {x : ℝ | cfDigit x i ∈ S} *
        gaussMeasure.real {x : ℝ | cfDigit x j ∈ T} := by
  let A : Set ℝ := {x : ℝ | cfDigit x i ∈ S}
  let B₁ : Set ℝ := {y : ℝ | cfDigit y 1 ∈ T}
  let k : ℕ := j - 1 - i
  have hik : i + k = j - 1 := by omega
  have hA : MeasurableSet[digitSigmaAlgebra i] A :=
    MeasurableSet.of_discrete.preimage (measurable_cfDigit_digitSigmaAlgebra hi le_rfl)
  have hB₁ : MeasurableSet B₁ := MeasurableSet.of_discrete.preimage (measurable_cfDigit 1)
  have hBj_eq : {x : ℝ | cfDigit x j ∈ T} = gaussMap^[i + k] ⁻¹' B₁ := by
    ext x; simp only [B₁, mem_ofPred_eq, mem_preimage, hik,
      cfDigit_eq_cfDigit_iterate_one x (by omega : 1 ≤ j)]
  have hBj_meas : gaussMeasure.real (gaussMap^[i + k] ⁻¹' B₁) = gaussMeasure.real B₁ :=
    (measurePreserving_iterate_gaussMap (i + k)).measureReal_preimage hB₁.nullMeasurableSet
  rw [hBj_eq, hBj_meas]
  exact abs_gaussMeasure_real_digitSigmaAlgebra_inter_preimage_sub_le i k hA hB₁

private lemma gaussMeasure_real_cfDigit_pair_ge_le {i j M : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hM : 1 ≤ M) :
    gaussMeasure.real ({x : ℝ | M ≤ cfDigit x i} ∩ {x : ℝ | M ≤ cfDigit x j}) ≤
      208 / (M : ℝ) ^ 2 := by
  have hpsi := abs_gaussMeasure_real_cfDigit_pair_sub_le hi hij (Ici M) (Ici M)
  simp only [mem_Ici] at hpsi
  have hpow : (23 / 24 : ℝ) ^ (j - 1 - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hAi_nn : 0 ≤ gaussMeasure.real {x : ℝ | M ≤ cfDigit x i} := measureReal_nonneg
  have hAj_nn : 0 ≤ gaussMeasure.real {x : ℝ | M ≤ cfDigit x j} := measureReal_nonneg
  have h12 : 12 * (23 / 24 : ℝ) ^ (j - 1 - i) * gaussMeasure.real {x : ℝ | M ≤ cfDigit x i} *
      gaussMeasure.real {x : ℝ | M ≤ cfDigit x j} ≤
      12 * (gaussMeasure.real {x : ℝ | M ≤ cfDigit x i} *
        gaussMeasure.real {x : ℝ | M ≤ cfDigit x j}) := by
    have hmul := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ 12 * (gaussMeasure.real {x : ℝ | M ≤ cfDigit x i} *
        gaussMeasure.real {x : ℝ | M ≤ cfDigit x j}) by positivity)
    linarith
  have h13 : gaussMeasure.real ({x : ℝ | M ≤ cfDigit x i} ∩ {x : ℝ | M ≤ cfDigit x j}) ≤
      13 * (gaussMeasure.real {x : ℝ | M ≤ cfDigit x i} *
        gaussMeasure.real {x : ℝ | M ≤ cfDigit x j}) := by
    linarith [(le_abs_self _).trans hpsi]
  calc gaussMeasure.real ({x : ℝ | M ≤ cfDigit x i} ∩ {x : ℝ | M ≤ cfDigit x j})
      ≤ 13 * ((4 / (M : ℝ)) * (4 / (M : ℝ))) :=
        h13.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (gaussMeasure_real_setOf_le_cfDigit hi hM)
            (gaussMeasure_real_setOf_le_cfDigit (by omega) hM) hAj_nn (by positivity))
          (by norm_num))
    _ = 208 / (M : ℝ) ^ 2 := by ring

private noncomputable def truncDigit (M : ℕ) (x : ℝ) (l : ℕ) : ℝ :=
  if cfDigit x l ≤ M then (cfDigit x l : ℝ) else 0

private noncomputable def truncSum (x : ℝ) (N M : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 N, truncDigit M x l

private noncomputable def truncMean (M : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 M, (d : ℝ) *
    (Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) / Real.log 2)

private lemma truncDigit_nonneg (M : ℕ) (x : ℝ) (l : ℕ) : 0 ≤ truncDigit M x l := by
  dsimp only [truncDigit]; split_ifs <;> positivity

private lemma truncDigit_le (M : ℕ) (x : ℝ) (l : ℕ) : truncDigit M x l ≤ (M : ℝ) := by
  dsimp only [truncDigit]; split_ifs with h <;> [exact Nat.cast_le.mpr h; exact Nat.cast_nonneg M]

private lemma truncSum_nonneg (x : ℝ) (N M : ℕ) : 0 ≤ truncSum x N M :=
  Finset.sum_nonneg fun l _ ↦ truncDigit_nonneg M x l

private lemma truncSum_mono {N₁ N₂ M₁ M₂ : ℕ} (hN : N₁ ≤ N₂) (hM : M₁ ≤ M₂) (x : ℝ) :
    truncSum x N₁ M₁ ≤ truncSum x N₂ M₂ := by
  dsimp only [truncSum]
  refine (Finset.sum_le_sum fun l _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN)
      fun l _ _ ↦ truncDigit_nonneg M₂ x l)
  dsimp only [truncDigit]
  split_ifs with h1 h2 <;> [exact le_rfl; omega; positivity; exact le_rfl]

private lemma truncSum_sub_le_trimmedPartQuotSum_and_le {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    {N₁ K N₂ M₁ M₂ : ℕ} (hN₁ : 1 ≤ N₁) (hNK : N₁ ≤ K) (hKN₂ : K ≤ N₂) (hM : M₁ ≤ M₂)
    (hone : ∀ i ∈ Finset.Icc 1 N₂, ∀ j ∈ Finset.Icc 1 N₂,
      M₁ < cfDigit x i → M₁ < cfDigit x j → i = j) :
    truncSum x N₁ M₁ - (M₁ : ℝ) ≤ (trimmedPartQuotSum x K : ℝ) ∧
      (trimmedPartQuotSum x K : ℝ) ≤ truncSum x N₂ M₂ := by
  obtain ⟨l₀, hl₀, hmax, herase⟩ :=
    exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase x (hN₁.trans hNK)
  have hdig : ∀ l ∈ Finset.Icc 1 K, Dynamics.cfPartQuotNat x l = cfDigit x l :=
    fun l hl ↦ cfPartQuotNat_eq_cfDigit_of_mem_Ico hx (Finset.mem_Icc.mp hl).1
  have herase_real : (trimmedPartQuotSum x K : ℝ) =
      ∑ l ∈ (Finset.Icc 1 K).erase l₀, (cfDigit x l : ℝ) := by
    rw [herase, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by rw [hdig l (Finset.mem_of_mem_erase hl)]
  have hK_bounds : truncSum x K M₁ - (M₁ : ℝ) ≤ (trimmedPartQuotSum x K : ℝ) ∧
      (trimmedPartQuotSum x K : ℝ) ≤ truncSum x K M₁ := by
    rcases le_or_gt (cfDigit x l₀) M₁ with hle | hgt
    · have hsum_eq : truncSum x K M₁ = ∑ l ∈ Finset.Icc 1 K, (cfDigit x l : ℝ) := by
        dsimp only [truncSum, truncDigit]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlM : cfDigit x l ≤ M₁ :=
          (show cfDigit x l ≤ cfDigit x l₀ by
            rw [← hdig l hl, ← hdig l₀ hl₀]; exact hmax l hl).trans hle
        simp only [hlM, ↓reduceIte]
      rw [hsum_eq, ← Finset.sum_erase_add (Finset.Icc 1 K) (fun l ↦ (cfDigit x l : ℝ)) hl₀,
        ← herase_real]
      exact ⟨by linarith [Nat.cast_le (α := ℝ).mpr hle],
        by linarith [Nat.cast_nonneg (α := ℝ) (cfDigit x l₀)]⟩
    · have hsum_eq : truncSum x K M₁ = (trimmedPartQuotSum x K : ℝ) := by
        rw [herase_real]; dsimp only [truncSum]
        rw [← Finset.sum_erase_add (Finset.Icc 1 K) (fun l ↦ truncDigit M₁ x l) hl₀]
        have hl₀_zero : truncDigit M₁ x l₀ = 0 := by
          dsimp only [truncDigit]; simp only [not_le.mpr hgt, ↓reduceIte]
        rw [hl₀_zero, add_zero]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_le : cfDigit x l ≤ M₁ := by
          by_contra hnot
          exact (Finset.mem_erase.mp hl).1 (hone l
            (Finset.Icc_subset_Icc_right hKN₂ (Finset.mem_of_mem_erase hl)) l₀
            (Finset.Icc_subset_Icc_right hKN₂ hl₀) (not_le.mp hnot) hgt)
        dsimp only [truncDigit]; simp only [hl_le, ↓reduceIte]
      rw [hsum_eq]; exact ⟨sub_le_self _ (Nat.cast_nonneg M₁), le_rfl⟩
  exact ⟨(sub_le_sub_right (truncSum_mono hNK le_rfl x) _).trans hK_bounds.1,
    hK_bounds.2.trans (truncSum_mono hKN₂ hM x)⟩

private lemma measurableSet_cfDigit_eq (l d : ℕ) : MeasurableSet {y : ℝ | cfDigit y l = d} :=
  (measurableSet_singleton d).preimage (measurable_cfDigit l)

private lemma truncDigit_pow_eq_sum_indicator (M : ℕ) {p : ℕ} (hp : p ≠ 0) (x : ℝ) (l : ℕ) :
    (truncDigit M x l) ^ p =
      ∑ d ∈ Finset.Icc 1 M, ({y : ℝ | cfDigit y l = d}).indicator (fun _ ↦ (d : ℝ) ^ p) x := by
  dsimp only [truncDigit]
  rcases eq_zero_or_pos (cfDigit x l) with h0 | hpos
  · simp only [h0, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_pow hp]
    symm; refine Finset.sum_eq_zero fun d hd ↦ indicator_of_notMem ?_ _
    have hd1 := (Finset.mem_Icc.mp hd).1; simp only [mem_ofPred_eq, h0]; omega
  · split_ifs with hle
    · symm; rw [Finset.sum_eq_single (cfDigit x l)]
      · exact indicator_of_mem rfl _
      · intro d _ hne; exact indicator_of_notMem (fun h : cfDigit x l = d ↦ hne h.symm) _
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hpos, hle⟩) hnot
    · rw [zero_pow hp]; symm
      refine Finset.sum_eq_zero fun d hd ↦ indicator_of_notMem ?_ _
      have hdM := (Finset.mem_Icc.mp hd).2; simp only [mem_ofPred_eq]; omega

private lemma integrable_truncDigit_pow (M l : ℕ) {p : ℕ} (hp : p ≠ 0) :
    Integrable (fun x : ℝ ↦ (truncDigit M x l) ^ p) gaussMeasure := by
  have heq : (fun x : ℝ ↦ (truncDigit M x l) ^ p) = fun x ↦
      ∑ d ∈ Finset.Icc 1 M, ({y : ℝ | cfDigit y l = d}).indicator (fun _ ↦ (d : ℝ) ^ p) x :=
    funext fun x ↦ truncDigit_pow_eq_sum_indicator M hp x l
  rw [heq]
  exact integrable_finsetSum (Finset.Icc 1 M) fun d _ ↦
    (integrable_const ((d : ℝ) ^ p)).indicator (measurableSet_cfDigit_eq l d)

private lemma integrable_truncDigit (M l : ℕ) :
    Integrable (fun x : ℝ ↦ truncDigit M x l) gaussMeasure := by
  simpa only [pow_one] using integrable_truncDigit_pow M l one_ne_zero

private lemma integral_truncDigit_eq {M l : ℕ} (hl : 1 ≤ l) :
    ∫ x, truncDigit M x l ∂gaussMeasure = truncMean M := by
  have heq : (fun x : ℝ ↦ truncDigit M x l) = fun x ↦
      ∑ d ∈ Finset.Icc 1 M, ({y : ℝ | cfDigit y l = d}).indicator (fun _ ↦ (d : ℝ)) x :=
    funext fun x ↦ by simpa only [pow_one] using truncDigit_pow_eq_sum_indicator M one_ne_zero x l
  rw [heq, integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
    (integrable_const (d : ℝ)).indicator (measurableSet_cfDigit_eq l d)]
  dsimp only [truncMean]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [integral_indicator_const _ (measurableSet_cfDigit_eq l d), smul_eq_mul,
    gaussMeasure_real_cfDigit_eq hl (Finset.mem_Icc.mp hd).1, mul_comm]

private lemma integral_truncDigit_sq_le {M l : ℕ} (hl : 1 ≤ l) :
    ∫ x, (truncDigit M x l) ^ 2 ∂gaussMeasure ≤ 2 * (M : ℝ) := by
  have heq : (fun x : ℝ ↦ (truncDigit M x l) ^ 2) = fun x ↦
      ∑ d ∈ Finset.Icc 1 M, ({y : ℝ | cfDigit y l = d}).indicator (fun _ ↦ (d : ℝ) ^ 2) x :=
    funext fun x ↦ truncDigit_pow_eq_sum_indicator M two_ne_zero x l
  rw [heq, integral_finsetSum (Finset.Icc 1 M) fun d _ ↦
    (integrable_const ((d : ℝ) ^ 2)).indicator (measurableSet_cfDigit_eq l d)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge := half_le_log_two
  have hterm : ∀ d ∈ Finset.Icc 1 M,
      ∫ x, ({y : ℝ | cfDigit y l = d}).indicator (fun _ ↦ (d : ℝ) ^ 2) x ∂gaussMeasure ≤ 2 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    rw [integral_indicator_const _ (measurableSet_cfDigit_eq l d), smul_eq_mul,
      gaussMeasure_real_cfDigit_eq hl hd1]
    have hlog_le : Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) ≤
        1 / ((d : ℝ) * ((d : ℝ) + 2)) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hnum_le : (d : ℝ) ^ 2 * Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) ≤ 1 := by
      calc (d : ℝ) ^ 2 * Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2)))
          ≤ (d : ℝ) ^ 2 * (1 / ((d : ℝ) * ((d : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)
        _ = (d : ℝ) / ((d : ℝ) + 2) := by field_simp [hd_pos.ne']
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc (Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) / Real.log 2) * (d : ℝ) ^ 2
        = ((d : ℝ) ^ 2 * Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2)))) / Real.log 2 := by ring
      _ ≤ 1 / Real.log 2 := div_le_div_of_nonneg_right hnum_le hlog2_pos.le
      _ ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  linarith

private lemma truncMean_nonneg (M : ℕ) : 0 ≤ truncMean M := by
  refine Finset.sum_nonneg fun d hd ↦ ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_nn : 0 ≤ Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) :=
    Real.log_nonneg (by linarith [show (0 : ℝ) < 1 / ((d : ℝ) * ((d : ℝ) + 2)) by positivity])
  positivity

private lemma abs_truncMean_sub_log_div_le {M : ℕ} (hM : 1 ≤ M) :
    |truncMean M - Real.log (M : ℝ) / Real.log 2| ≤ 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge := half_le_log_two
  let a : ℕ → ℝ := fun d ↦ (d : ℝ) * Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2)))
  let b : ℕ → ℝ := fun d ↦ Real.log (((d : ℝ) + 1) / (d : ℝ))
  have hsum_b : ∑ d ∈ Finset.Icc 1 M, b d = Real.log ((M : ℝ) + 1) := by
    rw [sum_Icc_one_eq_sum_range]
    have hcongr : ∑ k ∈ Finset.range M, b (k + 1) =
        ∑ k ∈ Finset.range M,
          (Real.log (((k + 1 + 1 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [b]
      rw [Real.log_div (by positivity) (by positivity)]
      congr 2; push_cast; ring
    rw [hcongr, Finset.sum_range_sub (fun k : ℕ ↦ Real.log (((k + 1 : ℕ) : ℝ))) M]
    simp [Nat.cast_add]
  have ha_le_b : ∀ d ∈ Finset.Icc 1 M, a d ≤ b d := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hlog_u : Real.log (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) ≤
        1 / ((d : ℝ) * ((d : ℝ) + 2)) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    have hlog_d := log_one_add_ge_div (one_div_pos.mpr hd_pos)
    have h1 : 1 + 1 / (d : ℝ) = ((d : ℝ) + 1) / (d : ℝ) := by field_simp [hd_pos.ne']
    have h2 : (1 / (d : ℝ)) / (1 + 1 / (d : ℝ)) = 1 / ((d : ℝ) + 1) := by field_simp [hd_pos.ne']
    rw [h2, h1] at hlog_d
    calc a d ≤ (d : ℝ) * (1 / ((d : ℝ) * ((d : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hlog_u hd_pos.le
      _ = 1 / ((d : ℝ) + 2) := by field_simp [hd_pos.ne']
      _ ≤ 1 / ((d : ℝ) + 1) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ ≤ b d := hlog_d
  have hb_sub_a : ∀ d ∈ Finset.Icc 1 M, b d - a d ≤ 2 / (d : ℝ) - 2 / ((d : ℝ) + 1) :=
    fun d hd ↦ by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
      have hb_le : b d ≤ 1 / (d : ℝ) := by
        dsimp only [b]; rw [show ((d : ℝ) + 1) / (d : ℝ) = 1 + 1 / (d : ℝ) by field_simp]
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
      have hlog_u := log_one_add_ge_div (show 0 < 1 / ((d : ℝ) * ((d : ℝ) + 2)) by positivity)
      rw [show (1 / ((d : ℝ) * ((d : ℝ) + 2))) / (1 + 1 / ((d : ℝ) * ((d : ℝ) + 2))) =
        1 / ((d : ℝ) + 1) ^ 2 by field_simp [hd_pos.ne', hd2_pos.ne', hd1_pos.ne']; ring] at hlog_u
      have ha_ge : (d : ℝ) / ((d : ℝ) + 1) ^ 2 ≤ a d := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlog_u hd_pos.le
      calc b d - a d
          ≤ 1 / (d : ℝ) - (d : ℝ) / ((d : ℝ) + 1) ^ 2 := sub_le_sub hb_le ha_ge
        _ = (2 * (d : ℝ) + 1) / ((d : ℝ) * ((d : ℝ) + 1) ^ 2) := by
            field_simp [hd_pos.ne', hd1_pos.ne']; ring
        _ ≤ (2 * ((d : ℝ) + 1)) / ((d : ℝ) * ((d : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 / (d : ℝ) - 2 / ((d : ℝ) + 1) := by field_simp [hd_pos.ne', hd1_pos.ne']; ring
  have hsum_tel : ∑ d ∈ Finset.Icc 1 M, (2 / (d : ℝ) - 2 / ((d : ℝ) + 1)) ≤ 2 := by
    rw [sum_Icc_one_eq_sum_range]
    have hcongr : ∑ k ∈ Finset.range M, (2 / ((k + 1 : ℕ) : ℝ) - 2 / (((k + 1 : ℕ) : ℝ) + 1)) =
        ∑ k ∈ Finset.range M, (2 / ((k + 1 : ℕ) : ℝ) - 2 / ((k + 1 + 1 : ℕ) : ℝ)) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 3; push_cast; ring
    rw [hcongr, Finset.sum_range_sub' (fun k : ℕ ↦ 2 / ((k + 1 : ℕ) : ℝ)) M]
    simp only [zero_add, Nat.cast_one, div_one]
    linarith [show (0 : ℝ) ≤ 2 / ((M + 1 : ℕ) : ℝ) by positivity]
  have hsum_upper : ∑ d ∈ Finset.Icc 1 M, a d ≤ Real.log ((M : ℝ) + 1) :=
    hsum_b ▸ Finset.sum_le_sum ha_le_b
  have hsum_lower : Real.log ((M : ℝ) + 1) - 2 ≤ ∑ d ∈ Finset.Icc 1 M, a d := by
    have hdiff := (Finset.sum_le_sum hb_sub_a).trans hsum_tel
    rw [Finset.sum_sub_distrib, hsum_b] at hdiff; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog_M_le : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 1) :=
    Real.log_le_log hM_pos (by linarith)
  have hlog_M1_le : Real.log ((M : ℝ) + 1) ≤ Real.log (M : ℝ) + 1 := by
    have h1 : Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) = Real.log (1 + 1 / (M : ℝ)) := by
      rw [← Real.log_div (by positivity) hM_pos.ne']; congr 1; field_simp [hM_pos.ne']
    have h2 : Real.log (1 + 1 / (M : ℝ)) ≤ 1 / (M : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
    linarith [(div_le_one hM_pos).mpr (show (1 : ℝ) ≤ M by exact_mod_cast hM)]
  have hmean_eq : truncMean M = (∑ d ∈ Finset.Icc 1 M, a d) / Real.log 2 := by
    dsimp only [truncMean, a]; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hmean_eq, ← sub_div, abs_div, abs_of_pos hlog2_pos]
  calc |(∑ d ∈ Finset.Icc 1 M, a d) - Real.log (M : ℝ)| / Real.log 2
      ≤ 2 / Real.log 2 :=
        div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hlog2_pos.le
    _ ≤ 4 := by rw [div_le_iff₀ hlog2_pos]; linarith

private lemma truncMean_le {M : ℕ} (hM : 1 ≤ M) : truncMean M ≤ 2 * Real.log (M : ℝ) + 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hdiv_le : Real.log (M : ℝ) / Real.log 2 ≤ 2 * Real.log (M : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith [half_le_log_two]
  linarith [(le_abs_self _).trans (abs_truncMean_sub_log_div_le hM)]

private lemma truncDigit_mul_eq_sum_indicator (M : ℕ) (x : ℝ) (i j : ℕ) :
    truncDigit M x i * truncDigit M x j =
      ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
        ({y : ℝ | cfDigit y i = d₁} ∩ {y : ℝ | cfDigit y j = d₂}).indicator
          (fun _ ↦ (d₁ : ℝ) * (d₂ : ℝ)) x := by
  have hi_eq := truncDigit_pow_eq_sum_indicator M one_ne_zero x i
  have hj_eq := truncDigit_pow_eq_sum_indicator M one_ne_zero x j
  simp only [pow_one] at hi_eq hj_eq
  rw [hi_eq, hj_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  by_cases h1 : cfDigit x i = d₁ <;> by_cases h2 : cfDigit x j = d₂ <;>
    simp [Set.indicator, h1, h2]

private lemma integrable_centered_truncDigit_mul (M i j : ℕ) :
    Integrable
      (fun x : ℝ ↦ (truncDigit M x i - truncMean M) * (truncDigit M x j - truncMean M))
      gaussMeasure := by
  have hi_int : Integrable (fun x : ℝ ↦ truncDigit M x i - truncMean M) gaussMeasure :=
    (integrable_truncDigit M i).sub (integrable_const (truncMean M))
  have hj_int : Integrable (fun x : ℝ ↦ truncDigit M x j - truncMean M) gaussMeasure :=
    (integrable_truncDigit M j).sub (integrable_const (truncMean M))
  refine hj_int.bdd_mul (c := (M : ℝ) + truncMean M) hi_int.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [truncDigit_nonneg M x i, truncMean_nonneg M],
    by linarith [truncDigit_le M x i, truncMean_nonneg M]⟩

private lemma abs_cov_truncDigit_le {M i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    |∫ x, (truncDigit M x i - truncMean M) * (truncDigit M x j - truncMean M) ∂gaussMeasure| ≤
      12 * (23 / 24 : ℝ) ^ (j - 1 - i) * (truncMean M) ^ 2 := by
  have hj1 : 1 ≤ j := by omega
  have hprod_eq : (fun x : ℝ ↦ truncDigit M x i * truncDigit M x j) = fun x ↦
      ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
        ({y : ℝ | cfDigit y i = d₁} ∩ {y : ℝ | cfDigit y j = d₂}).indicator
          (fun _ ↦ (d₁ : ℝ) * (d₂ : ℝ)) x :=
    funext fun x ↦ truncDigit_mul_eq_sum_indicator M x i j
  have hprod_int : Integrable (fun x : ℝ ↦ truncDigit M x i * truncDigit M x j) gaussMeasure := by
    rw [hprod_eq]
    exact integrable_finsetSum (Finset.Icc 1 M) fun d₁ _ ↦
      integrable_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦ (integrable_const _).indicator
        ((measurableSet_cfDigit_eq i d₁).inter (measurableSet_cfDigit_eq j d₂))
  have hcov_eq :
      (∫ x, (truncDigit M x i - truncMean M) * (truncDigit M x j - truncMean M) ∂gaussMeasure) =
        (∫ x, truncDigit M x i * truncDigit M x j ∂gaussMeasure) - (truncMean M) ^ 2 := by
    have hexp : (fun x : ℝ ↦ (truncDigit M x i - truncMean M) * (truncDigit M x j - truncMean M)) =
        fun x ↦ (truncDigit M x i * truncDigit M x j - truncMean M * truncDigit M x i) -
          (truncMean M * truncDigit M x j - (truncMean M) ^ 2) := by ext x; ring
    have h1 : Integrable
        (fun x ↦ truncDigit M x i * truncDigit M x j - truncMean M * truncDigit M x i)
        gaussMeasure := hprod_int.sub ((integrable_truncDigit M i).const_mul (truncMean M))
    have h2 : Integrable (fun x ↦ truncMean M * truncDigit M x j - (truncMean M) ^ 2)
        gaussMeasure :=
      ((integrable_truncDigit M j).const_mul (truncMean M)).sub
        (integrable_const ((truncMean M) ^ 2))
    rw [hexp, integral_sub h1 h2,
      integral_sub hprod_int ((integrable_truncDigit M i).const_mul (truncMean M)),
      integral_sub ((integrable_truncDigit M j).const_mul (truncMean M))
        (integrable_const ((truncMean M) ^ 2)),
      integral_const_mul, integral_const_mul, integral_truncDigit_eq hi, integral_truncDigit_eq hj1,
      integral_const, probReal_univ, one_smul]
    ring
  have hint_prod : ∫ x, truncDigit M x i * truncDigit M x j ∂gaussMeasure =
      ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M, (d₁ : ℝ) * (d₂ : ℝ) *
        gaussMeasure.real ({y : ℝ | cfDigit y i = d₁} ∩ {y : ℝ | cfDigit y j = d₂}) := by
    rw [hprod_eq, integral_finsetSum (Finset.Icc 1 M) fun d₁ _ ↦
      integrable_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦ (integrable_const _).indicator
        ((measurableSet_cfDigit_eq i d₁).inter (measurableSet_cfDigit_eq j d₂))]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [integral_finsetSum (Finset.Icc 1 M) fun d₂ _ ↦ (integrable_const _).indicator
      ((measurableSet_cfDigit_eq i d₁).inter (measurableSet_cfDigit_eq j d₂))]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [integral_indicator_const _
      ((measurableSet_cfDigit_eq i d₁).inter (measurableSet_cfDigit_eq j d₂)), smul_eq_mul,
      mul_comm]
  have hmean_i : truncMean M =
      ∑ d₁ ∈ Finset.Icc 1 M, (d₁ : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y i = d₁} :=
    Finset.sum_congr rfl fun d₁ hd₁ ↦ by
      rw [gaussMeasure_real_cfDigit_eq hi (Finset.mem_Icc.mp hd₁).1]
  have hmean_j : truncMean M =
      ∑ d₂ ∈ Finset.Icc 1 M, (d₂ : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y j = d₂} :=
    Finset.sum_congr rfl fun d₂ hd₂ ↦ by
      rw [gaussMeasure_real_cfDigit_eq hj1 (Finset.mem_Icc.mp hd₂).1]
  have hmean_sq : (truncMean M) ^ 2 =
      ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M, (d₁ : ℝ) * (d₂ : ℝ) *
        (gaussMeasure.real {y : ℝ | cfDigit y i = d₁} *
          gaussMeasure.real {y : ℝ | cfDigit y j = d₂}) := by
    calc (truncMean M) ^ 2 = truncMean M * truncMean M := sq _
      _ = (∑ d₁ ∈ Finset.Icc 1 M, (d₁ : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y i = d₁}) *
            ∑ d₂ ∈ Finset.Icc 1 M, (d₂ : ℝ) * gaussMeasure.real {y : ℝ | cfDigit y j = d₂} :=
          congrArg₂ (· * ·) hmean_i hmean_j
      _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d₂ _ ↦ by ring
  conv_lhs => rw [hcov_eq, hint_prod, hmean_sq, ← Finset.sum_sub_distrib]
  calc |∑ d₁ ∈ Finset.Icc 1 M,
          ((∑ d₂ ∈ Finset.Icc 1 M, (d₁ : ℝ) * (d₂ : ℝ) *
              gaussMeasure.real ({y : ℝ | cfDigit y i = d₁} ∩ {y : ℝ | cfDigit y j = d₂})) -
            ∑ d₂ ∈ Finset.Icc 1 M, (d₁ : ℝ) * (d₂ : ℝ) *
              (gaussMeasure.real {y : ℝ | cfDigit y i = d₁} *
                gaussMeasure.real {y : ℝ | cfDigit y j = d₂}))|
      ≤ ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M, (d₁ : ℝ) * (d₂ : ℝ) *
          |gaussMeasure.real ({y : ℝ | cfDigit y i = d₁} ∩ {y : ℝ | cfDigit y j = d₂}) -
            gaussMeasure.real {y : ℝ | cfDigit y i = d₁} *
              gaussMeasure.real {y : ℝ | cfDigit y j = d₂}| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ ∑ d₁ ∈ Finset.Icc 1 M, ∑ d₂ ∈ Finset.Icc 1 M,
          (12 * (23 / 24 : ℝ) ^ (j - 1 - i)) * ((d₁ : ℝ) * (d₂ : ℝ) *
            (gaussMeasure.real {y : ℝ | cfDigit y i = d₁} *
              gaussMeasure.real {y : ℝ | cfDigit y j = d₂})) := by
        refine Finset.sum_le_sum fun d₁ _ ↦ Finset.sum_le_sum fun d₂ _ ↦ ?_
        have hpsi := abs_gaussMeasure_real_cfDigit_pair_sub_le hi hij {d₁} {d₂}
        simp only [mem_singleton_iff] at hpsi
        have hm := mul_le_mul_of_nonneg_left hpsi
          (show (0 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) by positivity)
        linarith
    _ = 12 * (23 / 24 : ℝ) ^ (j - 1 - i) * (truncMean M) ^ 2 := by
        simp_rw [← Finset.mul_sum]; rw [← hmean_sq]

private lemma sum_range_pow_twentyThree_div_twentyFour_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (23 / 24 : ℝ) ^ k ≤ 24 := by
  have hexact : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (23 / 24 : ℝ) ^ k = 24 * (1 - (23 / 24 : ℝ) ^ n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hexact m]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 24) m]

private lemma variance_truncDigit_le {M i : ℕ} (hi : 1 ≤ i) :
    ∫ x, (truncDigit M x i - truncMean M) ^ 2 ∂gaussMeasure ≤ 2 * (M : ℝ) := by
  have hexp : (fun x : ℝ ↦ (truncDigit M x i - truncMean M) ^ 2) = fun x ↦
      ((truncDigit M x i) ^ 2 - 2 * truncMean M * truncDigit M x i) + (truncMean M) ^ 2 := by
    ext x; ring
  have hsq := integrable_truncDigit_pow M i two_ne_zero
  have h1 : Integrable (fun x ↦ (truncDigit M x i) ^ 2 - 2 * truncMean M * truncDigit M x i)
      gaussMeasure := hsq.sub ((integrable_truncDigit M i).const_mul (2 * truncMean M))
  rw [hexp, integral_add h1 (integrable_const ((truncMean M) ^ 2)),
    integral_sub hsq ((integrable_truncDigit M i).const_mul (2 * truncMean M)),
    integral_const_mul, integral_truncDigit_eq hi, integral_const, probReal_univ, one_smul]
  linarith [sq_nonneg (truncMean M), integral_truncDigit_sq_le (M := M) hi]

private lemma variance_truncSum_le (N M : ℕ) :
    ∫ x, (truncSum x N M - (N : ℝ) * truncMean M) ^ 2 ∂gaussMeasure ≤
      (N : ℝ) * (2 * (M : ℝ) + 576 * (truncMean M) ^ 2) := by
  let g : ℕ → ℝ → ℝ := fun l x ↦ truncDigit M x l - truncMean M
  have hS : (fun x : ℝ ↦ (truncSum x N M - (N : ℝ) * truncMean M) ^ 2) = fun x ↦
      ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N, g i x * g j x := by
    ext x
    have hsub : truncSum x N M - (N : ℝ) * truncMean M = ∑ l ∈ Finset.Icc 1 N, g l x := by
      dsimp only [truncSum, g]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hsub, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hS, integral_finsetSum (Finset.Icc 1 N) fun i _ ↦
    integrable_finsetSum (Finset.Icc 1 N) fun j _ ↦ integrable_centered_truncDigit_mul M i j]
  let c : ℕ → ℕ → ℝ := fun i j ↦ ∫ x, g i x * g j x ∂gaussMeasure
  have hc_symm : ∀ i j, c i j = c j i := fun i j ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hupper_row : ∀ i ∈ Finset.Icc 1 N,
      ∑ j ∈ Finset.Icc (i + 1) N, c i j ≤ 288 * (truncMean M) ^ 2 := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hterm : ∑ j ∈ Finset.Icc (i + 1) N, c i j ≤
        ∑ j ∈ Finset.Icc (i + 1) N, 12 * (23 / 24 : ℝ) ^ (j - 1 - i) * (truncMean M) ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ (le_abs_self _).trans
        (abs_cov_truncDigit_le hi1 (by have := (Finset.mem_Icc.mp hj).1; omega))
    have hbij : ∑ j ∈ Finset.Icc (i + 1) N, 12 * (23 / 24 : ℝ) ^ (j - 1 - i) * (truncMean M) ^ 2 =
        (12 * (truncMean M) ^ 2) * ∑ k ∈ Finset.range (N - i), (23 / 24 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - 1 - i) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ by ring)
      · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hj₁ hj₂; omega
      · rw [Finset.mem_range] at hk
        exact ⟨i + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    exact hterm.trans (hbij.trans_le (by
      nlinarith [sum_range_pow_twentyThree_div_twentyFour_le (N - i), sq_nonneg (truncMean M)]))
  have hsum_rows :
      (∑ i ∈ Finset.Icc 1 N, ∫ x, (∑ j ∈ Finset.Icc 1 N, g i x * g j x) ∂gaussMeasure) =
        (∑ i ∈ Finset.Icc 1 N, c i i) +
          2 * ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc (i + 1) N, c i j := by
    have hrew : ∀ i ∈ Finset.Icc 1 N,
        ∫ x, (∑ j ∈ Finset.Icc 1 N, g i x * g j x) ∂gaussMeasure =
          (∑ j ∈ (Finset.Icc 1 N).filter (· < i), c i j) +
            (c i i + ∑ j ∈ Finset.Icc (i + 1) N, c i j) := fun i hi ↦ by
      rw [integral_finsetSum (Finset.Icc 1 N) fun j _ ↦ integrable_centered_truncDigit_mul M i j]
      change ∑ j ∈ Finset.Icc 1 N, c i j = _
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (· < i) (c i),
        ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter (¬ · < i)) (· = i) (c i)]
      have hd : ((Finset.Icc 1 N).filter (¬ · < i)).filter (· = i) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        have := Finset.mem_Icc.mp hi; omega
      have hg : ((Finset.Icc 1 N).filter (¬ · < i)).filter (¬ · = i) = Finset.Icc (i + 1) N := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hd, hg, Finset.sum_singleton]
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hswap : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ (Finset.Icc 1 N).filter (· < i), c i j) =
        ∑ j ∈ Finset.Icc 1 N, ∑ i ∈ Finset.Icc (j + 1) N, c j i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_filter]
      have heq : (Finset.Icc 1 N).filter (j < ·) = Finset.Icc (j + 1) N := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; have := Finset.mem_Icc.mp hj; omega
      rw [heq]
      exact Finset.sum_congr rfl fun i _ ↦ hc_symm i j
    rw [hswap]; ring
  have hdiag_tot : ∑ i ∈ Finset.Icc 1 N, c i i ≤ (N : ℝ) * (2 * (M : ℝ)) := by
    have h := Finset.sum_le_sum fun i (hi : i ∈ Finset.Icc 1 N) ↦
      (by simpa only [c, sq] using variance_truncDigit_le (M := M) (Finset.mem_Icc.mp hi).1 :
        c i i ≤ 2 * (M : ℝ))
    simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using h
  have hupper_tot : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc (i + 1) N, c i j ≤
      (N : ℝ) * (288 * (truncMean M) ^ 2) := by
    have h := Finset.sum_le_sum hupper_row
    simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using h
  rw [hsum_rows]; linarith

end MixingAndMoments

/-! ### 3. Geometric Grids, Borel–Cantelli Concentration, and the Diamond–Vaaler Law -/

section GeometricGridAndMainLaw

private noncomputable def gridStep (q : ℕ) : ℝ := 1 + 1 / ((q : ℝ) + 1)

private noncomputable def gridN (q m : ℕ) : ℕ := ⌊(gridStep q) ^ m⌋₊

private noncomputable def gridM (q m : ℕ) : ℕ :=
  ⌊(gridN q m : ℝ) * (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ)⌋₊

private noncomputable def dvNorm (K : ℕ) : ℝ := (K : ℝ) * Real.log (K : ℝ) / Real.log 2

private lemma one_lt_gridStep (q : ℕ) : 1 < gridStep q := by
  dsimp only [gridStep]; linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]

private lemma gridStep_le_two (q : ℕ) : gridStep q ≤ 2 := by
  dsimp only [gridStep]
  have hle : 1 / ((q : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) q])
  linarith

private lemma one_le_gridN (q m : ℕ) : 1 ≤ gridN q m :=
  Nat.le_floor (by simpa using one_le_pow₀ (one_lt_gridStep q).le)

private lemma monotone_gridN (q : ℕ) : Monotone (gridN q) := fun _ _ hmn ↦
  Nat.floor_mono (pow_le_pow_right₀ (one_lt_gridStep q).le hmn)

private lemma monotone_gridM (q : ℕ) : Monotone (gridM q) := fun m₁ m₂ h12 ↦ by
  have hN := monotone_gridN q h12
  have hN1_pos : (0 : ℝ) < (gridN q m₁ : ℝ) := Nat.cast_pos.mpr (one_le_gridN q m₁)
  have hlog1_nn : 0 ≤ Real.log (gridN q m₁ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_gridN q m₁)
  exact Nat.floor_mono (mul_le_mul (Nat.cast_le.mpr hN)
    (Real.rpow_le_rpow hlog1_nn (Real.log_le_log hN1_pos (Nat.cast_le.mpr hN)) (by norm_num))
    (by positivity) (by positivity))

private lemma tendsto_gridN_atTop (q : ℕ) : Tendsto (gridN q) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_gridStep q))

private lemma gridN_succ_le_mul_add_one (q m : ℕ) :
    (gridN q (m + 1) : ℝ) ≤ gridStep q * ((gridN q m : ℝ) + 1) := by
  have hstep_pos : 0 < gridStep q := zero_lt_one.trans (one_lt_gridStep q)
  calc (gridN q (m + 1) : ℝ) ≤ (gridStep q) ^ (m + 1) := Nat.floor_le (pow_nonneg hstep_pos.le _)
    _ = gridStep q * (gridStep q) ^ m := pow_succ' _ _
    _ ≤ gridStep q * ((gridN q m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le hstep_pos.le

private lemma gridN_succ_le_four_mul (q m : ℕ) :
    (gridN q (m + 1) : ℝ) ≤ 4 * (gridN q m : ℝ) := by
  have h1N : (1 : ℝ) ≤ (gridN q m : ℝ) := by exact_mod_cast one_le_gridN q m
  calc (gridN q (m + 1) : ℝ) ≤ gridStep q * ((gridN q m : ℝ) + 1) := gridN_succ_le_mul_add_one q m
    _ ≤ 2 * ((gridN q m : ℝ) + 1) := mul_le_mul_of_nonneg_right (gridStep_le_two q) (by positivity)
    _ ≤ 4 * (gridN q m : ℝ) := by linarith

private lemma eventually_grid_bounds (q : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      16 ≤ gridN q m ∧ 1 ≤ Real.log (gridN q m : ℝ) ∧
        (Real.log (gridStep q) / 2) * (m : ℝ) ≤ Real.log (gridN q m : ℝ) ∧
        gridN q m ≤ gridM q m := by
  have hlog_step : 0 < Real.log (gridStep q) := Real.log_pos (one_lt_gridStep q)
  filter_upwards [(tendsto_gridN_atTop q).eventually_ge_atTop 16,
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_gridStep q)).eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlog_step).eventually_ge_atTop
      (2 * Real.log 2)] with m hm16 hm_pow hm_log
  have hlog1 : 1 ≤ Real.log (gridN q m : ℝ) := by
    have h4 : (4 : ℝ) ≤ (gridN q m : ℝ) := by exact_mod_cast (by omega : 4 ≤ gridN q m)
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [half_le_log_two]
    exact hlog4.trans (Real.log_le_log (by norm_num) h4)
  refine ⟨hm16, hlog1, ?_, ?_⟩
  · have hlt : (gridStep q) ^ m - 1 < (gridN q m : ℝ) :=
      sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
    have hhalf : (gridStep q) ^ m / 2 ≤ (gridN q m : ℝ) := by linarith
    have hlog_ge := Real.log_le_log (show 0 < (gridStep q) ^ m / 2 by positivity) hhalf
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at hlog_ge
    linarith
  · exact Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hlog1 (by norm_num)))

private lemma ae_gaussMeasure_eventually_notMem_of_summable {E : ℕ → Set ℝ}
    (hsum : Summable fun m : ℕ ↦ gaussMeasure.real (E m)) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ m : ℕ in atTop, x ∉ E m := by
  have htop : (∑' m : ℕ, gaussMeasure (E m)) ≠ ⊤ := by
    have heq : (fun m : ℕ ↦ gaussMeasure (E m)) =
        fun m : ℕ ↦ ENNReal.ofReal (gaussMeasure.real (E m)) :=
      funext fun m ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  have hbc := MeasureTheory.measure_setOfPred_frequently_eq_zero htop
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hbc
  rw [mem_ofPred_eq, Filter.not_eventually] at hx
  rw [mem_ofPred_eq]
  exact hx.mono fun _ h ↦ Classical.not_not.mp h

private lemma ae_eventually_atMostOne_gt_gridM (q : ℕ) :
    ∀ᵐ x ∂gaussMeasure, ∀ᶠ m : ℕ in atTop,
      ∀ i ∈ Finset.Icc 1 (gridN q (m + 1)), ∀ j ∈ Finset.Icc 1 (gridN q (m + 1)),
        gridM q m < cfDigit x i → gridM q m < cfDigit x j → i = j := by
  let E : ℕ → Set ℝ := fun m ↦
    ⋃ i ∈ Finset.Icc 1 (gridN q (m + 1)), ⋃ j ∈ Finset.Icc (i + 1) (gridN q (m + 1)),
      ({x : ℝ | gridM q m + 1 ≤ cfDigit x i} ∩ {x : ℝ | gridM q m + 1 ≤ cfDigit x j})
  have hE_bound : ∀ m : ℕ, gaussMeasure.real (E m) ≤
      208 * ((gridN q (m + 1) : ℝ) ^ 2 / ((gridM q m : ℝ) + 1) ^ 2) := fun m ↦ by
    let pairSet : ℕ → ℕ → Set ℝ := fun i j ↦
      {x : ℝ | gridM q m + 1 ≤ cfDigit x i} ∩ {x : ℝ | gridM q m + 1 ≤ cfDigit x j}
    calc gaussMeasure.real (E m)
        ≤ ∑ i ∈ Finset.Icc 1 (gridN q (m + 1)),
            ∑ j ∈ Finset.Icc (i + 1) (gridN q (m + 1)), gaussMeasure.real (pairSet i j) :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _ ∈ Finset.Icc 1 (gridN q (m + 1)),
            (gridN q (m + 1) : ℝ) * (208 / ((gridM q m : ℝ) + 1) ^ 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hinner : ∑ j ∈ Finset.Icc (i + 1) (gridN q (m + 1)),
                gaussMeasure.real (pairSet i j) ≤
              ∑ _ ∈ Finset.Icc (i + 1) (gridN q (m + 1)), (208 / ((gridM q m : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ by
              simpa only [pairSet, Nat.cast_add, Nat.cast_one] using
                gaussMeasure_real_cfDigit_pair_ge_le (Finset.mem_Icc.mp hi).1
                  (by have := (Finset.mem_Icc.mp hj).1; omega) (by omega : 1 ≤ gridM q m + 1)
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hinner
          exact hinner.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : gridN q (m + 1) + 1 - (i + 1) ≤ gridN q (m + 1)))
            (by positivity))
      _ = 208 * ((gridN q (m + 1) : ℝ) ^ 2 / ((gridM q m : ℝ) + 1) ^ 2) := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  let c : ℝ := Real.log (gridStep q) / 2
  have hc : 0 < c := half_pos (Real.log_pos (one_lt_gridStep q))
  have hev_le : ∀ᶠ m : ℕ in atTop,
      gaussMeasure.real (E m) ≤ (3328 / c ^ (3 / 2 : ℝ)) * (1 / (m : ℝ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [eventually_grid_bounds q, eventually_ge_atTop 1] with m
      ⟨hm16, hlog1, hm_log, _⟩ hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hN_pos : (0 : ℝ) < (gridN q m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : (gridN q (m + 1) : ℝ) / ((gridM q m : ℝ) + 1) ≤
        4 / (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) := by
      calc (gridN q (m + 1) : ℝ) / ((gridM q m : ℝ) + 1)
          ≤ (4 * (gridN q m : ℝ)) /
              ((gridN q m : ℝ) * (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ)) :=
            div_le_div₀ (by positivity) (gridN_succ_le_four_mul q m) (by positivity)
              (Nat.lt_floor_add_one _).le
        _ = 4 / (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) := by field_simp [hN_pos.ne']
    have hsq : (gridN q (m + 1) : ℝ) ^ 2 / ((gridM q m : ℝ) + 1) ^ 2 ≤
        16 / (Real.log (gridN q m : ℝ)) ^ (3 / 2 : ℝ) := by
      rw [← div_pow]
      refine (pow_le_pow_left₀ (by positivity) hratio 2).trans_eq ?_
      rw [div_pow, ← Real.rpow_natCast ((Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]; norm_num
    have hcm := Real.rpow_le_rpow (by positivity) hm_log (by norm_num : (0 : ℝ) ≤ 3 / 2)
    calc gaussMeasure.real (E m)
        ≤ 208 * (16 / (c * (m : ℝ)) ^ (3 / 2 : ℝ)) :=
          (hE_bound m).trans (mul_le_mul_of_nonneg_left
            (hsq.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hcm)) (by norm_num))
      _ = (3328 / c ^ (3 / 2 : ℝ)) * (1 / (m : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Real.mul_rpow hc.le hm_pos.le]; ring
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_le
  have hE_sum : Summable fun m : ℕ ↦ gaussMeasure.real (E m) := by
    rw [← _root_.summable_nat_add_iff m₀]
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ hm₀ (k + m₀) (by omega))
      ((_root_.summable_nat_add_iff m₀).mpr
        ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _))
  filter_upwards [ae_gaussMeasure_eventually_notMem_of_summable hE_sum] with x hx
  refine hx.mono fun m hm i hi j hj hMi hMj ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso; refine hm (mem_biUnion hi (mem_biUnion (x := j) ?_ ?_))
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj ⊢; omega
    · simp only [mem_inter_iff, mem_ofPred_eq]; omega
  · rfl
  · exfalso; refine hm (mem_biUnion hj (mem_biUnion (x := i) ?_ ?_))
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj ⊢; omega
    · simp only [mem_inter_iff, mem_ofPred_eq]; omega

private lemma tendsto_grid_truncMean_div (q : ℕ) :
    Tendsto (fun m : ℕ ↦ truncMean (gridM q m) / (Real.log (gridN q m : ℝ) / Real.log 2))
      atTop (𝓝 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN_top : Tendsto (fun m : ℕ ↦ Real.log (gridN q m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_gridN_atTop q))
  have hlogM_ratio : Tendsto
      (fun m : ℕ ↦ Real.log (gridM q m : ℝ) / Real.log (gridN q m : ℝ)) atTop (𝓝 1) := by
    have hr : Tendsto (fun m : ℕ ↦ (Real.log (gridN q m : ℝ)) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlogN_top).congr fun _ ↦ by
        dsimp only [Function.comp_def]; rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    have hupper : Tendsto
        (fun m : ℕ ↦ 1 + (3 / 2 : ℝ) * (Real.log (gridN q m : ℝ)) ^ (-1 / 2 : ℝ)) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hr.const_mul (3 / 2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_grid_bounds q] with m ⟨hm16, hlog1, _, hNM⟩
      exact (one_le_div (by positivity)).mpr
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hNM))
    · filter_upwards [eventually_grid_bounds q] with m ⟨hm16, hlog1, _, hNM⟩
      have hN_pos : (0 : ℝ) < (gridN q m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogN_pos : 0 < Real.log (gridN q m : ℝ) := by positivity
      have hM_le : (gridM q m : ℝ) ≤ (gridN q m : ℝ) * (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) :=
        Nat.floor_le (by positivity)
      have hlogM_le : Real.log (gridM q m : ℝ) ≤
          Real.log (gridN q m : ℝ) + (3 / 4 : ℝ) * Real.log (Real.log (gridN q m : ℝ)) := by
        rw [← Real.log_rpow hlogN_pos, ← Real.log_mul hN_pos.ne' (by positivity)]
        exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) hM_le
      have hll_raw := Real.log_le_rpow_div hlogN_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      have hll_le : Real.log (Real.log (gridN q m : ℝ)) ≤
          2 * (Real.log (gridN q m : ℝ)) ^ (1 / 2 : ℝ) := by linarith
      have hrpow_div : (Real.log (gridN q m : ℝ)) ^ (1 / 2 : ℝ) / Real.log (gridN q m : ℝ) =
          (Real.log (gridN q m : ℝ)) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hlogN_pos, Real.rpow_one]
      calc Real.log (gridM q m : ℝ) / Real.log (gridN q m : ℝ)
          ≤ (Real.log (gridN q m : ℝ) + (3 / 2 : ℝ) * (Real.log (gridN q m : ℝ)) ^ (1 / 2 : ℝ)) /
              Real.log (gridN q m : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hlogN_pos.le
        _ = 1 + (3 / 2 : ℝ) *
              ((Real.log (gridN q m : ℝ)) ^ (1 / 2 : ℝ) / Real.log (gridN q m : ℝ)) := by
            field_simp [hlogN_pos.ne']
        _ = 1 + (3 / 2 : ℝ) * (Real.log (gridN q m : ℝ)) ^ (-1 / 2 : ℝ) := by rw [hrpow_div]
  have herr_zero : Tendsto
      (fun m : ℕ ↦ (truncMean (gridM q m) - Real.log (gridM q m : ℝ) / Real.log 2) /
        (Real.log (gridN q m : ℝ) / Real.log 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_const_nhds (x := 4 * Real.log 2) |>.div_atTop hlogN_top)
    filter_upwards [eventually_grid_bounds q] with m ⟨hm16, hlog1, _, hNM⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (div_pos (by positivity) hlog2)]
    calc |truncMean (gridM q m) - Real.log (gridM q m : ℝ) / Real.log 2| /
            (Real.log (gridN q m : ℝ) / Real.log 2)
        ≤ 4 / (Real.log (gridN q m : ℝ) / Real.log 2) :=
          div_le_div_of_nonneg_right (abs_truncMean_sub_log_div_le (by omega))
            (div_pos (by positivity) hlog2).le
      _ = (4 * Real.log 2) / Real.log (gridN q m : ℝ) := by field_simp [hlog2.ne']
  have hsum := herr_zero.add hlogM_ratio
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_grid_bounds q] with m ⟨_, hlog1, _, _⟩
  have hlogN_ne : Real.log (gridN q m : ℝ) ≠ 0 := by positivity
  field_simp [hlog2.ne', hlogN_ne]; ring

private lemma summable_chebyshev_grid (q n : ℕ) :
    Summable fun m : ℕ ↦ gaussMeasure.real
      {x : ℝ | (1 / ((n : ℝ) + 1)) * (gridN q m : ℝ) * Real.log (gridN q m : ℝ) <
        |truncSum x (gridN q m) (gridM q m) - (gridN q m : ℝ) * truncMean (gridM q m)|} := by
  let c : ℝ := Real.log (gridStep q) / 2
  have hc : 0 < c := half_pos (Real.log_pos (one_lt_gridStep q))
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let E : ℕ → Set ℝ := fun m ↦
    {x : ℝ | ε * (gridN q m : ℝ) * Real.log (gridN q m : ℝ) <
      |truncSum x (gridN q m) (gridM q m) - (gridN q m : ℝ) * truncMean (gridM q m)|}
  have hev_le : ∀ᶠ m : ℕ in atTop, gaussMeasure.real (E m) ≤
      (2 / (ε ^ 2 * c ^ (5 / 4 : ℝ))) * (1 / (m : ℝ) ^ (5 / 4 : ℝ)) +
        (331776 / (ε ^ 2 * c ^ 2)) * (1 / (m : ℝ) ^ 2) := by
    filter_upwards [eventually_grid_bounds q, eventually_ge_atTop 1] with m
      ⟨hm16, hlog1, hm_log, hNM⟩ hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hN_pos : (0 : ℝ) < (gridN q m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (gridN q m : ℝ) := by positivity
    let S : ℝ → ℝ := fun x ↦
      truncSum x (gridN q m) (gridM q m) - (gridN q m : ℝ) * truncMean (gridM q m)
    have hS_sq_int : Integrable (fun x ↦ (S x) ^ 2) gaussMeasure := by
      have hsq_eq : (fun x ↦ (S x) ^ 2) = fun x ↦
          ∑ i ∈ Finset.Icc 1 (gridN q m), ∑ j ∈ Finset.Icc 1 (gridN q m),
            (truncDigit (gridM q m) x i - truncMean (gridM q m)) *
              (truncDigit (gridM q m) x j - truncMean (gridM q m)) := by
        ext x
        have hS_eq : S x = ∑ l ∈ Finset.Icc 1 (gridN q m),
            (truncDigit (gridM q m) x l - truncMean (gridM q m)) := by
          dsimp only [S, truncSum]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
        rw [hS_eq, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      rw [hsq_eq]
      exact integrable_finsetSum (Finset.Icc 1 (gridN q m)) fun i _ ↦
        integrable_finsetSum (Finset.Icc 1 (gridN q m)) fun j _ ↦
          integrable_centered_truncDigit_mul (gridM q m) i j
    let thr : ℝ := (ε * (gridN q m : ℝ) * Real.log (gridN q m : ℝ)) ^ 2
    have hthr : 0 < thr := by positivity
    have hsub : E m ⊆ {x : ℝ | thr ≤ (S x) ^ 2} := fun x hx ↦ by
      rw [mem_ofPred_eq] at hx ⊢
      nlinarith [sq_abs (S x), hx, show 0 ≤ ε * (gridN q m : ℝ) * Real.log (gridN q m : ℝ) by
        positivity]
    have hm_var := (measureReal_mono hsub (h₂ := measure_ne_top gaussMeasure _)).trans
      (((le_div_iff₀' hthr).mpr
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hS_sq_int thr)).trans
        (div_le_div_of_nonneg_right (variance_truncSum_le (gridN q m) (gridM q m)) hthr.le))
    have hM_le : (gridM q m : ℝ) ≤ (gridN q m : ℝ) * (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) :=
      Nat.floor_le (by positivity)
    have hM_le_sq : (gridM q m : ℝ) ≤ (gridN q m : ℝ) ^ 2 := by
      have h1 : (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) ≤ Real.log (gridN q m : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)).trans_eq (Real.rpow_one _)
      have h2 : Real.log (gridN q m : ℝ) ≤ (gridN q m : ℝ) :=
        (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
      exact hM_le.trans (by nlinarith)
    have hmean_le : truncMean (gridM q m) ≤ 8 * Real.log (gridN q m : ℝ) := by
      have hlogM_le : Real.log (gridM q m : ℝ) ≤ 2 * Real.log (gridN q m : ℝ) := by
        calc Real.log (gridM q m : ℝ)
            ≤ Real.log ((gridN q m : ℝ) ^ 2) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) hM_le_sq
          _ = 2 * Real.log (gridN q m : ℝ) := by rw [Real.log_pow]; norm_num
      linarith [truncMean_le (by omega : 1 ≤ gridM q m)]
    have ht1 : ((gridN q m : ℝ) * (2 * (gridM q m : ℝ))) / thr ≤
        (2 / (ε ^ 2 * c ^ (5 / 4 : ℝ))) * (1 / (m : ℝ) ^ (5 / 4 : ℝ)) := by
      have h_rpow : (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) /
          (Real.log (gridN q m : ℝ)) ^ (2 : ℕ) = 1 / (Real.log (gridN q m : ℝ)) ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hlogN_pos,
          show (3 / 4 : ℝ) - (2 : ℕ) = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hlogN_pos.le,
          one_div]
      have hcm := Real.rpow_le_rpow (by positivity) hm_log (by norm_num : (0 : ℝ) ≤ 5 / 4)
      calc ((gridN q m : ℝ) * (2 * (gridM q m : ℝ))) / thr
          ≤ ((gridN q m : ℝ) *
              (2 * ((gridN q m : ℝ) * (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ)))) / thr :=
            div_le_div_of_nonneg_right (by nlinarith) hthr.le
        _ = (2 / ε ^ 2) * ((Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) /
              (Real.log (gridN q m : ℝ)) ^ (2 : ℕ)) := by
            dsimp only [thr]; field_simp [hε.ne', hN_pos.ne', hlogN_pos.ne']
        _ ≤ (2 / ε ^ 2) * (1 / (c * (m : ℝ)) ^ (5 / 4 : ℝ)) := by
            rw [h_rpow]; exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left zero_le_one (by positivity) hcm) (by positivity)
        _ = (2 / (ε ^ 2 * c ^ (5 / 4 : ℝ))) * (1 / (m : ℝ) ^ (5 / 4 : ℝ)) := by
            rw [Real.mul_rpow hc.le hm_pos.le]; ring
    have ht2 : ((gridN q m : ℝ) * (576 * (truncMean (gridM q m)) ^ 2)) / thr ≤
        (331776 / (ε ^ 2 * c ^ 2)) * (1 / (m : ℝ) ^ 2) := by
      have hmean_sq : (truncMean (gridM q m)) ^ 2 ≤ 64 * (Real.log (gridN q m : ℝ)) ^ 2 := by
        nlinarith [truncMean_nonneg (gridM q m)]
      have hN_ge : (c * (m : ℝ)) ^ 2 / 4 ≤ (gridN q m : ℝ) := by
        have hlog_raw := Real.log_le_rpow_div hN_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        have hlog_sqrt : Real.log (gridN q m : ℝ) ≤ 2 * (gridN q m : ℝ) ^ (1 / 2 : ℝ) := by
          linarith
        have hsq_N : ((gridN q m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (gridN q m : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; simp
        have hlog_sq : (Real.log (gridN q m : ℝ)) ^ 2 ≤ 4 * (gridN q m : ℝ) := by
          nlinarith [Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
        have hcm_sq : (c * (m : ℝ)) ^ 2 ≤ (Real.log (gridN q m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hm_log 2
        linarith
      calc ((gridN q m : ℝ) * (576 * (truncMean (gridM q m)) ^ 2)) / thr
          ≤ ((gridN q m : ℝ) * (576 * (64 * (Real.log (gridN q m : ℝ)) ^ 2))) / thr :=
            div_le_div_of_nonneg_right (by nlinarith) hthr.le
        _ = (36864 / ε ^ 2) * (1 / (gridN q m : ℝ)) := by
            dsimp only [thr]; field_simp [hε.ne', hN_pos.ne', hlogN_pos.ne']; ring
        _ ≤ (36864 / ε ^ 2) * (1 / ((c * (m : ℝ)) ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left zero_le_one (by positivity) hN_ge) (by positivity)
        _ ≤ (331776 / (ε ^ 2 * c ^ 2)) * (1 / (m : ℝ) ^ 2) := by
            rw [show (36864 / ε ^ 2) * (1 / ((c * (m : ℝ)) ^ 2 / 4)) =
              (147456 / (ε ^ 2 * c ^ 2)) * (1 / (m : ℝ) ^ 2) by
                field_simp [hε.ne', hc.ne', hm_pos.ne']; ring]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    calc gaussMeasure.real (E m)
        ≤ ((gridN q m : ℝ) * (2 * (gridM q m : ℝ))) / thr +
            ((gridN q m : ℝ) * (576 * (truncMean (gridM q m)) ^ 2)) / thr := by
          refine hm_var.trans_eq ?_; ring
      _ ≤ _ := add_le_add ht1 ht2
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev_le
  rw [← _root_.summable_nat_add_iff m₀]
  exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun k ↦ hm₀ (k + m₀) (by omega))
    ((_root_.summable_nat_add_iff m₀).mpr
      (((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left _).add
        ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2)).mul_left _)))

private lemma ae_tendsto_truncSum_grid_div (q : ℕ) :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun m : ℕ ↦ truncSum x (gridN q m) (gridM q m) / dvNorm (gridN q m))
        atTop (𝓝 1) := by
  have hcheb_ae : ∀ n : ℕ, ∀ᵐ x ∂gaussMeasure, ∀ᶠ m : ℕ in atTop,
      |truncSum x (gridN q m) (gridM q m) - (gridN q m : ℝ) * truncMean (gridM q m)| ≤
        (1 / ((n : ℝ) + 1)) * (gridN q m : ℝ) * Real.log (gridN q m : ℝ) := fun n ↦ by
    filter_upwards [ae_gaussMeasure_eventually_notMem_of_summable
      (summable_chebyshev_grid q n)] with x hx
    exact hx.mono fun m hm ↦ not_lt.mp hm
  filter_upwards [eventually_countable_forall.mpr hcheb_ae] with x hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcent_zero : Tendsto
      (fun m : ℕ ↦ (truncSum x (gridN q m) (gridM q m) - (gridN q m : ℝ) * truncMean (gridM q m)) /
        dvNorm (gridN q m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let n : ℕ := ⌈(2 * Real.log 2) / δ⌉₊
    have hn_lt : (1 / ((n : ℝ) + 1)) * Real.log 2 < δ := by
      have h1 := (div_lt_iff₀ hδ).mp
        ((Nat.le_ceil ((2 * Real.log 2) / δ)).trans_lt (lt_add_one (n : ℝ)))
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((hx n).and (eventually_grid_bounds q))
    refine ⟨m₀, fun m hm ↦ ?_⟩
    obtain ⟨hbd, hm16, hlog1, _, _⟩ := hm₀ m hm
    have hN_pos : (0 : ℝ) < (gridN q m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdv_pos : 0 < dvNorm (gridN q m) := by dsimp only [dvNorm]; positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hdv_pos]
    calc |truncSum x (gridN q m) (gridM q m) - (gridN q m : ℝ) * truncMean (gridM q m)| /
            dvNorm (gridN q m)
        ≤ ((1 / ((n : ℝ) + 1)) * (gridN q m : ℝ) * Real.log (gridN q m : ℝ)) / dvNorm (gridN q m) :=
          div_le_div_of_nonneg_right hbd hdv_pos.le
      _ = (1 / ((n : ℝ) + 1)) * Real.log 2 := by
          have hlogN_ne : Real.log (gridN q m : ℝ) ≠ 0 := by positivity
          dsimp only [dvNorm]; field_simp [hN_pos.ne', hlogN_ne, hlog2.ne']
      _ < δ := hn_lt
  have hsum := hcent_zero.add (tendsto_grid_truncMean_div q)
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_grid_bounds q] with m ⟨hm16, hlog1, _, _⟩
  have hN_ne : (gridN q m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hlogN_ne : Real.log (gridN q m : ℝ) ≠ 0 := by positivity
  dsimp only [dvNorm]; field_simp [hN_ne, hlogN_ne, hlog2.ne']; ring

private lemma dvNorm_pos {K : ℕ} (hK : 2 ≤ K) : 0 < dvNorm K :=
  div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hK)))
    (Real.log_pos one_lt_two)

private lemma dvNorm_mono {K₁ K₂ : ℕ} (h1 : 1 ≤ K₁) (hle : K₁ ≤ K₂) : dvNorm K₁ ≤ dvNorm K₂ :=
  div_le_div_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hle)
      (Real.log_le_log (Nat.cast_pos.mpr h1) (Nat.cast_le.mpr hle))
      (Real.log_nonneg (by exact_mod_cast h1)) (Nat.cast_nonneg K₂))
    (Real.log_pos one_lt_two).le

private lemma eventually_dvNorm_grid_ratio_lt (q : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      dvNorm (gridN q (m + 1)) / dvNorm (gridN q m) < gridStep q + 1 / ((q : ℝ) + 1) := by
  have hN_top : Tendsto (fun m : ℕ ↦ (gridN q m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_gridN_atTop q)
  have hlogN_top : Tendsto (fun m : ℕ ↦ Real.log (gridN q m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hN_top
  have hf1 : Tendsto (fun m : ℕ ↦ 1 + 1 / (gridN q m : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hN_top)
  have hf2 : Tendsto (fun m : ℕ ↦ 1 + Real.log 4 / Real.log (gridN q m : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogN_top)
  have hprod : Tendsto
      (fun m : ℕ ↦ gridStep q * (1 + 1 / (gridN q m : ℝ)) *
        (1 + Real.log 4 / Real.log (gridN q m : ℝ))) atTop (𝓝 (gridStep q)) := by
    simpa only [mul_one] using ((tendsto_const_nhds (x := gridStep q)).mul hf1).mul hf2
  have hlt : gridStep q < gridStep q + 1 / ((q : ℝ) + 1) := by
    linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
  filter_upwards [eventually_grid_bounds q, hprod.eventually (gt_mem_nhds hlt)] with m
    ⟨hm16, hlog1, _, _⟩ hm_lt
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_pos : (0 : ℝ) < (gridN q m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (gridN q m : ℝ) := by positivity
  have h1 : (gridN q (m + 1) : ℝ) / (gridN q m : ℝ) ≤ gridStep q * (1 + 1 / (gridN q m : ℝ)) := by
    calc (gridN q (m + 1) : ℝ) / (gridN q m : ℝ)
        ≤ (gridStep q * ((gridN q m : ℝ) + 1)) / (gridN q m : ℝ) :=
          div_le_div_of_nonneg_right (gridN_succ_le_mul_add_one q m) hN_pos.le
      _ = gridStep q * (1 + 1 / (gridN q m : ℝ)) := by field_simp [hN_pos.ne']
  have h2 : Real.log (gridN q (m + 1) : ℝ) / Real.log (gridN q m : ℝ) ≤
      1 + Real.log 4 / Real.log (gridN q m : ℝ) := by
    have hlog_le : Real.log (gridN q (m + 1) : ℝ) ≤ Real.log 4 + Real.log (gridN q m : ℝ) := by
      rw [← Real.log_mul (by norm_num) hN_pos.ne']
      exact Real.log_le_log (Nat.cast_pos.mpr (one_le_gridN q (m + 1))) (gridN_succ_le_four_mul q m)
    calc Real.log (gridN q (m + 1) : ℝ) / Real.log (gridN q m : ℝ)
        ≤ (Real.log 4 + Real.log (gridN q m : ℝ)) / Real.log (gridN q m : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hlogN_pos.le
      _ = 1 + Real.log 4 / Real.log (gridN q m : ℝ) := by field_simp [hlogN_pos.ne']; ring
  have hdiv_eq : dvNorm (gridN q (m + 1)) / dvNorm (gridN q m) =
      ((gridN q (m + 1) : ℝ) / (gridN q m : ℝ)) *
        (Real.log (gridN q (m + 1) : ℝ) / Real.log (gridN q m : ℝ)) := by
    dsimp only [dvNorm]; field_simp [hN_pos.ne', hlogN_pos.ne', hlog2.ne']
  rw [hdiv_eq]
  have hlog1_nn : 0 ≤ Real.log (gridN q (m + 1) : ℝ) / Real.log (gridN q m : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_gridN q (m + 1))) hlogN_pos.le
  exact (mul_le_mul h1 h2 hlog1_nn
    (mul_nonneg (zero_lt_one.trans (one_lt_gridStep q)).le (by positivity))).trans_lt
    (by simpa only [mul_assoc] using hm_lt)

private lemma tendsto_gridM_div_dvNorm (q : ℕ) :
    Tendsto (fun m : ℕ ↦ (gridM q m : ℝ) / dvNorm (gridN q m)) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN_top : Tendsto (fun m : ℕ ↦ Real.log (gridN q m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_gridN_atTop q))
  have hr : Tendsto (fun m : ℕ ↦ Real.log 2 * (Real.log (gridN q m : ℝ)) ^ (-1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (Real.log (gridN q m : ℝ)) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlogN_top).congr fun _ ↦ by
        dsimp only [Function.comp_def]; rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num]
    simpa only [mul_zero] using h0.const_mul (Real.log 2)
  refine squeeze_zero' ?_ ?_ hr
  · filter_upwards [eventually_grid_bounds q] with m ⟨hm16, _, _, _⟩
    exact div_nonneg (Nat.cast_nonneg _) (dvNorm_pos (by omega)).le
  · filter_upwards [eventually_grid_bounds q] with m ⟨hm16, hlog1, _, _⟩
    have hN_pos : (0 : ℝ) < (gridN q m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogN_pos : 0 < Real.log (gridN q m : ℝ) := by positivity
    have hdv_pos : 0 < dvNorm (gridN q m) := dvNorm_pos (by omega)
    have hrpow_div : (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) / Real.log (gridN q m : ℝ) =
        (Real.log (gridN q m : ℝ)) ^ (-1 / 4 : ℝ) := by
      rw [show (-1 / 4 : ℝ) = (3 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hlogN_pos, Real.rpow_one]
    calc (gridM q m : ℝ) / dvNorm (gridN q m)
        ≤ ((gridN q m : ℝ) * (Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ)) / dvNorm (gridN q m) :=
          div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hdv_pos.le
      _ = Real.log 2 * ((Real.log (gridN q m : ℝ)) ^ (3 / 4 : ℝ) / Real.log (gridN q m : ℝ)) := by
          dsimp only [dvNorm]; field_simp [hN_pos.ne', hlogN_pos.ne', hlog2.ne']
      _ = Real.log 2 * (Real.log (gridN q m : ℝ)) ^ (-1 / 4 : ℝ) := by rw [hrpow_div]

/-- **Diamond–Vaaler strong law under `gaussMeasure`**: for `gaussMeasure`-almost every `x : ℝ`,
`trimmedPartQuotSum x K / (K * Real.log K / Real.log 2) → 1` as `K → ∞`. -/
theorem ae_gaussMeasure_tendsto_trimmedPartQuotSum_div :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto
        (fun K : ℕ ↦
          (trimmedPartQuotSum x K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
        atTop (𝓝 1) := by
  have hxIco : ∀ᵐ x ∂gaussMeasure, x ∈ Ico (0 : ℝ) 1 := by
    rw [ae_iff]; exact gaussMeasure_compl_Ico
  filter_upwards [hxIco, eventually_countable_forall.mpr ae_eventually_atMostOne_gt_gridM,
    eventually_countable_forall.mpr ae_tendsto_truncSum_grid_div] with x hx h_one h_lim
  change Tendsto (fun K : ℕ ↦ (trimmedPartQuotSum x K : ℝ) / dvNorm K) atTop (𝓝 1)
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let ε : ℝ := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  let q : ℕ := ⌈8 / ε⌉₊
  have hη_lt : 1 / ((q : ℝ) + 1) < ε / 8 := by
    have h1 := (div_lt_iff₀ hε).mp ((Nat.le_ceil (8 / ε)).trans_lt (lt_add_one (q : ℝ)))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let ρ : ℝ := gridStep q + 1 / ((q : ℝ) + 1)
  have hρ_pos : 1 < ρ := by
    dsimp only [ρ, gridStep]; linarith [show (0 : ℝ) < 1 / ((q : ℝ) + 1) by positivity]
  have hρ_le_3 : ρ ≤ 3 := by
    dsimp only [ρ]; linarith [gridStep_le_two q, show 1 / ((q : ℝ) + 1) ≤ 1 from
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) q])]
  have hU_target : (1 + ε / 8) * ρ < 1 + ε := by
    have hρ_lt : ρ < 1 + ε / 4 := by dsimp only [ρ, gridStep]; linarith
    have hε1 : ε ≤ 1 := min_le_right _ _
    nlinarith
  have hL_target : 1 - ε < (1 - ε / 8) * ρ⁻¹ - ε / 8 := by
    have hρ_lt : ρ < 1 + ε / 4 := by dsimp only [ρ, gridStep]; linarith
    have hinv_ge : 1 - ε / 4 ≤ ρ⁻¹ := by
      rw [← one_div, le_div_iff₀ (zero_lt_one.trans hρ_pos)]
      have hmul : (1 - ε / 4) * (1 + ε / 4) ≤ 1 := by nlinarith [sq_nonneg (ε / 4)]
      have hnn : 0 ≤ 1 - ε / 4 := by linarith [min_le_right ε₀ 1]
      exact (mul_le_mul_of_nonneg_left hρ_lt.le hnn).trans hmul
    nlinarith [min_le_right ε₀ 1]
  have h_lim_next : Tendsto
      (fun m : ℕ ↦ truncSum x (gridN q (m + 1)) (gridM q (m + 1)) / dvNorm (gridN q (m + 1)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def] using (h_lim q).comp (tendsto_add_atTop_nat 1)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp <|
    (h_one q).and <| (eventually_grid_bounds q).and <| (eventually_dvNorm_grid_ratio_lt q).and <|
      (h_lim_next.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε / 8))).and <|
      ((h_lim q).eventually (lt_mem_nhds (by linarith : 1 - ε / 8 < (1 : ℝ)))).and <|
      ((tendsto_gridM_div_dvNorm q).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 8)))
  refine ⟨max 2 (gridN q m₀), fun K hK ↦ ?_⟩
  classical
  have hEx : ∃ M : ℕ, K < gridN q M := ((tendsto_gridN_atTop q).eventually_gt_atTop K).exists
  let m₁ : ℕ := Nat.find hEx
  have hm₁_gt : K < gridN q m₁ := Nat.find_spec hEx
  have hm₁_ne : m₁ ≠ 0 := fun h0 ↦ by
    have hg0 : gridN q 0 = 1 := by simp [gridN]
    have hK2 : 2 ≤ K := (le_max_left 2 _).trans hK
    rw [h0, hg0] at hm₁_gt; omega
  let m : ℕ := m₁ - 1
  have hNm_le : gridN q m ≤ K := not_lt.mp (Nat.find_min hEx (by omega : m < m₁))
  have hK_lt : K < gridN q (m + 1) := (show m + 1 = m₁ by omega).symm ▸ hm₁_gt
  have hm_ge : m₀ ≤ m := by
    by_contra hlt
    have := monotone_gridN q (by omega : m + 1 ≤ m₀)
    have := (le_max_right 2 (gridN q m₀)).trans hK
    omega
  obtain ⟨hone_m, ⟨hm16, _, _, _⟩, hrat_lt, hW1_lt, hW0_gt, hM_lt⟩ := hm₀ m hm_ge
  obtain ⟨hsw_lo, hsw_hi⟩ := truncSum_sub_le_trimmedPartQuotSum_and_le hx (one_le_gridN q m)
    hNm_le hK_lt.le (monotone_gridM q (Nat.le_succ m)) hone_m
  have hdv_Nm_pos : 0 < dvNorm (gridN q m) := dvNorm_pos (by omega)
  have hdv_K_pos : 0 < dvNorm K := dvNorm_pos (by omega)
  have hdv_Nm1_pos : 0 < dvNorm (gridN q (m + 1)) := dvNorm_pos (by omega)
  have hdv_Nm_le : dvNorm (gridN q m) ≤ dvNorm K := dvNorm_mono (by omega) hNm_le
  have hdv_K_le : dvNorm K ≤ dvNorm (gridN q (m + 1)) := dvNorm_mono (by omega) hK_lt.le
  have hhi : (trimmedPartQuotSum x K : ℝ) / dvNorm K < 1 + ε := by
    calc (trimmedPartQuotSum x K : ℝ) / dvNorm K
        ≤ truncSum x (gridN q (m + 1)) (gridM q (m + 1)) / dvNorm (gridN q m) :=
          (div_le_div_of_nonneg_right hsw_hi hdv_K_pos.le).trans
            (div_le_div_of_nonneg_left (truncSum_nonneg _ _ _) hdv_Nm_pos hdv_Nm_le)
      _ = (truncSum x (gridN q (m + 1)) (gridM q (m + 1)) / dvNorm (gridN q (m + 1))) *
            (dvNorm (gridN q (m + 1)) / dvNorm (gridN q m)) := by
          field_simp [hdv_Nm1_pos.ne', hdv_Nm_pos.ne']
      _ ≤ (1 + ε / 8) * ρ :=
          mul_le_mul hW1_lt.le hrat_lt.le (by positivity) (by linarith)
      _ < 1 + ε := hU_target
  have hlo : 1 - ε < (trimmedPartQuotSum x K : ℝ) / dvNorm K := by
    have hinv_rat : ρ⁻¹ ≤ dvNorm (gridN q m) / dvNorm (gridN q (m + 1)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (zero_lt_one.trans hρ_pos) hdv_Nm1_pos]
      have h := (div_lt_iff₀ hdv_Nm_pos).mp hrat_lt
      linarith
    have h1 : (1 - ε / 8) * ρ⁻¹ ≤ truncSum x (gridN q m) (gridM q m) / dvNorm K := by
      calc (1 - ε / 8) * ρ⁻¹
          ≤ (truncSum x (gridN q m) (gridM q m) / dvNorm (gridN q m)) *
              (dvNorm (gridN q m) / dvNorm (gridN q (m + 1))) :=
            mul_le_mul hW0_gt.le hinv_rat (by positivity)
              (div_nonneg (truncSum_nonneg _ _ _) hdv_Nm_pos.le)
        _ = truncSum x (gridN q m) (gridM q m) / dvNorm (gridN q (m + 1)) := by
            field_simp [hdv_Nm_pos.ne', hdv_Nm1_pos.ne']
        _ ≤ truncSum x (gridN q m) (gridM q m) / dvNorm K :=
            div_le_div_of_nonneg_left (truncSum_nonneg _ _ _) hdv_K_pos hdv_K_le
    have h2 : (gridM q m : ℝ) / dvNorm K ≤ ε / 8 :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdv_Nm_pos hdv_Nm_le).trans hM_lt.le
    calc 1 - ε < (1 - ε / 8) * ρ⁻¹ - ε / 8 := hL_target
      _ ≤ truncSum x (gridN q m) (gridM q m) / dvNorm K - (gridM q m : ℝ) / dvNorm K :=
          sub_le_sub h1 h2
      _ = (truncSum x (gridN q m) (gridM q m) - (gridM q m : ℝ)) / dvNorm K := (sub_div _ _ _).symm
      _ ≤ (trimmedPartQuotSum x K : ℝ) / dvNorm K := div_le_div_of_nonneg_right hsw_lo hdv_K_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Diamond–Vaaler strong law on `[0, 1)`**: for Lebesgue-almost every `x ∈ [0, 1)`,
`trimmedPartQuotSum x K / (K * Real.log K / Real.log 2) → 1` as `K → ∞`. -/
theorem ae_restrict_Ico_tendsto_trimmedPartQuotSum_div :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto
        (fun K : ℕ ↦
          (trimmedPartQuotSum x K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
        atTop (𝓝 1) :=
  ((Measure.restrict_mono Ico_subset_Icc_self le_rfl).absolutelyContinuous.trans
    volume_restrict_Icc_absolutelyContinuous_gaussMeasure).ae_le
    ae_gaussMeasure_tendsto_trimmedPartQuotSum_div

/-- **Diamond–Vaaler strong law on `ℝ`**: for Lebesgue-almost every `x : ℝ`,
`trimmedPartQuotSum x K / (K * Real.log K / Real.log 2) → 1` as `K → ∞`. -/
theorem ae_volume_tendsto_trimmedPartQuotSum_div :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun K : ℕ ↦
          (trimmedPartQuotSum x K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
        atTop (𝓝 1) := by
  let P : ℝ → Prop := fun x ↦
    Tendsto (fun K : ℕ ↦ (trimmedPartQuotSum x K : ℝ) / ((K : ℝ) * Real.log K / Real.log 2))
      atTop (𝓝 1)
  have hfract : ∀ x : ℝ, P (Int.fract x) ↔ P x := fun x ↦ by
    dsimp only [P]; simp only [trimmedPartQuotSum_fract]
  have hIco : volume {x ∈ Ico (0 : ℝ) 1 | ¬ P x} = 0 := by
    have hae := ae_restrict_Ico_tendsto_trimmedPartQuotSum_div
    rw [ae_restrict_iff' measurableSet_Ico, ae_iff] at hae
    refine measure_mono_null (fun x ⟨hx, hnP⟩ ↦ ?_) hae
    rw [mem_ofPred_eq]; exact fun h ↦ hnP (h hx)
  rw [ae_iff]
  have hcov : {x : ℝ | ¬ P x} ⊆
      ⋃ m : ℤ, (fun x : ℝ ↦ x + (-(m : ℝ))) ⁻¹' {y ∈ Ico (0 : ℝ) 1 | ¬ P y} := fun x hnP ↦ by
    refine mem_iUnion.mpr ⟨⌊x⌋, mem_preimage.mpr ?_⟩
    rw [show x + (-(⌊x⌋ : ℝ)) = Int.fract x by rw [← sub_eq_add_neg]; rfl]
    exact ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, mt (hfract x).mp hnP⟩
  refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
  rw [measure_preimage_add_right, hIco]

end GeometricGridAndMainLaw

/-! ### 4. Sharpness of Trimming: Divergence of Untrimmed Partial-Quotient Sums -/

section UntrimmedSharpness

private lemma not_summable_inv_mul_log_add_two {C : ℝ} (hC : 0 < C) :
    ¬ Summable fun k : ℕ ↦ 1 / (C * (k : ℝ) * Real.log ((k : ℝ) + 2)) := by
  intro hs
  have hs1 : Summable fun j : ℕ ↦ 1 / (((j + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2)) := by
    refine (((_root_.summable_nat_add_iff 1).mpr hs).mul_left C).congr fun j ↦ ?_
    have hC0 : C ≠ 0 := hC.ne'; field_simp [hC0]
  let L : ℕ → ℝ := fun m ↦ Real.log (((m + 1 : ℕ) : ℝ) + 2)
  have hL_pos : ∀ m : ℕ, 0 < L m := fun m ↦
    Real.log_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  have hstep : ∀ j : ℕ, Real.log (L (j + 1)) - Real.log (L j) ≤
      1 / (((j + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2)) := fun j ↦ by
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 2 := by positivity
    have hj3 : (0 : ℝ) < (((j + 1 + 1 : ℕ) : ℝ) + 2) := by positivity
    have hdiff_L : L (j + 1) - L j ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
      dsimp only [L]; rw [← Real.log_div hj3.ne' hj2.ne']
      calc Real.log ((((j + 1 + 1 : ℕ) : ℝ) + 2) / (((j + 1 : ℕ) : ℝ) + 2))
          ≤ (((j + 1 + 1 : ℕ) : ℝ) + 2) / (((j + 1 : ℕ) : ℝ) + 2) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hj3 hj2)
        _ = 1 / (((j + 1 : ℕ) : ℝ) + 2) := by push_cast; field_simp [hj2.ne']; ring
        _ ≤ 1 / ((j + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left zero_le_one hj1 (by linarith)
    rw [← Real.log_div (hL_pos (j + 1)).ne' (hL_pos j).ne']
    calc Real.log (L (j + 1) / L j)
        ≤ L (j + 1) / L j - 1 := Real.log_le_sub_one_of_pos (div_pos (hL_pos (j + 1)) (hL_pos j))
      _ = (L (j + 1) - L j) / L j := by field_simp [(hL_pos j).ne']
      _ ≤ (1 / ((j + 1 : ℕ) : ℝ)) / L j := div_le_div_of_nonneg_right hdiff_L (hL_pos j).le
      _ = 1 / (((j + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2)) := by
          dsimp only [L]; rw [div_div]
  have htend_top : Tendsto (fun N : ℕ ↦
      ∑ j ∈ Finset.range N, 1 / (((j + 1 : ℕ) : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) + 2)))
      atTop atTop := by
    refine tendsto_atTop_mono (f := fun N : ℕ ↦ Real.log (L N) - Real.log (L 0)) (fun N ↦ ?_) ?_
    · rw [← Finset.sum_range_sub (fun m ↦ Real.log (L m)) N]
      exact Finset.sum_le_sum fun j _ ↦ hstep j
    · have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) + 2) atTop atTop :=
        tendsto_atTop_mono (f := fun N : ℕ ↦ (N : ℝ)) (fun N ↦ by push_cast; linarith)
          tendsto_natCast_atTop_atTop
      exact (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1)).atTop_add
        tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop htend_top _ hs1.hasSum.tendsto_sum_nat

/-- **Divergence of untrimmed continued-fraction partial-quotient sums**: for Lebesgue-almost every
`x ∈ [0, 1)` and every real constant `C`, `C * K * Real.log K ≤ ∑ l ∈ Finset.Icc 1 K, a_l(x)` holds
for infinitely many `K`. -/
theorem ae_restrict_Ico_frequently_sum_cfPartQuotNat_ge :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      ∀ C : ℝ, ∃ᶠ K : ℕ in atTop,
        C * (K : ℝ) * Real.log K ≤ ∑ l ∈ Finset.Icc 1 K, (Dynamics.cfPartQuotNat x l : ℝ) := by
  have hnat : ∀ m : ℕ, ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      ∃ᶠ K : ℕ in atTop,
        ((m + 1 : ℕ) : ℝ) * (K : ℝ) * Real.log K ≤
          ∑ l ∈ Finset.Icc 1 K, (Dynamics.cfPartQuotNat x l : ℝ) := fun m ↦ by
    let C : ℝ := ((m + 1 : ℕ) : ℝ)
    have hC : 0 < C := by positivity
    let φ : ℕ → ℝ := fun k ↦ C * (k : ℝ) * Real.log ((k : ℝ) + 2)
    have hφ_pos : ∀ k, 1 ≤ k → 0 < φ k := fun k hk ↦
      mul_pos (mul_pos hC (Nat.cast_pos.mpr hk))
        (Real.log_pos (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]))
    filter_upwards [ae_restrict_mem measurableSet_Ico,
      ae_frequently_cfDigit_ge_of_not_summable hφ_pos
        (not_summable_inv_mul_log_add_two hC)] with x hxIco ⟨_, hfreq⟩
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hKφ, hK1⟩ ↦ ?_
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    calc C * (K : ℝ) * Real.log K
        ≤ C * (K : ℝ) * Real.log ((K : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hKpos (by linarith))
            (mul_nonneg hC.le hKpos.le)
      _ ≤ (cfDigit x K : ℝ) := hKφ
      _ = (Dynamics.cfPartQuotNat x K : ℝ) := by rw [cfPartQuotNat_eq_cfDigit_of_mem_Ico hxIco hK1]
      _ ≤ ∑ l ∈ Finset.Icc 1 K, (Dynamics.cfPartQuotNat x l : ℝ) :=
          Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
  filter_upwards [eventually_countable_forall.mpr hnat] with x hx C
  let m : ℕ := ⌈max C 0⌉₊
  refine ((hx m).and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hKm, hK1⟩ ↦ ?_
  have hCm : C ≤ ((m + 1 : ℕ) : ℝ) := by
    have h1 : C ≤ (m : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
    push_cast; linarith
  have hKL_nn : 0 ≤ (K : ℝ) * Real.log K :=
    mul_nonneg (Nat.cast_nonneg K) (Real.log_nonneg (by exact_mod_cast hK1))
  calc C * (K : ℝ) * Real.log K = C * ((K : ℝ) * Real.log K) := by ring
    _ ≤ ((m + 1 : ℕ) : ℝ) * ((K : ℝ) * Real.log K) := mul_le_mul_of_nonneg_right hCm hKL_nn
    _ ≤ ∑ l ∈ Finset.Icc 1 K, (Dynamics.cfPartQuotNat x l : ℝ) := by linarith

/-- **Necessity of trimming the maximum partial quotient**: for Lebesgue-almost every `x ∈ [0, 1)`,
the untrimmed sum `(∑ l ∈ Finset.Icc 1 K, a_l(x)) / (K * Real.log K / Real.log 2)` fails to
converge to `1` as `K → ∞`. -/
theorem ae_restrict_Ico_not_tendsto_sum_cfPartQuotNat_div :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      ¬ Tendsto
        (fun K : ℕ ↦
          (∑ l ∈ Finset.Icc 1 K, (Dynamics.cfPartQuotNat x l : ℝ)) /
            ((K : ℝ) * Real.log K / Real.log 2))
        atTop (𝓝 1) := by
  filter_upwards [ae_restrict_Ico_frequently_sum_cfPartQuotNat_ge] with x hx ht
  obtain ⟨K, hge, hlt, hK2⟩ := ((hx (3 / Real.log 2)).and_eventually
    ((ht.eventually (gt_mem_nhds one_lt_two)).and (eventually_ge_atTop 2))).exists
  have hden : 0 < (K : ℝ) * Real.log K / Real.log 2 :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hK2)))
      (Real.log_pos one_lt_two)
  rw [div_lt_iff₀ hden] at hlt
  have hge' : 3 * ((K : ℝ) * Real.log K / Real.log 2) ≤
      ∑ l ∈ Finset.Icc 1 K, (Dynamics.cfPartQuotNat x l : ℝ) := by
    simpa only [show 3 * ((K : ℝ) * Real.log K / Real.log 2) =
      (3 / Real.log 2) * (K : ℝ) * Real.log K by ring] using hge
  linarith

end UntrimmedSharpness

end GenContFract
