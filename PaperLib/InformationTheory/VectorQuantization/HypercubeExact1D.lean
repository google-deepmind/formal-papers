module

public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Exact One-Dimensional Quantization Formula and Uniqueness on `[0, 1]`

Computes the exact $L^r$-optimal quantization distortion and unique optimal $n$-quantizer
for the uniform distribution on $[0, 1]$, and proves the exact value of the 1D hypercube
quantization constant $Q_r([0, 1], |\cdot|) = \frac{1}{2^r (r + 1)}$.

## Main declarations

- `InformationTheory.stdQuantizer1D`, `InformationTheory.stdQuantizerFin1`,
  `InformationTheory.nonempty_stdQuantizer1D`, `InformationTheory.card_stdQuantizer1D`.
- `InformationTheory.integral_dist_stdQuantizer1D_rpow`,
  `InformationTheory.le_integral_dist_rpow_of_card_le`,
  `InformationTheory.eq_stdQuantizer1D_of_integral_eq`.
- `InformationTheory.hypercubeConstant_one_abs`.

## References

- P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization
  dimension*, IEEE Trans. Inform. Theory **28** (1982), 139–149.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Section 6.2.
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

noncomputable section

namespace InformationTheory

section OneDimExact

/-- The midpoint `n`-quantizer on `[0, 1] ⊂ ℝ`: `{(2k + 1) / (2n) | 0 ≤ k < n}`. -/
def stdQuantizer1D (n : ℕ) : Finset ℝ :=
  Finset.image (fun k : Fin n ↦ ((2 * (k : ℝ) + 1) / (2 * (n : ℝ)))) Finset.univ

/-- Definitional expansion of `InformationTheory.stdQuantizer1D`. -/
theorem stdQuantizer1D_def (n : ℕ) :
    stdQuantizer1D n =
      Finset.image (fun k : Fin n ↦ ((2 * (k : ℝ) + 1) / (2 * (n : ℝ)))) Finset.univ := rfl

/-- `stdQuantizer1D n` is nonempty when `1 ≤ n`. -/
theorem nonempty_stdQuantizer1D {n : ℕ} (hn : 1 ≤ n) : (stdQuantizer1D n).Nonempty :=
  ⟨((2 * ((⟨0, hn⟩ : Fin n) : ℝ) + 1) / (2 * (n : ℝ))),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- `stdQuantizer1D n` has cardinality `n` for `1 ≤ n`. -/
theorem card_stdQuantizer1D {n : ℕ} (hn : 1 ≤ n) : (stdQuantizer1D n).card = n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stdQuantizer1D_def, Finset.card_image_of_injective]
  · simp
  · intro j k hjk
    have hmul := congrArg (fun x ↦ x * (2 * (n : ℝ))) hjk
    simp only [div_mul_cancel₀ _ (by positivity : (2 * (n : ℝ)) ≠ 0)] at hmul
    ext
    have hcast : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by linarith
    exact Nat.cast_injective hcast

/-- Every point of `stdQuantizer1D n` belongs to `(0, 1) ⊆ [0, 1]`. -/
theorem stdQuantizer1D_subset_Ioo {n : ℕ} (hn : 1 ≤ n) :
    (stdQuantizer1D n : Set ℝ) ⊆ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    linarith

/-- Embedded midpoint `n`-quantizer `stdQuantizerFin1 n ⊂ EuclideanSpace ℝ (Fin 1)`. -/
def stdQuantizerFin1 (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 1)) :=
  (stdQuantizer1D n).image fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

/-- Definitional expansion of `InformationTheory.stdQuantizerFin1`. -/
theorem stdQuantizerFin1_def (n : ℕ) :
    stdQuantizerFin1 n =
      (stdQuantizer1D n).image fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

/-- `stdQuantizerFin1 n` has cardinality `n` for `1 ≤ n`. -/
theorem card_stdQuantizerFin1 {n : ℕ} (hn : 1 ≤ n) : (stdQuantizerFin1 n).card = n := by
  rw [stdQuantizerFin1_def, Finset.card_image_of_injective _ (fun x y h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    exact this)]
  exact card_stdQuantizer1D hn

/-- `stdQuantizerFin1 n` is nonempty when `1 ≤ n`. -/
theorem nonempty_stdQuantizerFin1 {n : ℕ} (hn : 1 ≤ n) : (stdQuantizerFin1 n).Nonempty :=
  (nonempty_stdQuantizer1D hn).image _

/-- Auxiliary lemma: `ξ ↦ Γ.inf' hΓ (fun a ↦ |ξ - a|)` is continuous and nonnegative. -/
private lemma continuous_inf'_abs (Γ : Finset ℝ) (hΓ : Γ.Nonempty) :
    Continuous fun ξ : ℝ ↦ Γ.inf' hΓ fun a ↦ |ξ - a| := by
  classical
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a => exact (continuous_id.sub continuous_const).abs
  | cons a s ha hs ih =>
    simp_rw [Finset.inf'_cons hs]
    exact ((continuous_id.sub continuous_const).abs).min ih

private lemma inf'_abs_nonneg (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (ξ : ℝ) :
    0 ≤ Γ.inf' hΓ fun a ↦ |ξ - a| := by
  obtain ⟨a, _, hmin⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ |ξ - a|
  rw [hmin]
  exact abs_nonneg _

/-- Exact integral of `(1 - 2nt) t^(r-1)` on `(0, 1/(2n))`. -/
private lemma lintegral_tail_linear_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r *
        ∫⁻ t in Set.Ioo (0 : ℝ) (1 / (2 * (n : ℝ))),
          ENNReal.ofReal (1 - 2 * (n : ℝ) * t) * ENNReal.ofReal (t ^ (r - 1)) =
      ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let t0 : ℝ := 1 / (2 * (n : ℝ))
  have ht0_pos : 0 < t0 := by positivity
  have hI : IntegrableOn (fun t : ℝ ↦ (1 - 2 * (n : ℝ) * t) * t ^ (r - 1))
      (Set.Ioc (0 : ℝ) t0) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht0_pos.le]
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 1)) volume 0 t0 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume 0 t0 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsub : IntervalIntegrable
        (fun t : ℝ ↦ t ^ (r - 1) - (2 * (n : ℝ)) * t ^ r) volume 0 t0 :=
      h1.sub (h2.const_mul _)
    refine hsub.congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le ht0_pos.le] at ht
    calc
      t ^ (r - 1) - (2 * (n : ℝ)) * t ^ r
        = t ^ (r - 1) - (2 * (n : ℝ)) * (t * t ^ (r - 1)) := by
            congr 2
            rw [← Real.rpow_one_add' ht.1.le (by linarith : (1 : ℝ) + (r - 1) ≠ 0), add_sub_cancel]
      _ = (1 - 2 * (n : ℝ) * t) * t ^ (r - 1) := by ring
  have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) t0, 0 ≤ (1 - 2 * (n : ℝ) * t) * t ^ (r - 1) := by
    intro t ht
    have hle : 2 * (n : ℝ) * t ≤ 1 := by
      have := ht.2
      dsimp [t0] at this
      rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
      exact this
    exact mul_nonneg (by linarith) (Real.rpow_nonneg ht.1.le _)
  have hcongr_mul : ∫⁻ t in Set.Ioo (0 : ℝ) t0,
      ENNReal.ofReal (1 - 2 * (n : ℝ) * t) * ENNReal.ofReal (t ^ (r - 1)) =
      ∫⁻ t in Set.Ioc (0 : ℝ) t0,
        ENNReal.ofReal ((1 - 2 * (n : ℝ) * t) * t ^ (r - 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hle : 2 * (n : ℝ) * t ≤ 1 := by
      have := ht.2
      dsimp [t0] at this
      rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
      exact this
    rw [ENNReal.ofReal_mul (by linarith)]
  rw [hcongr_mul, ← ofReal_integral_eq_lintegral_ofReal hI
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn),
    ← intervalIntegral.integral_of_le ht0_pos.le,
    ← ENNReal.ofReal_mul hr.le]
  congr 1
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 1)) volume 0 t0 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (2 * (n : ℝ)) * t ^ r) volume 0 t0 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hint_sub : ∫ t in (0 : ℝ)..t0, (1 - 2 * (n : ℝ) * t) * t ^ (r - 1) =
      ∫ t in (0 : ℝ)..t0, (t ^ (r - 1) - (2 * (n : ℝ)) * t ^ r) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht0_pos.le] at ht
    calc
      (1 - 2 * (n : ℝ) * t) * t ^ (r - 1)
        = t ^ (r - 1) - 2 * (n : ℝ) * (t * t ^ (r - 1)) := by ring
      _ = t ^ (r - 1) - (2 * (n : ℝ)) * t ^ r := by
            congr 2
            rw [← Real.rpow_one_add' ht.1 (by linarith : (1 : ℝ) + (r - 1) ≠ 0), add_sub_cancel]
  rw [hint_sub, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
  simp only [Real.zero_rpow hr.ne', Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero,
    sub_add_cancel]
  have ht0_r1 : t0 ^ (r + 1) = t0 ^ r * t0 := by rw [Real.rpow_add ht0_pos, Real.rpow_one]
  have ht0_mul : 2 * (n : ℝ) * t0 = 1 := by dsimp [t0]; field_simp [hn_pos.ne']
  rw [ht0_r1]
  calc
    r * (t0 ^ r / r - 2 * (n : ℝ) * (t0 ^ r * t0 / (r + 1)))
      = t0 ^ r - (2 * (n : ℝ) * t0) * r * t0 ^ r / (r + 1) := by
          field_simp [hr.ne', (by linarith : r + 1 ≠ 0)]
    _ = t0 ^ r - 1 * r * t0 ^ r / (r + 1) := by rw [ht0_mul]
    _ = t0 ^ r / (r + 1) := by field_simp [(by linarith : r + 1 ≠ 0)]; ring
    _ = 1 / ((2 * (n : ℝ)) ^ r * (r + 1)) := by
          dsimp [t0]
          rw [one_div, Real.inv_rpow (by positivity), one_div, div_eq_mul_inv, mul_inv]

/-- Tail measure lower bound for any `n`-point quantizer `Γ ⊂ ℝ` on `[0, 1]`. -/
private lemma tail_measure_unitInterval_ge {n : ℕ} (Γ : Finset ℝ) (hΓ : Γ.Nonempty)
    (hcard : Γ.card ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (1 - 2 * (n : ℝ) * t) ≤
      (volume.restrict (Set.Icc (0 : ℝ) 1)) {ξ : ℝ | t ≤ Γ.inf' hΓ fun a ↦ |ξ - a|} := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let f : ℝ → ℝ := fun ξ ↦ Γ.inf' hΓ fun a ↦ |ξ - a|
  have hsub : {ξ : ℝ | f ξ < t} ⊆ ⋃ a ∈ Γ, Set.Icc (a - t) (a + t) := by
    intro ξ hξ
    obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ |ξ - a|
    simp only [f, Set.mem_ofPred_eq, ha_eq] at hξ
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.mp hξ
    exact ⟨by linarith, by linarith⟩
  have hmeas_lt : μ {ξ : ℝ | f ξ < t} ≤ ENNReal.ofReal (2 * (n : ℝ) * t) :=
    calc
      μ {ξ | f ξ < t} ≤ μ (⋃ a ∈ Γ, Set.Icc (a - t) (a + t)) := measure_mono hsub
      _ ≤ ∑ a ∈ Γ, μ (Set.Icc (a - t) (a + t)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ a ∈ Γ, volume (Set.Icc (a - t) (a + t)) :=
          Finset.sum_le_sum fun a _ ↦ Measure.restrict_le_self _
      _ = ∑ _a ∈ Γ, ENNReal.ofReal (2 * t) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Real.volume_Icc, show (a + t) - (a - t) = 2 * t by ring]
      _ = (Γ.card : ℝ≥0∞) * ENNReal.ofReal (2 * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (2 * t) :=
          mul_le_mul_left (Nat.cast_le.mpr hcard) _
      _ = ENNReal.ofReal (2 * (n : ℝ) * t) := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; ring
  have hmeas : MeasurableSet {ξ : ℝ | t ≤ f ξ} :=
    measurableSet_le measurable_const (continuous_inf'_abs Γ hΓ).measurable
  have hcompl : {ξ : ℝ | t ≤ f ξ}ᶜ = {ξ : ℝ | f ξ < t} := by ext ξ; simp
  have hsum : μ {ξ | t ≤ f ξ} + μ {ξ | f ξ < t} = 1 := by
    rw [← hcompl, measure_add_measure_compl hmeas, hprob.measure_univ]
  have hsub_le : 1 - ENNReal.ofReal (2 * (n : ℝ) * t) ≤ μ {ξ | t ≤ f ξ} := by
    calc
      1 - ENNReal.ofReal (2 * (n : ℝ) * t)
        = (μ {ξ | t ≤ f ξ} + μ {ξ | f ξ < t}) -
            ENNReal.ofReal (2 * (n : ℝ) * t) := by rw [hsum]
      _ ≤ (μ {ξ | t ≤ f ξ} + μ {ξ | f ξ < t}) - μ {ξ | f ξ < t} := tsub_le_tsub_left hmeas_lt _
      _ = μ {ξ | t ≤ f ξ} := ENNReal.add_sub_cancel_right (measure_ne_top _ _)
  rwa [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

private lemma lintegral_Icc_zero_one_stdQuantizer1D {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ξ in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal
          ((stdQuantizer1D n |>.inf' (nonempty_stdQuantizer1D hn) fun a ↦ |ξ - a|) ^ r) =
      ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun ξ ↦ (stdQuantizer1D n).inf' (nonempty_stdQuantizer1D hn) fun a ↦ |ξ - a|
  let I : Fin n → Set ℝ := fun k ↦ Set.Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))
  have hI_meas : ∀ k : Fin n, MeasurableSet (I k) := fun _ ↦ measurableSet_Ico
  have hI_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) I := by
    intro j _ k _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ hj hk
    apply hne
    ext
    by_contra hval
    rcases lt_or_gt_of_ne hval with hlt | hlt
    · have : ((j : ℕ) + 1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hlt
      have : (((j : ℝ) + 1) / (n : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by gcongr
      linarith [hj.2, hk.1]
    · have : ((k : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hlt
      have : (((k : ℝ) + 1) / (n : ℝ)) ≤ (j : ℝ) / (n : ℝ) := by gcongr
      linarith [hk.2, hj.1]
  have hI_cover : Set.Ico (0 : ℝ) 1 = ⋃ k ∈ (Finset.univ : Finset (Fin n)), I k := by
    ext ξ
    simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_univ, exists_true_left, I]
    constructor
    · rintro ⟨h0, h1⟩
      have hfl0 : 0 ≤ ⌊(n : ℝ) * ξ⌋ := Int.floor_nonneg.mpr (mul_nonneg hn_pos.le h0)
      have hfl_lt : ⌊(n : ℝ) * ξ⌋ < n := by
        rw [Int.floor_lt]
        exact_mod_cast mul_lt_of_lt_one_right hn_pos h1
      let k0 : ℕ := ⌊(n : ℝ) * ξ⌋.toNat
      have hk0_eq : (k0 : ℤ) = ⌊(n : ℝ) * ξ⌋ := Int.toNat_of_nonneg hfl0
      have hk0_lt : k0 < n := by omega
      refine ⟨⟨k0, hk0_lt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hn_pos]
        have hfl : (k0 : ℝ) ≤ (n : ℝ) * ξ := by
          have := Int.floor_le ((n : ℝ) * ξ)
          rw [← hk0_eq] at this
          exact_mod_cast this
        change (k0 : ℝ) ≤ ξ * (n : ℝ)
        linarith
      · rw [lt_div_iff₀ hn_pos]
        have hlt' : (n : ℝ) * ξ < (k0 : ℝ) + 1 := by
          have := Int.lt_floor_add_one ((n : ℝ) * ξ)
          rw [← hk0_eq] at this
          exact_mod_cast this
        change ξ * (n : ℝ) < (k0 : ℝ) + 1
        linarith
    · rintro ⟨k, hk1, hk2⟩
      have h0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
      have h1 : ((k : ℝ) + 1) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast k.isLt
      exact ⟨h0.trans hk1, hk2.trans_le h1⟩
  have hf_on_Ik : ∀ k : Fin n, ∀ ξ ∈ I k,
      f ξ = |ξ - (2 * (k : ℝ) + 1) / (2 * (n : ℝ))| := by
    intro k ξ hξ
    let ak : ℝ := (2 * (k : ℝ) + 1) / (2 * (n : ℝ))
    have hak_mem : ak ∈ stdQuantizer1D n := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    refine le_antisymm (Finset.inf'_le _ hak_mem) ?_
    refine Finset.le_inf' (nonempty_stdQuantizer1D hn) _ fun b hb ↦ ?_
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    let aj : ℝ := (2 * (j : ℝ) + 1) / (2 * (n : ℝ))
    have hξ_mid : |ξ - ak| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_le]
      have hlo : (k : ℝ) / (n : ℝ) ≤ ξ := hξ.1
      have hhi : ξ < ((k : ℝ) + 1) / (n : ℝ) := hξ.2
      have hak_eq : ak = (k : ℝ) / (n : ℝ) + 1 / (2 * (n : ℝ)) := by
        dsimp [ak]; field_simp [hn_pos.ne']
      have h2n : (k : ℝ) / (n : ℝ) + 1 / (n : ℝ) = ((k : ℝ) + 1) / (n : ℝ) := by ring
      have hhalf : (1 / (2 * (n : ℝ)) : ℝ) + 1 / (2 * (n : ℝ)) = 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']; norm_num
      exact ⟨by linarith, by linarith⟩
    rcases eq_or_ne j k with rfl | hne
    · exact le_rfl
    · have hsep : 1 / (2 * (n : ℝ)) ≤ |ξ - aj| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast hlt
          have hle_j : aj + 1 / (2 * (n : ℝ)) ≤ (k : ℝ) / (n : ℝ) := by
            dsimp [aj]
            rw [show (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) =
                ((j : ℝ) + 1) / (n : ℝ) by field_simp [hn_pos.ne']; ring]
            gcongr
          have hpos_diff : 0 ≤ ξ - aj := by
            linarith [hξ.1, hle_j, show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
          rw [abs_of_nonneg hpos_diff]
          linarith [hξ.1, hle_j]
        · have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hlt
          have hge_j : ((k : ℝ) + 1) / (n : ℝ) ≤ aj - 1 / (2 * (n : ℝ)) := by
            dsimp [aj]
            rw [show (2 * (j : ℝ) + 1) / (2 * (n : ℝ)) - 1 / (2 * (n : ℝ)) =
                (j : ℝ) / (n : ℝ) by field_simp [hn_pos.ne']; ring]
            gcongr
          have hneg_diff : ξ - aj ≤ 0 := by
            linarith [hξ.2, hge_j, show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
          rw [abs_of_nonpos hneg_diff]
          linarith [hξ.2, hge_j]
      exact hξ_mid.trans hsep
  have hpiece : ∀ k : Fin n,
      ∫⁻ ξ in I k, ENNReal.ofReal (f ξ ^ r) =
        ENNReal.ofReal (2 * ((1 / (2 * (n : ℝ))) ^ (r + 1) / (r + 1))) := by
    intro k
    let ak : ℝ := (2 * (k : ℝ) + 1) / (2 * (n : ℝ))
    have hcongr : ∫⁻ ξ in I k, ENNReal.ofReal (f ξ ^ r) =
        ∫⁻ ξ in I k, ENNReal.ofReal (|ξ - ak| ^ r) :=
      setLIntegral_congr_fun (hI_meas k) fun ξ hξ ↦ by rw [hf_on_Ik k ξ hξ]
    rw [hcongr, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    let lo : ℝ := (k : ℝ) / (n : ℝ)
    let hi : ℝ := ((k : ℝ) + 1) / (n : ℝ)
    have hlo_hi : lo ≤ hi := by dsimp [lo, hi]; gcongr; linarith
    have hcont : Continuous fun ξ : ℝ ↦ |ξ - ak| ^ r :=
      ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hr.le
    have hInt : IntegrableOn (fun ξ : ℝ ↦ |ξ - ak| ^ r) (Set.Ioc lo hi) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hlo_hi]
      exact hcont.intervalIntegrable lo hi
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
    congr 1
    rw [← intervalIntegral.integral_of_le hlo_hi]
    have hmid : lo ≤ ak ∧ ak ≤ hi := by
      dsimp [lo, hi, ak]; constructor <;> field_simp [hn_pos.ne'] <;> linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable lo ak) (hcont.intervalIntegrable ak hi)]
    have hleft : ∫ ξ in lo..ak, |ξ - ak| ^ r = (1 / (2 * (n : ℝ))) ^ (r + 1) / (r + 1) := by
      have hcongr1 : ∫ ξ in lo..ak, |ξ - ak| ^ r = ∫ ξ in lo..ak, (ak - ξ) ^ r := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le hmid.1] at hξ
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hξ.2)]
      rw [hcongr1, intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ r) ak, sub_self,
        show ak - lo = 1 / (2 * (n : ℝ)) by dsimp [ak, lo]; field_simp [hn_pos.ne']; ring,
        integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
    have hright : ∫ ξ in ak..hi, |ξ - ak| ^ r = (1 / (2 * (n : ℝ))) ^ (r + 1) / (r + 1) := by
      have hcongr2 : ∫ ξ in ak..hi, |ξ - ak| ^ r = ∫ ξ in ak..hi, (ξ - ak) ^ r := by
        refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le hmid.2] at hξ
        rw [abs_of_nonneg (sub_nonneg.mpr hξ.1)]
      rw [hcongr2, intervalIntegral.integral_comp_sub_right (fun t ↦ t ^ r) ak, sub_self,
        show hi - ak = 1 / (2 * (n : ℝ)) by dsimp [ak, hi]; field_simp [hn_pos.ne']; ring,
        integral_rpow (Or.inl (by linarith))]
      simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
    rw [hleft, hright, ← two_mul]
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm, hI_cover,
    lintegral_biUnion_finset hI_disj fun k _ ↦ hI_meas k]
  rw [Finset.sum_congr rfl fun k _ ↦ hpiece k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 1
  rw [one_div, Real.inv_rpow (by positivity), Real.rpow_add (by positivity), Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos (by positivity) r).ne', (by linarith : r + 1 ≠ 0),
    hn_pos.ne']

/-- Exact `L^r` distortion of the midpoint quantizer `stdQuantizer1D n` on `[0, 1]`:
`∫ ξ in Icc 0 1, (min_{a ∈ stdQuantizer1D n} |ξ - a|) ^ r = 1 / ((2 * n)^r * (r + 1))`. -/
theorem integral_dist_stdQuantizer1D_rpow {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∫ ξ in Set.Icc (0 : ℝ) 1,
        (stdQuantizer1D n |>.inf' (nonempty_stdQuantizer1D hn) fun a ↦ |ξ - a|) ^ r =
      1 / ((2 * (n : ℝ)) ^ r * (r + 1)) := by
  have hlint := lintegral_Icc_zero_one_stdQuantizer1D hn hr
  have hf_int : IntegrableOn
      (fun ξ ↦ ((stdQuantizer1D n).inf' (nonempty_stdQuantizer1D hn) fun a ↦ |ξ - a|) ^ r)
      (Set.Icc (0 : ℝ) 1) volume :=
    ((continuous_inf'_abs _ (nonempty_stdQuantizer1D hn)).rpow_const
      fun _ ↦ Or.inr hr.le).continuousOn.integrableOn_Icc
  have hnn : ∀ ξ, 0 ≤ ((stdQuantizer1D n).inf' (nonempty_stdQuantizer1D hn) fun a ↦ |ξ - a|) ^ r :=
    fun ξ ↦ Real.rpow_nonneg (inf'_abs_nonneg _ (nonempty_stdQuantizer1D hn) ξ) r
  have h_eq := ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hnn)
  rw [hlint] at h_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ξ ↦ hnn ξ) (by positivity)).mp h_eq

/-- Layer-cake lower bound on `[0, 1]`: for any nonempty finite set `Γ : Finset ℝ` with
`Γ.card ≤ n` (`1 ≤ n`) and `r > 0`,
`1 / ((2 * n)^r * (r + 1)) ≤ ∫ ξ in Icc 0 1, (min_{a ∈ Γ} |ξ - a|) ^ r`. -/
theorem le_integral_dist_rpow_of_card_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (hcard : Γ.card ≤ n) :
    1 / ((2 * (n : ℝ)) ^ r * (r + 1)) ≤
      ∫ ξ in Set.Icc (0 : ℝ) 1, (Γ.inf' hΓ fun a ↦ |ξ - a|) ^ r := by
  let f : ℝ → ℝ := fun ξ ↦ Γ.inf' hΓ fun a ↦ |ξ - a|
  have hf_cont := continuous_inf'_abs Γ hΓ
  have hf_nn := inf'_abs_nonneg Γ hΓ
  have hf_int : IntegrableOn (fun ξ ↦ f ξ ^ r) (Set.Icc (0 : ℝ) 1) volume :=
    (hf_cont.rpow_const fun _ ↦ Or.inr hr.le).continuousOn.integrableOn_Icc
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ hf_nn)
    hf_cont.measurable.aemeasurable hr
  have hbound : ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) ≤
      ∫⁻ ξ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (f ξ ^ r) := by
    rw [← lintegral_tail_linear_rpow hn hr]
    change _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω ^ r) ∂μ
    rw [hlayer]
    refine mul_le_mul_right ?_ _
    refine (setLIntegral_mono_ae' measurableSet_Ioo ?_).trans
      (lintegral_mono_set Set.Ioo_subset_Ioi_self)
    filter_upwards with t ht
    exact mul_le_mul_left (tail_measure_unitInterval_ge Γ hΓ hcard ht.1.le) _
  have heq_int := ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (hf_nn ξ) r)
  rw [← heq_int] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ ↦
    Real.rpow_nonneg (hf_nn ξ) r)).mp hbound

/-- Equality in the 1D optimal quantization bound on `[0, 1]` holds iff `Γ = stdQuantizer1D n`
(uniqueness of the optimal `n`-quantizer on `[0, 1]`, `thm:reg_zador(c)`). -/
theorem eq_stdQuantizer1D_of_integral_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (Γ : Finset ℝ) (hΓ : Γ.Nonempty) (hcard : Γ.card ≤ n)
    (heq : ∫ ξ in Set.Icc (0 : ℝ) 1, (Γ.inf' hΓ fun a ↦ |ξ - a|) ^ r =
      1 / ((2 * (n : ℝ)) ^ r * (r + 1))) :
    Γ = stdQuantizer1D n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let f : ℝ → ℝ := fun ξ ↦ Γ.inf' hΓ fun a ↦ |ξ - a|
  have hf_cont := continuous_inf'_abs Γ hΓ
  have hf_nn := inf'_abs_nonneg Γ hΓ
  have hf_int : IntegrableOn (fun ξ ↦ f ξ ^ r) (Set.Icc (0 : ℝ) 1) volume :=
    (hf_cont.rpow_const fun _ ↦ Or.inr hr.le).continuousOn.integrableOn_Icc
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  let t0 : ℝ := 1 / (2 * (n : ℝ))
  have ht0_pos : 0 < t0 := by positivity
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul μ (ae_of_all _ hf_nn)
    hf_cont.measurable.aemeasurable hr
  have h_ae_tail : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) t0),
      μ {ξ | t ≤ f ξ} = ENNReal.ofReal (1 - 2 * (n : ℝ) * t) := by
    let g₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 - 2 * (n : ℝ) * t) * ENNReal.ofReal (t ^ (r - 1))
    let g₂ : ℝ → ℝ≥0∞ := fun t ↦ μ {ξ | t ≤ f ξ} * ENNReal.ofReal (t ^ (r - 1))
    have hg_le : ∀ t ∈ Set.Ioo (0 : ℝ) t0, g₁ t ≤ g₂ t := fun t ht ↦
      mul_le_mul_left (tail_measure_unitInterval_ge Γ hΓ hcard ht.1.le) _
    have hint_eq : ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₁ t = ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₂ t := by
      have htot_g₁ := lintegral_tail_linear_rpow hn hr
      have htot_g₂_le : ENNReal.ofReal r * ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₂ t ≤
          ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) :=
        calc
          ENNReal.ofReal r * ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₂ t
            ≤ ENNReal.ofReal r * ∫⁻ t in Set.Ioi (0 : ℝ), g₂ t :=
              mul_le_mul_right (lintegral_mono_set Set.Ioo_subset_Ioi_self) _
          _ = ∫⁻ ξ, ENNReal.ofReal (f ξ ^ r) ∂μ := hlayer.symm
          _ = ENNReal.ofReal (∫ ξ in Set.Icc (0 : ℝ) 1, f ξ ^ r) :=
              (ofReal_integral_eq_lintegral_ofReal hf_int
                (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (hf_nn ξ) r)).symm
          _ = ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) := by rw [heq]
      have htot_eq : ENNReal.ofReal r * ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₁ t =
          ENNReal.ofReal r * ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₂ t :=
        le_antisymm (mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioo
          (ae_of_all _ hg_le)) _) (htot_g₂_le.trans htot_g₁.ge)
      have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
      exact (ENNReal.mul_right_strictMono hr0 ENNReal.ofReal_ne_top).injective htot_eq
    have hg₁_fin : ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₁ t ≠ ⊤ := by
      have hfin : ENNReal.ofReal r * ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₁ t < ⊤ := by
        calc
          ENNReal.ofReal r * ∫⁻ t in Set.Ioo (0 : ℝ) t0, g₁ t
            ≤ ENNReal.ofReal r * ∫⁻ t in Set.Ioi (0 : ℝ), g₂ t :=
              mul_le_mul_right ((setLIntegral_mono_ae' measurableSet_Ioo
                (ae_of_all _ hg_le)).trans (lintegral_mono_set Set.Ioo_subset_Ioi_self)) _
          _ = ∫⁻ ξ, ENNReal.ofReal (f ξ ^ r) ∂μ := hlayer.symm
          _ = ENNReal.ofReal (∫ ξ in Set.Icc (0 : ℝ) 1, f ξ ^ r) :=
              (ofReal_integral_eq_lintegral_ofReal hf_int
                (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (hf_nn ξ) r)).symm
          _ < ⊤ := ENNReal.ofReal_lt_top
      intro hinf
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne'] at hfin
      exact lt_irrefl ⊤ hfin
    have h_ae_eq : g₁ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) t0)] g₂ := by
      refine ae_eq_of_ae_le_of_lintegral_le (ae_restrict_of_forall_mem measurableSet_Ioo hg_le)
        hg₁_fin ?_ hint_eq.ge
      have h_antitone : Antitone (fun t : ℝ ↦ μ {ξ | t ≤ f ξ}) :=
        fun a b hab ↦ measure_mono fun ξ hξ ↦ hab.trans hξ
      exact (h_antitone.measurable.mul (measurable_id.pow_const _).ennreal_ofReal).aemeasurable
    filter_upwards [h_ae_eq, self_mem_ae_restrict measurableSet_Ioo] with t ht_eq ht_mem
    have hpow_pos : 0 < t ^ (r - 1) := Real.rpow_pos_of_pos ht_mem.1 _
    exact (ENNReal.mul_left_strictMono (ENNReal.ofReal_pos.mpr hpow_pos).ne'
      ENNReal.ofReal_ne_top).injective ht_eq.symm
  have hlt_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) t0),
      μ {ξ | f ξ < t} = ENNReal.ofReal (2 * (n : ℝ) * t) := by
    filter_upwards [h_ae_tail, self_mem_ae_restrict measurableSet_Ioo] with t ht_eq ht_mem
    have hmeas : MeasurableSet {ξ : ℝ | t ≤ f ξ} :=
      measurableSet_le measurable_const hf_cont.measurable
    have hsum : μ {ξ | t ≤ f ξ} + μ {ξ | f ξ < t} = 1 := by
      rw [← show {ξ : ℝ | t ≤ f ξ}ᶜ = {ξ : ℝ | f ξ < t} by ext ξ; simp]
      rw [measure_add_measure_compl hmeas, hprob.measure_univ]
    have h2n_le : 2 * (n : ℝ) * t ≤ 1 := by
      have := ht_mem.2
      dsimp [t0] at this
      rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
      exact this.le
    calc
      μ {ξ | f ξ < t} = 1 - μ {ξ | t ≤ f ξ} := by
          rw [← hsum, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 - 2 * (n : ℝ) * t) := by
          rw [ht_eq, ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - (1 - 2 * (n : ℝ) * t)) := by
          rw [← ENNReal.ofReal_sub _ (by linarith)]
      _ = ENNReal.ofReal (2 * (n : ℝ) * t) := by ring_nf
  have hex_seq : ∀ m : ℕ, ∃ t ∈ Set.Ioo (t0 * (1 - 1 / ((m : ℝ) + 2))) t0,
      μ {ξ | f ξ < t} = ENNReal.ofReal (2 * (n : ℝ) * t) := by
    intro m
    let lo : ℝ := t0 * (1 - 1 / ((m : ℝ) + 2))
    have hlo_nn : 0 ≤ lo := mul_nonneg ht0_pos.le (by
      have : 1 / ((m : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith)
    have hlo_lt : lo < t0 := by
      dsimp [lo]
      have h_sub : 1 - 1 / ((m : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((m : ℝ) + 2) := by positivity
        linarith
      exact mul_lt_of_lt_one_right ht0_pos h_sub
    have hmeas_pos : 0 < volume.restrict (Set.Ioo (0 : ℝ) t0) (Set.Ioo lo t0) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left hlo_nn), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt)
    by_contra hnot
    push Not at hnot
    exact hmeas_pos.ne' (measure_mono_null (fun t ht ↦ hnot t ht) (ae_iff.mp hlt_ae))
  choose ts hts_mem hts_eq using hex_seq
  have hts_sub : ∀ m, μ {ξ | f ξ < ts m} ≤ μ (⋃ a ∈ Γ, Set.Ioo (a - t0) (a + t0)) := by
    intro m
    refine measure_mono fun ξ hξ ↦ ?_
    obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ |ξ - a|
    simp only [f, Set.mem_ofPred_eq, ha_eq] at hξ
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    obtain ⟨h1, h2⟩ := abs_lt.mp (hξ.trans (hts_mem m).2)
    exact ⟨by linarith, by linarith⟩
  have hlim_ts : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (2 * (n : ℝ) * ts m)) atTop (𝓝 1) := by
    have hts_tend : Tendsto ts atTop (𝓝 t0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun m ↦ (hts_mem m).1.le) (fun m ↦ (hts_mem m).2.le)
      have hinv : Tendsto (fun m : ℕ ↦ t0 * (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 (t0 * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      simpa using hinv
    have hmul : Tendsto (fun m : ℕ ↦ 2 * (n : ℝ) * ts m) atTop (𝓝 (2 * (n : ℝ) * t0)) :=
      tendsto_const_nhds.mul hts_tend
    rw [show 2 * (n : ℝ) * t0 = 1 by dsimp [t0]; field_simp [hn_pos.ne']] at hmul
    exact ENNReal.ofReal_one ▸ (ENNReal.continuous_ofReal.tendsto 1).comp hmul
  have hS_eq_one : μ (⋃ a ∈ Γ, Set.Ioo (a - t0) (a + t0)) = 1 :=
    le_antisymm (hprob.measure_univ ▸ measure_mono (Set.subset_univ _))
      (le_of_tendsto hlim_ts (Eventually.of_forall fun m ↦ (hts_eq m).symm ▸ hts_sub m))
  have hchain : (1 : ℝ≥0∞) ≤ ∑ a ∈ Γ, μ (Set.Ioo (a - t0) (a + t0)) :=
    hS_eq_one.symm.le.trans (measure_biUnion_finset_le _ _)
  have hvol_Ioo : ∀ a : ℝ, volume (Set.Ioo (a - t0) (a + t0)) = ENNReal.ofReal (1 / (n : ℝ)) := by
    intro a; rw [Real.volume_Ioo]; congr 1; dsimp [t0]; field_simp [hn_pos.ne']; ring
  have hle_each : ∀ a ∈ Γ, μ (Set.Ioo (a - t0) (a + t0)) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
    intro a _
    rw [Measure.restrict_apply measurableSet_Ioo]
    exact (measure_mono Set.inter_subset_left).trans_eq (hvol_Ioo a)
  have hcard_eq : Γ.card = n := by
    have hge : (1 : ℝ≥0∞) ≤ (Γ.card : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ)) :=
      calc
        (1 : ℝ≥0∞) ≤ ∑ a ∈ Γ, μ (Set.Ioo (a - t0) (a + t0)) := hchain
        _ ≤ ∑ _a ∈ Γ, ENNReal.ofReal (1 / (n : ℝ)) := Finset.sum_le_sum hle_each
        _ = (Γ.card : ℝ≥0∞) * ENNReal.ofReal (1 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast Γ.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hge
    have hcard_ge : (n : ℝ) ≤ Γ.card := by rwa [mul_one_div, one_le_div hn_pos] at hge
    exact le_antisymm hcard (by exact_mod_cast hcard_ge)
  have hsum_eq : ∑ a ∈ Γ, μ (Set.Ioo (a - t0) (a + t0)) =
      ∑ _a ∈ Γ, ENNReal.ofReal (1 / (n : ℝ)) := by
    refine le_antisymm (Finset.sum_le_sum hle_each) ?_
    have htot : ∑ _a ∈ Γ, ENNReal.ofReal (1 / (n : ℝ)) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_one_div_cancel hn_pos.ne', ENNReal.ofReal_one]
    exact htot ▸ hchain
  have heach_eq : ∀ a ∈ Γ, μ (Set.Ioo (a - t0) (a + t0)) = ENNReal.ofReal (1 / (n : ℝ)) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀, hne₀⟩ := hnot
    have hlt₀ : μ (Set.Ioo (a₀ - t0) (a₀ + t0)) < ENNReal.ofReal (1 / (n : ℝ)) :=
      lt_of_le_of_ne (hle_each a₀ ha₀) hne₀
    have hsum_er_le : ∑ a ∈ Γ.erase a₀, μ (Set.Ioo (a - t0) (a + t0)) ≤
        ∑ _a ∈ Γ.erase a₀, ENNReal.ofReal (1 / (n : ℝ)) :=
      Finset.sum_le_sum fun a ha ↦ hle_each a (Finset.mem_of_mem_erase ha)
    have hsum_er_fin : ∑ a ∈ Γ.erase a₀, μ (Set.Ioo (a - t0) (a + t0)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun a _ ↦ measure_ne_top _ _
    have hlt_sum : ∑ a ∈ Γ, μ (Set.Ioo (a - t0) (a + t0)) <
        ∑ _a ∈ Γ, ENNReal.ofReal (1 / (n : ℝ)) := by
      rw [← Finset.add_sum_erase Γ _ ha₀,
        ← Finset.add_sum_erase Γ (fun _ ↦ ENNReal.ofReal (1 / (n : ℝ))) ha₀]
      exact ENNReal.add_lt_add_of_lt_of_le hsum_er_fin hlt₀ hsum_er_le
    exact hlt_sum.ne hsum_eq
  have hbounds : ∀ a ∈ Γ, 0 ≤ a - t0 ∧ a + t0 ≤ 1 := by
    intro a ha
    have hdiff0 : volume (Set.Ioo (a - t0) (a + t0) \ Set.Icc (0 : ℝ) 1) = 0 := by
      have hinter : μ (Set.Ioo (a - t0) (a + t0)) =
          volume (Set.Ioo (a - t0) (a + t0) ∩ Set.Icc (0 : ℝ) 1) :=
        Measure.restrict_apply measurableSet_Ioo
      have hadd := measure_inter_add_sdiff (Set.Ioo (a - t0) (a + t0))
        (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) (μ := volume)
      rw [← hinter, heach_eq a ha, hvol_Ioo a] at hadd
      have hadd' : ENNReal.ofReal (1 / (n : ℝ)) + 0 =
          ENNReal.ofReal (1 / (n : ℝ)) +
            volume (Set.Ioo (a - t0) (a + t0) \ Set.Icc (0 : ℝ) 1) := by
        simpa using hadd.symm
      exact (WithTop.add_left_cancel ENNReal.ofReal_ne_top hadd').symm
    have hempty : Set.Ioo (a - t0) (a + t0) \ Set.Icc (0 : ℝ) 1 = ∅ :=
      (IsOpen.measure_eq_zero_iff volume (isOpen_Ioo.sdiff isClosed_Icc)).mp hdiff0
    constructor
    · by_contra hlt
      push Not at hlt
      let m : ℝ := ((a - t0) + min 0 (a + t0)) / 2
      have h1 : a - t0 < min 0 (a + t0) := lt_min hlt (by linarith)
      have hm_in : m ∈ Set.Ioo (a - t0) (a + t0) \ Set.Icc (0 : ℝ) 1 :=
        ⟨⟨by dsimp [m]; linarith, by have := min_le_right 0 (a + t0); dsimp [m]; linarith⟩,
          fun hIcc ↦ (by have := min_le_left 0 (a + t0); dsimp [m]; linarith : m < 0).not_ge hIcc.1⟩
      rw [hempty] at hm_in
      exact hm_in
    · by_contra hgt
      push Not at hgt
      let m : ℝ := (max 1 (a - t0) + (a + t0)) / 2
      have h1 : max 1 (a - t0) < a + t0 := max_lt hgt (by linarith)
      have hm_in : m ∈ Set.Ioo (a - t0) (a + t0) \ Set.Icc (0 : ℝ) 1 :=
        ⟨⟨by have := le_max_right 1 (a - t0); dsimp [m]; linarith, by dsimp [m]; linarith⟩,
          fun hIcc ↦ (by have := le_max_left 1 (a - t0); dsimp [m]; linarith : 1 < m).not_ge hIcc.2⟩
      rw [hempty] at hm_in
      exact hm_in
  have hdisj : ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → 2 * t0 ≤ |a - b| := by
    intro a ha b hb hab
    by_contra hlt
    push Not at hlt
    let lo : ℝ := max a b - t0
    let hi : ℝ := min a b + t0
    have hlo_lt_hi : lo < hi := by
      dsimp [lo, hi]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [max_eq_right h.le, min_eq_left h.le]
        rw [abs_of_neg (sub_neg.mpr h)] at hlt
        linarith
      · rw [max_eq_left h.le, min_eq_right h.le]
        rw [abs_of_pos (sub_pos.mpr h)] at hlt
        linarith
    have hsub_inter : Set.Ioo lo hi ⊆
        Set.Ioo (a - t0) (a + t0) ∩ Set.Ioo (b - t0) (b + t0) := fun ξ hξ ↦ by
      dsimp [lo, hi] at hξ
      exact ⟨⟨(sub_le_sub_right (le_max_left _ _) _).trans_lt hξ.1,
          hξ.2.trans_le (add_le_add_left (min_le_left _ _) _)⟩,
        ⟨(sub_le_sub_right (le_max_right _ _) _).trans_lt hξ.1,
          hξ.2.trans_le (add_le_add_left (min_le_right _ _) _)⟩⟩
    have hsub_Icc : Set.Ioo lo hi ⊆ Set.Icc (0 : ℝ) 1 :=
      hsub_inter.trans (Set.inter_subset_left.trans fun ξ hξ ↦
        ⟨(hbounds a ha).1.trans hξ.1.le, hξ.2.le.trans (hbounds a ha).2⟩)
    have hpos_inter : 0 < μ (Set.Ioo (a - t0) (a + t0) ∩ Set.Ioo (b - t0) (b + t0)) := by
      have hinter_pos : 0 < μ (Set.Ioo lo hi) := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Icc,
          Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlo_lt_hi)
      exact hinter_pos.trans_le (measure_mono hsub_inter)
    have hpair : μ (Set.Ioo (a - t0) (a + t0) ∪ Set.Ioo (b - t0) (b + t0)) +
        μ (Set.Ioo (a - t0) (a + t0) ∩ Set.Ioo (b - t0) (b + t0)) =
        μ (Set.Ioo (a - t0) (a + t0)) + μ (Set.Ioo (b - t0) (b + t0)) :=
      measure_union_add_inter _ measurableSet_Ioo
    have hunion_lt : μ (Set.Ioo (a - t0) (a + t0) ∪ Set.Ioo (b - t0) (b + t0)) <
        μ (Set.Ioo (a - t0) (a + t0)) + μ (Set.Ioo (b - t0) (b + t0)) := by
      rw [← hpair]
      exact ENNReal.lt_add_right (measure_ne_top _ _) hpos_inter.ne'
    let Γ' : Finset ℝ := (Γ.erase a).erase b
    have hΓ_decomp : (⋃ c ∈ Γ, Set.Ioo (c - t0) (c + t0)) =
        (Set.Ioo (a - t0) (a + t0) ∪ Set.Ioo (b - t0) (b + t0)) ∪
          ⋃ c ∈ Γ', Set.Ioo (c - t0) (c + t0) := by
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_union, Γ', Finset.mem_erase]
      constructor
      · rintro ⟨c, hc, hξ⟩
        by_cases hcb : c = b
        · left; right; rwa [← hcb]
        · by_cases hca : c = a
          · left; left; rwa [← hca]
          · right; exact ⟨c, ⟨hcb, hca, hc⟩, hξ⟩
      · rintro ((hξ | hξ) | ⟨c, ⟨_, _, hc⟩, hξ⟩)
        · exact ⟨a, ha, hξ⟩
        · exact ⟨b, hb, hξ⟩
        · exact ⟨c, hc, hξ⟩
    have hlt_one : μ (⋃ c ∈ Γ, Set.Ioo (c - t0) (c + t0)) < 1 := by
      rw [hΓ_decomp]
      calc
        μ ((Set.Ioo (a - t0) (a + t0) ∪ Set.Ioo (b - t0) (b + t0)) ∪
            ⋃ c ∈ Γ', Set.Ioo (c - t0) (c + t0))
          ≤ μ (Set.Ioo (a - t0) (a + t0) ∪ Set.Ioo (b - t0) (b + t0)) +
              μ (⋃ c ∈ Γ', Set.Ioo (c - t0) (c + t0)) := measure_union_le _ _
        _ < (μ (Set.Ioo (a - t0) (a + t0)) + μ (Set.Ioo (b - t0) (b + t0))) +
              μ (⋃ c ∈ Γ', Set.Ioo (c - t0) (c + t0)) :=
            ENNReal.add_lt_add_right (measure_ne_top _ _) hunion_lt
        _ ≤ (μ (Set.Ioo (a - t0) (a + t0)) + μ (Set.Ioo (b - t0) (b + t0))) +
              ∑ c ∈ Γ', μ (Set.Ioo (c - t0) (c + t0)) :=
            add_le_add_right (measure_biUnion_finset_le _ _) _
        _ = ∑ c ∈ Γ, μ (Set.Ioo (c - t0) (c + t0)) := by
            have hb_er : b ∈ Γ.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
            rw [add_assoc, Finset.add_sum_erase (Γ.erase a) (fun c ↦ μ (Set.Ioo (c - t0) (c + t0)))
              hb_er, Finset.add_sum_erase Γ (fun c ↦ μ (Set.Ioo (c - t0) (c + t0))) ha]
        _ = 1 := by
            rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, hcard_eq, ← ENNReal.ofReal_natCast n,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_one_div_cancel hn_pos.ne',
              ENNReal.ofReal_one]
    exact hlt_one.ne hS_eq_one
  let g : Fin n ≃o Γ := Γ.orderIsoOfFin hcard_eq
  have hg_mono : StrictMono (fun k : Fin n ↦ (g k : ℝ)) :=
    fun i j hij ↦ g.strictMono hij
  have hg_step : ∀ k : ℕ, (hk : k + 1 < n) →
      (g ⟨k, Nat.lt_of_succ_lt hk⟩ : ℝ) + 2 * t0 ≤ (g ⟨k + 1, hk⟩ : ℝ) := by
    intro k hk
    let k0 : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let k1 : Fin n := ⟨k + 1, hk⟩
    have hlt : (g k0 : ℝ) < (g k1 : ℝ) := hg_mono (Nat.lt_succ_self k)
    have hsep := hdisj _ (g k0).property _ (g k1).property hlt.ne
    rw [abs_of_neg (sub_neg.mpr hlt)] at hsep
    linarith
  have hg_lo : ∀ k : ℕ, (hk : k < n) →
      ((2 * (k : ℝ) + 1) / (2 * (n : ℝ))) ≤ (g ⟨k, hk⟩ : ℝ) := by
    intro k hk
    induction k with
    | zero =>
      have h0 := (hbounds _ (g ⟨0, hk⟩).property).1
      have h_eq : ((2 * ((0 : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) = t0 := by dsimp [t0]; simp
      linarith
    | succ k ih =>
      have ih' := ih (Nat.lt_of_succ_lt hk)
      have hstep := hg_step k hk
      have h_eq : ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) =
          ((2 * ((k : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) + 2 * t0 := by
        dsimp [t0]; push_cast; field_simp [hn_pos.ne']; ring
      linarith
  have hg_hi : ∀ m : ℕ, (hm : m < n) →
      (g ⟨n - 1 - m, by omega⟩ : ℝ) ≤
        ((2 * ((n - 1 - m : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) := by
    intro m hm
    induction m with
    | zero =>
      have h1 := (hbounds _ (g ⟨n - 1 - 0, by omega⟩).property).2
      have hcast : ((n - 1 - 0 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.sub_zero, Nat.cast_sub hn, Nat.cast_one]
      have h_eq : 1 - t0 = (2 * ((n - 1 - 0 : ℕ) : ℝ) + 1) / (2 * (n : ℝ)) := by
        rw [hcast]; dsimp [t0]; field_simp [hn_pos.ne']; ring
      linarith
    | succ m ih =>
      have ih' := ih (Nat.lt_of_succ_lt hm)
      have hstep := hg_step (n - 1 - (m + 1)) (by omega)
      have hidx : n - 1 - (m + 1) + 1 = n - 1 - m := by omega
      have hstep' : (g ⟨n - 1 - (m + 1), by omega⟩ : ℝ) + 2 * t0 ≤
          (g ⟨n - 1 - m, by omega⟩ : ℝ) := by simpa [hidx] using hstep
      have hcast1 : ((n - 1 - (m + 1) : ℕ) : ℝ) = (n : ℝ) - 1 - (m : ℝ) - 1 := by
        have : m + 1 ≤ n - 1 := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_add, Nat.cast_one]; ring
      have hcast2 : ((n - 1 - m : ℕ) : ℝ) = (n : ℝ) - 1 - (m : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
      have h_eq : ((2 * ((n - 1 - m : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) - 2 * t0 =
          ((2 * ((n - 1 - (m + 1) : ℕ) : ℝ) + 1) / (2 * (n : ℝ))) := by
        rw [hcast1, hcast2]; dsimp [t0]; field_simp [hn_pos.ne']; ring
      linarith
  have hg_eq : ∀ k : Fin n, (g k : ℝ) = (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) := by
    intro k
    have hlo := hg_lo k.val k.isLt
    have hhi_raw := hg_hi (n - 1 - k.val) (by omega)
    have hk_eq : n - 1 - (n - 1 - k.val) = k.val := by omega
    have hhi : (g k : ℝ) ≤ (2 * (k : ℝ) + 1) / (2 * (n : ℝ)) := by
      simpa [hk_eq] using hhi_raw
    exact le_antisymm hhi hlo
  ext a
  rw [stdQuantizer1D_def, Finset.mem_image]
  constructor
  · intro ha
    obtain ⟨k, hk⟩ := g.surjective ⟨a, ha⟩
    refine ⟨k, Finset.mem_univ k, ?_⟩
    have := congrArg Subtype.val hk
    exact (hg_eq k).symm.trans this
  · rintro ⟨k, _, rfl⟩
    rw [← hg_eq k]
    exact (g k).property

/-- Exact value of the 1D hypercube quantization constant:
`hypercubeConstant 1 absSeminorm1 r = 1 / (2 ^ r * (r + 1))` for all `r > 0`. -/
theorem hypercubeConstant_one_abs {r : ℝ} (hr : 0 < r) :
    hypercubeConstant 1 absSeminorm1 r = 1 / (2 ^ r * (r + 1)) := by
  let equiv1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv).trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp_vol : MeasurePreserving equiv1
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) (volume : Measure ℝ) :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hcube_pre : equiv1 ⁻¹' Set.Icc (0 : ℝ) 1 = unitCube 1 := by
    ext x; simp [equiv1, Fin.forall_fin_one]
  have hmp_cube : MeasurePreserving equiv1 (unitCubeMeasure 1)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [unitCubeMeasure_def, ← hcube_pre]
    exact hmp_vol.restrict_preimage measurableSet_Icc
  have hdist_eq_1D : ∀ (Γ : Finset (EuclideanSpace ℝ (Fin 1))) (hΓ : Γ.Nonempty),
      unitCubeQuantDistortion absSeminorm1 r Γ hΓ =
        ENNReal.ofReal (∫ ξ in Set.Icc (0 : ℝ) 1,
          ((Γ.image equiv1).inf' (hΓ.image equiv1) fun a ↦ |ξ - a|) ^ r) := by
    intro Γ hΓ
    rw [unitCubeQuantDistortion_def]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ENNReal.ofReal ((Γ.inf' hΓ fun a ↦ absSeminorm1 (x - a)) ^ r)) =
        fun x ↦ (fun ξ : ℝ ↦ ENNReal.ofReal
          (((Γ.image equiv1).inf' (hΓ.image equiv1) fun a ↦ |ξ - a|) ^ r)) (equiv1 x) := by
      ext x
      congr 2
      rw [Finset.inf'_image]
      refine Finset.inf'_congr hΓ rfl fun a _ ↦ ?_
      rw [absSeminorm1_apply]
      simp [equiv1]
    rw [hfun]
    have hm_rhs : Measurable fun ξ : ℝ ↦
        ENNReal.ofReal (((Γ.image equiv1).inf' (hΓ.image equiv1) fun a ↦ |ξ - a|) ^ r) :=
      measurable_id.ennreal_ofReal.comp
        ((continuous_inf'_abs _ (hΓ.image equiv1)).measurable.pow_const r)
    have hInt : IntegrableOn
        (fun ξ : ℝ ↦ ((Γ.image equiv1).inf' (hΓ.image equiv1) fun a ↦ |ξ - a|) ^ r)
        (Set.Icc (0 : ℝ) 1) volume :=
      ((continuous_inf'_abs _ (hΓ.image equiv1)).rpow_const
        fun _ ↦ Or.inr hr.le).continuousOn.integrableOn_Icc
    exact (hmp_cube.lintegral_comp hm_rhs).trans
      (ofReal_integral_eq_lintegral_ofReal hInt
        (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (inf'_abs_nonneg _ (hΓ.image equiv1) ξ) r)).symm
  have hopt_eq : ∀ {n : ℕ}, 1 ≤ n →
      unitCubeOptDistortion 1 absSeminorm1 r n =
        ENNReal.ofReal (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) := by
    intro n hn
    refine le_antisymm ?_ ?_
    · refine (unitCubeOptDistortion_le 1 absSeminorm1 r (nonempty_stdQuantizerFin1 hn)
        (card_stdQuantizerFin1 hn).le).trans ?_
      rw [hdist_eq_1D]
      have himg : (stdQuantizerFin1 n).image equiv1 = stdQuantizer1D n := by
        ext t
        simp only [Finset.mem_image, stdQuantizerFin1_def]
        constructor
        · rintro ⟨x, ⟨s, hs, rfl⟩, rfl⟩; simpa [equiv1] using hs
        · intro ht
          exact ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t), ⟨t, ht, rfl⟩, by simp [equiv1]⟩
      have hcongr : (fun ξ : ℝ ↦
          ((stdQuantizerFin1 n |>.image equiv1).inf'
            ((nonempty_stdQuantizerFin1 hn).image equiv1) fun a ↦ |ξ - a|) ^ r) =
          (fun ξ : ℝ ↦
            ((stdQuantizer1D n).inf' (nonempty_stdQuantizer1D hn) fun a ↦ |ξ - a|) ^ r) := by
        ext ξ
        congr 1
        exact Finset.inf'_congr ((nonempty_stdQuantizerFin1 hn).image equiv1) himg fun _ _ ↦ rfl
      rw [hcongr, integral_dist_stdQuantizer1D_rpow hn hr]
    · refine le_iInf fun Γ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
      rw [hdist_eq_1D]
      refine ENNReal.ofReal_le_ofReal ?_
      exact le_integral_dist_rpow_of_card_le hn hr (Γ.image equiv1) (hΓ.image equiv1)
        (Finset.card_image_le.trans hcard)
  have hconst_enn : hypercubeConstantENNReal 1 absSeminorm1 r =
      ENNReal.ofReal (1 / (2 ^ r * (r + 1))) := by
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le 1 le_rfl).trans ?_
      rw [hopt_eq le_rfl]
      simp [Nat.cast_one, Real.one_rpow]
    · refine le_iInf₂ fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hopt_eq hn, Nat.cast_one, div_one,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le r)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcalc : (n : ℝ) ^ r * (1 / ((2 * (n : ℝ)) ^ r * (r + 1))) = 1 / (2 ^ r * (r + 1)) := by
        rw [Real.mul_rpow (by norm_num) hn_pos.le]
        have hn_r_ne : (n : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos hn_pos r).ne'
        field_simp [hn_r_ne, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) r).ne',
          (by linarith : r + 1 ≠ 0)]
      exact hcalc.ge
  rw [hypercubeConstant_def, hconst_enn, ENNReal.toReal_ofReal (by positivity)]

end OneDimExact

end InformationTheory
