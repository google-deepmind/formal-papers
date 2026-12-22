module

public import PaperLib.Analysis.PositiveDefinite.StableKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Exponentially Decaying Rational Sequence Kernels (TC, DC, and SS)

Formalization of the three canonical exponentially decaying rational sequence kernels on `ℕ` used in
linear system identification — Tuned/Correlated (`RKHS.tcKernel`), Diagonal/Correlated
(`RKHS.dcKernel`), and second-order Stable Spline (`RKHS.ssKernel`) — together with their
algebraic identities, entrywise rank-one geometric bounds, Mercer positive semidefiniteness, BIBO
stability, `ℓ¹` RKHS membership, concrete witnesses, and parameter-boundary sharpness:

1. **Kernel definitions and algebraic identities**: `RKHS.tcKernel`, `RKHS.dcKernel`,
   `RKHS.ssKernel`, unfolding and evaluation lemmas, symmetry, diagonal formulas, and square-root
   factorizations `RKHS.dcKernel_eq_sqrt_pow` and `RKHS.dcKernel_eq_sqrt_mul`.
2. **Entrywise rank-one geometric bounds**: `RKHS.abs_tcKernel_le`, `RKHS.abs_dcKernel_le`, and
   `RKHS.abs_ssKernel_le`, bounding every entry by `(Real.sqrt β) ^ s * (Real.sqrt β) ^ t`
   (with sharp factor `2 / 3` for `RKHS.ssKernel`).
3. **Mercer positivity, BIBO stability, and `ℓ¹` RKHS inclusion**: `RKHS.isMercerKernel_tcKernel`,
   `RKHS.isMercerKernel_dcKernel`, `RKHS.isMercerKernel_ssKernel`, `RKHS.isStableKernel_tcKernel`,
   `RKHS.isStableKernel_dcKernel`, `RKHS.isStableKernel_ssKernel`, and Chen-stability `ℓ¹`
   membership `RKHS.memℓp_one_of_isSeqRKHS_tcKernel`, `RKHS.memℓp_one_of_isSeqRKHS_dcKernel`,
   `RKHS.memℓp_one_of_isSeqRKHS_ssKernel`.
4. **Concrete witnesses and sharpness**: Mercer and stability witnesses at `β = 1 / 2` and
   `γ = 1 / 3` (`RKHS.isMercerKernel_tcKernel_half`, `RKHS.isStableKernel_tcKernel_half`,
   `RKHS.isMercerKernel_dcKernel_half_third`, `RKHS.isStableKernel_dcKernel_half_third`,
   `RKHS.isMercerKernel_ssKernel_half`, `RKHS.isStableKernel_ssKernel_half`), failure of BIBO
   stability for `RKHS.tcKernel 1` (`RKHS.not_isStableKernel_tcKernel_one`), and failure of Mercer
   positivity for `RKHS.dcKernel (1 / 2) 2` (`RKHS.not_isMercerKernel_dcKernel_half_two`).

## Main declarations

* `RKHS.tcKernel`, `RKHS.tcKernel_def`, `RKHS.tcKernel_apply`, `RKHS.tcKernel_symm`,
  `RKHS.tcKernel_self`.
* `RKHS.dcKernel`, `RKHS.dcKernel_def`, `RKHS.dcKernel_apply`, `RKHS.dcKernel_symm`,
  `RKHS.dcKernel_self`, `RKHS.dcKernel_eq_sqrt_mul`, `RKHS.dcKernel_eq_sqrt_pow`.
* `RKHS.ssKernel`, `RKHS.ssKernel_def`, `RKHS.ssKernel_apply`, `RKHS.ssKernel_symm`,
  `RKHS.ssKernel_self`.
* `RKHS.abs_tcKernel_le`, `RKHS.abs_dcKernel_le`, `RKHS.abs_ssKernel_le`.
* `RKHS.isMercerKernel_tcKernel`, `RKHS.isMercerKernel_dcKernel`, `RKHS.isMercerKernel_ssKernel`,
  `RKHS.isStableKernel_tcKernel`, `RKHS.isStableKernel_dcKernel`, `RKHS.isStableKernel_ssKernel`,
  `RKHS.memℓp_one_of_isSeqRKHS_tcKernel`, `RKHS.memℓp_one_of_isSeqRKHS_dcKernel`,
  `RKHS.memℓp_one_of_isSeqRKHS_ssKernel`.
* `RKHS.isMercerKernel_tcKernel_half`, `RKHS.isStableKernel_tcKernel_half`,
  `RKHS.isMercerKernel_dcKernel_half_third`, `RKHS.isStableKernel_dcKernel_half_third`,
  `RKHS.isMercerKernel_ssKernel_half`, `RKHS.isStableKernel_ssKernel_half`,
  `RKHS.not_isStableKernel_tcKernel_one`, `RKHS.not_isMercerKernel_dcKernel_half_two`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace RKHS

/-! ### 1. Kernel Definitions and Algebraic Identities -/

section KernelDefs

/-- Tuned/Correlated (TC) sequence kernel `K_TC(s, t) = β ^ max s t` on `ℕ`. -/
noncomputable def tcKernel (β : ℝ) (s t : ℕ) : ℝ := β ^ max s t

/-- Unfolding equation for `RKHS.tcKernel`. -/
theorem tcKernel_def (β : ℝ) (s t : ℕ) :
    tcKernel β s t = β ^ max s t := by rfl

/-- Evaluation formula for `RKHS.tcKernel`. -/
@[simp, grind =]
theorem tcKernel_apply (β : ℝ) (s t : ℕ) :
    tcKernel β s t = β ^ max s t := by rfl

/-- Symmetry of `RKHS.tcKernel`: `tcKernel β s t = tcKernel β t s`. -/
theorem tcKernel_symm (β : ℝ) (s t : ℕ) :
    tcKernel β s t = tcKernel β t s := by
  simp [tcKernel_apply, max_comm]

/-- Diagonal evaluation of `RKHS.tcKernel`: `tcKernel β t t = β ^ t`. -/
theorem tcKernel_self (β : ℝ) (t : ℕ) :
    tcKernel β t t = β ^ t := by
  simp [tcKernel_apply]

/-- Diagonal/Correlated (DC) sequence kernel
`K_DC(s, t) = β ^ ((s + t) / 2) * γ ^ |s - t|` on `ℕ`. -/
noncomputable def dcKernel (β γ : ℝ) (s t : ℕ) : ℝ :=
  β ^ (((s : ℝ) + t) / 2) * γ ^ (s - t : ℤ).natAbs

/-- Unfolding equation for `RKHS.dcKernel`. -/
theorem dcKernel_def (β γ : ℝ) (s t : ℕ) :
    dcKernel β γ s t = β ^ (((s : ℝ) + t) / 2) * γ ^ (s - t : ℤ).natAbs := by rfl

/-- Evaluation formula for `RKHS.dcKernel`. -/
@[simp, grind =]
theorem dcKernel_apply (β γ : ℝ) (s t : ℕ) :
    dcKernel β γ s t = β ^ (((s : ℝ) + t) / 2) * γ ^ (s - t : ℤ).natAbs := by rfl

/-- Symmetry of `RKHS.dcKernel`: `dcKernel β γ s t = dcKernel β γ t s`. -/
theorem dcKernel_symm (β γ : ℝ) (s t : ℕ) :
    dcKernel β γ s t = dcKernel β γ t s := by
  have habs : (s - t : ℤ).natAbs = (t - s : ℤ).natAbs := by omega
  simp [dcKernel_apply, add_comm, habs]

/-- Diagonal evaluation of `RKHS.dcKernel`: `dcKernel β γ t t = β ^ t`. -/
theorem dcKernel_self (β γ : ℝ) (t : ℕ) :
    dcKernel β γ t t = β ^ t := by
  rw [dcKernel_apply]
  have hhalf : ((t : ℝ) + t) / 2 = (t : ℝ) := by ring
  rw [hhalf, Real.rpow_natCast, sub_self, Int.natAbs_zero, pow_zero, mul_one]

/-- Single-power square-root form of `RKHS.dcKernel` for `0 ≤ β`:
`dcKernel β γ s t = Real.sqrt β ^ (s + t) * γ ^ (s - t : ℤ).natAbs`. -/
theorem dcKernel_eq_sqrt_pow {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) (s t : ℕ) :
    dcKernel β γ s t = Real.sqrt β ^ (s + t) * γ ^ (s - t : ℤ).natAbs := by
  rw [dcKernel_apply]
  congr 1
  calc β ^ (((s : ℝ) + t) / 2)
      = (Real.sqrt β ^ 2) ^ (((s : ℝ) + t) / 2) := by rw [Real.sq_sqrt hβ]
    _ = (Real.sqrt β ^ ((2 : ℕ) : ℝ)) ^ (((s : ℝ) + t) / 2) := by rw [Real.rpow_natCast]
    _ = Real.sqrt β ^ ((2 : ℝ) * (((s : ℝ) + t) / 2)) := by
        rw [← Real.rpow_mul (Real.sqrt_nonneg β), Nat.cast_ofNat]
    _ = Real.sqrt β ^ ((s + t : ℕ) : ℝ) := by
        congr 1
        push_cast
        ring
    _ = Real.sqrt β ^ (s + t) := Real.rpow_natCast (Real.sqrt β) (s + t)

/-- Split-product square-root form of `RKHS.dcKernel` for `0 ≤ β`:
`dcKernel β γ s t = Real.sqrt β ^ s * Real.sqrt β ^ t * γ ^ (s - t : ℤ).natAbs`. -/
theorem dcKernel_eq_sqrt_mul {β : ℝ} (hβ : 0 ≤ β) (γ : ℝ) (s t : ℕ) :
    dcKernel β γ s t = Real.sqrt β ^ s * Real.sqrt β ^ t * γ ^ (s - t : ℤ).natAbs := by
  rw [dcKernel_eq_sqrt_pow hβ γ s t, pow_add]

/-- Second-order Stable Spline (SS) sequence kernel
`K_SS(s, t) = β ^ (s + t + max s t) / 2 - β ^ (3 * max s t) / 6` on `ℕ`. -/
noncomputable def ssKernel (β : ℝ) (s t : ℕ) : ℝ :=
  β ^ (s + t + max s t) / 2 - β ^ (3 * max s t) / 6

/-- Unfolding equation for `RKHS.ssKernel`. -/
theorem ssKernel_def (β : ℝ) (s t : ℕ) :
    ssKernel β s t = β ^ (s + t + max s t) / 2 - β ^ (3 * max s t) / 6 := by rfl

/-- Evaluation formula for `RKHS.ssKernel`. -/
@[simp, grind =]
theorem ssKernel_apply (β : ℝ) (s t : ℕ) :
    ssKernel β s t = β ^ (s + t + max s t) / 2 - β ^ (3 * max s t) / 6 := by rfl

/-- Symmetry of `RKHS.ssKernel`: `ssKernel β s t = ssKernel β t s`. -/
theorem ssKernel_symm (β : ℝ) (s t : ℕ) :
    ssKernel β s t = ssKernel β t s := by
  simp [ssKernel_apply, add_comm, max_comm]

/-- Diagonal evaluation of `RKHS.ssKernel`: `ssKernel β t t = β ^ (3 * t) / 3`. -/
theorem ssKernel_self (β : ℝ) (t : ℕ) :
    ssKernel β t t = β ^ (3 * t) / 3 := by
  rw [ssKernel_apply, max_self]
  have hexp : t + t + t = 3 * t := by omega
  rw [hexp]
  ring

end KernelDefs

/-! ### 2. Entrywise Rank-One Geometric Bounds -/

section EntrywiseBounds

private lemma pow_le_sqrt_mul {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {s t k : ℕ} (hk : s + t ≤ 2 * k) :
    β ^ k ≤ Real.sqrt β ^ s * Real.sqrt β ^ t := by
  calc β ^ k = (Real.sqrt β ^ 2) ^ k := by rw [Real.sq_sqrt hβ0]
    _ = Real.sqrt β ^ (2 * k) := (pow_mul (Real.sqrt β) 2 k).symm
    _ ≤ Real.sqrt β ^ (s + t) :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg β) (Real.sqrt_le_one.mpr hβ1) hk
    _ = Real.sqrt β ^ s * Real.sqrt β ^ t := pow_add (Real.sqrt β) s t

/-- Entrywise geometric bound for `RKHS.tcKernel` when `0 ≤ β` and `β ≤ 1`. -/
theorem abs_tcKernel_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (s t : ℕ) :
    |tcKernel β s t| ≤ Real.sqrt β ^ s * Real.sqrt β ^ t := by
  rw [tcKernel_apply, abs_of_nonneg (pow_nonneg hβ0 _)]
  exact pow_le_sqrt_mul hβ0 hβ1 (by omega)

/-- Entrywise geometric bound for `RKHS.dcKernel` when `0 ≤ β` and `|γ| ≤ 1`. -/
theorem abs_dcKernel_le {β γ : ℝ} (hβ : 0 ≤ β) (hγ : |γ| ≤ 1) (s t : ℕ) :
    |dcKernel β γ s t| ≤ Real.sqrt β ^ s * Real.sqrt β ^ t := by
  have hnonneg : 0 ≤ Real.sqrt β ^ s * Real.sqrt β ^ t :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg β) s) (pow_nonneg (Real.sqrt_nonneg β) t)
  rw [dcKernel_eq_sqrt_mul hβ γ s t, abs_mul, abs_of_nonneg hnonneg, abs_pow]
  exact mul_le_of_le_one_right hnonneg (pow_le_one₀ (abs_nonneg γ) hγ)

/-- Entrywise geometric bound for `RKHS.ssKernel` when `0 ≤ β` and `β ≤ 1`, with sharp prefactor
`2 / 3`. -/
theorem abs_ssKernel_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (s t : ℕ) :
    |ssKernel β s t| ≤ 2 / 3 * (Real.sqrt β ^ s * Real.sqrt β ^ t) := by
  rw [ssKernel_apply]
  have h1 : β ^ (s + t + max s t) ≤ Real.sqrt β ^ s * Real.sqrt β ^ t :=
    pow_le_sqrt_mul hβ0 hβ1 (by omega)
  have h2 : β ^ (3 * max s t) ≤ Real.sqrt β ^ s * Real.sqrt β ^ t :=
    pow_le_sqrt_mul hβ0 hβ1 (by omega)
  calc |β ^ (s + t + max s t) / 2 - β ^ (3 * max s t) / 6|
      ≤ |β ^ (s + t + max s t) / 2| + |β ^ (3 * max s t) / 6| := abs_sub _ _
    _ = β ^ (s + t + max s t) / 2 + β ^ (3 * max s t) / 6 := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (Real.sqrt β ^ s * Real.sqrt β ^ t) / 2 +
          (Real.sqrt β ^ s * Real.sqrt β ^ t) / 6 := by linarith
    _ = 2 / 3 * (Real.sqrt β ^ s * Real.sqrt β ^ t) := by ring

end EntrywiseBounds

/-! ### 3. Mercer Positivity, BIBO Stability, and `ℓ¹` RKHS Inclusion -/

section MercerAndStable

/-- `RKHS.tcKernel β` is a Mercer sequence kernel for every `0 ≤ β` with `β ≤ 1`. -/
theorem isMercerKernel_tcKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsMercerKernel (tcKernel β) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval : tcKernel β 0 0 = 0 := congrFun (congrFun h0 0) 0
    norm_num [tcKernel_apply] at hval
  · have heq : Matrix.of (tcKernel β) =
        fun s t : ℕ ↦ ∏ _a ∈ Finset.range s ∪ Finset.range t, β := by
      ext s t
      rw [Matrix.of_apply, tcKernel_apply]
      rcases le_total s t with hst | hts
      · rw [max_eq_right hst, Finset.union_eq_right.mpr (Finset.range_mono hst),
          Finset.prod_const, Finset.card_range]
      · rw [max_eq_left hts, Finset.union_eq_left.mpr (Finset.range_mono hts),
          Finset.prod_const, Finset.card_range]
    rw [heq]
    exact TauCeti.posSemidef_prod_union Finset.range (fun _ ↦ hβ0) (fun _ ↦ hβ1)

/-- `RKHS.dcKernel β γ` is a Mercer sequence kernel for every `0 ≤ β` and `|γ| ≤ 1`. -/
theorem isMercerKernel_dcKernel {β γ : ℝ} (hβ : 0 ≤ β) (hγ : |γ| ≤ 1) :
    IsMercerKernel (dcKernel β γ) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval : dcKernel β γ 0 0 = 0 := congrFun (congrFun h0 0) 0
    norm_num [dcKernel_apply] at hval
  · have hsymmDiff : Matrix.PosSemidef (fun s t : ℕ ↦ γ ^ (s - t : ℤ).natAbs) := by
      have heq : (fun s t : ℕ ↦ γ ^ (s - t : ℤ).natAbs) =
          fun s t : ℕ ↦ ((∏ _a ∈ symmDiff (Finset.range s) (Finset.range t), γ : ℝ) : ℝ) := by
        ext s t
        rw [Finset.prod_const]
        congr 1
        rcases le_total s t with hst | hts
        · rw [symmDiff_of_le (Finset.range_mono hst),
            Finset.card_sdiff_of_subset (Finset.range_mono hst),
            Finset.card_range, Finset.card_range]
          omega
        · rw [symmDiff_of_ge (Finset.range_mono hts),
            Finset.card_sdiff_of_subset (Finset.range_mono hts),
            Finset.card_range, Finset.card_range]
          omega
      rw [heq]
      exact TauCeti.posSemidef_prod_symmDiff (𝕜 := ℝ) Finset.range (fun _ ↦ hγ)
    let v : ℕ → ℝ := fun s ↦ Real.sqrt β ^ s
    have heq : Matrix.of (dcKernel β γ) =
        (Matrix.vecMulVec (star v) v).hadamard (fun s t : ℕ ↦ γ ^ (s - t : ℤ).natAbs) := by
      ext s t
      rw [Matrix.of_apply, dcKernel_eq_sqrt_mul hβ]
      simp [v, Matrix.hadamard, Matrix.vecMulVec]
    rw [heq]
    exact (Matrix.posSemidef_vecMulVec_star_self v).hadamard hsymmDiff

private lemma intervalIntegral_max_sub_mul_max_sub {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ u in (0 : ℝ)..1, max (a - u) 0 * max (b - u) 0 = a ^ 2 * b / 2 - a ^ 3 / 6 := by
  have hf_cont : Continuous (fun u : ℝ ↦ max (a - u) 0 * max (b - u) 0) :=
    ((continuous_const.sub continuous_id).max continuous_const).mul
      ((continuous_const.sub continuous_id).max continuous_const)
  have hsplit : (∫ u in (0 : ℝ)..a, max (a - u) 0 * max (b - u) 0) +
      (∫ u in a..1, max (a - u) 0 * max (b - u) 0) =
      ∫ u in (0 : ℝ)..1, max (a - u) 0 * max (b - u) 0 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a 1)
  have hleft : ∫ u in (0 : ℝ)..a, max (a - u) 0 * max (b - u) 0 =
      a ^ 2 * b / 2 - a ^ 3 / 6 := by
    have hcongr : ∫ u in (0 : ℝ)..a, max (a - u) 0 * max (b - u) 0 =
        ∫ u in (0 : ℝ)..a, (a * b - (a + b) * u + u ^ 2) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le ha0] at hu
      have hua : u ≤ a := hu.2
      have hub : u ≤ b := hua.trans hab
      rw [max_eq_left (sub_nonneg.mpr hua), max_eq_left (sub_nonneg.mpr hub)]
      ring
    rw [hcongr]
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ a * b) MeasureTheory.volume 0 a :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun u : ℝ ↦ (a + b) * u) MeasureTheory.volume 0 a :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 a
    have h3 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) MeasureTheory.volume 0 a :=
      (continuous_pow 2).intervalIntegrable 0 a
    rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    simp only [smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Nat.reduceAdd]
    ring
  have hright : ∫ u in a..1, max (a - u) 0 * max (b - u) 0 = 0 := by
    have hcongr : ∫ u in a..1, max (a - u) 0 * max (b - u) 0 = ∫ _u in a..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (hab.trans hb1)] at hu
      rw [max_eq_right (sub_nonpos.mpr hu.1), zero_mul]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [← hsplit, hleft, hright, add_zero]

private lemma ssKernel_eq_intervalIntegral {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (s t : ℕ) :
    ssKernel β s t = ∫ u in (0 : ℝ)..1, max (β ^ s - u) 0 * max (β ^ t - u) 0 := by
  rw [ssKernel_apply]
  rcases le_total s t with hst | hts
  · have hint := intervalIntegral_max_sub_mul_max_sub (pow_nonneg hβ0 t)
      (pow_le_pow_of_le_one hβ0 hβ1 hst) (pow_le_one₀ hβ0 hβ1)
    have hcomm : ∫ u in (0 : ℝ)..1, max (β ^ s - u) 0 * max (β ^ t - u) 0 =
        ∫ u in (0 : ℝ)..1, max (β ^ t - u) 0 * max (β ^ s - u) 0 :=
      intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
    rw [hcomm, hint, max_eq_right hst]
    ring
  · have hint := intervalIntegral_max_sub_mul_max_sub (pow_nonneg hβ0 s)
      (pow_le_pow_of_le_one hβ0 hβ1 hts) (pow_le_one₀ hβ0 hβ1)
    rw [hint, max_eq_left hts]
    ring

/-- `RKHS.ssKernel β` is a Mercer sequence kernel for every `0 ≤ β` with `β ≤ 1`. -/
theorem isMercerKernel_ssKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsMercerKernel (ssKernel β) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hval : ssKernel β 0 0 = 0 := congrFun (congrFun h0 0) 0
    norm_num [ssKernel_apply] at hval
  · rw [show Matrix.of (ssKernel β) = ssKernel β from rfl,
      TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}]
    refine ⟨ssKernel_symm β, fun {ι} _ v x ↦ ?_⟩
    have hcont : ∀ i : ι, Continuous (fun u : ℝ ↦ x i * max (β ^ v i - u) 0) := fun i ↦
      continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const)
    have hsum : ∑ i : ι, ∑ j : ι, star (x i) * ssKernel β (v i) (v j) * x j =
        ∫ u in (0 : ℝ)..1, (∑ i : ι, x i * max (β ^ v i - u) 0) ^ 2 := by
      have hprod : (fun u : ℝ ↦ (∑ i : ι, x i * max (β ^ v i - u) 0) ^ 2) =
          fun u : ℝ ↦ ∑ i : ι, ∑ j : ι,
            (x i * max (β ^ v i - u) 0) * (x j * max (β ^ v j - u) 0) := by
        ext u
        rw [sq, Finset.sum_mul_sum]
      rw [hprod, intervalIntegral.integral_finsetSum
        (f := fun i u ↦ ∑ j : ι, (x i * max (β ^ v i - u) 0) * (x j * max (β ^ v j - u) 0))
        fun i _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
          ∑ j : ι, (x i * max (β ^ v i - u) 0) * (x j * max (β ^ v j - u) 0)).intervalIntegrable
            0 1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun j u ↦ (x i * max (β ^ v i - u) 0) * (x j * max (β ^ v j - u) 0))
        fun j _ ↦ ((hcont i).mul (hcont j)).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ssKernel_eq_intervalIntegral hβ0 hβ1 (v i) (v j), star_trivial,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring
    rw [hsum]
    exact intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ sq_nonneg _

private lemma isStableKernel_of_abs_le_sqrt_mul {K : ℕ → ℕ → ℝ} {β : ℝ}
    (hβ1 : β < 1)
    (hK : ∀ s t : ℕ, |K s t| ≤ Real.sqrt β ^ s * Real.sqrt β ^ t) :
    IsStableKernel K := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt β := Real.sqrt_nonneg β
  have hsqrt_lt : Real.sqrt β < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hβ1)
  have hgeom : Summable (fun n : ℕ ↦ Real.sqrt β ^ n) :=
    summable_geometric_of_lt_one hsqrt_nonneg hsqrt_lt
  have hrow : ∀ t : ℕ, Summable (fun s ↦ |K t s|) := fun t ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun s ↦ hK t s)
      (hgeom.mul_left (Real.sqrt β ^ t))
  refine isStableKernel_of_summable_norm_row ⟨hrow, ?_⟩
  have hle : ∀ t : ℕ, ∑' s, |K t s| ≤ Real.sqrt β ^ t * ∑' s, Real.sqrt β ^ s := fun t ↦
    ((hrow t).tsum_le_tsum (fun s ↦ hK t s) (hgeom.mul_left (Real.sqrt β ^ t))).trans_eq
      tsum_mul_left
  exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) hle
    (hgeom.mul_right (∑' s, Real.sqrt β ^ s))

/-- `RKHS.tcKernel β` is a stable sequence kernel for every `0 ≤ β` with `β < 1`. -/
theorem isStableKernel_tcKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsStableKernel (tcKernel β) :=
  isStableKernel_of_abs_le_sqrt_mul hβ1 (abs_tcKernel_le hβ0 hβ1.le)

/-- `RKHS.dcKernel β γ` is a stable sequence kernel for every `0 ≤ β`, `β < 1`, and `|γ| ≤ 1`. -/
theorem isStableKernel_dcKernel {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hγ : |γ| ≤ 1) :
    IsStableKernel (dcKernel β γ) :=
  isStableKernel_of_abs_le_sqrt_mul hβ1 (abs_dcKernel_le hβ0 hγ)

/-- `RKHS.ssKernel β` is a stable sequence kernel for every `0 ≤ β` with `β < 1`. -/
theorem isStableKernel_ssKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsStableKernel (ssKernel β) := by
  refine isStableKernel_of_abs_le_sqrt_mul hβ1 fun s t ↦ ?_
  have hnonneg : 0 ≤ Real.sqrt β ^ s * Real.sqrt β ^ t :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg β) s) (pow_nonneg (Real.sqrt_nonneg β) t)
  exact (abs_ssKernel_le hβ0 hβ1.le s t).trans (by linarith)

/-- Every function in a sequence RKHS for `RKHS.tcKernel β` (`0 ≤ β < 1`) lies in `ℓ¹(ℕ, ℝ)`. -/
theorem memℓp_one_of_isSeqRKHS_tcKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS (tcKernel β) H) (g : H) :
    Memℓp (g : ℕ → ℝ) 1 :=
  (isStableKernel_iff_memℓp_one (isMercerKernel_tcKernel hβ0 hβ1.le) hKH).mpr
    (isStableKernel_tcKernel hβ0 hβ1) g

/-- Every function in a sequence RKHS for `RKHS.dcKernel β γ` (`0 ≤ β < 1`, `|γ| ≤ 1`) lies in
`ℓ¹(ℕ, ℝ)`. -/
theorem memℓp_one_of_isSeqRKHS_dcKernel {β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hγ : |γ| ≤ 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS (dcKernel β γ) H) (g : H) :
    Memℓp (g : ℕ → ℝ) 1 :=
  (isStableKernel_iff_memℓp_one (isMercerKernel_dcKernel hβ0 hγ) hKH).mpr
    (isStableKernel_dcKernel hβ0 hβ1 hγ) g

/-- Every function in a sequence RKHS for `RKHS.ssKernel β` (`0 ≤ β < 1`) lies in `ℓ¹(ℕ, ℝ)`. -/
theorem memℓp_one_of_isSeqRKHS_ssKernel {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hKH : IsSeqRKHS (ssKernel β) H) (g : H) :
    Memℓp (g : ℕ → ℝ) 1 :=
  (isStableKernel_iff_memℓp_one (isMercerKernel_ssKernel hβ0 hβ1.le) hKH).mpr
    (isStableKernel_ssKernel hβ0 hβ1) g

end MercerAndStable

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete Mercer witness: `RKHS.tcKernel (1 / 2)` is a Mercer sequence kernel. -/
theorem isMercerKernel_tcKernel_half : IsMercerKernel (tcKernel (1 / 2)) :=
  isMercerKernel_tcKernel (by norm_num) (by norm_num)

/-- Concrete stability witness: `RKHS.tcKernel (1 / 2)` is a stable sequence kernel. -/
theorem isStableKernel_tcKernel_half : IsStableKernel (tcKernel (1 / 2)) :=
  isStableKernel_tcKernel (by norm_num) (by norm_num)

/-- Concrete Mercer witness: `RKHS.dcKernel (1 / 2) (1 / 3)` is a Mercer sequence kernel. -/
theorem isMercerKernel_dcKernel_half_third : IsMercerKernel (dcKernel (1 / 2) (1 / 3)) :=
  isMercerKernel_dcKernel (by norm_num) (by norm_num)

/-- Concrete stability witness: `RKHS.dcKernel (1 / 2) (1 / 3)` is a stable sequence kernel. -/
theorem isStableKernel_dcKernel_half_third : IsStableKernel (dcKernel (1 / 2) (1 / 3)) :=
  isStableKernel_dcKernel (by norm_num) (by norm_num) (by norm_num)

/-- Concrete Mercer witness: `RKHS.ssKernel (1 / 2)` is a Mercer sequence kernel. -/
theorem isMercerKernel_ssKernel_half : IsMercerKernel (ssKernel (1 / 2)) :=
  isMercerKernel_ssKernel (by norm_num) (by norm_num)

/-- Concrete stability witness: `RKHS.ssKernel (1 / 2)` is a stable sequence kernel. -/
theorem isStableKernel_ssKernel_half : IsStableKernel (ssKernel (1 / 2)) :=
  isStableKernel_ssKernel (by norm_num) (by norm_num)

/-- Sharpness of `β < 1` for BIBO stability of `RKHS.tcKernel`: at `β = 1`, `RKHS.tcKernel 1`
is not stable (witnessed by the bounded constant-one input sequence). -/
theorem not_isStableKernel_tcKernel_one : ¬ IsStableKernel (tcKernel 1) := by
  intro hstab
  have hu : BddAbove (Set.range (fun s : ℕ ↦ |(1 : ℕ → ℝ) s|)) := ⟨1, by
    rintro _ ⟨s, rfl⟩
    norm_num⟩
  have hsum := (hstab 1 hu).1 0
  have heq : (fun s : ℕ ↦ (1 : ℕ → ℝ) s * tcKernel 1 0 s) = fun _ ↦ (1 : ℝ) := by
    ext s
    simp [tcKernel_apply]
  rw [heq] at hsum
  exact one_ne_zero (tendsto_const_nhds_iff.mp hsum.tendsto_atTop_zero)

/-- Sharpness of `|γ| ≤ 1` for Mercer positivity of `RKHS.dcKernel`: at `β = 1 / 2` and `γ = 2`,
`RKHS.dcKernel (1 / 2) 2` fails the `2 × 2` Cauchy–Schwarz inequality at `(0, 1)`. -/
theorem not_isMercerKernel_dcKernel_half_two : ¬ IsMercerKernel (dcKernel (1 / 2) 2) := by
  intro hM
  have hcs := hM.sq_le_diag_mul_diag 0 1
  have h00 : dcKernel (1 / 2) 2 0 0 = 1 := by
    rw [dcKernel_self, pow_zero]
  have h11 : dcKernel (1 / 2) 2 1 1 = 1 / 2 := by
    rw [dcKernel_self, pow_one]
  have h01 : dcKernel (1 / 2) 2 0 1 = 2 * Real.sqrt (1 / 2) := by
    rw [dcKernel_eq_sqrt_mul (by norm_num)]
    norm_num
    ring
  rw [h00, h11, h01] at hcs
  have hsq : (2 * Real.sqrt (1 / 2)) ^ 2 = 2 := by
    calc (2 * Real.sqrt (1 / 2)) ^ 2 = 4 * Real.sqrt (1 / 2) ^ 2 := by ring
      _ = 4 * (1 / 2) := by rw [Real.sq_sqrt (by norm_num)]
      _ = 2 := by norm_num
  rw [hsq] at hcs
  norm_num at hcs

end Witnesses

end RKHS
