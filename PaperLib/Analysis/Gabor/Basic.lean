module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

/-!
# Gabor Analysis: Wiener Shift Spaces, Time-Frequency Shifts, and Gabor Frames

Wiener amalgam space $W(L^\infty, \ell^1)$ on $\mathbb{R}$, unitary time-frequency shift operators
on $L^2(\mathbb{R}, \mathbb{C})$, Gabor systems, Gabor frames, frame sets, and canonical
symmetries (scaling, reflection, dilation, and Fourier duality).

## Main declarations

- Wiener shift space (`Gabor`): `MemWienerShiftSpace`, `integrable`, `memLp_two`, `summable_shift`,
  `summable_shift_scaled`, `const_mul`, `add`, `comp_neg`, `comp_mul_left`, `comp_div`,
  `memWienerShiftSpace_of_exp_decay`, `memWienerShiftSpace_of_inv_one_add_sq`,
  `continuous_tsum_shift_mul_exp`.
- Time-frequency shifts (`Gabor`): `translateFun`, `modulateFun`, `timeFreqShiftFun`,
  `translateLp`, `modulateLp`, `timeFreqShiftLp`, `translateLp_modulateLp_comm`,
  `dilateLinearIsometryEquiv_timeFreqShiftLp`, `fourierTransform_timeFreqShiftLp`.
- Gabor frames & witnesses (`Gabor`): `gaborSystemLp`, `IsGaborFrameLp`, `IsGaborFrame`,
  `gaborFrameSet`, `isGaborFrame_const_mul_iff`, `isGaborFrame_comp_neg_iff`,
  `isGaborFrame_comp_div_iff`, `isGaborFrame_fourier_iff`, `isGaborFrame_iff_fourier_comp_div`,
  `isGaborFrame_indicator_Ico_one_one`, `not_isGaborFrame_indicator_Ico_two_one`.
-/

public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### Partition and unimodular-exponential helpers -/

private lemma iUnion_Ico_int : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial,
    fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma lintegral_eq_tsum_Ico_int (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume = ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int]

private lemma setLIntegral_Ico_int_shift (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
  rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)) f]

private lemma sub_floor_mem_Ico (x : ℝ) : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

private lemma norm_exp_mod (b x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ) =
    ((2 * Real.pi * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### Wiener shift space `W(L∞, ℓ¹)` -/

/-- Membership in the Wiener shift space `W(L∞, ℓ¹)`: `g : ℝ → ℂ` is `AEStronglyMeasurable` and
its uniform norms on `[k, k + 1)` are dominated by a nonnegative summable sequence `w : ℤ → ℝ`. -/
def MemWienerShiftSpace (g : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable g volume ∧
    ∃ w : ℤ → ℝ, (∀ k, 0 ≤ w k) ∧ Summable w ∧
      ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k

theorem memWienerShiftSpace_def (g : ℝ → ℂ) : MemWienerShiftSpace g =
    (AEStronglyMeasurable g volume ∧ ∃ w : ℤ → ℝ, (∀ k, 0 ≤ w k) ∧ Summable w ∧
      ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k) := by rfl

@[simp, grind =] theorem memWienerShiftSpace_iff {g : ℝ → ℂ} : MemWienerShiftSpace g ↔
    AEStronglyMeasurable g volume ∧ ∃ w : ℤ → ℝ, (∀ k, 0 ≤ w k) ∧ Summable w ∧
      ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k := by rfl

/-- Functions in `W(L∞, ℓ¹)` are almost everywhere strongly measurable. -/
theorem MemWienerShiftSpace.aestronglyMeasurable {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    AEStronglyMeasurable g volume := hg.1

private lemma MemWienerShiftSpace.memLp_nat {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {n : ℕ} (hn : 1 ≤ n) : MemLp g n volume := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := hg
  have hw_pow : Summable (fun k : ℤ ↦ w k ^ n) :=
    Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (hw0 k) n) (fun k ↦ by
      rw [show w k ^ n = w k ^ (n - 1) * w k by rw [← pow_succ, Nat.sub_add_cancel hn]]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hw0 k) (hwsum.le_tsum k fun j _ ↦ hw0 j) _) (hw0 k))
      (hwsum.mul_left ((∑' j : ℤ, w j) ^ (n - 1)))
  rw [memLp_iff_eLpNorm_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
    eLpNorm_eq_eLpNorm' (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n) hmeas,
    eLpNorm']
  simp only [ENNReal.toReal_natCast]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  rw [lintegral_eq_tsum_Ico_int]
  refine (tsum_le_tsum fun k : ℤ ↦ ?_).trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (hw0 k) n) hw_pow]
    exact ENNReal.ofReal_lt_top)
  rw [setLIntegral_Ico_int_shift]
  refine (setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_).trans_eq (by
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one])
  rw [← ofReal_norm, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hbound k x hx) n)

/-- Every function in `W(L∞, ℓ¹)` is Lebesgue integrable on `ℝ`. -/
theorem MemWienerShiftSpace.integrable {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    Integrable g volume := memLp_one_iff_integrable.mp (by simpa using hg.memLp_nat le_rfl)

/-- Every function in `W(L∞, ℓ¹)` belongs to `L²(ℝ, ℂ)`. -/
theorem MemWienerShiftSpace.memLp_two {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    MemLp g 2 volume := by simpa using hg.memLp_nat (n := 2) (by omega)

private lemma MemWienerShiftSpace.exists_uniform_shift_bound {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      Summable (fun k : ℤ ↦ ‖g (t + k)‖) ∧ (∑' k : ℤ, ‖g (t + k)‖) ≤ C := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := hg
  refine ⟨∑' m : ℤ, w m, tsum_nonneg hw0, fun t ↦ ?_⟩
  let n : ℤ := ⌊t⌋
  have hshift : Summable (fun k : ℤ ↦ w (n + k)) := (Equiv.addLeft n).summable_iff.mpr hwsum
  have hle : ∀ k : ℤ, ‖g (t + k)‖ ≤ w (n + k) := fun k ↦ by
    simpa only [show (t - (n : ℝ)) + ((n + k : ℤ) : ℝ) = t + (k : ℝ) by push_cast; ring] using
      hbound (n + k) (t - n) (sub_floor_mem_Ico t)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hshift
  exact ⟨hsum, (hsum.tsum_le_tsum hle hshift).trans_eq ((Equiv.addLeft n).tsum_eq w)⟩

/-- For every `g ∈ W(L∞, ℓ¹)` and `t : ℝ`, the sequence `k ↦ ‖g (t - k)‖` is summable. -/
theorem MemWienerShiftSpace.summable_norm_shift {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (t : ℝ) : Summable (fun k : ℤ ↦ ‖g (t - k)‖) := by
  obtain ⟨_, _, h⟩ := hg.exists_uniform_shift_bound
  simpa only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, ← sub_eq_add_neg] using
    (Equiv.neg ℤ).summable_iff.mpr (h t).1

/-- For every `g ∈ W(L∞, ℓ¹)` and `t : ℝ`, the sequence `k ↦ g (t - k)` is summable. -/
theorem MemWienerShiftSpace.summable_shift {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (t : ℝ) :
    Summable (fun k : ℤ ↦ g (t - k)) := (hg.summable_norm_shift t).of_norm

/-- `W(L∞, ℓ¹)` is closed under scalar multiplication. -/
theorem MemWienerShiftSpace.const_mul {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) (c : ℂ) :
    MemWienerShiftSpace (fun x ↦ c * g x) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := hg
  exact ⟨hmeas.const_mul c, fun k ↦ ‖c‖ * w k, fun k ↦ mul_nonneg (norm_nonneg c) (hw0 k),
    hwsum.mul_left ‖c‖, fun k x hx ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound k x hx) (norm_nonneg c)⟩

/-- `W(L∞, ℓ¹)` is closed under addition. -/
theorem MemWienerShiftSpace.add {g₁ g₂ : ℝ → ℂ} (hg₁ : MemWienerShiftSpace g₁)
    (hg₂ : MemWienerShiftSpace g₂) : MemWienerShiftSpace (fun x ↦ g₁ x + g₂ x) := by
  obtain ⟨hmeas₁, w₁, hw₁0, hw₁sum, hbound₁⟩ := hg₁
  obtain ⟨hmeas₂, w₂, hw₂0, hw₂sum, hbound₂⟩ := hg₂
  exact ⟨hmeas₁.add hmeas₂, fun k ↦ w₁ k + w₂ k, fun k ↦ add_nonneg (hw₁0 k) (hw₂0 k),
    hw₁sum.add hw₂sum, fun k x hx ↦
      (norm_add_le _ _).trans (add_le_add (hbound₁ k x hx) (hbound₂ k x hx))⟩

/-- `W(L∞, ℓ¹)` is closed under reflection `x ↦ -x`. -/
theorem MemWienerShiftSpace.comp_neg {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    MemWienerShiftSpace (fun x ↦ g (-x)) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := hg
  refine ⟨hmeas.comp_quasiMeasurePreserving
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving,
    fun k ↦ w (-k) + w (-k - 1), fun k ↦ add_nonneg (hw0 _) (hw0 _),
    ((Equiv.neg ℤ).summable_iff.mpr hwsum).add
      ((Equiv.neg ℤ).summable_iff.mpr ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum)),
    fun k x hx ↦ ?_⟩
  dsimp only; rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · rw [show -((0 : ℝ) + (k : ℝ)) = (0 : ℝ) + ((-k : ℤ) : ℝ) by push_cast; ring]
    exact (hbound (-k) 0 ⟨le_rfl, zero_lt_one⟩).trans (le_add_of_nonneg_right (hw0 _))
  · rw [show -(x + (k : ℝ)) = (1 - x) + ((-k - 1 : ℤ) : ℝ) by push_cast; ring]
    exact (hbound (-k - 1) (1 - x) ⟨by linarith [hx.2], by linarith⟩).trans
      (le_add_of_nonneg_left (hw0 _))

private lemma MemWienerShiftSpace.comp_mul_left_pos {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {c : ℝ} (hc : 0 < c) : MemWienerShiftSpace (fun x ↦ g (c * x)) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := hg
  let I : ℤ → Finset ℤ := fun k ↦ Finset.Icc ⌊c * (k : ℝ)⌋ ⌊c * ((k : ℝ) + 1)⌋
  let w' : ℤ → ℝ := fun k ↦ ∑ m ∈ I k, w m
  have hw'0 : ∀ k, 0 ≤ w' k := fun k ↦ Finset.sum_nonneg fun m _ ↦ hw0 m
  refine ⟨hmeas.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hc.ne'),
    w', hw'0, ?_, fun k x hx ↦ ?_⟩
  · let N : ℕ := ⌊c⁻¹⌋₊ + 4
    refine summable_of_sum_le hw'0 (c := (N : ℝ) * ∑' m : ℤ, w m) fun s ↦ ?_
    let T : Finset ℤ := s.biUnion I
    have hswap : ∑ k ∈ s, w' k = ∑ m ∈ T, ((s.filter fun k ↦ m ∈ I k).card : ℝ) * w m :=
      calc ∑ k ∈ s, ∑ m ∈ I k, w m
          = ∑ k ∈ s, ∑ m ∈ T, if m ∈ I k then w m else 0 := Finset.sum_congr rfl fun k hk ↦ by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem I hk)]
        _ = ∑ m ∈ T, ∑ k ∈ s, if m ∈ I k then w m else 0 := Finset.sum_comm
        _ = ∑ m ∈ T, ((s.filter fun k ↦ m ∈ I k).card : ℝ) * w m := Finset.sum_congr rfl
              fun _ _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ∀ m : ℤ, (s.filter fun k ↦ m ∈ I k).card ≤ N := fun m ↦ by
      let lo : ℤ := ⌊((m : ℝ) - c) / c⌋; let hi : ℤ := ⌈((m : ℝ) + 1) / c⌉
      have hsub : (s.filter fun k ↦ m ∈ I k) ⊆ Finset.Icc lo hi := fun k hk ↦ by
        simp only [Finset.mem_filter, I, Finset.mem_Icc] at hk
        have h1' : c * (k : ℝ) - 1 < m :=
          (Int.sub_one_lt_floor _).trans_le (by exact_mod_cast hk.2.1)
        have h2' : (m : ℝ) ≤ c * ((k : ℝ) + 1) :=
          (by exact_mod_cast hk.2.2 : (m : ℝ) ≤ ⌊c * ((k : ℝ) + 1)⌋).trans (Int.floor_le _)
        exact Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by rw [div_lt_iff₀ hc]; nlinarith),
          Int.le_ceil_iff.mpr (by rw [lt_div_iff₀ hc]; nlinarith)⟩
      refine (Finset.card_le_card hsub).trans ?_; rw [Int.card_Icc]
      have hsimp : ((m : ℝ) + 1) / c - ((m : ℝ) - c) / c = c⁻¹ + 1 := by field_simp [hc.ne']; ring
      have hlt : hi + 1 - lo < (N : ℤ) + 1 := by
        exact_mod_cast (show ((hi + 1 - lo : ℤ) : ℝ) < ((N + 1 : ℕ) : ℝ) by
          simp only [N]; push_cast; linarith [Int.ceil_lt_add_one (((m : ℝ) + 1) / c),
            Int.sub_one_lt_floor (((m : ℝ) - c) / c), Nat.lt_floor_add_one c⁻¹])
      omega
    rw [hswap]
    have hle : ∑ m ∈ T, ((s.filter fun k ↦ m ∈ I k).card : ℝ) * w m ≤ (N : ℝ) * ∑ m ∈ T, w m := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard m) (hw0 m)
    exact hle.trans (mul_le_mul_of_nonneg_left (hwsum.sum_le_tsum T fun m _ ↦ hw0 m)
      (Nat.cast_nonneg N))
  · dsimp only; let m : ℤ := ⌊c * (x + k)⌋
    have hm : m ∈ I k := Finset.mem_Icc.mpr
      ⟨Int.floor_mono (by nlinarith [hx.1]), Int.floor_mono (by nlinarith [hx.2])⟩
    have hgm : ‖g (c * (x + k))‖ ≤ w m := by
      simpa only [sub_add_cancel] using hbound m (c * (x + k) - m) (sub_floor_mem_Ico _)
    exact hgm.trans (Finset.single_le_sum (fun j _ ↦ hw0 j) hm)

/-- `W(L∞, ℓ¹)` is closed under nonzero linear rescaling `x ↦ c * x`. -/
theorem MemWienerShiftSpace.comp_mul_left {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {c : ℝ} (hc : c ≠ 0) : MemWienerShiftSpace (fun x ↦ g (c * x)) := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · simpa only [neg_mul, neg_neg] using hg.comp_neg.comp_mul_left_pos (neg_pos.mpr hc_neg)
  · exact hg.comp_mul_left_pos hc_pos

/-- `W(L∞, ℓ¹)` is closed under nonzero division `x ↦ x / c`. -/
theorem MemWienerShiftSpace.comp_div {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {c : ℝ} (hc : c ≠ 0) : MemWienerShiftSpace (fun x ↦ g (x / c)) := by
  simpa only [inv_mul_eq_div] using hg.comp_mul_left (inv_ne_zero hc)

/-- For `g ∈ W(L∞, ℓ¹)` and `a > 0`, the scaled lattice sums `∑' k : ℤ, ‖g (t + a * k)‖` converge
for every `t : ℝ` and admit a uniform upper bound independent of `t`. -/
theorem MemWienerShiftSpace.summable_shift_scaled {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      Summable (fun k : ℤ ↦ ‖g (t + a * k)‖) ∧ (∑' k : ℤ, ‖g (t + a * k)‖) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := (hg.comp_mul_left ha.ne').exists_uniform_shift_bound
  exact ⟨C, hC0, fun t ↦ by
    simpa only [show ∀ k : ℤ, a * (t / a + (k : ℝ)) = t + a * (k : ℝ) from
      fun k ↦ by field_simp [ha.ne']] using hC (t / a)⟩

/-- Measurable functions with exponential decay `‖g x‖ ≤ C * exp (-γ * |x|)` (`γ > 0`) lie in
`W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_of_exp_decay {g : ℝ → ℂ} (hmeas : AEStronglyMeasurable g volume)
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hbound : ∀ x : ℝ, ‖g x‖ ≤ C * Real.exp (-γ * |x|)) :
    MemWienerShiftSpace g := by
  refine ⟨hmeas, fun k ↦ (C * Real.exp γ) * Real.exp (-γ * |(k : ℝ)|),
    fun _ ↦ by positivity, ?_, fun k x hx ↦ ?_⟩
  · refine Summable.mul_left _ (summable_int_iff_summable_nat_and_neg.mpr ?_)
    have hnat : Summable (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) := by
      rw [show (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-γ)) ^ n from
        funext fun n ↦ by rw [← Real.exp_natCast_mul]; ring_nf]
      exact summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
    exact ⟨by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat,
      by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat⟩
  · have habs : |(k : ℝ)| - 1 ≤ |x + (k : ℝ)| := by
      have htri : |(k : ℝ)| ≤ |x + (k : ℝ)| + |x| := by
        simpa [add_sub_cancel_left] using abs_sub (x + (k : ℝ)) x
      linarith [show |x| ≤ 1 by rw [abs_of_nonneg hx.1]; exact hx.2.le]
    calc ‖g (x + k)‖ ≤ C * Real.exp (-γ * |x + (k : ℝ)|) := hbound (x + k)
      _ ≤ C * Real.exp (-γ * (|(k : ℝ)| - 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC
      _ = (C * Real.exp γ) * Real.exp (-γ * |(k : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Measurable functions with inverse-quadratic decay `‖g x‖ ≤ C / (1 + x ^ 2)` lie in
`W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_of_inv_one_add_sq {g : ℝ → ℂ} (hmeas : AEStronglyMeasurable g volume)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : ℝ, ‖g x‖ ≤ C / (1 + x ^ 2)) :
    MemWienerShiftSpace g := by
  have hbase : Summable (fun k : ℤ ↦ (1 : ℝ) / (1 + (k : ℝ) ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ one_div_le_one_div_of_le (by positivity) (by linarith))
        ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)))
    exact ⟨by simpa only [Int.cast_natCast] using hnat,
      by simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat⟩
  refine ⟨hmeas, fun k ↦ C / (1 + (k : ℝ) ^ 2) + C / (1 + ((k + 1 : ℤ) : ℝ) ^ 2),
    fun _ ↦ by positivity, ?_, fun k x hx ↦ ?_⟩
  · have h1 : Summable (fun k : ℤ ↦ C / (1 + (k : ℝ) ^ 2)) := by
      simpa only [div_eq_mul_inv, one_mul] using hbase.mul_left C
    exact h1.add ((Equiv.addRight (1 : ℤ)).summable_iff.mpr h1)
  · by_cases hk : (0 : ℤ) ≤ k
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact (hbound (x + k)).trans ((div_le_div_of_nonneg_left hC (by positivity)
        (by nlinarith [hx.1])).trans (le_add_of_nonneg_right (by positivity)))
    · have hk' : ((k + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show k + 1 ≤ 0 by omega)
      have hxk : x + (k : ℝ) ≤ ((k + 1 : ℤ) : ℝ) := by push_cast; linarith [hx.2]
      exact (hbound (x + k)).trans ((div_le_div_of_nonneg_left hC (by positivity)
        (by nlinarith)).trans (le_add_of_nonneg_left (by positivity)))

/-- If `g` is continuous and belongs to `W(L∞, ℓ¹)`, then the Zak-type series
`(t, x) ↦ ∑' m : ℤ, g (t - m) * exp (2π i m x)` is jointly continuous on `ℝ × ℝ`. -/
theorem MemWienerShiftSpace.continuous_tsum_shift_mul_exp {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) :
    Continuous (fun p : ℝ × ℝ ↦
      ∑' m : ℤ, g (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * m * p.2)) := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := hg
  rw [continuous_iff_continuousAt]; intro ⟨t₀, x₀⟩
  let k₀ : ℤ := ⌊t₀⌋; let U : Set (ℝ × ℝ) := Set.Ioo (t₀ - 1) (t₀ + 1) ×ˢ Set.univ
  let u : ℤ → ℝ := fun m ↦ w (k₀ - 1 - m) + w (k₀ - m) + w (k₀ + 1 - m)
  have hu_sum : Summable u :=
    let hs := fun a : ℤ ↦ (Equiv.subLeft a).summable_iff.mpr hwsum
    ((hs (k₀ - 1)).add (hs k₀)).add (hs (k₀ + 1))
  refine (continuousOn_tsum (s := U) (u := u) (fun m ↦ (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      g (p.1 - m) * Complex.exp (2 * Real.pi * Complex.I * m * p.2)).continuousOn) hu_sum
      fun m p hp ↦ ?_).continuousAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩)
  rw [norm_mul, ← Complex.ofReal_intCast, norm_exp_mod (m : ℝ) p.2, mul_one]
  let n : ℤ := ⌊p.1⌋
  have hgn : ‖g (p.1 - m)‖ ≤ w (n - m) := by
    simpa only [show (p.1 - (n : ℝ)) + ((n - m : ℤ) : ℝ) = p.1 - (m : ℝ) by push_cast; ring] using
      hbound (n - m) (p.1 - n) (sub_floor_mem_Ico p.1)
  have hlo : k₀ - 2 < n := by exact_mod_cast (show ((k₀ - 2 : ℤ) : ℝ) < (n : ℝ) by
    push_cast; linarith [Int.floor_le t₀, Int.lt_floor_add_one p.1, hp.1.1])
  have hhi : n < k₀ + 2 := by exact_mod_cast (show (n : ℝ) < ((k₀ + 2 : ℤ) : ℝ) by
    push_cast; linarith [Int.lt_floor_add_one t₀, Int.floor_le p.1, hp.1.2])
  rcases (show n = k₀ - 1 ∨ n = k₀ ∨ n = k₀ + 1 by omega) with h | h | h <;> rw [h] at hgn
  · exact hgn.trans (by dsimp only [u]; linarith [hw0 (k₀ - m), hw0 (k₀ + 1 - m)])
  · exact hgn.trans (by dsimp only [u]; linarith [hw0 (k₀ - 1 - m), hw0 (k₀ + 1 - m)])
  · exact hgn.trans (by dsimp only [u]; linarith [hw0 (k₀ - 1 - m), hw0 (k₀ - m)])

/-! ### Time-frequency shifts on `L²(ℝ, ℂ)` -/

/-- Pointwise translation `(T_a g)(x) = g (x - a)` on `ℝ → ℂ`. -/
def translateFun (a : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := fun x ↦ g (x - a)

theorem translateFun_def (a : ℝ) (g : ℝ → ℂ) : translateFun a g = fun x ↦ g (x - a) := by rfl

@[simp, grind =] theorem translateFun_apply (a : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    translateFun a g x = g (x - a) := by rfl

/-- Pointwise modulation `(M_b g)(x) = exp (2π i b x) * g x` on `ℝ → ℂ`. -/
def modulateFun (b : ℝ) (g : ℝ → ℂ) : ℝ → ℂ :=
  fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) * g x

theorem modulateFun_def (b : ℝ) (g : ℝ → ℂ) : modulateFun b g =
    fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) * g x := by rfl

@[simp, grind =] theorem modulateFun_apply (b : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    modulateFun b g x = Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) * g x := by rfl

/-- Pointwise time-frequency shift `(M_b T_a g)(x) = exp (2π i b x) * g (x - a)`. -/
def timeFreqShiftFun (a b : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := modulateFun b (translateFun a g)

theorem timeFreqShiftFun_def (a b : ℝ) (g : ℝ → ℂ) :
    timeFreqShiftFun a b g = modulateFun b (translateFun a g) := by rfl

@[simp, grind =] theorem timeFreqShiftFun_apply (a b : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    timeFreqShiftFun a b g x =
      Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) * g (x - a) := by rfl

private lemma memLp_top_exp_mod (b : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))) ⊤
      (volume : Measure ℝ) :=
  memLp_top_of_bound (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ))).aestronglyMeasurable
    1 (.of_forall fun x ↦ (norm_exp_mod b x).le)

private def modSymbol (b : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_exp_mod b).toLp (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)))

private lemma coeFn_modSymbol (b : ℝ) : (⇑(modSymbol b) : ℝ → ℂ) =ᵐ[volume]
    fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * b * (x : ℂ)) :=
  (memLp_top_exp_mod b).coeFn_toLp

private lemma modSymbol_comp_cancel (b₁ b₂ : ℝ) (h : b₁ + b₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (p := 2) (modSymbol b₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (p := 2) (modSymbol b₂) =
        ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(modSymbol b₁ * modSymbol b₂) : ℝ → ℂ) =ᵐ[volume] fun _ : ℝ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (modSymbol b₁) (modSymbol b₂), coeFn_modSymbol b₁,
      coeFn_modSymbol b₂] with x hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, ← Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (b₁ : ℂ) * (x : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (b₂ : ℂ) * (x : ℂ) = 0 by
          have : (b₁ : ℂ) + (b₂ : ℂ) = 0 := by exact_mod_cast h
          linear_combination 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * this, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

/-- Unitary translation `T_a : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` acting a.e. by `f ↦ f (· - a)`. -/
def translateLp (a : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
    (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp))

/-- Almost-everywhere evaluation formula for `Gabor.translateLp`. -/
theorem coeFn_translateLp (a : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(translateLp a f) : ℝ → ℂ) =ᵐ[volume] translateFun a f := by
  simpa only [translateLp, translateFun_def, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_sub_right volume a)
      (measurePreserving_sub_right volume (-a)) (.of_eq (funext fun x ↦ by simp)) f

/-- Almost-everywhere evaluation of `translateLp a` on `hg.toLp g`. -/
theorem coeFn_translateLp_toLp (a : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(translateLp a (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] translateFun a g :=
  (coeFn_translateLp a (hg.toLp g)).trans
    ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)

@[simp, grind =] theorem translateLp_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp 0 f = f := Lp.ext ((coeFn_translateLp 0 f).mono fun _ hx ↦ by
  simpa only [translateFun_apply, sub_zero] using hx)

/-- Group law `T_{a₁ + a₂} = T_{a₁} ∘ T_{a₂}` on `L²(ℝ, ℂ)`. -/
theorem translateLp_add (a₁ a₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp (a₁ + a₂) f = translateLp a₁ (translateLp a₂ f) := Lp.ext (by
  filter_upwards [coeFn_translateLp (a₁ + a₂) f, coeFn_translateLp a₁ (translateLp a₂ f),
    (measurePreserving_sub_right volume a₁).quasiMeasurePreserving.ae_eq_comp
      (coeFn_translateLp a₂ f)] with x h12 h1 h2
  simp only [Function.comp_apply, translateFun_apply] at h12 h1 h2
  rw [h12, h1, h2, sub_add_eq_sub_sub])

@[simp, grind =] theorem translateLp_symm (a : ℝ) : (translateLp a).symm = translateLp (-a) :=
  LinearIsometryEquiv.ext fun f ↦ (translateLp a).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← translateLp_add, add_neg_cancel, translateLp_zero])

/-- Unitary modulation `M_b : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` acting a.e. by
`f ↦ fun x ↦ exp (2π i b x) * f x`. -/
def modulateLp (b : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (modSymbol b)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_modSymbol b).mono fun x hx ↦ by rw [hx, norm_exp_mod]) }
    (Lp.multiplicationOperator (E := ℂ) (modSymbol (-b))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (modSymbol_comp_cancel b (-b) (add_neg_cancel b))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (modSymbol_comp_cancel (-b) b (neg_add_cancel b))) f)

/-- Almost-everywhere evaluation formula for `Gabor.modulateLp`. -/
theorem coeFn_modulateLp (b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(modulateLp b f) : ℝ → ℂ) =ᵐ[volume] modulateFun b f := by
  filter_upwards [Lp.multiplicationOperator_ae (modSymbol b) f, coeFn_modSymbol b] with x hx hu
  simpa only [modulateLp, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, modulateFun_apply, smul_eq_mul, hu] using hx

/-- Almost-everywhere evaluation of `modulateLp b` on `hg.toLp g`. -/
theorem coeFn_modulateLp_toLp (b : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(modulateLp b (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] modulateFun b g := by
  filter_upwards [coeFn_modulateLp b (hg.toLp g), hg.coeFn_toLp] with x hx hg'
  simp only [modulateFun_apply] at hx ⊢; rw [hx, hg']

@[simp, grind =] theorem modulateLp_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateLp 0 f = f := Lp.ext ((coeFn_modulateLp 0 f).mono fun _ hx ↦ by
  simpa only [modulateFun_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul] using hx)

/-- Group law `M_{b₁ + b₂} = M_{b₁} ∘ M_{b₂}` on `L²(ℝ, ℂ)`. -/
theorem modulateLp_add (b₁ b₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    modulateLp (b₁ + b₂) f = modulateLp b₁ (modulateLp b₂ f) := Lp.ext (by
  filter_upwards [coeFn_modulateLp (b₁ + b₂) f, coeFn_modulateLp b₁ (modulateLp b₂ f),
    coeFn_modulateLp b₂ f] with x h12 h1 h2
  simp only [modulateFun_apply] at h12 h1 h2
  rw [h12, h1, h2, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)

@[simp, grind =] theorem modulateLp_symm (b : ℝ) : (modulateLp b).symm = modulateLp (-b) :=
  LinearIsometryEquiv.ext fun f ↦ (modulateLp b).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← modulateLp_add, add_neg_cancel, modulateLp_zero])

/-- Unitary time-frequency shift `M_b T_a : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)`. -/
def timeFreqShiftLp (a b : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (translateLp a).trans (modulateLp b)

theorem timeFreqShiftLp_def (a b : ℝ) :
    timeFreqShiftLp a b = (translateLp a).trans (modulateLp b) := by rfl

@[simp, grind =] theorem timeFreqShiftLp_apply (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp a b f = modulateLp b (translateLp a f) := by rfl

/-- Almost-everywhere evaluation formula for `Gabor.timeFreqShiftLp`. -/
theorem coeFn_timeFreqShiftLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(timeFreqShiftLp a b f) : ℝ → ℂ) =ᵐ[volume] timeFreqShiftFun a b f := by
  filter_upwards [coeFn_modulateLp b (translateLp a f), coeFn_translateLp a f] with x hm ht
  simp only [timeFreqShiftLp_apply, modulateFun_apply, translateFun_apply,
    timeFreqShiftFun_apply] at hm ht ⊢; rw [hm, ht]

/-- Almost-everywhere evaluation of `timeFreqShiftLp a b` on `hg.toLp g`. -/
theorem coeFn_timeFreqShiftLp_toLp (a b : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(timeFreqShiftLp a b (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] timeFreqShiftFun a b g := by
  filter_upwards [coeFn_modulateLp b (translateLp a (hg.toLp g)),
    coeFn_translateLp_toLp a hg] with x hm ht
  simp only [timeFreqShiftLp_apply, modulateFun_apply, translateFun_apply,
    timeFreqShiftFun_apply] at hm ht ⊢; rw [hm, ht]

/-- Evaluating `timeFreqShiftLp` at `(0, 0)` acts as the identity. -/
theorem timeFreqShiftLp_zero_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp 0 0 f = f := by simp [timeFreqShiftLp_apply]

/-- Weyl commutation relation `T_a M_b = exp (-2π i a b) • M_b T_a` on `L²(ℝ, ℂ)`. -/
theorem translateLp_modulateLp_comm (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    translateLp a (modulateLp b f) =
      Complex.exp (-2 * Real.pi * Complex.I * a * b) • timeFreqShiftLp a b f := Lp.ext (by
  filter_upwards [coeFn_translateLp a (modulateLp b f),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_modulateLp b f),
    Lp.coeFn_smul (Complex.exp (-2 * Real.pi * Complex.I * a * b)) (timeFreqShiftLp a b f),
    coeFn_timeFreqShiftLp a b f] with x htr hmod hsmul htfs
  simp only [Function.comp_apply, translateFun_apply, modulateFun_apply, Pi.smul_apply,
    smul_eq_mul, timeFreqShiftFun_apply] at htr hmod hsmul htfs
  rw [htr, hmod, hsmul, htfs, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)

/-- Intertwining of unitary `L²` dilation (`MeasureTheory.Lp.dilateLinearIsometryEquiv`) with
time-frequency shifts: `D_c (M_b T_a f) = M_{c b} T_{a / c} (D_c f)`. -/
theorem dilateLinearIsometryEquiv_timeFreqShiftLp {c : ℝ} (hc : c ≠ 0) (a b : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (timeFreqShiftLp a b f) =
      timeFreqShiftLp (a / c) (c * b) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) := Lp.ext (by
  have hqmp_c := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc
  have hqmp_t := (measurePreserving_sub_right (volume : Measure ℝ) (a / c)).quasiMeasurePreserving
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc (timeFreqShiftLp a b f),
    hqmp_c.ae_eq_comp (coeFn_timeFreqShiftLp a b f),
    coeFn_timeFreqShiftLp (a / c) (c * b) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f),
    hqmp_t.ae_eq_comp (Lp.coeFn_dilateLinearIsometryEquiv c hc f)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, timeFreqShiftFun_apply, smul_eq_mul,
    Complex.real_smul] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, show c * (x - a / c) = c * x - a by field_simp [hc],
    show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * ((c * x : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((c * b : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]; ring)

private lemma fourier_timeFreqShiftFun (a b : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (timeFreqShiftFun a b f) ξ =
      Complex.exp (2 * Real.pi * Complex.I * a * b) * timeFreqShiftFun b (-a) (𝓕 f) ξ := by
  simp only [Real.fourier_eq', timeFreqShiftFun_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  rw [← integral_add_right_eq_self _ a, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_); simp only [add_sub_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add,
    show (↑(-2 * Real.pi * (ξ * (y + a))) * Complex.I +
      2 * Real.pi * Complex.I * b * ↑(y + a) : ℂ) =
      2 * Real.pi * Complex.I * a * b + (2 * Real.pi * Complex.I * ↑(-a : ℝ) * ξ +
        ↑(-2 * Real.pi * ((ξ - b) * y)) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_add]; ring

/-- Fourier intertwining on `L²(ℝ, ℂ)`:
`𝓕 (M_b T_a f) = exp (2π i a b) • M_{-a} T_b (𝓕 f)`. -/
theorem fourierTransform_timeFreqShiftLp (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (timeFreqShiftLp a b f) =
      Complex.exp (2 * Real.pi * Complex.I * a * b) •
        timeFreqShiftLp b (-a) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  refine DenseRange.induction_on (p := fun g : Lp ℂ 2 (volume : Measure ℝ) ↦
      Lp.fourierTransformₗᵢ ℝ ℂ (timeFreqShiftLp a b g) =
        Complex.exp (2 * Real.pi * Complex.I * a * b) •
          timeFreqShiftLp b (-a) (Lp.fourierTransformₗᵢ ℝ ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ1 : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ2 : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 two_ne_zero volume
  have htr2 : MemLp (translateFun a φ) 2 volume :=
    hφ2.comp_measurePreserving (measurePreserving_sub_right volume a)
  have htfs_int : Integrable (timeFreqShiftFun a b φ) volume :=
    (hφ1.comp_sub_right a).norm.mono'
      ((memLp_top_exp_mod b).aestronglyMeasurable.mul (hφ1.comp_sub_right a).aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [norm_exp_mod])
  have htfs_mem : MemLp (timeFreqShiftFun a b φ) 2 volume :=
    htr2.norm.mono' ((memLp_top_exp_mod b).aestronglyMeasurable.mul htr2.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [norm_exp_mod])
  apply Lp.ext
  rw [show φ.toLp 2 volume = hφ2.toLp φ from φ.toLp_of_ne_zero two_ne_zero,
    Lp.ext ((coeFn_timeFreqShiftLp_toLp a b hφ2).trans htfs_mem.coeFn_toLp.symm),
    show Lp.fourierTransformₗᵢ ℝ ℂ (hφ2.toLp φ) =
      (hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ)) from
      Lp.ext ((hφ1.coeFn_fourier_toLp hφ2).trans (hφ1.memLp_fourier_two hφ2).coeFn_toLp.symm)]
  filter_upwards [htfs_int.coeFn_fourier_toLp htfs_mem,
    Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * a * b))
      (timeFreqShiftLp b (-a) ((hφ1.memLp_fourier_two hφ2).toLp (𝓕 (φ : ℝ → ℂ)))),
    coeFn_timeFreqShiftLp_toLp b (-a) (hφ1.memLp_fourier_two hφ2)] with ξ hξ1 hξ2 hξ3
  simp only [Pi.smul_apply, smul_eq_mul] at hξ2
  change ⇑(𝓕 (htfs_mem.toLp (timeFreqShiftFun a b φ)) : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
  rw [hξ1, hξ2, hξ3]; exact fourier_timeFreqShiftFun a b φ ξ

/-! ### Gabor systems, Gabor frames, and frame sets -/

/-- The Gabor system `{(M_{β m} T_{α k} g)}_{(k, m) ∈ ℤ × ℤ}` in `L²(ℝ, ℂ)`. -/
def gaborSystemLp (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) :=
  fun km ↦ timeFreqShiftLp (α * km.1) (β * km.2) g

theorem gaborSystemLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    gaborSystemLp g α β = fun km ↦ timeFreqShiftLp (α * km.1) (β * km.2) g := by rfl

@[simp, grind =] theorem gaborSystemLp_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (km : ℤ × ℤ) : gaborSystemLp g α β km = timeFreqShiftLp (α * km.1) (β * km.2) g := by rfl

/-- Predicate that `gaborSystemLp g α β` forms a Hilbert frame of `L²(ℝ, ℂ)`. -/
def IsGaborFrameLp (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : Prop :=
  ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B

theorem isGaborFrameLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : IsGaborFrameLp g α β =
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B := by rfl

@[simp, grind =] theorem isGaborFrameLp_iff {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} :
    IsGaborFrameLp g α β ↔
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B := by rfl

/-- Predicate that `g : ℝ → ℂ` lies in `L²(ℝ, ℂ)` and generates a Gabor frame at `(α, β)`. -/
def IsGaborFrame (g : ℝ → ℂ) (α β : ℝ) : Prop :=
  ∃ hg : MemLp g 2 volume, IsGaborFrameLp (hg.toLp g) α β

theorem isGaborFrame_def (g : ℝ → ℂ) (α β : ℝ) :
    IsGaborFrame g α β = ∃ hg : MemLp g 2 volume, IsGaborFrameLp (hg.toLp g) α β := by rfl

@[simp, grind =] theorem isGaborFrame_iff {g : ℝ → ℂ} {α β : ℝ} :
    IsGaborFrame g α β ↔ ∃ hg : MemLp g 2 volume, IsGaborFrameLp (hg.toLp g) α β := by rfl

/-- Every Gabor frame window lies in `L²(ℝ, ℂ)`. -/
theorem IsGaborFrame.memLp_two {g : ℝ → ℂ} {α β : ℝ} (hg : IsGaborFrame g α β) :
    MemLp g 2 volume := hg.1

/-- The Gabor frame set `ℱ(g) = {(α, β) ∈ ℝ₊² : 𝒢(g, α, β) is a frame}`. -/
def gaborFrameSet (g : ℝ → ℂ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ IsGaborFrame g p.1 p.2}

theorem gaborFrameSet_def (g : ℝ → ℂ) :
    gaborFrameSet g = {p | 0 < p.1 ∧ 0 < p.2 ∧ IsGaborFrame g p.1 p.2} := by rfl

@[simp, grind =] theorem mem_gaborFrameSet_iff {g : ℝ → ℂ} {p : ℝ × ℝ} :
    p ∈ gaborFrameSet g ↔ 0 < p.1 ∧ 0 < p.2 ∧ IsGaborFrame g p.1 p.2 := by rfl

/-- Almost-everywhere equal windows have identical Gabor frame properties. -/
theorem isGaborFrame_congr_ae {g₁ g₂ : ℝ → ℂ} (h : g₁ =ᵐ[volume] g₂) (α β : ℝ) :
    IsGaborFrame g₁ α β ↔ IsGaborFrame g₂ α β :=
  ⟨fun ⟨hg₁, hf⟩ ↦ ⟨hg₁.ae_eq h, by rwa [← MemLp.toLp_congr hg₁ (hg₁.ae_eq h) h]⟩,
    fun ⟨hg₂, hf⟩ ↦ ⟨hg₂.ae_eq h.symm, by rwa [MemLp.toLp_congr (hg₂.ae_eq h.symm) hg₂ h]⟩⟩

private def unitIndicatorLp (a : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico a (a + 1)) measurableSet_Ico
    (by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

private lemma norm_unitIndicatorLp (a : ℝ) : ‖unitIndicatorLp a‖ = 1 := by
  rw [unitIndicatorLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real, Real.volume_Ico]

/-- The zero `L²` function never generates a Gabor frame. -/
theorem IsGaborFrameLp.ne_zero {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : g ≠ 0 := by
  rintro rfl; obtain ⟨_, _, hframe⟩ := hf
  have hf0 : unitIndicatorLp 0 = 0 :=
    hframe.eq_zero_of_forall_inner_eq_zero fun km ↦ by simp [gaborSystemLp_apply]
  have h1 := norm_unitIndicatorLp 0; rw [hf0, norm_zero] at h1; exact zero_ne_one h1

/-- The zero function on `ℝ` never generates a Gabor frame. -/
theorem IsGaborFrame.ne_zero {g : ℝ → ℂ} {α β : ℝ} (hf : IsGaborFrame g α β) : g ≠ 0 := by
  rintro rfl; obtain ⟨_, hframe⟩ := hf; exact hframe.ne_zero (by simp)

/-- Negative witness: `0 : ℝ → ℂ` is not a Gabor frame window for any `(α, β)`. -/
theorem not_isGaborFrame_zero (α β : ℝ) : ¬ IsGaborFrame (0 : ℝ → ℂ) α β := fun h ↦ h.ne_zero rfl

/-! ### Canonical frame invariances -/

private lemma isHilbertFrame_unit_smul_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ u i • v i) A B ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪u i • v i, x⟫_ℂ‖ ^ 2 = ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

private lemma isHilbertFrame_const_smul_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {c : ℂ} (hc : c ≠ 0) {A B : ℝ} :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ c • v i) (‖c‖ ^ 2 * A) (‖c‖ ^ 2 * B) ↔
      InnerProductSpace.IsHilbertFrame ℂ v A B := by
  have hc2 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  simp only [InnerProductSpace.isHilbertFrame_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪c • v i, x⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪v i, x⟫_ℂ‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow],
    summable_mul_left_iff hc2.ne', tsum_mul_left, mul_assoc,
    mul_pos_iff_of_pos_left hc2, mul_le_mul_iff_right₀ hc2]

/-- Scaling an `L²` window by a nonzero complex constant preserves `IsGaborFrameLp`. -/
theorem isGaborFrameLp_smul_iff {c : ℂ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ))
    (α β : ℝ) : IsGaborFrameLp (c • g) α β ↔ IsGaborFrameLp g α β := by
  have hc2 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
  rw [isGaborFrameLp_iff, isGaborFrameLp_iff,
    show gaborSystemLp (c • g) α β = fun km ↦ c • gaborSystemLp g α β km from
      funext fun km ↦ by simp only [gaborSystemLp_apply, map_smul]]
  exact ⟨fun ⟨A, B, h⟩ ↦ ⟨A / ‖c‖ ^ 2, B / ‖c‖ ^ 2,
      (isHilbertFrame_const_smul_iff hc).mp (by simpa only [mul_div_cancel₀ _ hc2.ne'] using h)⟩,
    fun ⟨A, B, h⟩ ↦ ⟨‖c‖ ^ 2 * A, ‖c‖ ^ 2 * B, (isHilbertFrame_const_smul_iff hc).mpr h⟩⟩

/-- Scaling a window `g : ℝ → ℂ` by a nonzero complex constant preserves `IsGaborFrame`. -/
theorem isGaborFrame_const_mul_iff {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (α β : ℝ) :
    IsGaborFrame (fun x ↦ c * g x) α β ↔ IsGaborFrame g α β := by
  have htoLp : ∀ (hg : MemLp g 2 volume) (hcg : MemLp (fun x ↦ c * g x) 2 volume),
      hcg.toLp (fun x ↦ c * g x) = c • hg.toLp g := fun hg hcg ↦ Lp.ext (by
    filter_upwards [hcg.coeFn_toLp, Lp.coeFn_smul c (hg.toLp g), hg.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2; rw [h1, h2, h3])
  refine ⟨fun ⟨hcg, hf⟩ ↦ ?_, fun ⟨hg, hf⟩ ↦ ⟨hg.const_smul c, by
    rwa [htoLp hg (hg.const_smul c), isGaborFrameLp_smul_iff hc]⟩⟩
  have hg : MemLp g 2 volume :=
    (hcg.const_smul c⁻¹).ae_eq (.of_forall fun x ↦ by simp [inv_mul_cancel_left₀ hc])
  exact ⟨hg, by rwa [htoLp hg hcg, isGaborFrameLp_smul_iff hc] at hf⟩

private lemma isGaborFrameLp_neg_neg (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    IsGaborFrameLp g (-α) (-β) ↔ IsGaborFrameLp g α β := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  have hcomp : gaborSystemLp g (-α) (-β) = gaborSystemLp g α β ∘ σ :=
    funext fun ⟨k, m⟩ ↦ by simp [σ, gaborSystemLp_apply, mul_neg, neg_mul]
  simp only [isGaborFrameLp_iff, hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Unitary dilation invariance: `IsGaborFrameLp (D_c g) α β ↔ IsGaborFrameLp g (c * α) (β / c)`. -/
theorem isGaborFrameLp_dilate_iff {c : ℝ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ))
    (α β : ℝ) :
    IsGaborFrameLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β ↔
      IsGaborFrameLp g (c * α) (β / c) := by
  have hmap : gaborSystemLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β =
      fun km ↦ Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (gaborSystemLp g (c * α) (β / c) km) :=
    funext fun ⟨k, m⟩ ↦ by
      simp only [gaborSystemLp_apply, dilateLinearIsometryEquiv_timeFreqShiftLp hc]
      rw [show c * α * (k : ℝ) / c = α * (k : ℝ) by field_simp [hc],
        show c * (β / c * (m : ℝ)) = β * (m : ℝ) by field_simp [hc]]
  simp only [isGaborFrameLp_iff, hmap,
    InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff]

/-- Dilation invariance: `IsGaborFrame (fun x ↦ g (c * x)) α β ↔ IsGaborFrame g (c * α) (β / c)`. -/
theorem isGaborFrame_comp_mul_iff {c : ℝ} (hc : c ≠ 0) (g : ℝ → ℂ) (α β : ℝ) :
    IsGaborFrame (fun x ↦ g (c * x)) α β ↔ IsGaborFrame g (c * α) (β / c) := by
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  let s : ℂ := ((|c| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  rw [← isGaborFrame_const_mul_iff hs]
  have htoLp : ∀ (hg : MemLp g 2 volume) (hgc : MemLp (fun x ↦ s * g (c * x)) 2 volume),
      hgc.toLp (fun x ↦ s * g (c * x)) = Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (hg.toLp g) :=
    fun hg hgc ↦ Lp.ext (by
      filter_upwards [hgc.coeFn_toLp, Lp.coeFn_dilateLinearIsometryEquiv c hc (hg.toLp g),
        (Measure.quasiMeasurePreserving_smul volume hc).ae_eq_comp hg.coeFn_toLp] with x h1 h2 h3
      simp only [Function.comp_apply, smul_eq_mul, Complex.real_smul, hfin, s] at h1 h2 h3 ⊢
      rw [h1, h2, h3])
  refine ⟨fun ⟨hgc, hf⟩ ↦ ?_, fun ⟨hg, hf⟩ ↦ ?_⟩
  · have hg : MemLp g 2 volume :=
      (hgc.unitaryDilate (inv_ne_zero hc)).ae_eq (.of_forall fun x ↦ by
        simp only [hfin, smul_eq_mul, Complex.real_smul, s]
        have habs : 0 < |c| := abs_pos.mpr hc
        rw [← mul_assoc, ← Complex.ofReal_mul, abs_inv, Real.inv_rpow habs.le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos habs _).ne', Complex.ofReal_one, one_mul,
          mul_inv_cancel_left₀ hc])
    exact ⟨hg, by rwa [htoLp hg hgc, isGaborFrameLp_dilate_iff hc] at hf⟩
  · have hgc : MemLp (fun x ↦ s * g (c * x)) 2 volume := by
      simpa only [hfin, smul_eq_mul, Complex.real_smul, s] using hg.unitaryDilate hc
    exact ⟨hgc, by rwa [htoLp hg hgc, isGaborFrameLp_dilate_iff hc]⟩

/-- Reflection invariance: `IsGaborFrame (fun x ↦ g (-x)) α β ↔ IsGaborFrame g α β`. -/
theorem isGaborFrame_comp_neg_iff (g : ℝ → ℂ) (α β : ℝ) :
    IsGaborFrame (fun x ↦ g (-x)) α β ↔ IsGaborFrame g α β := by
  have h := isGaborFrame_comp_mul_iff (c := -1) (by norm_num) g α β
  simp only [neg_one_mul, div_neg, div_one] at h
  rw [h]; exact exists_congr fun hg ↦ isGaborFrameLp_neg_neg (hg.toLp g) α β

/-- Dilation normalization to unit modulation step: for `0 < β`,
`IsGaborFrame g α β ↔ IsGaborFrame (fun x ↦ g (x / β)) (α * β) 1`. -/
theorem isGaborFrame_comp_div_iff {β : ℝ} (hβ : 0 < β) (g : ℝ → ℂ) (α : ℝ) :
    IsGaborFrame g α β ↔ IsGaborFrame (fun x ↦ g (x / β)) (α * β) 1 := by
  have h := isGaborFrame_comp_mul_iff (inv_ne_zero hβ.ne') g (α * β) 1
  simp only [inv_mul_eq_div, div_inv_eq_mul, one_mul, mul_div_cancel_right₀ _ hβ.ne'] at h
  exact h.symm

/-- Fourier duality on `L²(ℝ, ℂ)`: `IsGaborFrameLp g α β ↔ IsGaborFrameLp (𝓕 g) β α`. -/
theorem isGaborFrameLp_fourier_iff (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    IsGaborFrameLp g α β ↔ IsGaborFrameLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun km ↦ (km.2, -km.1), invFun := fun km ↦ (-km.2, km.1),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  let u : ℤ × ℤ → ℂ := fun km ↦ Complex.exp (2 * Real.pi * Complex.I * (α * km.1) * (β * km.2))
  have hu : ∀ km : ℤ × ℤ, ‖u km‖ = 1 := fun km ↦ by
    simpa only [u, Complex.ofReal_mul, Complex.ofReal_intCast] using
      norm_exp_mod (α * km.1) (β * km.2)
  have hmap : (fun km ↦ Lp.fourierTransformₗᵢ ℝ ℂ (gaborSystemLp g α β km)) =
      fun km ↦ u km • (gaborSystemLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α ∘ σ) km :=
    funext fun ⟨k, m⟩ ↦ by
      simp only [gaborSystemLp_apply, Function.comp_apply, σ, Equiv.coe_fn_mk,
        fourierTransform_timeFreqShiftLp, u, Int.cast_neg, mul_neg]; push_cast; rfl
  simp only [isGaborFrameLp_iff]; refine exists₂_congr fun A B ↦ ?_
  rw [← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff (Lp.fourierTransformₗᵢ ℝ ℂ),
    hmap, isHilbertFrame_unit_smul_iff hu, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Fourier duality for windows in `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`:
`IsGaborFrame g α β ↔ IsGaborFrame (𝓕 g) β α`. -/
theorem isGaborFrame_fourier_iff {g : ℝ → ℂ} (hg₁ : Integrable g volume)
    (hg₂ : MemLp g 2 volume) (α β : ℝ) : IsGaborFrame g α β ↔ IsGaborFrame (𝓕 g) β α := by
  have hFg₂ : MemLp (𝓕 g) 2 volume := hg₁.memLp_fourier_two hg₂
  have htoLp : Lp.fourierTransformₗᵢ ℝ ℂ (hg₂.toLp g) = hFg₂.toLp (𝓕 g) :=
    Lp.ext ((hg₁.coeFn_fourier_toLp hg₂).trans hFg₂.coeFn_toLp.symm)
  refine ⟨fun ⟨hg₂', hf⟩ ↦ ⟨hFg₂, ?_⟩, fun ⟨hFg₂', hf⟩ ↦ ⟨hg₂, ?_⟩⟩
  · rwa [MemLp.toLp_congr hg₂' hg₂ .rfl, isGaborFrameLp_fourier_iff, htoLp] at hf
  · rwa [MemLp.toLp_congr hFg₂' hFg₂ .rfl, ← htoLp, ← isGaborFrameLp_fourier_iff] at hf

/-- Combined Fourier duality and dilation normalization: if `g ∈ L¹ ∩ L²`, `0 < α`, `c ≠ 0`, and
`∀ ξ, 𝓕 g ξ = c * h ξ`, then `IsGaborFrame g α β ↔ IsGaborFrame (fun ξ ↦ h (ξ / α)) (α * β) 1`. -/
theorem isGaborFrame_iff_fourier_comp_div {g h : ℝ → ℂ} (hg₁ : Integrable g volume)
    (hg₂ : MemLp g 2 volume) {α : ℝ} {c : ℂ} (hα : 0 < α) (hc : c ≠ 0)
    (hF : ∀ ξ : ℝ, 𝓕 g ξ = c * h ξ) (β : ℝ) :
    IsGaborFrame g α β ↔ IsGaborFrame (fun ξ ↦ h (ξ / α)) (α * β) 1 := by
  rw [isGaborFrame_fourier_iff hg₁ hg₂, show 𝓕 g = fun ξ ↦ c * h ξ from funext hF,
    isGaborFrame_const_mul_iff hc, isGaborFrame_comp_div_iff hα, mul_comm β α]

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Positive witness: `1_{[0, 1)}` belongs to `W(L∞, ℓ¹)`. -/
theorem memWienerShiftSpace_indicator_Ico :
    MemWienerShiftSpace (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) := by
  refine ⟨aestronglyMeasurable_const.indicator measurableSet_Ico,
    fun k ↦ if k = 0 then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all, fun k x hx ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; simp [Set.indicator_of_mem hx]
  · have hnot : x + (k : ℝ) ∉ Set.Ico (0 : ℝ) 1 := fun ⟨_, _⟩ ↦ by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hx.2])
      have h2' : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hx.1])
      omega
    simp [hk, Set.indicator_of_notMem hnot]

/-- Negative witness: the constant function `1` does not belong to `W(L∞, ℓ¹)`. -/
theorem not_memWienerShiftSpace_const_one : ¬ MemWienerShiftSpace (fun _ : ℝ ↦ (1 : ℂ)) := by
  rintro ⟨_, w, _, hwsum, hbound⟩
  have hnat : Tendsto (fun n : ℕ ↦ w n) atTop (nhds 0) :=
    hwsum.tendsto_cofinite_zero.comp
      (Int.ofNat_injective.tendsto_cofinite.mono_left Nat.cofinite_eq_atTop.symm.le)
  linarith [ge_of_tendsto' hnat fun n ↦ by simpa using hbound n 0 ⟨le_rfl, zero_lt_one⟩]

/-- Positive witness: `1_{[0, 1)}` generates a Parseval Gabor frame at lattice `(1, 1)`. -/
theorem isGaborFrame_indicator_Ico_one_one :
    IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 1 := by
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  have hg : MemLp g 2 volume := memWienerShiftSpace_indicator_Ico.memLp_two
  refine ⟨hg, 1, 1, InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩⟩
  have hinner : ∀ (k m : ℤ), ⟪gaborSystemLp (hg.toLp g) 1 1 (k, m), f⟫_ℂ =
      AddCircle.fourierCoeffOn (show (k : ℝ) < (k : ℝ) + 1 by linarith) f m := fun k m ↦ by
    rw [gaborSystemLp_apply, one_mul, one_mul, L2.inner_def, AddCircle.fourierCoeffOn_eq_integral]
    simp only [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, one_div_one, one_smul]
    rw [intervalIntegral.integral_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1),
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc, ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (k : ℝ) (m : ℝ) hg] with x hx
    simp only [RCLike.inner_apply, hx, timeFreqShiftFun_apply, g, Set.indicator_apply, Set.mem_Ico]
    have hmem : (0 ≤ x - (k : ℝ) ∧ x - (k : ℝ) < 1) ↔ ((k : ℝ) ≤ x ∧ x < (k : ℝ) + 1) := by
      constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
    by_cases hxk : (k : ℝ) ≤ x ∧ x < (k : ℝ) + 1
    · simp only [hxk, hmem.mpr hxk, and_self, ↓reduceIte, mul_one, smul_eq_mul]
      rw [mul_comm]; congr 1; rw [AddCircle.fourier_coe_apply, ← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg]
      push_cast; simp
    · simp only [hxk, mt hmem.mp hxk, ↓reduceIte, mul_zero, map_zero]
  have hrow : ∀ k : ℤ, HasSum (fun m : ℤ ↦ ‖⟪gaborSystemLp (hg.toLp g) 1 1 (k, m), f⟫_ℂ‖ ^ 2)
      (∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖f x‖ ^ 2 ∂volume) := fun k ↦ by
    have hklt : (k : ℝ) < (k : ℝ) + 1 := by linarith
    have hP := AddCircle.hasSum_sq_fourierCoeffOn hklt ((Lp.memLp f).restrict (Set.Ioc (k : ℝ)
        ((k : ℝ) + 1)))
    simp only [show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, inv_one, one_smul] at hP
    rw [intervalIntegral.integral_of_le hklt.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
    simpa only [hinner] using hP
  have houter : HasSum (fun k : ℤ ↦ ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖f x‖ ^ 2 ∂volume)
      (‖f‖ ^ 2) := by
    have hs := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int
      (Lp.memLp f).norm.integrable_sq.integrableOn
    rw [iUnion_Ico_int, Measure.restrict_univ] at hs
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    rwa [show ∫ x : ℝ, ‖f x‖ ^ 2 ∂volume = ‖f‖ ^ 2 by
      simpa only [inner_self_eq_norm_sq] using h.symm] at hs
  have hsum_prod : Summable (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp (hg.toLp g) 1 1 km, f⟫_ℂ‖ ^ 2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun k ↦ (hrow k).summable,
      by simpa only [fun k ↦ (hrow k).tsum_eq] using houter.summable⟩
  have htsum : ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp (hg.toLp g) 1 1 km, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [hsum_prod.tsum_prod]; simp_rw [(hrow _).tsum_eq]; exact houter.tsum_eq
  exact ⟨hsum_prod, by rw [one_mul, htsum], by rw [one_mul, htsum]⟩

/-- Positive witness for `gaborFrameSet`: `(1, 1) ∈ gaborFrameSet 1_{[0, 1)}`. -/
theorem mem_gaborFrameSet_indicator_Ico :
    (1, 1) ∈ gaborFrameSet (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) :=
  ⟨zero_lt_one, zero_lt_one, isGaborFrame_indicator_Ico_one_one⟩

/-- Negative witness: `1_{[0, 1)}` is not a Gabor frame at `(2, 1)` because `1_{[1, 2)}` is
nonzero and orthogonal to every atom. -/
theorem not_isGaborFrame_indicator_Ico_two_one :
    ¬ IsGaborFrame (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 1 := by
  rintro ⟨hg, _, _, hframe⟩
  have hf_zero : unitIndicatorLp 1 = 0 := hframe.eq_zero_of_forall_inner_eq_zero fun ⟨k, m⟩ ↦ by
    rw [gaborSystemLp_apply, L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp_toLp (2 * (k : ℝ)) (1 * (m : ℝ)) hg,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ico (a := (1 : ℝ)) (b := 1 + 1))
        (hμs := by rw [Real.volume_Ico, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top)
        (c := (1 : ℂ))] with x hx hf
    simp only [Pi.zero_apply, RCLike.inner_apply, hx, show (unitIndicatorLp 1 : ℝ → ℂ) x =
      (Set.Ico (1 : ℝ) (1 + 1)).indicator (fun _ ↦ (1 : ℂ)) x from hf,
      timeFreqShiftFun_apply, Set.indicator_apply, Set.mem_Ico]
    by_cases hx12 : (1 : ℝ) ≤ x ∧ x < 1 + 1
    · have hnot : ¬ (0 ≤ x - 2 * (k : ℝ) ∧ x - 2 * (k : ℝ) < 1) := fun ⟨_, _⟩ ↦ by
        have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < (k : ℝ) by linarith)
        have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
        omega
      simp only [hnot, ↓reduceIte, mul_zero, map_zero]
    · simp only [hx12, ↓reduceIte, zero_mul]
  have h1 := norm_unitIndicatorLp 1; rw [hf_zero, norm_zero] at h1; exact zero_ne_one h1

end Gabor
