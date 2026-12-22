module

public import PaperLib.Analysis.Fourier.MatrixWiener
public import PaperLib.Analysis.Gabor.GaussianWindow
public import PaperLib.Analysis.Gabor.ShiftInvariant.Periodization

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Decay

/-!
# Gabor Shift-Invariant Spaces: Fourier Stability and Mutual Independence

Fourier nonvanishing characterization of stable integer shifts across all `1 ≤ p ≤ ∞` on `W₀`,
mutual independence of finitely many generators via matrix Wiener invertibility, and examples and
counterexamples.

## Main declarations

- Fourier characterization (`Gabor`): `hasStableShiftsLp_iff_fourier_ne_zero`,
  `hasStableIntegerShifts_iff_fourier_ne_zero`, `hasStableIntegerShifts_of_hasStableShiftsLp`,
  `hasStableScaledShifts_iff_fourier_ne_zero`.
- Multi-generator mutual independence (`Gabor`): `AreMutuallyIndependent`,
  `areMutuallyIndependent_def`, `areMutuallyIndependent_iff`,
  `areMutuallyIndependent_of_fourier_linearIndependent`.
- Examples and counterexamples (`Gabor`): `isContWiener_gaussianWindow`,
  `hasStableIntegerShifts_gaussianWindow`, `not_hasStableShiftsLp_zero`,
  `not_hasStableIntegerShifts_zero`, `not_hasStableIntegerShifts_gaussianWindow_sub_translate`,
  `areMutuallyIndependent_finOne_gaussianWindow`,
  `areMutuallyIndependent_finTwo_gaussianWindow`, `not_areMutuallyIndependent_duplicate`.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate ComplexOrder

namespace Gabor

/-! ### Private normalization and shift-bound helpers -/

private lemma sub_floor_mem_Ico_si'' (x : ℝ) : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

private lemma bddAbove_image_norm_of_mem_range'' {c : ℤ → ℂ}
    (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖c n‖ ≤ M := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨max 0 C, le_max_left 0 C, fun n ↦ (hC ⟨n, rfl⟩).trans (le_max_right 0 C)⟩

private lemma uniform_shift_bound_of_majorant'' {g : ℝ → ℂ} {w : ℤ → ℝ}
    (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖g (t - k)‖) ∧ (∑' k : ℤ, ‖g (t - k)‖) ≤ ∑' m : ℤ, w m := by
  let n : ℤ := ⌊t⌋
  have hshift : Summable (fun k : ℤ ↦ w (n - k)) := (Equiv.subLeft n).summable_iff.mpr hwsum
  have hle : ∀ k : ℤ, ‖g (t - k)‖ ≤ w (n - k) := fun k ↦ by
    simpa only [show (t - (n : ℝ)) + ((n - k : ℤ) : ℝ) = t - (k : ℝ) by push_cast; ring] using
      hbound (n - k) (t - n) (sub_floor_mem_Ico_si'' t)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hshift
  exact ⟨hsum, (hsum.tsum_le_tsum hle hshift).trans_eq ((Equiv.subLeft n).tsum_eq w)⟩

private lemma norm_exp_two_pi_I'' (a : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) = ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_shiftSeries_le'' {g : ℝ → ℂ} {w : ℤ → ℝ} (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k)
    {c : ℤ → ℂ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n : ℤ, ‖c n‖ ≤ M) (x : ℝ) :
    ‖shiftSeries g c x‖ ≤ M * ∑' k : ℤ, w k := by
  have hsub := uniform_shift_bound_of_majorant'' hwsum hbound x
  have hterm : Summable fun n : ℤ ↦ ‖c n‖ * ‖g (x - n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)) (hsub.1.mul_left M)
  have hterm' : Summable fun n : ℤ ↦ ‖c n * g (x - n)‖ := by simpa only [norm_mul] using hterm
  calc ‖shiftSeries g c x‖
      = ‖∑' n : ℤ, c n * g (x - n)‖ := by rw [shiftSeries_apply]
    _ ≤ ∑' n : ℤ, ‖c n * g (x - n)‖ := norm_tsum_le_tsum_norm hterm'
    _ = ∑' n : ℤ, ‖c n‖ * ‖g (x - n)‖ := tsum_congr fun _ ↦ norm_mul _ _
    _ ≤ ∑' n : ℤ, M * ‖g (x - n)‖ := hterm.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)) (hsub.1.mul_left M)
    _ = M * ∑' n : ℤ, ‖g (x - n)‖ := tsum_mul_left
    _ ≤ M * ∑' k : ℤ, w k := mul_le_mul_of_nonneg_left hsub.2 hM0

private lemma unitAddCircle_eq_coe_Ico'' (t : UnitAddCircle) :
    ∃ ξ ∈ Set.Ico (0 : ℝ) 1, (ξ : UnitAddCircle) = t := by
  refine QuotientAddGroup.induction_on t fun r ↦ ⟨r - ⌊r⌋, sub_floor_mem_Ico_si'' r, ?_⟩
  apply QuotientAddGroup.eq.mpr
  rw [neg_sub, sub_add_cancel]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨⌊r⌋, by simp⟩

private lemma iUnion_Ico_int_si'' : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int_si'' :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma lintegral_eq_tsum_Ico_int_si'' (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume =
      ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int_si'',
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int_si'']

/-! ### Fourier nonvanishing characterization of stable integer shifts -/

private lemma norm_shiftSeries_tail_le_of_sum_zero {g : ℝ → ℂ} {w : ℤ → ℝ}
    (hw0 : ∀ k : ℤ, 0 ≤ w k) (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k)
    {c₀ : ℤ → ℂ} (hc₀ : ∀ n : ℤ, ‖c₀ n‖ = 1) (hzero : ∀ x : ℝ, shiftSeries g c₀ x = 0)
    (hg : MemWienerShiftSpace g) {M N : ℕ} (hN : M ≤ N) {m : ℤ}
    (hm : m ∈ Finset.Icc (-((N - M : ℕ) : ℤ)) (N - M))
    {x : ℝ} (hx : x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1)) :
    ‖shiftSeries g (fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) N then c₀ n else 0) x‖ ≤
      ∑' k : ℤ, if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k := by
  let cN : ℤ → ℂ := fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) N then c₀ n else 0
  let cTail : ℤ → ℂ := fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) N then 0 else c₀ n
  let wTail : ℤ → ℝ := fun k ↦ if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k
  let wShift : ℤ → ℝ := fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) N then 0 else w (m - n)
  have hbd0 : BddAbove (Set.range fun n : ℤ ↦ ‖c₀ n‖) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hc₀ n).le⟩
  have hbdN : BddAbove (Set.range fun n : ℤ ↦ ‖cN n‖) :=
    ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only [cN]
      by_cases h : n ∈ Finset.Icc (-(N : ℤ)) N
      · rw [ite_eq_left h]; exact (hc₀ n).le
      · rw [ite_eq_right h, norm_zero]; exact zero_le_one⟩
  have hs0 := summable_shiftSeries_of_bdd hg hbd0 x
  have hsN := summable_shiftSeries_of_bdd hg hbdN x
  have hsT : Summable fun n : ℤ ↦ cTail n * g (x - n) :=
    (hs0.sub hsN).congr fun n ↦ by
      dsimp only [cN, cTail]
      by_cases h : n ∈ Finset.Icc (-(N : ℤ)) N
      · rw [ite_eq_left h, ite_eq_left h, zero_mul, sub_self]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul, sub_zero]
  have hadd := hsN.tsum_add hsT
  have hadd_fn : (fun n : ℤ ↦ cN n * g (x - n) + cTail n * g (x - n)) =
      fun n : ℤ ↦ c₀ n * g (x - n) := funext fun n ↦ by
    dsimp only [cN, cTail]
    by_cases h : n ∈ Finset.Icc (-(N : ℤ)) N
    · rw [ite_eq_left h, ite_eq_left h, zero_mul, add_zero]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_add]
  rw [hadd_fn, ← shiftSeries_apply, hzero x] at hadd
  have hdiff : shiftSeries g cN x = -∑' n : ℤ, cTail n * g (x - n) := by
    rw [shiftSeries_apply]
    exact eq_neg_of_add_eq_zero_left hadd.symm
  rw [hdiff, norm_neg]
  have hm_sub : x - (m : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hwTail_sum : Summable wTail :=
    Summable.of_nonneg_of_le (fun k ↦ by dsimp only [wTail]; split_ifs <;> simp [hw0 k])
      (fun k ↦ by dsimp only [wTail]; split_ifs <;> simp [hw0 k]) hwsum
  have hdom : Summable wShift :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp only [wShift]; split_ifs <;> simp [hw0 _])
      (fun n ↦ by dsimp only [wShift]; split_ifs <;> simp [hw0 _])
      ((Equiv.subLeft m).summable_iff.mpr hwsum)
  have hle_pt : ∀ n : ℤ, ‖cTail n * g (x - n)‖ ≤ wShift n := fun n ↦ by
    dsimp only [cTail, wShift]
    by_cases h : n ∈ Finset.Icc (-(N : ℤ)) N
    · rw [ite_eq_left h, ite_eq_left h, zero_mul, norm_zero]
    · rw [ite_eq_right h, ite_eq_right h, norm_mul, hc₀ n, one_mul]
      simpa only [show (x - (m : ℝ)) + ((m - n : ℤ) : ℝ) = x - (n : ℝ) by
        push_cast; ring] using hbound (m - n) (x - m) hm_sub
  have hterm : Summable fun n : ℤ ↦ ‖cTail n * g (x - n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_pt hdom
  refine (norm_tsum_le_tsum_norm hterm).trans ((hterm.tsum_le_tsum hle_pt hdom).trans ?_)
  change ∑' n : ℤ, wShift n ≤ ∑' k : ℤ, wTail k
  rw [← (Equiv.subLeft m).tsum_eq wTail]
  refine hdom.tsum_le_tsum (fun n ↦ ?_) ((Equiv.subLeft m).summable_iff.mpr hwTail_sum)
  simp only [Equiv.subLeft_apply, wShift, wTail]
  by_cases hn : n ∈ Finset.Icc (-(N : ℤ)) N
  · rw [ite_eq_left hn]; split_ifs <;> simp [hw0 _]
  · rw [ite_eq_right hn]
    have hm1 := Finset.mem_Icc.mp hm
    have hsub : ((N - M : ℕ) : ℤ) = (N : ℤ) - M := Int.ofNat_sub hN
    simp only [Finset.mem_Icc] at hn
    have hnot : ¬ m - n ∈ Finset.Icc (-(M : ℤ)) M := by
      rw [Finset.mem_Icc]
      intro hmem
      rcases lt_or_ge n (-(N : ℤ)) with hn1 | hn1
      · omega
      · have hn2 : (N : ℤ) < n := by omega
        omega
    rw [ite_eq_right hnot]

private lemma sum_Icc_sub_tail_le {w : ℤ → ℝ} (hw0 : ∀ k : ℤ, 0 ≤ w k) (hwsum : Summable w)
    (M N : ℕ) :
    (∑' m : ℤ, if m ∈ Finset.Icc (-(N : ℤ) - M) (N + M) then 0 else
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) ≤
      (2 * (N : ℝ) + 1) * ∑' k : ℤ, if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k := by
  let I3 : Finset ℤ := Finset.Icc (-(N : ℤ) - M) (N + M)
  let tailFun : ℤ → ℝ := fun k ↦ if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k
  have htail_sum : Summable tailFun :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [tailFun]; split_ifs <;> simp [hw0 _])
      (fun _ ↦ by dsimp only [tailFun]; split_ifs <;> simp [hw0 _]) hwsum
  have hswap : (∑' m : ℤ, if m ∈ I3 then 0 else ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ∑' m : ℤ, if m ∈ I3 then 0 else w (m - n) := by
    rw [show (fun m : ℤ ↦ if m ∈ I3 then (0 : ℝ) else
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) =
        fun m ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, if m ∈ I3 then (0 : ℝ) else w (m - n)
        from funext fun m ↦ by split_ifs <;> simp]
    exact Summable.tsum_finsetSum fun n _ ↦
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> simp [hw0 _])
        (fun _ ↦ by split_ifs <;> simp [hw0 _]) ((Equiv.subRight n).summable_iff.mpr hwsum)
  rw [hswap]
  have hle_n : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      (∑' m : ℤ, if m ∈ I3 then 0 else w (m - n)) ≤ ∑' k : ℤ, tailFun k := fun n hn ↦ by
    have hsum_L : Summable fun m : ℤ ↦ if m ∈ I3 then (0 : ℝ) else w (m - n) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> simp [hw0 _])
        (fun _ ↦ by split_ifs <;> simp [hw0 _]) ((Equiv.subRight n).summable_iff.mpr hwsum)
    have hsum_R : Summable fun m : ℤ ↦ tailFun ((Equiv.subRight n) m) :=
      (Equiv.subRight n).summable_iff.mpr htail_sum
    rw [← (Equiv.subRight n).tsum_eq tailFun]
    refine hsum_L.tsum_le_tsum (fun m ↦ ?_) hsum_R
    simp only [Equiv.subRight_apply, tailFun]
    by_cases hm3 : m ∈ I3
    · rw [ite_eq_left hm3]; split_ifs <;> simp [hw0 _]
    · rw [ite_eq_right hm3]
      simp only [I3, Finset.mem_Icc] at hm3 hn
      rw [ite_eq_right (show ¬ m - n ∈ Finset.Icc (-(M : ℤ)) M by rw [Finset.mem_Icc]; omega)]
  refine (Finset.sum_le_sum hle_n).trans_eq ?_
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have hcard : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hcard]; push_cast; ring

/-- **Characterization of stable integer shifts**: for a continuous Wiener window `g ∈ W₀` and any
`1 ≤ p ≤ ∞`, `HasStableShiftsLp g p` holds if and only if the periodized Fourier transform
`(𝓕 g (ξ + n))_{n ∈ ℤ}` never vanishes identically on `[0, 1)`. -/
theorem hasStableShiftsLp_iff_fourier_ne_zero {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasStableShiftsLp g p ↔ ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ∃ n : ℤ, 𝓕 g (ξ + n) ≠ 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let S : ℝ := ∑' k : ℤ, w k
  have hS0 : 0 ≤ S := tsum_nonneg hw0
  constructor
  · intro hstab ξ₀ _
    by_contra hzero
    push Not at hzero
    have hP0 : periodizeModCircle g hcont ξ₀ = 0 :=
      (ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero _).2 fun m ↦ by
        rw [fourierCoeff_periodizeModCircle g hcont hg]; exact hzero m
    let c₀ : ℤ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ξ₀ : ℂ))
    have hc₀_norm : ∀ n : ℤ, ‖c₀ n‖ = 1 := fun n ↦ by
      dsimp only [c₀]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (ξ₀ : ℂ) =
        2 * Real.pi * Complex.I * (((n : ℝ) * ξ₀ : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I'']
    have hshift0 : ∀ x : ℝ, shiftSeries g c₀ x = 0 := fun x ↦ by
      have hx := congrArg (fun F : C(UnitAddCircle, ℂ) ↦ F (x : UnitAddCircle)) hP0
      rw [FunLike.coe_zero, Pi.zero_apply, periodizeModCircle_coe g hcont hg] at hx
      have hfac : Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (ξ₀ : ℂ))) *
          shiftSeries g c₀ x = 0 := by
        rw [shiftSeries_apply, ← tsum_mul_left]
        refine (tsum_congr fun n ↦ ?_).trans (((Equiv.neg ℤ).tsum_eq _).trans hx)
        simp only [Equiv.neg_apply, Int.cast_neg, ← sub_eq_add_neg, c₀]
        rw [← mul_assoc, ← Complex.exp_add, mul_comm _ (g (x - n))]
        congr 3; push_cast; ring
      exact (mul_eq_zero.mp hfac).resolve_left (Complex.exp_ne_zero _)
    obtain ⟨A, B, hA, _, hbounds⟩ := hasStableShiftsLp_iff.mp hstab
    rcases eq_or_ne p ⊤ with rfl | hptop
    · have hc₀_mem : Memℓp c₀ ⊤ := memℓp_infty_iff.mpr ⟨1, by
        rintro _ ⟨n, rfl⟩; exact (hc₀_norm n).le⟩
      let c : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨c₀, hc₀_mem⟩
      have hc_ge : 1 ≤ ‖c‖ := by
        calc (1 : ℝ) = ‖(c : ℤ → ℂ) 0‖ := (hc₀_norm 0).symm
          _ ≤ ‖c‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero c 0
      have hlow := (hbounds c).2.1
      rw [show (shiftSeries g c : ℝ → ℂ) = 0 from funext hshift0,
        eLpNorm_zero, ENNReal.toReal_zero] at hlow
      have hpos : 0 < A * ‖c‖ := mul_pos hA (lt_of_lt_of_le zero_lt_one hc_ge)
      linarith
    · let q : ℝ := p.toReal
      have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hptop hp
      have hq0 : 0 < q := zero_lt_one.trans_le hq1
      let tail : ℕ → ℝ := fun M ↦ ∑' k : ℤ, if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k
      have htail0 : ∀ M : ℕ, 0 ≤ tail M := fun M ↦
        tsum_nonneg fun k ↦ by split_ifs <;> simp [hw0 k]
      have htail_eq : ∀ M : ℕ, tail M = S - ∑ k ∈ Finset.Icc (-(M : ℤ)) M, w k := fun M ↦ by
        have h1 : Summable fun k : ℤ ↦ if k ∈ Finset.Icc (-(M : ℤ)) M then w k else 0 :=
          summable_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
        have h2 : Summable fun k : ℤ ↦ if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k :=
          Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> simp [hw0 k])
            (fun k ↦ by split_ifs <;> simp [hw0 k]) hwsum
        have hadd := h1.tsum_add h2
        simp_rw [show ∀ k : ℤ, (if k ∈ Finset.Icc (-(M : ℤ)) M then w k else 0) +
          (if k ∈ Finset.Icc (-(M : ℤ)) M then 0 else w k) = w k from fun k ↦ by split_ifs <;> ring]
          at hadd
        have hfin : ∑' k : ℤ, (if k ∈ Finset.Icc (-(M : ℤ)) M then w k else 0) =
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M, w k :=
          (tsum_eq_sum fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk).trans
            (Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk)
        linarith
      have htail_tend : Tendsto tail atTop (nhds 0) := by
        have hIcc : Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun M hM k hk ↦
            Finset.mem_Icc.mpr ⟨by have := (Finset.le_sup (f := Int.natAbs) hk).trans hM; omega,
              by have := (Finset.le_sup (f := Int.natAbs) hk).trans hM; omega⟩⟩
        have h := (tendsto_const_nhds (x := S)).sub (hwsum.hasSum.comp hIcc)
        rw [sub_self] at h
        exact h.congr fun M ↦ (htail_eq M).symm
      have ht0 : Tendsto (fun M : ℕ ↦ 2 * S ^ (q - 1) * tail M) atTop (nhds 0) := by
        simpa using htail_tend.const_mul (2 * S ^ (q - 1))
      obtain ⟨M, hM_lt⟩ := (ht0.eventually (gt_mem_nhds (by positivity : 0 < A ^ q / 2))).exists
      obtain ⟨N, hN_ge, hN_lt⟩ : ∃ N : ℕ, M ≤ N ∧
          S ^ (q - 1) * (4 * (M : ℝ) + 2) * S < (2 * (N : ℝ) + 1) * (A ^ q / 2) := by
        obtain ⟨K, hK⟩ := exists_nat_gt ((S ^ (q - 1) * (4 * (M : ℝ) + 2) * S) / (A ^ q / 2))
        refine ⟨max M K, le_max_left M K, ?_⟩
        rw [← div_lt_iff₀ (by positivity)]
        refine hK.trans_le ?_
        have hle : (K : ℝ) ≤ (max M K : ℕ) := by exact_mod_cast le_max_right M K
        have h0 : (0 : ℝ) ≤ (max M K : ℕ) := Nat.cast_nonneg _
        linarith
      let cN_fun : ℤ → ℂ := fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) N then c₀ n else 0
      have hcN_mem : Memℓp cN_fun p := memℓp_gen <| by
        simpa [hp0, hptop] using summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
          fun n hn ↦ by dsimp only [cN_fun]; rw [ite_eq_right hn, norm_zero, Real.zero_rpow hq0.ne']
      let cN : lp (fun _ : ℤ ↦ ℂ) p := ⟨cN_fun, hcN_mem⟩
      have hcN_norm : ‖cN‖ ^ q = 2 * (N : ℝ) + 1 := by
        have hhas := lp.hasSum_norm hq0 cN
        have hval : ∀ n : ℤ, (cN : ℤ → ℂ) n = cN_fun n := fun _ ↦ rfl
        rw [← hhas.tsum_eq, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ by
          rw [hval n]; dsimp only [cN_fun]; rw [ite_eq_right hn, norm_zero, Real.zero_rpow hq0.ne']]
        have hsum1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖(cN : ℤ → ℂ) n‖ ^ q =
            ∑ _ ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := Finset.sum_congr rfl fun n hn ↦ by
          rw [hval n]; dsimp only [cN_fun]; rw [ite_eq_left hn, hc₀_norm n, Real.one_rpow]
        rw [hsum1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have hcard : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        rw [hcard]; push_cast; ring
      have hnorm_S : ∀ x : ℝ, ‖shiftSeries g cN x‖ ≤ S := fun x ↦ by
        have hcN_1 : ∀ n : ℤ, ‖(cN : ℤ → ℂ) n‖ ≤ 1 := fun n ↦ by
          change ‖cN_fun n‖ ≤ 1
          dsimp only [cN_fun]
          by_cases hn : n ∈ Finset.Icc (-(N : ℤ)) N
          · rw [ite_eq_left hn, hc₀_norm n]
          · rw [ite_eq_right hn, norm_zero]; exact zero_le_one
        simpa only [one_mul] using norm_shiftSeries_le'' hwsum hbound zero_le_one hcN_1 x
      let I1 : Finset ℤ := Finset.Icc (-((N - M : ℕ) : ℤ)) (N - M)
      let I3 : Finset ℤ := Finset.Icc (-(N : ℤ) - M) (N + M)
      let I2 : Finset ℤ := I3 \ I1
      have hI1_card : (I1.card : ℝ) ≤ 2 * (N : ℝ) + 1 := by
        exact_mod_cast (show I1.card ≤ 2 * N + 1 by simp only [I1, Int.card_Icc]; omega)
      have hI2_card : (I2.card : ℝ) ≤ 4 * (M : ℝ) + 2 := by
        have hsub : I2 ⊆ Finset.Icc (-(N : ℤ) - M) (-((N - M : ℕ) : ℤ)) ∪
            Finset.Icc ((N - M : ℕ) : ℤ) (N + M) := fun m hm ↦ by
          simp only [I2, Finset.mem_sdiff, I3, I1, Finset.mem_Icc] at hm ⊢
          have hNM : ((N - M : ℕ) : ℤ) = (N : ℤ) - M := Int.ofNat_sub hN_ge
          rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
          rcases not_and_or.mp hm.2 with hmL | hmR
          · left; exact ⟨hm.1.1, by omega⟩
          · right; exact ⟨by omega, hm.1.2⟩
        exact_mod_cast ((Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (by simp only [Int.card_Icc]; omega)))
      have hreg1 : ∀ m ∈ I1, ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1),
          ‖shiftSeries g cN x‖ₑ ∂volume ≤ ENNReal.ofReal (tail M) := fun m hm ↦ by
        calc ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1), ‖shiftSeries g cN x‖ₑ ∂volume
            ≤ ∫⁻ _ in Set.Ico (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal (tail M) ∂volume :=
              setLIntegral_mono' measurableSet_Ico fun x hx ↦ by
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (norm_shiftSeries_tail_le_of_sum_zero hw0 hwsum
                  hbound hc₀_norm hshift0 hg hN_ge hm hx)
          _ = ENNReal.ofReal (tail M) := by
              rw [setLIntegral_const, Real.volume_Ico, show (m : ℝ) + 1 - m = 1 by ring,
                ENNReal.ofReal_one, mul_one]
      have hreg2 : ∀ m ∈ I2, ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1),
          ‖shiftSeries g cN x‖ₑ ∂volume ≤ ENNReal.ofReal S := fun m _ ↦ by
        calc ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1), ‖shiftSeries g cN x‖ₑ ∂volume
            ≤ ∫⁻ _ in Set.Ico (m : ℝ) ((m : ℝ) + 1), ENNReal.ofReal S ∂volume :=
              setLIntegral_mono' measurableSet_Ico fun x _ ↦ by
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hnorm_S x)
          _ = ENNReal.ofReal S := by
              rw [setLIntegral_const, Real.volume_Ico, show (m : ℝ) + 1 - m = 1 by ring,
                ENNReal.ofReal_one, mul_one]
      have hreg3_pt : ∀ m : ℤ, m ∉ I3 → ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1),
          ‖shiftSeries g cN x‖ₑ ∂volume ≤
          ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) := fun m _ ↦ by
        have hpt : ∀ x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), ‖shiftSeries g cN x‖ₑ ≤
            ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) := fun x hx ↦ by
          rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
          rw [shiftSeries_apply]
          change ‖∑' n : ℤ, cN_fun n * g (x - n)‖ ≤ _
          rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ by
            dsimp only [cN_fun]; rw [ite_eq_right hn, zero_mul]]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          dsimp only [cN_fun]; rw [norm_mul, ite_eq_left hn, hc₀_norm n, one_mul]
          have hm_sub : x - (m : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          simpa only [show (x - (m : ℝ)) + ((m - n : ℤ) : ℝ) = x - (n : ℝ) by
            push_cast; ring] using hbound (m - n) (x - m) hm_sub
        calc ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1), ‖shiftSeries g cN x‖ₑ ∂volume
            ≤ ∫⁻ _ in Set.Ico (m : ℝ) ((m : ℝ) + 1),
                ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) ∂volume :=
              setLIntegral_mono' measurableSet_Ico hpt
          _ = ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) := by
              rw [setLIntegral_const, Real.volume_Ico, show (m : ℝ) + 1 - m = 1 by ring,
                ENNReal.ofReal_one, mul_one]
      have hreg3_sum : (∑' m : ℤ, if m ∈ I3 then 0 else
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)) ≤ (2 * (N : ℝ) + 1) * tail M :=
        sum_Icc_sub_tail_le hw0 hwsum M N
      have hL1_bound : ∫⁻ x : ℝ, ‖shiftSeries g cN x‖ₑ ∂volume ≤
          ENNReal.ofReal ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S) := by
        rw [lintegral_eq_tsum_Ico_int_si'']
        have hI1_sub_I3 : I1 ⊆ I3 := fun m hm ↦ by
          simp only [I1, I3, Finset.mem_Icc] at hm ⊢; omega
        have h12 : ∀ m : ℤ, ∫⁻ x in Set.Ico (m : ℝ) ((m : ℝ) + 1),
            ‖shiftSeries g cN x‖ₑ ∂volume ≤
            (if m ∈ I1 then ENNReal.ofReal (tail M) else 0) +
            (if m ∈ I2 then ENNReal.ofReal S else 0) +
            (if m ∈ I3 then 0 else
              ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n))) := fun m ↦ by
          by_cases hm3 : m ∈ I3
          · by_cases hm1 : m ∈ I1
            · have hm2 : m ∉ I2 := fun h ↦ (Finset.mem_sdiff.mp h).2 hm1
              rw [ite_eq_left hm1, ite_eq_right hm2, ite_eq_left hm3, add_zero, add_zero]
              exact hreg1 m hm1
            · have hm2 : m ∈ I2 := Finset.mem_sdiff.mpr ⟨hm3, hm1⟩
              rw [ite_eq_right hm1, ite_eq_left hm2, ite_eq_left hm3, zero_add, add_zero]
              exact hreg2 m hm2
          · have hm1 : m ∉ I1 := fun h ↦ hm3 (hI1_sub_I3 h)
            have hm2 : m ∉ I2 := fun h ↦ hm3 (Finset.mem_sdiff.mp h).1
            rw [ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3, zero_add, zero_add]
            exact hreg3_pt m hm3
        refine (tsum_le_tsum h12).trans ?_
        have hts1 : (∑' m : ℤ, ((if m ∈ I1 then ENNReal.ofReal (tail M) else 0) +
            (if m ∈ I2 then ENNReal.ofReal S else 0) +
            (if m ∈ I3 then 0 else
              ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n))))) =
            (∑' m : ℤ, if m ∈ I1 then ENNReal.ofReal (tail M) else 0) +
            (∑' m : ℤ, if m ∈ I2 then ENNReal.ofReal S else 0) +
            (∑' m : ℤ, if m ∈ I3 then 0 else
              ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n))) := by
          rw [tsum_add, tsum_add]
        rw [hts1, tsum_eq_sum (s := I1) fun m hm ↦ ite_eq_right hm,
          tsum_eq_sum (s := I2) fun m hm ↦ ite_eq_right hm]
        have hs1 : (∑ m ∈ I1, if m ∈ I1 then ENNReal.ofReal (tail M) else 0) ≤
            ENNReal.ofReal ((2 * (N : ℝ) + 1) * tail M) := by
          rw [Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm,
            Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hI1_card (htail0 M))
        have hs2 : (∑ m ∈ I2, if m ∈ I2 then ENNReal.ofReal S else 0) ≤
            ENNReal.ofReal ((4 * (M : ℝ) + 2) * S) := by
          rw [Finset.sum_congr rfl fun m hm ↦ ite_eq_left hm,
            Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hI2_card hS0)
        have hs3 : (∑' m : ℤ, if m ∈ I3 then 0 else
            ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n))) ≤
            ENNReal.ofReal ((2 * (N : ℝ) + 1) * tail M) := by
          let f3 : ℤ → ℝ := fun m ↦ if m ∈ I3 then 0 else
            ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n)
          have hf3_nn : ∀ m : ℤ, 0 ≤ f3 m := fun m ↦ by
            dsimp only [f3]
            by_cases hm3 : m ∈ I3
            · rw [ite_eq_left hm3]
            · rw [ite_eq_right hm3]; exact Finset.sum_nonneg fun _ _ ↦ hw0 _
          have hf3_le : ∀ m : ℤ, f3 m ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n) := fun m ↦ by
            dsimp only [f3]
            by_cases hm3 : m ∈ I3
            · rw [ite_eq_left hm3]; exact Finset.sum_nonneg fun _ _ ↦ hw0 _
            · rw [ite_eq_right hm3]
          have hsum_dom : Summable fun m : ℤ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n) :=
            summable_sum fun n _ ↦ ((Equiv.subRight n).summable_iff.mpr hwsum).congr fun _ ↦ rfl
          have hsum_nn : Summable f3 := Summable.of_nonneg_of_le hf3_nn hf3_le hsum_dom
          rw [show (fun m : ℤ ↦ if m ∈ I3 then 0 else
              ENNReal.ofReal (∑ n ∈ Finset.Icc (-(N : ℤ)) N, w (m - n))) =
              fun m ↦ ENNReal.ofReal (f3 m) from funext fun m ↦ by
                dsimp only [f3]; by_cases hm3 : m ∈ I3 <;> simp [hm3],
            ← ENNReal.ofReal_tsum_of_nonneg hf3_nn hsum_nn]
          exact ENNReal.ofReal_le_ofReal hreg3_sum
        have h_t1 : 0 ≤ (2 * (N : ℝ) + 1) * tail M :=
          mul_nonneg (by positivity) (htail0 M)
        have h_t2 : 0 ≤ (4 * (M : ℝ) + 2) * S :=
          mul_nonneg (by positivity) hS0
        refine (add_le_add (add_le_add hs1 hs2) hs3).trans_eq ?_
        rw [← ENNReal.ofReal_add h_t1 h_t2, ← ENNReal.ofReal_add (add_nonneg h_t1 h_t2) h_t1]
        congr 1; ring
      have hlint_bound : ∫⁻ x : ℝ, ‖shiftSeries g cN x‖ₑ ^ q ∂volume ≤
          ENNReal.ofReal (S ^ (q - 1) *
            ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S)) := by
        calc ∫⁻ x : ℝ, ‖shiftSeries g cN x‖ₑ ^ q ∂volume
            ≤ ∫⁻ x : ℝ, ENNReal.ofReal (S ^ (q - 1)) * ‖shiftSeries g cN x‖ₑ ∂volume := by
              refine lintegral_mono fun x ↦ ?_
              have hnx := norm_nonneg (shiftSeries g cN x)
              have hleft : ‖shiftSeries g cN x‖ₑ ^ q =
                  ENNReal.ofReal (‖shiftSeries g cN x‖ ^ q) := by
                rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg hnx hq0.le]
              have hright : ENNReal.ofReal (S ^ (q - 1)) * ‖shiftSeries g cN x‖ₑ =
                  ENNReal.ofReal (S ^ (q - 1) * ‖shiftSeries g cN x‖) := by
                rw [← ofReal_norm, ENNReal.ofReal_mul (Real.rpow_nonneg hS0 _)]
              rw [hleft, hright]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow : ‖shiftSeries g cN x‖ ^ q =
                  ‖shiftSeries g cN x‖ ^ (q - 1) * ‖shiftSeries g cN x‖ := by
                conv_lhs => rw [show q = (q - 1) + 1 by ring]
                rw [Real.rpow_add' hnx (by linarith), Real.rpow_one]
              rw [hpow]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hnx (hnorm_S x) (sub_nonneg.mpr hq1)) hnx
          _ = ENNReal.ofReal (S ^ (q - 1)) * ∫⁻ x : ℝ, ‖shiftSeries g cN x‖ₑ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (S ^ (q - 1)) *
                ENNReal.ofReal ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S) := by
              gcongr
          _ = ENNReal.ofReal (S ^ (q - 1) *
                ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hS0 _)]
      have hmem_N := (hbounds cN).1
      have hlow_N := (hbounds cN).2.1
      have hel_pow : eLpNorm (shiftSeries g cN) p volume ^ q ≤
          ENNReal.ofReal (S ^ (q - 1) *
            ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S)) := by
        rw [eLpNorm_eq_eLpNorm' hp0 hptop hmem_N.aestronglyMeasurable, eLpNorm',
          ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        exact hlint_bound
      have hlow_pow : (A * ‖cN‖) ^ q ≤ (eLpNorm (shiftSeries g cN) p volume).toReal ^ q :=
        Real.rpow_le_rpow (mul_nonneg hA.le (norm_nonneg cN)) hlow_N hq0.le
      have hrhs_le : (eLpNorm (shiftSeries g cN) p volume).toReal ^ q ≤
          S ^ (q - 1) * ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S) := by
        calc (eLpNorm (shiftSeries g cN) p volume).toReal ^ q
            = (eLpNorm (shiftSeries g cN) p volume ^ q).toReal :=
              ENNReal.toReal_rpow (eLpNorm (shiftSeries g cN) p volume) q
          _ ≤ (ENNReal.ofReal (S ^ (q - 1) *
                ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S))).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hel_pow
          _ = S ^ (q - 1) * ((2 * (N : ℝ) + 1) * (2 * tail M) + (4 * (M : ℝ) + 2) * S) :=
              ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hS0 _)
                (add_nonneg (mul_nonneg (by positivity) (mul_nonneg zero_le_two (htail0 M)))
                  (mul_nonneg (by positivity) hS0)))
      rw [Real.mul_rpow hA.le (norm_nonneg cN), hcN_norm] at hlow_pow
      have h1 : (2 * (N : ℝ) + 1) * (2 * S ^ (q - 1) * tail M) <
          (2 * (N : ℝ) + 1) * (A ^ q / 2) := mul_lt_mul_of_pos_left hM_lt (by positivity)
      linarith
  · intro hne
    obtain ⟨B, hB, hupp⟩ := exists_upper_bound_shiftSeries_lp hg
    let a_auto : DiscreteConvolution.AddLpOneAlgebra ℤ :=
      DiscreteConvolution.AddLpOneAlgebra.toConv ⟨autocoCorr g g,
        memℓp_gen <| by simpa [Real.rpow_one] using summable_norm_autocoCorr hg hg⟩
    let f_alg := AddCircle.fourierSynthesisStarAlgEquiv 1 a_auto
    let Φ : C(UnitAddCircle, ℂ) := ((f_alg : AddCircle.wienerSubalgebra 1) : C(UnitAddCircle, ℂ))
    have hΦ_eq : Φ = AddCircle.fourierSynthesis 1 a_auto :=
      AddCircle.coe_fourierSynthesisStarAlgEquiv_apply (T := (1 : ℝ)) a_auto
    have hΦ_coe : ∀ ξ : ℝ, Φ (ξ : UnitAddCircle) = ∑' m : ℤ, ‖𝓕 g (ξ + m)‖ ^ 2 := fun ξ ↦ by
      rw [hΦ_eq, AddCircle.fourierSynthesis_apply]
      have ht := (tsum_autocoCorr_mul_fourier hcont hg hcont hg ξ).2.2
      have heq : (∑' r : ℤ, a_auto.ofConv r * AddCircle.fourier (T := (1 : ℝ)) r
          (ξ : UnitAddCircle)) = ∑' m : ℤ, 𝓕 g (ξ + m) * star (𝓕 g (ξ + m)) := by
        refine (tsum_congr fun r ↦ ?_).trans ht
        rw [AddCircle.fourier_coe_apply]
        change autocoCorr g g r * Complex.exp (2 * Real.pi * Complex.I * r * ξ / 1) = _
        congr 2; ring
      rw [heq, Complex.ofReal_tsum]
      exact tsum_congr fun m ↦ by
        rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hΦ_ne : ∀ t : UnitAddCircle, Φ t ≠ 0 := fun t ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := unitAddCircle_eq_coe_Ico'' t
      rw [hΦ_coe ξ]
      obtain ⟨n, hn⟩ := hne ξ hξ
      have hpos : 0 < ∑' m : ℤ, ‖𝓕 g (ξ + m)‖ ^ 2 :=
        lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hn))
          ((tsum_autocoCorr_mul_fourier hcont hg hcont hg ξ).1.le_tsum n fun _ _ ↦ sq_nonneg _)
      exact_mod_cast hpos.ne'
    have hΦ_abs : AddCircle.HasAbsSummableFourier (Φ : UnitAddCircle → ℂ) := by
      rw [hΦ_eq]; exact AddCircle.hasAbsSummableFourier_fourierSynthesis a_auto
    have hinv_abs : AddCircle.HasAbsSummableFourier (fun t : UnitAddCircle ↦ (Φ t)⁻¹) :=
      hΦ_abs.inv hΦ_ne
    let Φinv : C(UnitAddCircle, ℂ) := ⟨fun t ↦ (Φ t)⁻¹, Φ.continuous.inv₀ hΦ_ne⟩
    let d_sc : ℤ → ℂ := fun r ↦ AddCircle.fourierCoeff (Φinv : UnitAddCircle → ℂ) r
    have hd_sum : Summable fun r : ℤ ↦ ‖d_sc r‖ :=
      (AddCircle.hasAbsSummableFourier_iff (Φinv : UnitAddCircle → ℂ)).1 hinv_abs
    let g₁ : Fin 1 → ℝ → ℂ := fun _ ↦ g
    let d₁ : ℤ → Fin 1 → ℂ := fun r _ ↦ d_sc r
    let h_dual : ℝ → ℂ := dualMultiWindow g₁ d₁
    have hh_dual : MemWienerShiftSpace h_dual :=
      memWienerShiftSpace_dualMultiWindow (fun _ ↦ hg) (fun _ ↦ hd_sum)
    have hconv : ∀ q : ℤ,
        (∑' r : ℤ, autocoCorr g g (q - r) * d_sc r) = if q = 0 then 1 else 0 := fun q ↦ by
      let g_alg : AddCircle.wienerSubalgebra 1 :=
        ⟨Φinv, (AddCircle.mem_wienerSubalgebra_iff Φinv).2 hinv_abs⟩
      have hfg : f_alg * g_alg = 1 :=
        Subtype.ext (ContinuousMap.ext fun t ↦ mul_inv_cancel₀ (hΦ_ne t))
      have hmul : (AddCircle.fourierSynthesisStarAlgEquiv 1).symm (f_alg * g_alg) =
          (AddCircle.fourierSynthesisStarAlgEquiv 1).symm f_alg *
            (AddCircle.fourierSynthesisStarAlgEquiv 1).symm g_alg :=
        map_mul (AddCircle.fourierSynthesisStarAlgEquiv 1).symm f_alg g_alg
      rw [hfg, map_one, (AddCircle.fourierSynthesisStarAlgEquiv 1).symm_apply_apply a_auto] at hmul
      have hmulq := congrArg (fun a : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ a.ofConv q) hmul
      rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply] at hmulq
      have hlhs : (∑' s : ℤ, a_auto.ofConv s *
          ((AddCircle.fourierSynthesisStarAlgEquiv 1).symm g_alg).ofConv (q - s)) =
          ∑' r : ℤ, autocoCorr g g (q - r) * d_sc r := by
        rw [← (Equiv.subLeft q).tsum_eq fun r ↦ autocoCorr g g (q - r) * d_sc r]
        refine tsum_congr fun s ↦ ?_
        simp only [Equiv.subLeft_apply, sub_sub_cancel,
          AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply]
        rfl
      have hrhs : (1 : DiscreteConvolution.AddLpOneAlgebra ℤ).ofConv q =
          if q = 0 then 1 else 0 := by
        change (DiscreteConvolution.AddLpOneAlgebra.single (0 : ℤ) (1 : ℂ)).ofConv q = _
        rw [DiscreteConvolution.AddLpOneAlgebra.ofConv_single_apply, Pi.single_apply, eq_comm]
      exact hlhs.symm.trans (hmulq.symm.trans hrhs)
    have hbio : ∀ (c : lp (fun _ : ℤ ↦ ℂ) p) (m : ℤ),
        c m = ∫ x : ℝ, shiftSeries g c x * h_dual (x - m) ∂volume := fun c m ↦ by
      have hc_bdd : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖) :=
        memℓp_infty_iff.mp ((lp.memℓp c).of_exponent_ge le_top)
      rw [integral_shiftSeries_mul_dualMultiWindow (fun _ ↦ hg) (fun _ ↦ hd_sum) hc_bdd 0 m]
      simp only [Fin.sum_univ_one]
      change (c m = ∑' n : ℤ, c n * ∑' r : ℤ, autocoCorr g g (n - m - r) * d_sc r)
      simp_rw [hconv]
      rw [tsum_eq_single m (fun n hnm ↦ by simp [sub_ne_zero.mpr hnm])]
      simp
    obtain ⟨A, hA, hlow⟩ := lp_norm_le_of_biorthogonal_integral hh_dual hp
    rw [hasStableShiftsLp_iff]
    refine ⟨min A B, max A B, lt_min hA hB, le_trans (min_le_left _ _) (le_max_left _ _),
      fun c ↦ ?_⟩
    obtain ⟨hmem, hle_B⟩ := hupp p hp c
    exact ⟨hmem, (mul_le_mul_of_nonneg_right (min_le_left A B) (norm_nonneg c)).trans
      (hlow (shiftSeries g c) c hmem (hbio c)),
      hle_B.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (norm_nonneg c))⟩

/-- **Characterization of stable integer shifts across all `1 ≤ p ≤ ∞`**: `HasStableIntegerShifts g`
for `g ∈ W₀` holds iff the periodized Fourier transform `(𝓕 g (ξ + n))_{n ∈ ℤ}` never vanishes
identically on `[0, 1)`. -/
theorem hasStableIntegerShifts_iff_fourier_ne_zero {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) :
    HasStableIntegerShifts g ↔ ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ∃ n : ℤ, 𝓕 g (ξ + n) ≠ 0 := by
  rw [hasStableIntegerShifts_iff]
  exact ⟨fun h ↦ (hasStableShiftsLp_iff_fourier_ne_zero hcont hg le_rfl).mp (h 1 le_rfl),
    fun h _ hp ↦ (hasStableShiftsLp_iff_fourier_ne_zero hcont hg hp).mpr h⟩

/-- **Exponent transfer**: if a continuous Wiener window `g ∈ W₀` has stable integer shifts at any
single exponent `p₀ ∈ [1, ∞]`, it has stable integer shifts for every `p ∈ [1, ∞]`. -/
theorem hasStableIntegerShifts_of_hasStableShiftsLp {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (h : HasStableShiftsLp g p₀) : HasStableIntegerShifts g :=
  (hasStableIntegerShifts_iff_fourier_ne_zero hcont hg).mpr
    ((hasStableShiftsLp_iff_fourier_ne_zero hcont hg hp₀).mp h)

/-- **Characterization of stable `b`-scaled integer shifts** (`b > 0`) for `g ∈ W₀`:
`HasStableScaledShifts g b` holds iff `(𝓕 g ((ξ + n) / b))_{n ∈ ℤ}` never vanishes identically
on `[0, 1)`. -/
theorem hasStableScaledShifts_iff_fourier_ne_zero {g : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hcont : Continuous g) (hg : MemWienerShiftSpace g) :
    HasStableScaledShifts g b ↔
      ∀ ξ ∈ Set.Ico (0 : ℝ) 1, ∃ n : ℤ, 𝓕 g ((ξ + n) / b) ≠ 0 := by
  have hcont_b : Continuous (fun x : ℝ ↦ g (b * x)) :=
    hcont.comp (continuous_const.mul continuous_id)
  have hg_b : MemWienerShiftSpace (fun x : ℝ ↦ g (b * x)) := hg.comp_mul_left hb.ne'
  rw [hasStableScaledShifts_iff, hasStableIntegerShifts_iff_fourier_ne_zero hcont_b hg_b]
  have h𝓕 : ∀ η : ℝ, 𝓕 (fun x : ℝ ↦ g (b * x)) η = (b⁻¹ : ℂ) * 𝓕 g (η / b) := fun η ↦ by
    rw [Real.fourier_eq', Real.fourier_eq']
    let f : ℝ → ℂ := fun u ↦ Complex.exp (-(2 * Real.pi * Complex.I * (u / b : ℝ) * η)) • g u
    have hmul : ∫ x : ℝ, f (b * x) ∂volume = (b⁻¹ : ℝ) • ∫ x : ℝ, f x ∂volume := by
      rw [MeasureTheory.Measure.integral_comp_mul_left f b, abs_inv, abs_of_pos hb]
    have hL : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪v, η⟫_ℝ) * Complex.I) • g (b * v)
        ∂volume) = ∫ x : ℝ, f (b * x) ∂volume := by
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp only [f, RCLike.inner_apply, conj_trivial]; congr 2; push_cast
      have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
      rw [mul_div_cancel_left₀ _ hb_ne]; ring
    have hR : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * ⟪v, η / b⟫_ℝ) * Complex.I) • g v ∂volume) =
        ∫ x : ℝ, f x ∂volume := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      simp only [f, RCLike.inner_apply, conj_trivial]; congr 2; push_cast; ring
    rw [hL, hR, hmul, Complex.real_smul, Complex.ofReal_inv]
  refine ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h ξ hξ
    rw [h𝓕] at hn
    exact ⟨n, right_ne_zero_of_mul hn⟩
  · obtain ⟨n, hn⟩ := h ξ hξ
    exact ⟨n, by rw [h𝓕]; exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne')) hn⟩

/-! ### Mutual independence of finite families of shift-invariant generators -/

/-- A finite family of windows `g : Fin N → ℝ → ℂ` is *mutually independent* if each generator has
stable integer shifts (`HasStableIntegerShifts (g j)`) and the sum `∑ j, f j` of elements
`f j ∈ V^∞(g j)` is uniquely determined by its summands. -/
def AreMutuallyIndependent {N : ℕ} (g : Fin N → ℝ → ℂ) : Prop :=
  (∀ j : Fin N, HasStableIntegerShifts (g j)) ∧
    ∀ (f₁ f₂ : Fin N → ℝ → ℂ),
      (∀ j : Fin N, memShiftInvariantInfty (g j) (f₁ j)) →
      (∀ j : Fin N, memShiftInvariantInfty (g j) (f₂ j)) →
      (∑ j : Fin N, f₁ j) = (∑ j : Fin N, f₂ j) → ∀ j : Fin N, f₁ j = f₂ j

theorem areMutuallyIndependent_def {N : ℕ} (g : Fin N → ℝ → ℂ) :
    AreMutuallyIndependent g =
      ((∀ j : Fin N, HasStableIntegerShifts (g j)) ∧
        ∀ (f₁ f₂ : Fin N → ℝ → ℂ),
          (∀ j : Fin N, memShiftInvariantInfty (g j) (f₁ j)) →
          (∀ j : Fin N, memShiftInvariantInfty (g j) (f₂ j)) →
          (∑ j : Fin N, f₁ j) = (∑ j : Fin N, f₂ j) → ∀ j : Fin N, f₁ j = f₂ j) := by rfl

theorem areMutuallyIndependent_iff {N : ℕ} {g : Fin N → ℝ → ℂ} :
    AreMutuallyIndependent g ↔
      (∀ j : Fin N, HasStableIntegerShifts (g j)) ∧
        ∀ (f₁ f₂ : Fin N → ℝ → ℂ),
          (∀ j : Fin N, memShiftInvariantInfty (g j) (f₁ j)) →
          (∀ j : Fin N, memShiftInvariantInfty (g j) (f₂ j)) →
          (∑ j : Fin N, f₁ j) = (∑ j : Fin N, f₂ j) → ∀ j : Fin N, f₁ j = f₂ j := by rfl

/-- **Mutual independence criterion (Fourier linear independence)**: if `g₀, ..., g_{N-1} ∈ W₀`
satisfy that for every `ξ ∈ [0, 1]`, the sequence vectors `(𝓕 (g j) (ξ + m))_{m ∈ ℤ}` are
`ℂ`-linearly independent, then `g` is mutually independent (`AreMutuallyIndependent g`). -/
theorem areMutuallyIndependent_of_fourier_linearIndependent {N : ℕ}
    {g : Fin N → ℝ → ℂ} (hg : ∀ j : Fin N, Continuous (g j) ∧ MemWienerShiftSpace (g j))
    (hli : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      LinearIndependent ℂ (fun j : Fin N ↦ fun m : ℤ ↦ 𝓕 (g j) (ξ + m))) :
    AreMutuallyIndependent g := by
  refine ⟨fun j ↦ ?_, fun f₁ f₂ hf₁ hf₂ hsum j₀ ↦ ?_⟩
  · rw [hasStableIntegerShifts_iff_fourier_ne_zero (hg j).1 (hg j).2]
    intro ξ hξ
    have hnz := (hli ξ ⟨hξ.1, hξ.2.le⟩).ne_zero j
    by_contra h0; push Not at h0
    exact hnz (funext h0)
  · choose c₁ hc₁ hf₁_eq using fun j ↦ memShiftInvariantInfty_iff.mp (hf₁ j)
    choose c₂ hc₂ hf₂_eq using fun j ↦ memShiftInvariantInfty_iff.mp (hf₂ j)
    let c : Fin N → ℤ → ℂ := fun j n ↦ c₁ j n - c₂ j n
    have hc_bdd : ∀ j : Fin N, BddAbove (Set.range fun n : ℤ ↦ ‖c j n‖) := fun j ↦ by
      obtain ⟨M₁, _, hM₁⟩ := bddAbove_image_norm_of_mem_range'' (hc₁ j)
      obtain ⟨M₂, _, hM₂⟩ := bddAbove_image_norm_of_mem_range'' (hc₂ j)
      refine ⟨M₁ + M₂, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add (hM₁ n) (hM₂ n))
    have hc_diff : ∀ (j : Fin N) (x : ℝ), f₁ j x - f₂ j x = shiftSeries (g j) (c j) x := by
      intro j x
      rw [hf₁_eq j x, hf₂_eq j x]
      exact (shiftSeries_sub_right (summable_shiftSeries_of_bdd (hg j).2 (hc₁ j) x)
        (summable_shiftSeries_of_bdd (hg j).2 (hc₂ j) x)).symm
    have hsum_c : ∀ x : ℝ, ∑ j : Fin N, shiftSeries (g j) (c j) x = 0 := fun x ↦ by
      have hx := congrArg (fun φ : ℝ → ℂ ↦ φ x) hsum
      simp only [Finset.sum_apply] at hx
      calc ∑ j : Fin N, shiftSeries (g j) (c j) x
          = ∑ j : Fin N, (f₁ j x - f₂ j x) := Finset.sum_congr rfl fun j _ ↦ (hc_diff j x).symm
        _ = (∑ j : Fin N, f₁ j x) - ∑ j : Fin N, f₂ j x :=
            (Finset.sum_sub_distrib (f := fun j ↦ f₁ j x) (g := fun j ↦ f₂ j x))
        _ = 0 := sub_eq_zero.mpr hx
    let a_auto : Fin N → Fin N → DiscreteConvolution.AddLpOneAlgebra ℤ := fun j k ↦
      DiscreteConvolution.AddLpOneAlgebra.toConv ⟨autocoCorr (g k) (g j),
        memℓp_gen <| by
          simpa [Real.rpow_one] using summable_norm_autocoCorr (hg k).2 (hg j).2⟩
    let G_entry : Fin N → Fin N → C(UnitAddCircle, ℂ) := fun j k ↦
      AddCircle.fourierSynthesis 1 (a_auto j k)
    let G : C(UnitAddCircle, Matrix (Fin N) (Fin N) ℂ) :=
      ⟨fun t ↦ Matrix.of fun j k ↦ G_entry j k t,
        continuous_pi fun j ↦ continuous_pi fun k ↦ (G_entry j k).continuous⟩
    have hG_coe : ∀ (ξ : ℝ) (j k : Fin N),
        G (ξ : UnitAddCircle) j k = ∑' m : ℤ, 𝓕 (g j) (ξ + m) * star (𝓕 (g k) (ξ + m)) := by
      intro ξ j k
      change AddCircle.fourierSynthesis 1 (a_auto j k) (ξ : UnitAddCircle) = _
      rw [AddCircle.fourierSynthesis_apply]
      have ht := (tsum_autocoCorr_mul_fourier (hg k).1 (hg k).2 (hg j).1 (hg j).2 ξ).2.2
      refine (tsum_congr fun r ↦ ?_).trans ht
      rw [AddCircle.fourier_coe_apply]
      change autocoCorr (g k) (g j) r * Complex.exp (2 * Real.pi * Complex.I * r * ξ / 1) = _
      congr 2; ring
    have hG_abs : Matrix.HasAbsSummableFourier (G : UnitAddCircle → Matrix (Fin N) (Fin N) ℂ) := by
      rw [Matrix.hasAbsSummableFourier_iff]
      intro j k
      exact AddCircle.hasAbsSummableFourier_fourierSynthesis (a_auto j k)
    have hG_pos : ∀ t : UnitAddCircle, (G t).PosDef := by
      intro t
      obtain ⟨ξ, hξ, rfl⟩ := unitAddCircle_eq_coe_Ico'' t
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
      · ext j k
        rw [Matrix.conjTranspose_apply, hG_coe ξ k j, hG_coe ξ j k, RCLike.star_def,
          Complex.conj_tsum]
        exact tsum_congr fun m ↦ by
          rw [map_mul, ← Complex.star_def, star_star, mul_comm]
      · have hsq_sum : ∀ j k : Fin N, Summable fun m : ℤ ↦
            star (v j) * v k * (𝓕 (g j) (ξ + m) * star (𝓕 (g k) (ξ + m))) := fun j k ↦
          (tsum_autocoCorr_mul_fourier (hg k).1 (hg k).2 (hg j).1 (hg j).2 ξ).2.1.mul_left _
        have hquad : star v ⬝ᵥ (Matrix.mulVec (G (ξ : UnitAddCircle)) v) =
            ∑' m : ℤ, ((‖∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          calc ∑ j : Fin N, star (v j) * ∑ k : Fin N, G (ξ : UnitAddCircle) j k * v k
              = ∑ j : Fin N, ∑ k : Fin N,
                  ∑' m : ℤ, star (v j) * v k * (𝓕 (g j) (ξ + m) * star (𝓕 (g k) (ξ + m))) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hG_coe ξ j k, mul_comm _ (v k), ← mul_assoc, ← tsum_mul_left]
            _ = ∑' m : ℤ, ∑ j : Fin N, ∑ k : Fin N,
                  star (v j) * v k * (𝓕 (g j) (ξ + m) * star (𝓕 (g k) (ξ + m))) := by
                rw [Summable.tsum_finsetSum fun j _ ↦
                  summable_sum fun k _ ↦ hsq_sum j k]
                exact Finset.sum_congr rfl fun j _ ↦
                  (Summable.tsum_finsetSum fun k _ ↦ hsq_sum j k).symm
            _ = _ := by
                refine tsum_congr fun m ↦ ?_
                have hconj : ((‖∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)‖ ^ 2 : ℝ) : ℂ) =
                    (∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)) *
                      star (∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)) := by
                  rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
                rw [hconj]
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [star_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [star_mul, star_star]; ring
        have hcomb_ne : (∑ j : Fin N, star (v j) • fun m : ℤ ↦ 𝓕 (g j) (ξ + m)) ≠ 0 := by
          have hlin := (Fintype.linearIndependent_iff.mp
            (hli ξ ⟨hξ.1, hξ.2.le⟩)) (fun j ↦ star (v j))
          intro h0
          apply hv; ext j
          exact star_eq_zero.mp (hlin h0 j)
        obtain ⟨m₀, hm₀⟩ : ∃ m : ℤ, (∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)) ≠ 0 := by
          by_contra hall; push Not at hall
          apply hcomb_ne; ext m
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hall m
        have hsum_nn : Summable fun m : ℤ ↦ ‖∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)‖ ^ 2 := by
          let T : Fin N → Fin N → ℤ → ℂ := fun j k m ↦
            star (v j) * v k * (𝓕 (g j) (ξ + m) * star (𝓕 (g k) (ξ + m)))
          have hsum_T : Summable fun m : ℤ ↦ ∑ j : Fin N, ∑ k : Fin N, T j k m :=
            summable_sum fun j _ ↦ summable_sum fun k _ ↦ hsq_sum j k
          have hsum_c : Summable fun m : ℤ ↦
              ((‖∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)‖ ^ 2 : ℝ) : ℂ) := by
            refine hsum_T.congr fun m ↦ ?_
            have hconj : ((‖∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)‖ ^ 2 : ℝ) : ℂ) =
                (∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)) *
                  star (∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)) := by
              rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [hconj, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [star_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_mul, star_star]; dsimp only [T]; ring
          exact Complex.summable_ofReal.mp hsum_c
        have hpos_r : 0 < ∑' m : ℤ, ‖∑ j : Fin N, star (v j) * 𝓕 (g j) (ξ + m)‖ ^ 2 :=
          lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hm₀))
            (hsum_nn.le_tsum m₀ fun _ _ ↦ sq_nonneg _)
        rw [hquad, ← Complex.ofReal_tsum, Complex.pos_iff]
        exact ⟨hpos_r, rfl⟩
    let G_alg : Matrix.wienerSubalgebra (Fin N) 1 :=
      ⟨G, (Matrix.mem_wienerSubalgebra_iff G).2 hG_abs⟩
    obtain ⟨u, hwu⟩ := (Matrix.wienerSubalgebra_isUnit_iff (w := G_alg)).2 fun t ↦ (hG_pos t).isUnit
    let H_alg : Matrix.wienerSubalgebra (Fin N) 1 := (↑u⁻¹ : Matrix.wienerSubalgebra (Fin N) 1)
    let H : C(UnitAddCircle, Matrix (Fin N) (Fin N) ℂ) := H_alg.val
    have hH_abs : Matrix.HasAbsSummableFourier (H : UnitAddCircle → Matrix (Fin N) (Fin N) ℂ) :=
      (Matrix.mem_wienerSubalgebra_iff H).1 H_alg.property
    have hGH : (G : UnitAddCircle → Matrix (Fin N) (Fin N) ℂ) * H = 1 := by
      have h1 : G_alg * H_alg = 1 := by simpa only [hwu] using Units.mul_inv u
      exact congrArg (fun w : Matrix.wienerSubalgebra (Fin N) 1 ↦
        (w.val : UnitAddCircle → Matrix (Fin N) (Fin N) ℂ)) h1
    let d : ℤ → Fin N → ℂ := fun r k ↦
      AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ H t k j₀) r
    have hd_sum : ∀ k : Fin N, Summable fun r : ℤ ↦ ‖d r k‖ := fun k ↦
      (AddCircle.hasAbsSummableFourier_iff (fun t : UnitAddCircle ↦ H t k j₀)).1
        ((Matrix.hasAbsSummableFourier_iff _).1 hH_abs k j₀)
    have hconv : ∀ (j : Fin N) (q : ℤ),
        (∑' r : ℤ, ∑ k : Fin N, autocoCorr (g k) (g j) (q - r) * d r k) =
          if q = 0 ∧ j = j₀ then 1 else 0 := fun j q ↦ by
      have hG_coeff : ∀ (k : Fin N) (s : ℤ),
          AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ G t j k) s =
            autocoCorr (g k) (g j) s := by
        intro k s
        change AddCircle.fourierCoeff
            (AddCircle.fourierSynthesis 1 (a_auto j k) : UnitAddCircle → ℂ) s = _
        rw [AddCircle.fourierCoeff_fourierSynthesis]
        rfl
      have hprod_entry_sum : ∀ k : Fin N, Summable fun s : ℤ ↦
          autocoCorr (g k) (g j) s * d (q - s) k := fun k ↦ by
        have hs1 := (AddCircle.hasAbsSummableFourier_iff
          (fun t : UnitAddCircle ↦ G t j k)).1 ((Matrix.hasAbsSummableFourier_iff _).1 hG_abs j k)
        have hs2 := hd_sum k
        refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
          (hs1.mul_right (∑' r : ℤ, ‖d r k‖))
        rw [norm_mul, ← hG_coeff k s]
        exact mul_le_mul_of_nonneg_left (hs2.le_tsum (q - s) fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)
      have hmul_entry : AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (G t * H t) j j₀) q =
          ∑ k : Fin N, ∑' s : ℤ,
            AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ G t j k) s *
              AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ H t k j₀) (q - s) := by
        have hsum_k : ∀ k : Fin N,
            AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ G t j k * H t k j₀) q =
              ∑' s : ℤ, AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ G t j k) s *
                AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ H t k j₀) (q - s) := fun k ↦ by
          let f_ent : AddCircle.wienerSubalgebra 1 :=
            ⟨⟨fun t ↦ G t j k, (continuous_apply k).comp ((continuous_apply j).comp G.continuous)⟩,
              (AddCircle.mem_wienerSubalgebra_iff _).2
                ((Matrix.hasAbsSummableFourier_iff _).1 hG_abs j k)⟩
          let g_ent : AddCircle.wienerSubalgebra 1 :=
            ⟨⟨fun t ↦ H t k j₀, (continuous_apply j₀).comp
              ((continuous_apply k).comp H.continuous)⟩,
              (AddCircle.mem_wienerSubalgebra_iff _).2
                ((Matrix.hasAbsSummableFourier_iff _).1 hH_abs k j₀)⟩
          have hmul_sc := congrArg (fun a : DiscreteConvolution.AddLpOneAlgebra ℤ ↦ a.ofConv q)
            (map_mul (AddCircle.fourierSynthesisStarAlgEquiv 1).symm f_ent g_ent)
          have h1e : ((f_ent * g_ent : AddCircle.wienerSubalgebra 1) : UnitAddCircle → ℂ) =
              fun t ↦ G t j k * H t k j₀ := rfl
          have h2e : ((f_ent : AddCircle.wienerSubalgebra 1) : UnitAddCircle → ℂ) =
              fun t ↦ G t j k := rfl
          have h3e : ((g_ent : AddCircle.wienerSubalgebra 1) : UnitAddCircle → ℂ) =
              fun t ↦ H t k j₀ := rfl
          simpa only [DiscreteConvolution.AddLpOneAlgebra.ofConv_mul_apply,
            AddCircle.ofConv_fourierSynthesisStarAlgEquiv_symm_apply, h1e, h2e, h3e] using hmul_sc
        have hsum_int : ∀ k : Fin N, Integrable (fun t : UnitAddCircle ↦ G t j k * H t k j₀)
            AddCircle.haarAddCircle := fun k ↦
          (((continuous_apply k).comp ((continuous_apply j).comp G.continuous)).mul
            ((continuous_apply j₀).comp ((continuous_apply k).comp
              H.continuous))).integrable_of_hasCompactSupport (.of_compactSpace _)
        have hsum_lhs : (fun t : UnitAddCircle ↦ (G t * H t) j j₀) =
            ∑ k : Fin N, fun t : UnitAddCircle ↦ G t j k * H t k j₀ := by
          ext t; simp [Matrix.mul_apply]
        rw [hsum_lhs, AddCircle.fourierCoeff_sum Finset.univ (fun k t ↦ G t j k * H t k j₀)
          (fun k _ ↦ hsum_int k)]
        simp only [Finset.sum_apply, hsum_k]
      have h1 : AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ (G t * H t) j j₀) q =
          if q = 0 ∧ j = j₀ then 1 else 0 := by
        have hGH_entry : (fun t : UnitAddCircle ↦ (G t * H t) j j₀) =
            fun _ ↦ if j = j₀ then 1 else 0 := by
          ext t
          have ht := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M j j₀) (congrFun hGH t)
          simpa only [Pi.mul_apply, Pi.one_apply, Matrix.one_apply] using ht
        rw [hGH_entry, AddCircle.fourierCoeff_const]
        by_cases hq0 : q = 0
        · subst hq0; simp [eq_comm]
        · simp [hq0]
      rw [← h1, hmul_entry]
      have hswap : (∑ k : Fin N, ∑' s : ℤ,
          AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ G t j k) s *
            AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ H t k j₀) (q - s)) =
          ∑' s : ℤ, ∑ k : Fin N, autocoCorr (g k) (g j) s * d (q - s) k := by
        have hswap' := Summable.tsum_finsetSum (s := Finset.univ)
          (fun k _ ↦ hprod_entry_sum k)
        refine (Finset.sum_congr rfl fun k _ ↦ tsum_congr fun s ↦ ?_).trans hswap'.symm
        rw [hG_coeff k s]
      rw [hswap, ← (Equiv.subLeft q).tsum_eq
        fun r ↦ ∑ k : Fin N, autocoCorr (g k) (g j) (q - r) * d r k]
      exact tsum_congr fun s ↦ by simp only [Equiv.subLeft_apply, sub_sub_cancel]
    let h_dual : ℝ → ℂ := dualMultiWindow g d
    have hc0 : ∀ m : ℤ, c j₀ m = 0 := fun m ↦ by
      have hint_zero : ∫ x : ℝ, (∑ j : Fin N, shiftSeries (g j) (c j) x) * h_dual (x - m)
          ∂volume = 0 := by
        simp_rw [hsum_c, zero_mul, integral_zero]
      have hterm_int : ∀ j : Fin N, Integrable
          (fun x : ℝ ↦ shiftSeries (g j) (c j) x * h_dual (x - m)) volume := fun j ↦ by
        obtain ⟨M, _, hM⟩ := bddAbove_image_norm_of_mem_range'' (hc_bdd j)
        obtain ⟨_, wj, hwj0, hwjsum, hboundj⟩ := memWienerShiftSpace_iff.mp (hg j).2
        have hh_mem : MemWienerShiftSpace h_dual :=
          memWienerShiftSpace_dualMultiWindow (fun k ↦ (hg k).2) hd_sum
        obtain ⟨_, wh, hwh0, hwhsum, hboundh⟩ := memWienerShiftSpace_iff.mp hh_mem
        have hmeas_j : AEStronglyMeasurable
            (fun x : ℝ ↦ shiftSeries (g j) (c j) x * h_dual (x - m)) volume := by
          have hc_mem : Memℓp (c j) ⊤ := memℓp_infty_iff.mpr (hc_bdd j)
          obtain ⟨B', _, hB'⟩ := exists_upper_bound_shiftSeries_lp (hg j).2
          have hshift_meas := ((hB' ⊤ le_top ⟨c j, hc_mem⟩).1).aestronglyMeasurable
          exact hshift_meas.mul (hh_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume (m : ℝ)).quasiMeasurePreserving)
        refine ⟨hmeas_j, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have hbdd : ∀ x : ℝ, ‖shiftSeries (g j) (c j) x‖ ≤ M * ∑' k : ℤ, wj k := fun x ↦
          norm_shiftSeries_le'' hwjsum hboundj (by positivity) hM x
        have hle_tot : ∫⁻ x : ℝ, ‖shiftSeries (g j) (c j) x * h_dual (x - m)‖ₑ ∂volume ≤
            ENNReal.ofReal (M * ∑' k : ℤ, wj k) * ENNReal.ofReal (∑' k : ℤ, wh k) := by
          calc ∫⁻ x : ℝ, ‖shiftSeries (g j) (c j) x * h_dual (x - m)‖ₑ ∂volume
              ≤ ∫⁻ x : ℝ, ENNReal.ofReal (M * ∑' k : ℤ, wj k) * ‖h_dual (x - m)‖ₑ ∂volume := by
                refine lintegral_mono fun x ↦ ?_
                rw [eNorm_mul]; gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbdd x)
            _ = ENNReal.ofReal (M * ∑' k : ℤ, wj k) * ∫⁻ x : ℝ, ‖h_dual (x - m)‖ₑ ∂volume :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (M * ∑' k : ℤ, wj k) * ENNReal.ofReal (∑' k : ℤ, wh k) := by
                gcongr; rw [lintegral_sub_right_eq_self (fun x ↦ ‖h_dual x‖ₑ) (m : ℝ)]
                rw [lintegral_eq_tsum_Ico_int_si'']
                refine (tsum_le_tsum fun k : ℤ ↦ ?_).trans_eq
                  (ENNReal.ofReal_tsum_of_nonneg hwh0 hwhsum).symm
                have hshift : ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖h_dual x‖ₑ ∂volume =
                    ∫⁻ x in Set.Ico (0 : ℝ) 1, ‖h_dual (x + k)‖ₑ ∂volume := by
                  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) =
                      Set.Ico (0 : ℝ) 1 := by
                    ext x; simp only [mem_preimage, mem_Ico]
                    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
                  rw [← hpre, ← (measurePreserving_add_right (volume : Measure ℝ)
                    (k : ℝ)).setLIntegral_comp_preimage_emb
                      (measurableEmbedding_addRight (k : ℝ)) fun x ↦ ‖h_dual x‖ₑ]
                rw [hshift]
                refine (setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_).trans_eq (by
                  rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one])
                rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hboundh k x hx)
        exact hle_tot.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      have hsum_eq : (∑ j : Fin N, ∫ x : ℝ, shiftSeries (g j) (c j) x * h_dual (x - m) ∂volume) =
          0 := by
        rw [← integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
        simpa only [Finset.sum_mul] using hint_zero
      have hterm_val : ∀ j : Fin N,
          ∫ x : ℝ, shiftSeries (g j) (c j) x * h_dual (x - m) ∂volume =
            if j = j₀ then c j₀ m else 0 := fun j ↦ by
        rw [integral_shiftSeries_mul_dualMultiWindow (fun k ↦ (hg k).2) hd_sum (hc_bdd j) j m]
        simp_rw [hconv j]
        by_cases hj : j = j₀
        · subst hj; simp only [↓reduceIte]
          rw [tsum_eq_single m (fun n hnm ↦ by simp [sub_ne_zero.mpr hnm])]
          simp
        · simp [hj]
      have hsum_ite : (∑ j : Fin N, if j = j₀ then c j₀ m else 0) = c j₀ m := by
        simp [Finset.sum_ite_eq']
      calc c j₀ m
          = ∑ j : Fin N, if j = j₀ then c j₀ m else 0 := hsum_ite.symm
        _ = ∑ j : Fin N, ∫ x : ℝ, shiftSeries (g j) (c j) x * h_dual (x - m) ∂volume :=
            Finset.sum_congr rfl fun j _ ↦ (hterm_val j).symm
        _ = 0 := hsum_eq
    funext x
    have hdiff := hc_diff j₀ x
    have hc_z : shiftSeries (g j₀) (c j₀) x = 0 := by simp [shiftSeries_apply, hc0]
    exact sub_eq_zero.mp (hdiff.trans hc_z)

/-! ### Non-vacuity and sharpness witnesses -/

/-- The canonical Gaussian window `gaussianWindow` lies in `W₀ = C(ℝ) ∩ W(L∞, ℓ¹)`. -/
theorem isContWiener_gaussianWindow : IsContWiener gaussianWindow := by
  rw [isContWiener_iff]
  exact ⟨continuous_gaussianWindow, memWienerShiftSpace_gaussianWindow⟩

/-- The canonical Gaussian window has stable integer shifts across every `p ∈ [1, ∞]`. -/
theorem hasStableIntegerShifts_gaussianWindow : HasStableIntegerShifts gaussianWindow := by
  rw [hasStableIntegerShifts_iff_fourier_ne_zero continuous_gaussianWindow
    memWienerShiftSpace_gaussianWindow]
  intro ξ _
  refine ⟨0, ?_⟩
  rw [Int.cast_zero, add_zero, fourier_gaussianWindow]
  exact gaussianWindow_ne_zero ξ

/-- Sharpness (failure at vanishing periodization): the zero window does not have stable
`L^p`-shifts for any `1 ≤ p ≤ ∞`. -/
theorem not_hasStableShiftsLp_zero {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ HasStableShiftsLp (0 : ℝ → ℂ) p := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [hasStableShiftsLp_iff]
  rintro ⟨A, _, hA, _, h⟩
  let f₀ : ℤ → ℂ := Pi.single (0 : ℤ) (1 : ℂ)
  have hf₀_norm : ∀ i : ℤ, ‖f₀ i‖ ≤ 1 := fun i ↦ by
    dsimp only [f₀]; by_cases hi : i = 0 <;> simp [hi]
  have hc_mem : Memℓp f₀ p := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    by_cases hptop : p = ⊤
    · subst hptop
      exact memℓp_infty_iff.mpr ⟨1, by rintro _ ⟨i, rfl⟩; exact hf₀_norm i⟩
    · have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      exact memℓp_gen <| by
        simpa [hp0, hptop] using summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
          have hi0 : i ≠ 0 := Finset.mem_singleton.not.mp hi
          simp [f₀, hi0, Real.zero_rpow hq0.ne']
  let c : lp (fun _ : ℤ ↦ ℂ) p := ⟨f₀, hc_mem⟩
  have hc_norm : ‖c‖ = 1 := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    by_cases hptop : p = ⊤
    · subst hptop; rw [lp.norm_eq_ciSup]
      apply le_antisymm
      · exact ciSup_le fun i ↦ hf₀_norm i
      · exact le_ciSup_of_le ⟨1, by rintro _ ⟨i, rfl⟩; exact hf₀_norm i⟩ 0
          (by change 1 ≤ ‖f₀ 0‖; simp [f₀])
    · have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [lp.norm_eq_tsum_rpow hq0]
      change (∑' i : ℤ, ‖f₀ i‖ ^ p.toReal) ^ (1 / p.toReal) = 1
      rw [tsum_eq_single 0 (fun i hi ↦ by simp [f₀, hi, Real.zero_rpow hq0.ne'])]
      simp [f₀]
  have hlow := (h c).2.1
  have h0 : shiftSeries (0 : ℝ → ℂ) c = 0 := funext fun x ↦ by simp [shiftSeries_apply]
  rw [h0, eLpNorm_zero, ENNReal.toReal_zero, hc_norm, mul_one] at hlow
  linarith

/-- Sharpness: the zero window does not have `HasStableIntegerShifts`. -/
theorem not_hasStableIntegerShifts_zero : ¬ HasStableIntegerShifts (0 : ℝ → ℂ) :=
  fun h ↦ not_hasStableShiftsLp_zero le_rfl (h.hasStableShiftsLp le_rfl)

/-- Sharpness (nontrivial window with vanishing periodization): `g(x) = φ(x) - φ(x - 1)` lies in
`W₀` and is nonzero, yet `𝓕 g (0 + n) = (1 - 1) 𝓕 φ(n) = 0` for all `n : ℤ`, so its integer
shifts are unstable. -/
theorem not_hasStableIntegerShifts_gaussianWindow_sub_translate :
    ¬ HasStableIntegerShifts (fun x : ℝ ↦ gaussianWindow x - gaussianWindow (x - 1)) := by
  let g : ℝ → ℂ := fun x ↦ gaussianWindow x - gaussianWindow (x - 1)
  have hcont : Continuous g :=
    continuous_gaussianWindow.sub
      (continuous_gaussianWindow.comp (continuous_id.sub continuous_const))
  have hg_sub : MemWienerShiftSpace (fun x : ℝ ↦ gaussianWindow (x - 1)) := by
    obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ :=
      memWienerShiftSpace_iff.mp memWienerShiftSpace_gaussianWindow
    refine memWienerShiftSpace_iff.mpr ⟨hmeas.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving,
      fun k ↦ w (k - 1), fun k ↦ hw0 (k - 1),
      (Equiv.subRight (1 : ℤ)).summable_iff.mpr hwsum, fun k x hx ↦ ?_⟩
    simpa only [show x + (k : ℝ) - 1 = x + ((k - 1 : ℤ) : ℝ) by push_cast; ring] using
      hbound (k - 1) x hx
  have hg_neg : MemWienerShiftSpace (fun x : ℝ ↦ -gaussianWindow (x - 1)) := by
    obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg_sub
    exact memWienerShiftSpace_iff.mpr ⟨hmeas.neg, w, hw0, hwsum, fun k x hx ↦ by
      simpa only [norm_neg] using hbound k x hx⟩
  have hg_mem : MemWienerShiftSpace g := by
    obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ :=
      memWienerShiftSpace_iff.mp (memWienerShiftSpace_gaussianWindow.add hg_neg)
    exact memWienerShiftSpace_iff.mpr ⟨hmeas.congr (.of_forall fun x ↦ by
      simp [g, sub_eq_add_neg]), w, hw0, hwsum, fun k x hx ↦ by
      simpa only [g, sub_eq_add_neg] using hbound k x hx⟩
  rw [hasStableIntegerShifts_iff_fourier_ne_zero hcont hg_mem]
  push Not
  refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun n ↦ ?_⟩
  have hsub : g = fun x : ℝ ↦ gaussianWindow x - translateFun 1 gaussianWindow x :=
    funext fun x ↦ by simp [g, translateFun_apply]
  rw [hsub, zero_add]
  have hint1 : Integrable gaussianWindow volume := integrable_gaussianWindow
  have hint2 : Integrable (fun x : ℝ ↦ translateFun 1 gaussianWindow x) volume := by
    simpa only [translateFun_apply] using hint1.comp_sub_right 1
  have hft_sub : 𝓕 (fun x : ℝ ↦ gaussianWindow x - translateFun 1 gaussianWindow x) (n : ℝ) =
      𝓕 gaussianWindow n - 𝓕 (translateFun 1 gaussianWindow) n := by
    simp only [Real.fourier_eq]
    have hcont_char : Continuous fun v : ℝ ↦ Real.fourierChar (-⟪v, (n : ℝ)⟫_ℝ) :=
      Real.continuous_fourierChar.comp (continuous_neg.comp
        (continuous_id.inner continuous_const))
    let F1 : ℝ → ℂ := fun v ↦ Real.fourierChar (-⟪v, (n : ℝ)⟫_ℝ) • gaussianWindow v
    let F2 : ℝ → ℂ := fun v ↦ Real.fourierChar (-⟪v, (n : ℝ)⟫_ℝ) • translateFun 1 gaussianWindow v
    have h1 : Integrable F1 volume :=
      hint1.mono (hcont_char.aestronglyMeasurable.smul hint1.aestronglyMeasurable)
        (.of_forall fun v ↦ by dsimp only [F1]; rw [Circle.norm_smul])
    have h2 : Integrable F2 volume :=
      hint2.mono (hcont_char.aestronglyMeasurable.smul hint2.aestronglyMeasurable)
        (.of_forall fun v ↦ by dsimp only [F2]; rw [Circle.norm_smul])
    calc ∫ v : ℝ, Real.fourierChar (-⟪v, (n : ℝ)⟫_ℝ) •
          (gaussianWindow v - translateFun 1 gaussianWindow v) ∂volume
        = ∫ v : ℝ, (F1 v - F2 v) ∂volume :=
          integral_congr_ae (.of_forall fun v ↦ smul_sub _ _ _)
      _ = (∫ v : ℝ, F1 v ∂volume) - (∫ v : ℝ, F2 v ∂volume) := integral_sub h1 h2
  rw [hft_sub, fourier_translateFun, fourier_gaussianWindow]
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (1 : ℝ) * (n : ℝ)) = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) * ((n : ℝ) : ℂ) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, one_mul, sub_self]

/-- Non-vacuity (`Fin 1`): the single-element family `![gaussianWindow]` is mutually independent. -/
theorem areMutuallyIndependent_finOne_gaussianWindow :
    AreMutuallyIndependent (fun _ : Fin 1 ↦ gaussianWindow) := by
  refine areMutuallyIndependent_of_fourier_linearIndependent
    (fun _ ↦ ⟨continuous_gaussianWindow, memWienerShiftSpace_gaussianWindow⟩) fun ξ _ ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  have h0 := congrFun hc 0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Pi.smul_apply, smul_eq_mul, Int.cast_zero, add_zero, fourier_gaussianWindow,
    Pi.zero_apply] at h0
  exact (mul_eq_zero.mp h0).resolve_right (gaussianWindow_ne_zero ξ)

/-- Non-vacuity (`Fin 2`): `(gaussianWindow, x ↦ x * gaussianWindow x)` is a mutually independent
pair of generators in `W₀`. -/
theorem areMutuallyIndependent_finTwo_gaussianWindow :
    AreMutuallyIndependent ![gaussianWindow, fun x : ℝ ↦ (x : ℂ) * gaussianWindow x] := by
  let g₀ : ℝ → ℂ := gaussianWindow
  let g₁ : ℝ → ℂ := fun x : ℝ ↦ (x : ℂ) * gaussianWindow x
  let g : Fin 2 → ℝ → ℂ := ![g₀, g₁]
  have hg₀_cont : Continuous g₀ := continuous_gaussianWindow
  have hg₁_cont : Continuous g₁ := by
    dsimp only [g₁]; exact Complex.continuous_ofReal.mul continuous_gaussianWindow
  have hg₀_mem : MemWienerShiftSpace g₀ := memWienerShiftSpace_gaussianWindow
  have hg₁_mem : MemWienerShiftSpace g₁ := by
    refine memWienerShiftSpace_of_exp_decay hg₁_cont.aestronglyMeasurable
      one_pos (C := (2 : ℝ) ^ (1 / 4 : ℝ)) (by positivity) fun x ↦ ?_
    dsimp only [g₁]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, gaussianWindow_apply, norm_mul,
      Complex.norm_real, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
    have hmul : |x| * Real.exp (-(Real.pi * x ^ 2)) =
        (|x| * Real.exp (-(Real.pi * x ^ 2 - |x|))) * Real.exp (-|x|) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hmul, neg_one_mul]
    calc |x| * Real.exp (-(Real.pi * x ^ 2 - |x|)) * Real.exp (-|x|)
        ≤ 1 * Real.exp (-|x|) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          have hle1 : |x| ≤ Real.exp (Real.pi * x ^ 2 - |x|) := by
            have htri : |x| - 1 ≤ Real.pi * x ^ 2 - |x| := by
              have hsq : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
              nlinarith [sq_abs x, Real.two_le_pi]
            exact (Real.add_one_le_exp (|x| - 1)).trans' (by linarith) |>.trans
              (Real.exp_le_exp.mpr htri)
          rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      _ = Real.exp (-|x|) := one_mul _
  have hfourier_g₁ : ∀ η : ℝ,
      𝓕 g₁ η = -Complex.I * (η : ℂ) * gaussianWindow η := fun η ↦ by
    have hderiv_gauss : Differentiable ℝ gaussianWindow := by
      rw [← coe_gaussianWindowSchwartz]; exact gaussianWindowSchwartz.differentiable
    have hg_int : Integrable gaussianWindow volume := integrable_gaussianWindow
    have hfd_val : ∀ x : ℝ, fderiv ℝ gaussianWindow x 1 = (-2 * (Real.pi : ℂ)) * g₁ x := fun x ↦ by
      have hhas : HasDerivAt gaussianWindow
          ((-2 * (Real.pi : ℂ) * (x : ℂ)) * gaussianWindow x) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(Real.pi : ℂ) * (t : ℂ) ^ 2)
            (-2 * (Real.pi : ℂ) * (x : ℂ)) x := by
          have h := ((Complex.ofRealCLM.hasDerivAt (x := x)).pow 2).const_mul (-(Real.pi : ℂ))
          refine h.congr_deriv ?_
          simp only [Complex.ofRealCLM_apply]; push_cast; ring
        have h2 : HasDerivAt (fun t : ℝ ↦
              (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
            ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
              (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * (-2 * (Real.pi : ℂ) * (x : ℂ)))) x :=
          (h1.cexp).const_mul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)
        have h3 : (fun t : ℝ ↦
              (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)) =
            gaussianWindow := funext fun t ↦ by
          rw [gaussianWindow_apply]
          push_cast
          congr 2; ring
        rw [h3] at h2
        refine h2.congr_deriv ?_
        rw [gaussianWindow_apply]
        push_cast; ring_nf
      have hd := hhas.hasFDerivAt.fderiv
      have hf1 : fderiv ℝ gaussianWindow x 1 = (1 : ℝ) • ((-2 * (Real.pi : ℂ) * (x : ℂ)) *
          gaussianWindow x) := by
        rw [hd]; simp
      rw [hf1, one_smul]; dsimp only [g₁]; ring
    have hfderiv_int : Integrable (fderiv ℝ gaussianWindow) volume := by
      rw [← coe_gaussianWindowSchwartz]
      exact (SchwartzMap.fderivCLM ℝ ℝ ℂ gaussianWindowSchwartz).integrable
    have hft := TauCeti.fourier_fderiv_apply hg_int hderiv_gauss hfderiv_int 1 η
    simp only [hfd_val, RCLike.inner_apply, conj_trivial, one_mul] at hft
    have hconst_ft : 𝓕 (fun x : ℝ ↦ (-2 * (Real.pi : ℂ)) * g₁ x) η =
        (-2 * (Real.pi : ℂ)) * 𝓕 g₁ η := by
      simp only [Real.fourier_eq]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * ((-2 * (Real.pi : ℂ)) * g₁ x) =
        (-2 * (Real.pi : ℂ)) * ((Real.fourierChar (-⟪x, η⟫_ℝ) : ℂ) * g₁ x)
      ring
    rw [hconst_ft, fourier_gaussianWindow] at hft
    have hft' : (-2 * (Real.pi : ℂ)) * 𝓕 g₁ η =
        (2 * (Real.pi : ℂ) * Complex.I * (η : ℂ)) * gaussianWindow η := by
      simpa only [smul_eq_mul] using hft
    have hpi : (-2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
    exact mul_left_cancel₀ hpi (hft'.trans (by ring))
  refine areMutuallyIndependent_of_fourier_linearIndependent (fun j ↦ by
    fin_cases j
    · exact ⟨hg₀_cont, hg₀_mem⟩
    · exact ⟨hg₁_cont, hg₁_mem⟩) fun ξ _ ↦ ?_
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_zero, add_zero, Int.cast_one,
    Pi.zero_apply] at h0 h1
  change c 0 * 𝓕 gaussianWindow ξ + c 1 * 𝓕 g₁ ξ = 0 at h0
  change c 0 * 𝓕 gaussianWindow (ξ + 1) + c 1 * 𝓕 g₁ (ξ + 1) = 0 at h1
  rw [fourier_gaussianWindow, hfourier_g₁] at h0 h1
  have hlin0 : c 0 - c 1 * Complex.I * (ξ : ℂ) = 0 := by
    have hfac : (c 0 - c 1 * Complex.I * (ξ : ℂ)) * gaussianWindow ξ = 0 := by
      calc (c 0 - c 1 * Complex.I * (ξ : ℂ)) * gaussianWindow ξ
          = c 0 * gaussianWindow ξ + c 1 * (-Complex.I * (ξ : ℂ) * gaussianWindow ξ) := by ring
        _ = 0 := h0
    exact (mul_eq_zero.mp hfac).resolve_right (gaussianWindow_ne_zero ξ)
  have hlin1 : c 0 - c 1 * Complex.I * ((ξ : ℂ) + 1) = 0 := by
    have hfac : (c 0 - c 1 * Complex.I * ((ξ : ℂ) + 1)) * gaussianWindow (ξ + 1) = 0 := by
      calc (c 0 - c 1 * Complex.I * ((ξ : ℂ) + 1)) * gaussianWindow (ξ + 1)
          = c 0 * gaussianWindow (ξ + 1) +
              c 1 * (-Complex.I * ((ξ + 1 : ℝ) : ℂ) * gaussianWindow (ξ + 1)) := by
            push_cast; ring
        _ = 0 := h1
    exact (mul_eq_zero.mp hfac).resolve_right (gaussianWindow_ne_zero (ξ + 1))
  have hc1_eq : c 1 = 0 := by
    have hdiff : c 1 * Complex.I = 0 := by linear_combination hlin0 - hlin1
    exact (mul_eq_zero.mp hdiff).resolve_right Complex.I_ne_zero
  have hc0_eq : c 0 = 0 := by linear_combination hlin0 + (ξ : ℂ) * Complex.I * hc1_eq
  intro j; fin_cases j <;> assumption

/-- Sharpness: duplicating a generator `(gaussianWindow, gaussianWindow)` breaks mutual
independence. -/
theorem not_areMutuallyIndependent_duplicate :
    ¬ AreMutuallyIndependent (fun _ : Fin 2 ↦ gaussianWindow) := by
  rw [areMutuallyIndependent_iff]
  intro ⟨_, huniq⟩
  have hmem : memShiftInvariantInfty gaussianWindow gaussianWindow := by
    rw [memShiftInvariantInfty_iff]
    exact ⟨Pi.single 0 1, ⟨1, by rintro _ ⟨n, rfl⟩; by_cases hn : n = 0 <;> simp [hn]⟩,
      fun x ↦ by rw [shiftSeries_apply, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp⟩
  have hmem0 : memShiftInvariantInfty gaussianWindow (0 : ℝ → ℂ) := by
    rw [memShiftInvariantInfty_iff]
    exact ⟨0, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, fun x ↦ by simp [shiftSeries_apply]⟩
  let f₁ : Fin 2 → ℝ → ℂ := ![gaussianWindow, 0]
  let f₂ : Fin 2 → ℝ → ℂ := ![0, gaussianWindow]
  have hsum : (∑ j : Fin 2, f₁ j) = ∑ j : Fin 2, f₂ j := by
    ext x; simp [f₁, f₂, Fin.sum_univ_two]
  have heq := huniq f₁ f₂
    (fun j ↦ by
      fin_cases j
      · exact hmem
      · exact hmem0)
    (fun j ↦ by
      fin_cases j
      · exact hmem0
      · exact hmem)
    hsum 0
  have h0 := congrFun heq 0
  simp only [f₁, f₂, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact gaussianWindow_ne_zero 0 h0

end Gabor
