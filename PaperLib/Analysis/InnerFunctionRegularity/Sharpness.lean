module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Inner Function Regularity: Non-Degenerate Witnesses and Hypothesis Sharpness

Witnesses (under standard Lean axioms) and hypothesis-sharpness counterexamples for all three
complex-analytic pillars
in `PaperLib.Analysis.InnerFunctionRegularity.Megatheorems`:

## Main declarations

- `Complex.exists_isGarnettCarlesonContour_id`,
  `Complex.not_exists_isGarnettCarlesonContour_indicator_zero`
- `Complex.lacunaryDiskSchur`, `Complex.memAnalyticBesovSpace_lacunaryDiskSchur_three_fourths`,
  `Complex.not_memAnalyticBesovSpace_lacunaryDiskSchur_three_halves`,
  `Complex.exists_schur_holomorphic_not_memAnalyticBesovSpace_rescale_iff`
- `Complex.stolzAngleZeroSumIntegral_eq_zero_of_le_one_of_ne_zero`
- `Complex.isDiskInnerFunction_atomicDiskSingularInner`,
  `Complex.not_exists_isDiskBlaschkeProductWithZeros_atomicDiskSingularInner`,
  `Complex.memDiskHardySpace_deriv_atomicDiskSingularInner`,
  `Complex.atomicDiskSingularInner_sharpness`
-/

@[expose] public section

namespace Complex

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate

private noncomputable abbrev ray (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_ray {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖ray r θ‖ = r := by
  rw [ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma volume_Ioc_two_pi :
    volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Ioc, sub_zero]

private lemma eq_of_exp_ofReal_mul_I_eq {α β : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) (hβ0 : 0 < β) (hβ2 : β ≤ 2 * Real.pi)
    (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) : α = β := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp; have him := congr_arg Complex.im hm
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at him
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
    have h2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at him; exact him

/-! ### 1. Garnett–Cohn Carleson Contour Witness and Holomorphicity Sharpness -/
section CarlesonContourSharpness

/-- Every injective finite family of points in $\mathbb{D}$ is pseudohyperbolically separated. -/
lemma isDiskSeparatedSequence_of_injective {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1) (hinj : Function.Injective z) :
    IsDiskSeparatedSequence z := by
  classical
  cases nonempty_fintype ι; rw [isDiskSeparatedSequence_iff]; refine ⟨hz, ?_⟩
  by_cases hne : (Finset.univ.offDiag : Finset (ι × ι)).Nonempty
  · let S := Finset.univ.offDiag.image (fun p : ι × ι ↦ diskPseudoDist (z p.1) (z p.2))
    have hS : S.Nonempty := hne.image _
    have hmin_pos : 0 < S.min' hS := by
      rcases Finset.mem_image.mp (S.min'_mem hS) with ⟨⟨n, k⟩, hnk, h_eq⟩; rw [← h_eq]
      exact diskPseudoDist_pos_of_ne (hz n) (hz k) (hinj.ne (Finset.mem_offDiag.mp hnk).2.2)
    refine ⟨S.min' hS / 2, half_pos hmin_pos, fun n k hnk ↦ (half_lt_self hmin_pos).trans_le ?_⟩
    exact S.min'_le _ (Finset.mem_image.mpr
      ⟨(n, k), Finset.mem_offDiag.mpr ⟨Finset.mem_univ n, Finset.mem_univ k, hnk⟩, rfl⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 2, by norm_num, fun n k hnk ↦ absurd ?_ (Finset.notMem_empty (n, k))⟩
    rw [← hne]; exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ n, Finset.mem_univ k, hnk⟩

/-- Every finite family in $\mathbb{D}$ is a Carleson sequence with a positive constant. -/
lemma exists_isDiskCarlesonSequence_of_finite {ι : Type*} [Finite ι] {z : ι → ℂ}
    (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1) : ∃ C > 0, IsDiskCarlesonSequence z C := by
  classical
  cases nonempty_fintype ι
  refine ⟨(Fintype.card ι : ℝ) + 1, by positivity, isDiskCarlesonSequence_iff.mpr ⟨hz, ?_, ?_⟩⟩
  · rw [tsum_fintype]
    refine (Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal
      (show 1 - ‖z k‖ ≤ 2 * Real.pi by linarith [norm_nonneg (z k), Real.two_le_pi])).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.two_pi_pos])
  · intro θ₀ h hh; rw [tsum_fintype]
    have hw : ∀ k : ι, (z ⁻¹' diskCarlesonWindow θ₀ h).indicator
        (fun j ↦ ENNReal.ofReal (1 - ‖z j‖)) k ≤ ENNReal.ofReal h := fun k ↦ by
      by_cases hk : k ∈ z ⁻¹' diskCarlesonWindow θ₀ h
      · rw [Set.indicator_of_mem hk]
        exact ENNReal.ofReal_le_ofReal (by linarith [(mem_diskCarlesonWindow_iff.mp hk).1])
      · rw [Set.indicator_of_notMem hk]; exact bot_le
    refine (Finset.sum_le_sum fun k _ ↦ hw k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hh.1])

private noncomputable def quarterCircleSubarc (ε : ℝ) (k : Fin 4) : DiskCarlesonSubarc :=
  DiskCarlesonSubarc.circular (ε / 2) ((k.val : ℝ) * Real.pi / 2) (((k.val : ℝ) + 1) * Real.pi / 2)

/-- **Carleson contour base case (coordinate inner function)**: for every $\varepsilon \in (0, 1)$,
the four quarter-circle subarcs of radius $\varepsilon / 2$ form a Garnett–Cohn Carleson contour
for $\mathrm{id}$ over $\Omega = D(0, \varepsilon / 2)$. -/
theorem exists_isGarnettCarlesonContour_id {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ I : Fin 4 → DiskCarlesonSubarc, IsGarnettCarlesonContour id ε I (Metric.ball 0 (ε / 2)) := by
  let I := quarterCircleSubarc ε
  have hr₀ : 0 < ε / 2 := half_pos hε₀
  have hr₁ : ε / 2 < 1 := by linarith
  have hIn : ∀ k : Fin 4, (I k).InUnitDisc := fun k ↦ by
    dsimp [I, quarterCircleSubarc]; rw [DiskCarlesonSubarc.inUnitDisc_circular]
    refine ⟨hr₀, hr₁, ?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  have hdisj : Pairwise (Disjoint on fun k : Fin 4 ↦ (I k).openArc) := by
    intro j k hjk; rw [Function.onFun, Set.disjoint_left]; rintro z ⟨α, hα, rfl⟩ ⟨β, hβ, hz⟩
    have hj3 : (j.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hk3 : (k.val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hβα : β = α := eq_of_exp_ofReal_mul_I_eq
      (by nlinarith [Real.pi_pos, hβ.1]) (by nlinarith [Real.pi_pos, hβ.2])
      (by nlinarith [Real.pi_pos, hα.1]) (by nlinarith [Real.pi_pos, hα.2])
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr₀.ne') hz)
    rw [hβα] at hβ
    have hjk_nat : j.val < k.val + 1 := by
      exact_mod_cast (show (j.val : ℝ) < (k.val : ℝ) + 1 by nlinarith [Real.pi_pos, hα.1, hβ.2])
    have hkj_nat : k.val < j.val + 1 := by
      exact_mod_cast (show (k.val : ℝ) < (j.val : ℝ) + 1 by nlinarith [Real.pi_pos, hβ.1, hα.2])
    exact hjk (Fin.ext (by omega))
  refine ⟨I, isGarnettCarlesonContour_iff.mpr ⟨inferInstance, hε₀, hε₁, Metric.isOpen_ball,
    Metric.ball_subset_ball hr₁.le, hIn, hdisj, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨ε / 4, ⟨by linarith, by linarith⟩, fun z hz ↦ ?_, fun z hz ↦ ?_, fun k z hz ↦ ?_⟩
    · rw [id_eq]; exact (mem_ball_zero_iff.mp hz).trans (by linarith)
    · rw [id_eq]; linarith [not_lt.mp (mem_ball_zero_iff.not.mp hz.2)]
    · rcases hz with ⟨θ, _, rfl⟩
      rw [id_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨by linarith, by linarith⟩
  · rintro z ⟨hz_fr, _⟩
    rw [frontier_ball (0 : ℂ) hr₀.ne', mem_sphere_zero_iff_norm] at hz_fr
    let θ := if Complex.arg z < 0 then Complex.arg z + 2 * Real.pi else Complex.arg z
    have hz_eq : ((ε / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := by
      rw [← hz_fr]; dsimp [θ]; split_ifs with hneg
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one, Complex.norm_mul_exp_arg_mul_I]
      · exact Complex.norm_mul_exp_arg_mul_I z
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp [θ]; split_ifs with hneg
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
      · exact ⟨not_lt.mp hneg, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
    rw [Set.mem_iUnion]; rcases le_total θ (Real.pi / 2) with h1 | h1
    · exact ⟨0, θ, ⟨by norm_num; linarith [hθ_mem.1], by norm_num; linarith⟩, hz_eq⟩
    · rcases le_total θ Real.pi with h2 | h2
      · exact ⟨1, θ, ⟨by norm_num; linarith, by norm_num; linarith⟩, hz_eq⟩
      · rcases le_total θ (3 * Real.pi / 2) with h3 | h3
        · exact ⟨2, θ, ⟨by norm_num; linarith, by norm_num; linarith⟩, hz_eq⟩
        · exact ⟨3, θ, ⟨by norm_num; linarith, by norm_num; linarith [hθ_mem.2]⟩, hz_eq⟩
  · let a₀ := (I 0).leftEndpoint; let b₀ := (I 0).rightEndpoint
    have ha₀_eq : a₀ = ((ε / 2 : ℝ) : ℂ) := by simp [a₀, I, quarterCircleSubarc]
    have hb₀_eq : b₀ = ((ε / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [b₀, I, quarterCircleSubarc]
      have hexp : Complex.exp ((((((0 : ℕ) : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I := by
        rw [show (((((0 : ℕ) : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
      rw [hexp]
    have ha₀_ball : a₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [ha₀_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr₀.le]; exact hr₁
    have hb₀_ball : b₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [hb₀_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
        norm_I, mul_one]; exact hr₁
    have hab_ne : a₀ ≠ b₀ := fun h ↦ hr₀.ne' (by
      have hre := congr_arg Complex.re h
      rw [ha₀_eq, hb₀_eq, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero] at hre; exact hre)
    let d₀ := diskPseudoDist a₀ b₀
    refine ⟨d₀, d₀, diskPseudoDist_pos_of_ne ha₀_ball hb₀_ball hab_ne, le_rfl,
      diskPseudoDist_lt_one ha₀_ball hb₀_ball, fun k ↦ ?_⟩
    let u : ℂ := Complex.exp ((((k.val : ℝ) * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
    have hleft : (I k).leftEndpoint = u * a₀ := by
      rw [ha₀_eq]; dsimp [I, quarterCircleSubarc, u]; ring
    have hright : (I k).rightEndpoint = u * b₀ := by
      dsimp [b₀, I, quarterCircleSubarc, u]; rw [mul_left_comm u, ← Complex.exp_add]
      congr 2; norm_num; ring
    have heq : diskPseudoDist (I k).leftEndpoint (I k).rightEndpoint = d₀ := by
      rw [hleft, hright, diskPseudoDist_mul_left_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I _)]
    exact ⟨heq.ge, heq.le⟩
  · refine isDiskSeparatedSequence_of_injective (fun k ↦ (hIn k).midpoint_mem_ball)
      fun j k hmid ↦ by_contra fun hjk ↦
        Set.disjoint_left.mp (hdisj hjk) (hIn j).midpoint_mem_openArc
          (hmid ▸ (hIn k).midpoint_mem_openArc)
  · exact exists_isDiskCarlesonSequence_of_finite fun k ↦ (hIn k).midpoint_mem_ball

/-- **Holomorphicity sharpness for Garnett–Cohn Carleson contours**: the origin-punctured indicator
$f(z) = 0$ ($z = 0$), $f(z) = 1$ ($z \ne 0$) satisfies $\|f(z)\| \le 1$ on $\mathbb{D}$ and has
radial modulus limit $1$ at every angle $\theta \in (0, 2\pi]$, yet admits no Garnett–Cohn Carleson
contour at any level $\varepsilon \in (0, 1)$. -/
theorem not_exists_isGarnettCarlesonContour_indicator_zero :
    let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else 1
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) ∧
      (∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        Filter.Tendsto (fun r : ℝ ↦ ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 1)) ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ¬ ∃ (ι : Type) (I : ι → DiskCarlesonSubarc) (Ω : Set ℂ),
          IsGarnettCarlesonContour f ε I Ω := by
  intro f; refine ⟨fun z _ ↦ by dsimp [f]; split_ifs <;> norm_num, fun θ _ ↦ ?_,
    fun {ε} _ hε₁ ⟨ι, I, Ω, hΓ⟩ ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r hr
    simp [f, mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hr).ne') (Complex.exp_ne_zero _)]
  · rcases isGarnettCarlesonContour_iff.mp hΓ with
      ⟨_, _, _, hΩ_open, _, _, _, ⟨ε₀, ⟨hε₀0, _⟩, hΩ_lt, hcompl_gt, _⟩, _, _, _, _⟩
    have h0Ω : (0 : ℂ) ∈ Ω := by_contra fun h0nΩ ↦ by
      have hgt := hcompl_gt 0 ⟨by simp, h0nΩ⟩; simp [f] at hgt; linarith
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open 0 h0Ω
    let t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
    have hzΩ : (t : ℂ) ∈ Ω := hr_sub (by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hlt := hΩ_lt (t : ℂ) hzΩ
    have hfz : ‖f (t : ℂ)‖ = 1 := by simp [f, Complex.ofReal_ne_zero.mpr ht_pos.ne']
    linarith
end CarlesonContourSharpness

/-! ### 2. Lacunary Schur-Class Counterexample to Besov Rescaling -/
section LacunarySchurSharpness
/-- The **lacunary Schur-class function**
$g(z) = \sum_{k=0}^\infty 2^{-(k+1)} z^{2^k - 1}$ on the unit disc. -/
noncomputable def lacunaryDiskSchur (z : ℂ) : ℂ :=
  ∑' k : ℕ, (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * z ^ (2 ^ k - 1)

lemma lacunaryDiskSchur_def (z : ℂ) :
    lacunaryDiskSchur z = ∑' k : ℕ, (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * z ^ (2 ^ k - 1) := rfl

@[simp, grind =] lemma lacunaryDiskSchur_zero : lacunaryDiskSchur 0 = (2 : ℂ)⁻¹ := by
  rw [lacunaryDiskSchur_def, tsum_eq_single 0]
  · norm_num
  · intro k hk; have hlt : 1 < 2 ^ k := Nat.one_lt_two_pow hk; rw [zero_pow (by omega), mul_zero]

private lemma strictMono_two_pow_sub_one : StrictMono (fun k : ℕ ↦ 2 ^ k - 1) := fun j k hjk ↦ by
  dsimp; have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hlt : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right one_lt_two hjk; omega

private abbrev lacExp (k : ℕ) : ℕ := 2 ^ k - 1

private abbrev lacDiff (j k : ℕ) : ℤ := (lacExp j : ℤ) - (lacExp k : ℤ)

private noncomputable def lacunaryCoeff : ℕ → ℂ :=
  Function.extend lacExp (fun k : ℕ ↦ (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ)) 0

private lemma lacunaryCoeff_lacExp (k : ℕ) :
    lacunaryCoeff (lacExp k) = (((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) :=
  strictMono_two_pow_sub_one.injective.extend_apply _ _ k

private lemma lacunaryCoeff_eq_zero_of_forall_ne {n : ℕ} (hn : ∀ k : ℕ, lacExp k ≠ n) :
    lacunaryCoeff n = 0 := Function.extend_apply' _ _ _ fun ⟨k, hk⟩ ↦ hn k hk

private lemma norm_lacunaryCoeff_le_one (n : ℕ) : ‖lacunaryCoeff n‖ ≤ 1 := by
  by_cases h : ∃ k : ℕ, lacExp k = n
  · rcases h with ⟨k, rfl⟩
    rw [lacunaryCoeff_lacExp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (by norm_num)
  · push Not at h; rw [lacunaryCoeff_eq_zero_of_forall_ne h, norm_zero]; exact zero_le_one

private lemma tsum_lacunaryCoeff_mul_pow (z : ℂ) :
    (∑' n : ℕ, lacunaryCoeff n * z ^ n) = lacunaryDiskSchur z := by
  rw [lacunaryDiskSchur_def]
  refine (strictMono_two_pow_sub_one.injective.tsum_eq ?_).symm.trans
    (tsum_congr fun k ↦ by rw [lacunaryCoeff_lacExp])
  intro n hn; by_contra hnr
  exact hn (by dsimp; rw [lacunaryCoeff_eq_zero_of_forall_ne fun k hk ↦ hnr ⟨k, hk⟩, zero_mul])

/-- On the closed unit disc $\|z\| \le 1$, `lacunaryDiskSchur` satisfies $\|g(z)\| \le 1$. -/
theorem norm_lacunaryDiskSchur_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖lacunaryDiskSchur z‖ ≤ 1 := by
  rw [lacunaryDiskSchur_def]
  have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) := by
    simp_rw [pow_succ']
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsum_eq : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
    simp_rw [pow_succ', tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)]
    norm_num
  have hterm : ∀ k : ℕ,
      ‖(((2 : ℝ)⁻¹ ^ (k + 1) : ℝ) : ℂ) * z ^ (2 ^ k - 1)‖ ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz) (by positivity)).trans_eq
      (mul_one _)
  exact (norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
    ((hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hgeom |>.trans_eq
      hsum_eq)

private lemma hasFPowerSeriesOnBall_lacunaryDiskSchur {R : NNReal}
    (hR0 : 0 < R) (hR1 : (R : ℝ) < 1) :
    HasFPowerSeriesOnBall lacunaryDiskSchur
      (FormalMultilinearSeries.ofScalars ℂ lacunaryCoeff) 0 R where
  r_le := (ENNReal.coe_le_one_iff.mpr hR1.le).trans <| by
    have hrad := FormalMultilinearSeries.le_radius_of_bound
      (FormalMultilinearSeries.ofScalars ℂ lacunaryCoeff) 1 (r := (1 : NNReal)) fun n ↦ by
        simpa using norm_lacunaryCoeff_le_one n
    exact le_of_eq_of_le (by simp) hrad
  r_pos := ENNReal.coe_pos.mpr hR0
  hasSum {y} hy := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hy
    have hsum : Summable (fun n : ℕ ↦ lacunaryCoeff n * y ^ n) :=
      Summable.of_norm <| (summable_geometric_of_lt_one (norm_nonneg y)
        ((NNReal.coe_lt_coe.mpr hy).trans hR1)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [norm_mul, norm_pow]
          exact (mul_le_mul_of_nonneg_right (norm_lacunaryCoeff_le_one n)
            (pow_nonneg (norm_nonneg y) n)).trans_eq (one_mul _)
    rw [zero_add, ← tsum_lacunaryCoeff_mul_pow y]
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum.hasSum

/-- `lacunaryDiskSchur` is complex differentiable on the open unit disc. -/
theorem differentiableOn_lacunaryDiskSchur :
    DifferentiableOn ℂ lacunaryDiskSchur (Metric.ball 0 1) := fun z hz ↦ by
  obtain ⟨R, hR1, hR2⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg z) hR1; lift R to NNReal using hR0.le
  exact ((hasFPowerSeriesOnBall_lacunaryDiskSchur hR0 hR2).analyticAt_of_mem
    (by rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]; exact hR1)
    ).differentiableAt.differentiableWithinAt

private lemma diskTaylorCoeff_lacunaryDiskSchur (n : ℕ) :
    diskTaylorCoeff lacunaryDiskSchur n = lacunaryCoeff n := by
  have hfac := (hasFPowerSeriesOnBall_lacunaryDiskSchur (R := ⟨1 / 2, by norm_num⟩)
    (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) < 1; norm_num)).factorial_smul
    (y := (1 : ℂ)) n
  rw [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq, one_pow,
    smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  rw [diskTaylorCoeff_def, ← hfac,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma diskFractionalDeriv_lacunaryDiskSchur (β : ℝ) (z : ℂ) :
    diskFractionalDeriv β lacunaryDiskSchur z =
      ∑' k : ℕ, (((2 : ℝ)⁻¹ * (2 : ℝ) ^ ((β - 1) * (k : ℝ)) : ℝ) : ℂ) * z ^ (lacExp k) := by
  rw [diskFractionalDeriv_def]; simp_rw [diskTaylorCoeff_lacunaryDiskSchur]
  refine (strictMono_two_pow_sub_one.injective.tsum_eq ?_).symm.trans ?_
  · intro n hn; by_contra hnr
    exact hn (by
      dsimp; rw [lacunaryCoeff_eq_zero_of_forall_ne fun k hk ↦ hnr ⟨k, hk⟩, mul_zero, zero_mul])
  · refine tsum_congr fun k ↦ ?_; rw [lacunaryCoeff_lacExp]; congr 1; rw [← Complex.ofReal_mul]
    congr 1
    have hpow : ((lacExp k : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow
    have h2inv : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
    rw [hpow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two, pow_succ',
      ← mul_assoc, mul_comm _ (2 : ℝ)⁻¹, mul_assoc, h2inv, ← Real.rpow_add zero_lt_two]
    congr 2; ring

private lemma summable_lacunary_mode {γ r : ℝ} (hγ : γ ≤ 2) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (γ * (k : ℝ)) * r ^ (lacExp k)) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * r ^ n) := by
    have h0 := summable_geometric_of_lt_one hr0 hr1
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0])
    exact ((h2.add (h1.mul_left 2)).add h0).congr fun n ↦ by simp only [pow_one]; ring
  refine ((hbase.comp_injective strictMono_two_pow_sub_one.injective).mul_left (2 : ℝ)⁻¹
    ).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  dsimp [Function.comp_def]
  have hpow : ((lacExp k : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sub_add_cancel Nat.one_le_two_pow
  rw [hpow, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _))
    (by positivity)
  calc (2 : ℝ) ^ (γ * (k : ℝ))
      = ((2 : ℝ) ^ k) ^ γ := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    _ ≤ ((2 : ℝ) ^ k) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hγ
    _ = ((2 : ℝ) ^ k) ^ 2 := Real.rpow_ofNat _ 2

private lemma setIntegral_cos_int_mul_Ioc (m : ℤ) :
    (∫ θ in Set.Ioc 0 (2 * Real.pi), Real.cos ((m : ℝ) * θ)) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp [Measure.real, Real.pi_pos.le]
  · rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hm0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hderiv : ∀ θ ∈ Set.uIcc 0 (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Real.sin ((m : ℝ) * t) / (m : ℝ))
          (Real.cos ((m : ℝ) * θ)) θ := fun θ _ ↦ by
      simpa [mul_div_cancel_right₀ _ hm0] using
        (((hasDerivAt_id θ).const_mul (m : ℝ)).sin).div_const (m : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * m)
    rw [hsin, mul_zero, Real.sin_zero, sub_self]

private lemma diskRay_pow_eq (r θ : ℝ) (m : ℕ) :
    (ray r θ) ^ m = (r ^ m : ℂ) * Complex.exp (((m : ℝ) * θ : ℝ) * Complex.I) := by
  rw [ray, mul_pow, ← Complex.ofReal_pow, ← exp_natCast_mul]; congr 2; push_cast; ring

private lemma re_ofReal_mul_exp_ofReal_mul_I (a x : ℝ) :
    ((a : ℂ) * Complex.exp ((x : ℂ) * Complex.I)).re = a * Real.cos x := by
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- At the rescaled parameters $(\alpha / t, p t, q t) = (3 / 4, 2, 2)$, `lacunaryDiskSchur`
belongs to $B_{3/4}^{2, 2}(\mathbb{D})$. -/
theorem memAnalyticBesovSpace_lacunaryDiskSchur_three_fourths :
    MemAnalyticBesovSpace lacunaryDiskSchur (3 / 4) 2 2 := by
  rw [memAnalyticBesovSpace_iff]
  refine ⟨differentiableOn_lacunaryDiskSchur, by norm_num, zero_lt_two, zero_lt_two, ?_⟩
  rw [analyticBesovNormRpow_def, div_self two_ne_zero, show (1 : ℝ) + 3 / 4 = 7 / 4 by norm_num,
    show (2 : ℝ) - 1 = 1 by norm_num]; simp_rw [ENNReal.rpow_one, Real.rpow_one]
  let coeff (k : ℕ) : ℝ := 2⁻¹ * (2 : ℝ) ^ ((3 / 4 : ℝ) * (k : ℝ))
  have hcm_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      diskCircleMeanRpow 2 r (diskFractionalDeriv (7 / 4) lacunaryDiskSchur) ≤
        ∑' k : ℕ, ENNReal.ofReal ((coeff k) ^ 2 * r ^ (2 * lacExp k)) := fun r hr ↦ by
    let d (k : ℕ) : ℝ := coeff k * r ^ (lacExp k)
    let S (N : ℕ) (θ : ℝ) : ℂ :=
      ∑ k ∈ Finset.range N, (d k : ℂ) * Complex.exp ((((lacExp k : ℝ) * θ : ℝ) : ℂ) * Complex.I)
    have hpoint : ∀ θ : ℝ, Tendsto (fun N ↦ ENNReal.ofReal (‖S N θ‖ ^ (2 : ℝ))) atTop
        (nhds (ENNReal.ofReal
          (‖diskFractionalDeriv (7 / 4) lacunaryDiskSchur (ray r θ)‖ ^ (2 : ℝ)))) := fun θ ↦ by
      have hs : Summable (fun k : ℕ ↦
          (((2 : ℝ)⁻¹ * (2 : ℝ) ^ (((7 / 4 : ℝ) - 1) * (k : ℝ)) : ℝ) : ℂ) *
            (ray r θ) ^ (lacExp k)) := Summable.of_norm <|
        (summable_lacunary_mode (γ := 3 / 4) (by norm_num) hr.1.le hr.2).congr fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
            norm_ray hr.1.le, show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num]
      have hsum : HasSum
          (fun k : ℕ ↦ (d k : ℂ) * Complex.exp ((((lacExp k : ℝ) * θ : ℝ) : ℂ) * Complex.I))
          (diskFractionalDeriv (7 / 4) lacunaryDiskSchur (ray r θ)) := by
        rw [diskFractionalDeriv_lacunaryDiskSchur]; refine hs.hasSum.congr_fun fun k ↦ ?_
        rw [diskRay_pow_eq, show (7 / 4 : ℝ) - 1 = 3 / 4 by norm_num, ← mul_assoc,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      exact (ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const zero_le_two).comp
        continuous_norm)).continuousAt.tendsto.comp hsum.tendsto_sum_nat
    have hfatou := (lintegral_congr (μ := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
      fun θ ↦ (hpoint θ).liminf_eq.symm).le.trans (lintegral_liminf_le fun N ↦ by fun_prop)
    have hSN_int : ∀ N : ℕ,
        (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖S N θ‖ ^ (2 : ℝ))) =
          ENNReal.ofReal (2 * Real.pi) * ∑ k ∈ Finset.range N, ENNReal.ofReal ((d k) ^ 2) :=
      fun N ↦ by
        have hcont : Continuous (fun θ : ℝ ↦ ‖S N θ‖ ^ (2 : ℝ)) := by fun_prop
        rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ by positivity)]
        have hsq : ∀ θ : ℝ, ‖S N θ‖ ^ (2 : ℝ) = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            d j * d k * Real.cos ((lacDiff j k : ℝ) * θ) := fun θ ↦ by
          have hnorm_re : ‖S N θ‖ ^ (2 : ℝ) = (S N θ * star (S N θ)).re := by
            rw [Real.rpow_ofNat, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
              Complex.ofReal_re]
          rw [hnorm_re, Complex.star_def]; dsimp [S]; rw [map_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum, map_mul, Complex.conj_ofReal]
          rw [Complex.re_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hexp : Complex.exp ((((lacExp j : ℝ) * θ : ℝ) : ℂ) * Complex.I) *
              conj (Complex.exp ((((lacExp k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
              Complex.exp ((((lacDiff j k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
              ← Complex.exp_add]; congr 1; push_cast; ring
          rw [mul_mul_mul_comm, hexp, ← Complex.ofReal_mul, re_ofReal_mul_exp_ofReal_mul_I]
        simp_rw [hsq]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
          Continuous.integrableOn_Ioc (by fun_prop)]
        have hinner : ∀ j ∈ Finset.range N, (∫ θ in Set.Ioc 0 (2 * Real.pi), ∑ k ∈ Finset.range N,
            d j * d k * Real.cos ((lacDiff j k : ℝ) * θ)) = 2 * Real.pi * (d j) ^ 2 := fun j hj ↦ by
          rw [integral_finsetSum _ fun k _ ↦ Continuous.integrableOn_Ioc (by fun_prop)]
          simp_rw [integral_const_mul, setIntegral_cos_int_mul_Ioc]; rw [Finset.sum_eq_single j]
          · simp [lacDiff, sq, mul_comm]
          · intro k _ hkj
            have hne : lacDiff j k ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr
              (strictMono_two_pow_sub_one.injective.ne hkj.symm))
            rw [ite_eq_right hne, mul_zero]
          · intro hj_not; exact absurd hj hj_not
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ENNReal.ofReal_mul Real.two_pi_pos.le,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    have hlim_le : liminf (fun N ↦ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
        ENNReal.ofReal (‖S N θ‖ ^ (2 : ℝ))) atTop ≤
        ENNReal.ofReal (2 * Real.pi) * ∑' k : ℕ, ENNReal.ofReal ((d k) ^ 2) := by
      simp_rw [hSN_int]
      exact liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦
        mul_le_mul_right (sum_le_tsum _) _)
    rw [diskCircleMeanRpow_def]; refine (mul_le_mul_right (hfatou.trans hlim_le) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_mul]
    exact tsum_congr fun k ↦ by dsimp [d]; rw [mul_pow, ← pow_mul, mul_comm (lacExp k) 2]
  have hint_le : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
      diskCircleMeanRpow 2 r (diskFractionalDeriv (7 / 4) lacunaryDiskSchur) *
        ENNReal.ofReal (1 - r) ≤ ∑' k : ℕ, ENNReal.ofReal ((coeff k) ^ 2) *
          ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * lacExp k) * (1 - r)) := by
    refine (setLIntegral_mono' measurableSet_Ioo fun r hr ↦
      mul_le_mul_left (hcm_le r hr) _).trans ?_
    simp_rw [← ENNReal.tsum_mul_right]; rw [lintegral_tsum fun k ↦ by fun_prop]
    refine tsum_le_tsum fun k ↦ ?_; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ le_of_eq ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.1.le _)]
  have hbeta : ∀ k : ℕ, (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * lacExp k) * (1 - r))) ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) := fun k ↦ by
    let m := 2 * lacExp k
    have hcont : Continuous (fun r : ℝ ↦ r ^ m * (1 - r)) := by fun_prop
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
          mul_nonneg (pow_nonneg hr.1.le _) (sub_nonneg.mpr hr.2)),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (fun r : ℝ ↦ r ^ m * (1 - r)) = fun r ↦ r ^ m - r ^ (m + 1) :=
      funext fun r ↦ by rw [pow_succ]; ring
    rw [hsub, intervalIntegral.integral_sub ((continuous_pow m).intervalIntegrable _ _)
      ((continuous_pow (m + 1)).intervalIntegrable _ _), integral_pow, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]; refine ENNReal.ofReal_le_ofReal ?_
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hdiff : 1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) =
        1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by push_cast; field_simp; ring
    have hm_ge : (2 : ℝ) ^ k ≤ (m : ℝ) + 1 := by
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      exact_mod_cast (show 2 ^ k ≤ 2 * (2 ^ k - 1) + 1 by omega)
    have hprod : ((2 : ℝ) ^ k) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      rw [sq]; exact mul_le_mul hm_ge (by linarith) (by positivity) hm1_pos.le
    rw [hdiff]; exact (one_div_le_one_div_of_le (by positivity) hprod).trans_eq
      (by rw [← pow_right_comm, one_div, ← inv_pow]; norm_num)
  have hterm_le : ∀ k : ℕ, ENNReal.ofReal ((coeff k) ^ 2) *
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * lacExp k) * (1 - r))) ≤
        ENNReal.ofReal ((4 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ k) := fun k ↦ by
    refine (mul_le_mul_right (hbeta k) _).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
    have h23 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [← Real.rpow_ofNat, ← Real.rpow_mul zero_le_two]; norm_num
      nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
    have hc_sq : (coeff k) ^ 2 = (4 : ℝ)⁻¹ * ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ k := by
      dsimp [coeff]; rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, Nat.cast_ofNat,
        ← Real.rpow_mul zero_le_two,
        show (3 / 4 : ℝ) * (k : ℝ) * 2 = (3 / 2 : ℝ) * (k : ℝ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast]; norm_num
    rw [hc_sq, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)
  refine hint_le.trans_lt ((tsum_le_tsum hterm_le).trans_lt ?_)
  have hgeom : Summable (fun k : ℕ ↦ (4 : ℝ)⁻¹ * (3 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]; exact ENNReal.ofReal_lt_top

/-- At the unrescaled parameters $(\alpha, p, q) = (3 / 2, 1, 1)$, `lacunaryDiskSchur` does not
belong to $B_{3/2}^{1, 1}(\mathbb{D})$. -/
theorem not_memAnalyticBesovSpace_lacunaryDiskSchur_three_halves :
    ¬ MemAnalyticBesovSpace lacunaryDiskSchur (3 / 2) 1 1 := by
  rw [memAnalyticBesovSpace_iff]; rintro ⟨_, _, _, _, hlt⟩
  rw [analyticBesovNormRpow_def, div_one, show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num, sub_self] at hlt
  simp_rw [ENNReal.rpow_one, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at hlt
  let H := diskFractionalDeriv (5 / 2) lacunaryDiskSchur
  have hH_ray_cont : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Continuous (fun θ : ℝ ↦ H (ray r θ)) := fun r hr ↦ by
    have hb_sum := summable_lacunary_mode (γ := 3 / 2) (by norm_num) hr.1.le hr.2
    have heq : (fun θ : ℝ ↦ H (ray r θ)) = fun θ : ℝ ↦ ∑' j : ℕ,
        (((2 : ℝ)⁻¹ * (2 : ℝ) ^ (((5 / 2 : ℝ) - 1) * (j : ℝ)) : ℝ) : ℂ) * (ray r θ) ^ (lacExp j) :=
      funext fun θ ↦ diskFractionalDeriv_lacunaryDiskSchur (5 / 2) (ray r θ)
    rw [heq]; refine continuous_tsum (fun _ ↦ by fun_prop) hb_sum fun j θ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow,
      norm_ray hr.1.le, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
  have hcm_ge : ∀ (k : ℕ), ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * r ^ (lacExp k)) ≤
        diskCircleMeanRpow 1 r H := fun k r hr ↦ by
    let b (j : ℕ) : ℝ := 2⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (j : ℝ)) * r ^ (lacExp j)
    have hb_nn : ∀ j : ℕ, 0 ≤ b j := fun _ ↦ mul_nonneg (by positivity) (pow_nonneg hr.1.le _)
    have hb_sum : Summable b := summable_lacunary_mode (by norm_num) hr.1.le hr.2
    let e_neg (θ : ℝ) : ℂ := Complex.exp (-((((lacExp k : ℝ) * θ : ℝ) : ℂ) * Complex.I))
    have hre_eq : ∀ θ : ℝ, (H (ray r θ) * e_neg θ).re =
        ∑' j : ℕ, b j * Real.cos ((lacDiff j k : ℝ) * θ) := fun θ ↦ by
      have hc_sum : Summable (fun j : ℕ ↦
          ((b j : ℂ) * Complex.exp ((((lacDiff j k : ℝ) * θ : ℝ) : ℂ) * Complex.I))) :=
        Summable.of_norm <| hb_sum.congr fun j ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn j),
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have hmul : H (ray r θ) * e_neg θ = ∑' j : ℕ,
          ((b j : ℂ) * Complex.exp ((((lacDiff j k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
        dsimp [H]; rw [diskFractionalDeriv_lacunaryDiskSchur, ← tsum_mul_right]
        refine tsum_congr fun j ↦ ?_; rw [diskRay_pow_eq, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]
        dsimp [b, e_neg]; push_cast; simp only [mul_assoc]; congr 3; rw [← Complex.exp_add]
        congr 1; ring
      rw [hmul, ← Complex.reCLM_apply, ContinuousLinearMap.map_tsum Complex.reCLM hc_sum]
      exact tsum_congr fun j ↦ by rw [Complex.reCLM_apply, re_ofReal_mul_exp_ofReal_mul_I]
    have hint_re : (∫ θ in Set.Ioc 0 (2 * Real.pi), (H (ray r θ) * e_neg θ).re) =
        2 * Real.pi * b k := by
      simp_rw [hre_eq]
      have hmeas : ∀ j : ℕ, AEStronglyMeasurable
          (fun θ : ℝ ↦ b j * Real.cos ((lacDiff j k : ℝ) * θ))
          (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := fun _ ↦
        Continuous.aestronglyMeasurable (by fun_prop)
      have hbound_sum : (∑' j : ℕ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
          ‖b j * Real.cos ((lacDiff j k : ℝ) * θ)‖ₑ) ≠ ⊤ := by
        have hle : (∑' j : ℕ, ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            ‖b j * Real.cos ((lacDiff j k : ℝ) * θ)‖ₑ) ≤
            ∑' j : ℕ, ENNReal.ofReal (b j * (2 * Real.pi)) := by
          refine tsum_le_tsum fun j ↦ ?_
          have h1 : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖b j * Real.cos ((lacDiff j k : ℝ) * θ)‖ₑ ≤ ENNReal.ofReal (b j) := fun θ _ ↦ by
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hb_nn j)]
            exact ENNReal.ofReal_le_ofReal
              ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hb_nn j)).trans_eq (mul_one _))
          refine (setLIntegral_mono' measurableSet_Ioc h1).trans_eq ?_
          rw [setLIntegral_const, volume_Ioc_two_pi, ← ENNReal.ofReal_mul (hb_nn j)]
        refine ne_top_of_le_ne_top ?_ hle
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (hb_nn j) Real.two_pi_pos.le)
          (hb_sum.mul_right _)]; exact ENNReal.ofReal_ne_top
      rw [integral_tsum hmeas hbound_sum]; simp_rw [integral_const_mul, setIntegral_cos_int_mul_Ioc]
      rw [tsum_eq_single k]
      · simp [lacDiff, mul_comm]
      · intro j hjk
        have hne : lacDiff j k ≠ 0 :=
          sub_ne_zero.mpr (Int.ofNat_inj.not.mpr (strictMono_two_pow_sub_one.injective.ne hjk))
        rw [ite_eq_right hne, mul_zero]
    have hpt_le : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi), (H (ray r θ) * e_neg θ).re ≤ ‖H (ray r θ)‖ :=
      fun θ _ ↦ by
        have he1 : ‖e_neg θ‖ = 1 := by
          dsimp [e_neg]; rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
        exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul, he1, mul_one])
    have hnorm_cont : Continuous (fun θ : ℝ ↦ ‖H (ray r θ)‖) :=
      continuous_norm.comp (hH_ray_cont r hr)
    have hre_cont : Continuous (fun θ : ℝ ↦ (H (ray r θ) * e_neg θ).re) :=
      Complex.continuous_re.comp ((hH_ray_cont r hr).mul (by fun_prop))
    have hint_le : 2 * Real.pi * b k ≤ ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖H (ray r θ)‖ := by
      rw [← hint_re]; exact setIntegral_mono_on hre_cont.integrableOn_Ioc
        hnorm_cont.integrableOn_Ioc measurableSet_Ioc hpt_le
    rw [diskCircleMeanRpow_def]; simp_rw [Real.rpow_one]
    rw [← ofReal_integral_eq_lintegral_ofReal hnorm_cont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le)]
    exact ENNReal.ofReal_le_ofReal <| (le_of_eq (inv_mul_cancel_left₀ Real.two_pi_pos.ne' _).symm
      ).trans (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le))
  let I (k : ℕ) : Set ℝ := Set.Ioo (1 - (2 : ℝ)⁻¹ ^ (k + 1)) (1 - (2 : ℝ)⁻¹ ^ (k + 2))
  have hI_sub : ∀ k : ℕ, I k ⊆ Set.Ioo 0 1 := fun k r hr ↦ by
    have hpow_le : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos k)
    have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ (k + 2) := by positivity
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hI_disj : Pairwise (Disjoint on I) := by
    have hlt_d : ∀ {j k : ℕ}, j < k → Disjoint (I j) (I k) := fun {j k} hjk ↦
      Set.disjoint_left.mpr fun r hrj hrk ↦ by
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ (j + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [hrj.2, hrk.1]
    intro j k hjk; rcases lt_trichotomy j k with h | rfl | h
    · exact hlt_d h
    · exact absurd rfl hjk
    · exact (hlt_d h).symm
  have hI_int_ge : ∀ k : ℕ, ENNReal.ofReal (16 : ℝ)⁻¹ ≤ ∫⁻ r in I k, diskCircleMeanRpow 1 r H :=
    fun k ↦ by
      have hr_pow : ∀ r ∈ I k, (2 : ℝ)⁻¹ ≤ r ^ (lacExp k) := fun r hr ↦ by
        have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := hI_sub k hr
        have hle1 : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have hbern := one_add_mul_le_pow
          (show (-2 : ℝ) ≤ -((2 : ℝ)⁻¹ ^ (k + 1)) by linarith) (2 ^ k)
        have hbern_val : 1 + (2 ^ k : ℝ) * (-((2 : ℝ)⁻¹ ^ (k + 1))) = (2 : ℝ)⁻¹ := by
          have h2 : (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k = 1 := by rw [← mul_pow]; norm_num
          rw [pow_succ']; linear_combination -(2 : ℝ)⁻¹ * h2
        calc (2 : ℝ)⁻¹ = 1 + ((2 ^ k : ℕ) : ℝ) * (-((2 : ℝ)⁻¹ ^ (k + 1))) := by
              push_cast; exact hbern_val.symm
          _ ≤ (1 - (2 : ℝ)⁻¹ ^ (k + 1)) ^ (2 ^ k) := by simpa [sub_eq_add_neg] using hbern
          _ ≤ r ^ (2 ^ k) := pow_le_pow_left₀ (by linarith) hr.1.le _
          _ ≤ r ^ (lacExp k) := pow_le_pow_of_le_one hr01.1.le hr01.2.le (Nat.sub_le _ _)
      have hpt : ∀ r ∈ I k, ENNReal.ofReal ((4 : ℝ)⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))) ≤
          diskCircleMeanRpow 1 r H := fun r hr ↦
        (ENNReal.ofReal_le_ofReal (by
          calc (4 : ℝ)⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))
              = 2⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * 2⁻¹ := by ring
            _ ≤ 2⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * r ^ (lacExp k) :=
                mul_le_mul_of_nonneg_left (hr_pow r hr) (by positivity))).trans
          (hcm_ge k r (hI_sub k hr))
      have hvol : volume (I k) = ENNReal.ofReal ((4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) := by
        dsimp [I]; rw [Real.volume_Ioo]; congr 1; rw [pow_succ', pow_succ']; ring
      calc ENNReal.ofReal (16 : ℝ)⁻¹
          ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))) * volume (I k) := by
            rw [hvol, ← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
            have h2inv : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
              rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
            rw [h2inv, mul_mul_mul_comm, ← Real.rpow_add zero_lt_two,
              show (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ = (16 : ℝ)⁻¹ by norm_num,
              show (3 / 2 : ℝ) * (k : ℝ) + -(k : ℝ) = (1 / 2 : ℝ) * (k : ℝ) by ring]
            linarith [Real.one_le_rpow one_le_two (show (0 : ℝ) ≤ (1 / 2 : ℝ) * k by positivity)]
        _ = ∫⁻ _ in I k, ENNReal.ofReal ((4 : ℝ)⁻¹ * (2 : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ r in I k, diskCircleMeanRpow 1 r H := setLIntegral_mono' measurableSet_Ioo hpt
  have htop : (∫⁻ r in Set.Ioo (0 : ℝ) 1, diskCircleMeanRpow 1 r H) = ⊤ := by
    rw [← top_le_iff]
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (16 : ℝ)⁻¹ :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne').symm
      _ ≤ ∑' k : ℕ, ∫⁻ r in I k, diskCircleMeanRpow 1 r H := tsum_le_tsum hI_int_ge
      _ = ∫⁻ r in ⋃ k : ℕ, I k, diskCircleMeanRpow 1 r H :=
          (lintegral_iUnion (fun _ ↦ measurableSet_Ioo) hI_disj _).symm
      _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1, diskCircleMeanRpow 1 r H :=
          lintegral_mono_set (Set.iUnion_subset hI_sub)
  rw [htop] at hlt; exact lt_irrefl ⊤ hlt

/-- **Sharpness of `IsDiskInnerFunction` in Verbitsky–Ahern–Jevtić–GGJ Besov rescaling**: there
exist a holomorphic Schur-class function $g$ on $\mathbb{D}$ ($\|g(z)\| \le 1$ on $\mathbb{D}$) and
parameters $(p, q, \alpha, t) = (1, 1, 3 / 2, 2)$ satisfying $p, q > 0$, $1 \le \alpha < t$, and
$1 / p - 1 < \alpha$ with $g \in B_{\alpha / t}^{p t, q t}(\mathbb{D})$ and
$g \notin B_\alpha^{p, q}(\mathbb{D})$. -/
theorem exists_schur_holomorphic_not_memAnalyticBesovSpace_rescale_iff :
    ∃ (g : ℂ → ℂ) (p q α t : ℝ),
      0 < p ∧ 0 < q ∧ 1 ≤ α ∧ α < t ∧ 1 / p - 1 < α ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧
        ¬ (MemAnalyticBesovSpace g α p q ↔ MemAnalyticBesovSpace g (α / t) (p * t) (q * t)) := by
  refine ⟨lacunaryDiskSchur, 1, 1, 3 / 2, 2, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by norm_num, differentiableOn_lacunaryDiskSchur,
    fun z hz ↦ norm_lacunaryDiskSchur_le_one (mem_ball_zero_iff.mp hz).le, fun hiff ↦ ?_⟩
  have hmem : MemAnalyticBesovSpace lacunaryDiskSchur ((3 / 2 : ℝ) / 2) (1 * 2) (1 * 2) := by
    simpa only [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num, one_mul]
      using memAnalyticBesovSpace_lacunaryDiskSchur_three_fourths
  exact not_memAnalyticBesovSpace_lacunaryDiskSchur_three_halves (hiff.mpr hmem)
end LacunarySchurSharpness

/-! ### 3. Critical Stolz Aperture Degeneracy ($\eta \le 1$) -/
section StolzApertureSharpness
private lemma norm_sub_norm_mul_sq_eq {w ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖w - (‖w‖ : ℂ) * ζ‖ ^ 2 = ‖w‖ * (‖w - ζ‖ ^ 2 - (1 - ‖w‖) ^ 2) := by
  have hw_sq : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hζ_sq : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  linear_combination (1 - ‖w‖) * hw_sq + (‖w‖ ^ 2 - ‖w‖) * hζ_sq

/-- **Critical aperture degeneracy ($\eta \le 1$)**: for every countable family
$(z_k)_{k \in \iota}$ avoiding the origin ($z_k \ne 0$ for all $k$), every $\eta \le 1$, and every
$p > 0$, the Stolz-angle zero-sum $L^p$ integral vanishes identically. -/
theorem stolzAngleZeroSumIntegral_eq_zero_of_le_one_of_ne_zero {ι : Type*} [Countable ι]
    {z : ι → ℂ} (hz : ∀ k, z k ≠ 0) {η p : ℝ} (hη : η ≤ 1) (hp : 0 < p) :
    stolzAngleZeroSumIntegral z η p = 0 := by
  suffices h1 : stolzAngleZeroSumIntegral z 1 p = 0 by
    exact le_antisymm ((stolzAngleZeroSumIntegral_mono z hη hp.le).trans_eq h1) bot_le
  let S (k : ι) : Set ℝ := {θ ∈ Set.Ioc 0 (2 * Real.pi) | z k ∈ diskStolzRegion 1 θ}
  have hsub : ∀ k : ι, (S k).Subsingleton := fun k θ₁ hθ₁ θ₂ hθ₂ ↦ by
    have hray : ∀ {θ : ℝ}, z k ∈ diskStolzRegion 1 θ →
        z k = (‖z k‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun {θ} hmem ↦ by
      obtain ⟨_, hstolz⟩ := mem_diskStolzRegion_iff.mp hmem; rw [one_mul] at hstolz
      have hnonpos : ‖z k - (‖z k‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ 0 := by
        rw [norm_sub_norm_mul_sq_eq (Complex.norm_exp_ofReal_mul_I θ)]
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
          (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hstolz 2))
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _))))
    exact eq_of_exp_ofReal_mul_I_eq hθ₁.1.1 hθ₁.1.2 hθ₂.1.1 hθ₂.1.2 <|
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz k)))
        ((hray hθ₁.2).symm.trans (hray hθ₂.2))
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
      (stolzAngleZeroSum z 1 θ) ^ p = 0 := by
    have hnull : volume (⋃ k : ι, S k) = 0 :=
      measure_iUnion_null fun k ↦ (hsub k).measure_zero volume
    rw [ae_restrict_iff' measurableSet_Ioc, eventually_iff_exists_mem]
    refine ⟨(⋃ k : ι, S k)ᶜ, mem_ae_iff.mpr (by rwa [compl_compl]), fun θ hnot hθ_Ioc ↦ ?_⟩
    have hsum0 : stolzAngleZeroSum z 1 θ = 0 := by
      rw [stolzAngleZeroSum_def, tsum_eq_zero_iff]
      exact fun k ↦ Set.indicator_of_notMem (fun hk ↦ hnot (Set.mem_iUnion.mpr ⟨k, hθ_Ioc, hk⟩)) _
    rw [hsum0, ENNReal.zero_rpow_of_pos hp]
  rw [stolzAngleZeroSumIntegral_def, lintegral_congr_ae hae, lintegral_zero]
end StolzApertureSharpness

/-! ### 4. Atomic Singular Inner Function and Exponent $p > 1 / 2$ Sharpness -/
section AtomicSingularSharpness
private lemma re_add_one_div_sub_one (z : ℂ) :
    ((z + 1) / (z - 1)).re = (‖z‖ ^ 2 - 1) / ‖z - 1‖ ^ 2 := by
  rw [Complex.div_re, ← add_div]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, add_zero, sub_zero, Complex.normSq_eq_norm_sq]
  have hsq : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  congr 1; linarith

/-- Exact modulus formula $\|S(z)\| = \exp\left(\frac{\|z\|^2 - 1}{\|z - 1\|^2}\right)$. -/
lemma norm_atomicDiskSingularInner (z : ℂ) :
    ‖atomicDiskSingularInner z‖ = Real.exp ((‖z‖ ^ 2 - 1) / ‖z - 1‖ ^ 2) := by
  rw [atomicDiskSingularInner_apply, Complex.norm_exp, re_add_one_div_sub_one]

private lemma ne_one_of_mem_ball_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : z ≠ 1 := by
  rintro rfl; exact lt_irrefl (1 : ℝ) (by simpa using mem_ball_zero_iff.mp hz)

/-- For every $z \in \mathbb{D}$, $\|S(z)\| < 1$. -/
lemma norm_atomicDiskSingularInner_lt_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖atomicDiskSingularInner z‖ < 1 := by
  rw [norm_atomicDiskSingularInner, Real.exp_lt_one_iff]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg z])
    (sq_pos_of_pos (norm_sub_pos_iff.mpr (ne_one_of_mem_ball_one hz)))

private lemma differentiableAt_atomicDiskSingularInner {z : ℂ} (hz : z ≠ 1) :
    DifferentiableAt ℂ atomicDiskSingularInner z := by
  rw [atomicDiskSingularInner_def]
  exact ((differentiableAt_id.add (differentiableAt_const (1 : ℂ))).div
    (differentiableAt_id.sub (differentiableAt_const (1 : ℂ))) (sub_ne_zero.mpr hz)).cexp

/-- The atomic singular inner function $S(z) = \exp\left(\frac{z + 1}{z - 1}\right)$ is an inner
function on $\mathbb{D}$. -/
theorem isDiskInnerFunction_atomicDiskSingularInner :
    IsDiskInnerFunction atomicDiskSingularInner := by
  rw [isDiskInnerFunction_iff]
  refine ⟨fun z hz ↦ (differentiableAt_atomicDiskSingularInner
      (ne_one_of_mem_ball_one hz)).differentiableWithinAt,
    fun z hz ↦ (norm_atomicDiskSingularInner_lt_one hz).le, ?_⟩
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), θ ∈ Set.Ioo 0 (2 * Real.pi) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact (by rw [ae_iff]; simp : ∀ᵐ θ : ℝ ∂volume, θ ≠ 2 * Real.pi).mono fun θ hne hIoc ↦
      ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne⟩
  refine hae.mono fun θ hθ ↦ ?_; let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ1 : ζ ≠ 1 := fun h1 ↦ hθ.2.ne <|
    eq_of_exp_ofReal_mul_I_eq hθ.1 hθ.2.le Real.two_pi_pos le_rfl (h1.trans (by
      rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_two_pi_mul_I.symm))
  have htend_z : Tendsto (fun r : ℝ ↦ (r : ℂ) * ζ) (nhdsWithin 1 (Set.Iio 1)) (nhds ζ) := by
    simpa only [Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  have ht := (continuous_norm.tendsto (atomicDiskSingularInner ζ)).comp
    ((differentiableAt_atomicDiskSingularInner hζ1).continuousAt.tendsto.comp htend_z)
  rwa [norm_atomicDiskSingularInner, Complex.norm_exp_ofReal_mul_I, one_pow, sub_self, zero_div,
    Real.exp_zero] at ht

/-- The atomic singular inner function $S$ is not a Blaschke product over any zero family. -/
theorem not_isDiskBlaschkeProductWithZeros_atomicDiskSingularInner {ι : Type*} (z : ι → ℂ) :
    ¬ IsDiskBlaschkeProductWithZeros atomicDiskSingularInner z := by
  rw [isDiskBlaschkeProductWithZeros_iff]; rintro ⟨hcond, _, c, hc, hprod⟩
  have hisEmpty : IsEmpty ι := ⟨fun k ↦ by
    have hev : (fun s : Finset ι ↦ ∏ j ∈ s, diskBlaschkeFactor (z j) (z k)) =ᶠ[atTop]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [eventually_ge_atTop {k}] with s hs
      exact Finset.prod_eq_zero (Finset.singleton_subset_iff.mp hs) (diskBlaschkeFactor_self _)
    have h0 := tendsto_nhds_unique (hprod (z k) (hcond.mem_ball k))
      (tendsto_const_nhds.congr' hev.symm)
    have hS0 := (mul_eq_zero.mp h0).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)))
    rw [atomicDiskSingularInner_apply] at hS0; exact Complex.exp_ne_zero _ hS0⟩
  have hnorm := congr_arg norm (tendsto_nhds_unique (hprod 0 (by simp)) hasProd_empty)
  simp only [norm_mul, norm_inv, hc, inv_one, one_mul, norm_one, norm_atomicDiskSingularInner,
    norm_zero, zero_pow two_ne_zero, zero_sub, norm_neg, one_pow, div_one] at hnorm
  exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne hnorm

/-- The atomic singular inner function admits no Blaschke-product zero representation. -/
theorem not_exists_isDiskBlaschkeProductWithZeros_atomicDiskSingularInner :
    ¬ ∃ (ι : Type) (z : ι → ℂ), IsDiskBlaschkeProductWithZeros atomicDiskSingularInner z :=
  fun ⟨_, z, hB⟩ ↦ not_isDiskBlaschkeProductWithZeros_atomicDiskSingularInner z hB

private lemma hasDerivAt_atomicDiskSingularInner {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt atomicDiskSingularInner ((-2 / (z - 1) ^ 2) * atomicDiskSingularInner z) z := by
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hquot : HasDerivAt (fun w : ℂ ↦ (w + 1) / (w - 1)) (-2 / (z - 1) ^ 2) z := by
    convert ((hasDerivAt_id z).add (hasDerivAt_const z (1 : ℂ))).div
      ((hasDerivAt_id z).sub (hasDerivAt_const z (1 : ℂ))) hsub using 1
    · rfl
    · change -2 / (z - 1) ^ 2 = ((1 + 0) * (z - 1) - (z + 1) * (1 - 0)) / (z - 1) ^ 2; ring
  rw [atomicDiskSingularInner_def]; simpa [atomicDiskSingularInner_apply, mul_comm] using hquot.cexp

private lemma differentiableOn_deriv_atomicDiskSingularInner :
    DifferentiableOn ℂ (deriv atomicDiskSingularInner) (Metric.ball 0 1) := by
  refine DifferentiableOn.congr (fun z hz ↦ ?_)
    fun z hz ↦ (hasDerivAt_atomicDiskSingularInner (ne_one_of_mem_ball_one hz)).deriv
  have hne : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (ne_one_of_mem_ball_one hz))
  have hd_sub : DifferentiableAt ℂ (fun w : ℂ ↦ (w - 1) ^ 2) z :=
    ((differentiableAt_id (x := z)).sub (differentiableAt_const (1 : ℂ))).pow 2
  exact (((differentiableAt_const (-2 : ℂ)).div hd_sub hne).mul
    (differentiableAt_atomicDiskSingularInner (ne_one_of_mem_ball_one hz))).differentiableWithinAt

private lemma norm_deriv_atomicDiskSingularInner_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv atomicDiskSingularInner z‖ ≤ 2 / ‖z - 1‖ ^ 2 := by
  rw [(hasDerivAt_atomicDiskSingularInner (ne_one_of_mem_ball_one hz)).deriv, norm_mul,
    norm_div, norm_neg, norm_ofNat, norm_pow]
  exact (mul_le_mul_of_nonneg_left (norm_atomicDiskSingularInner_lt_one hz).le
    (by positivity)).trans_eq (mul_one _)

private lemma two_mul_sin_sq_le_norm_ray_sub_one_sq {r : ℝ} (hr : 1 / 2 ≤ r) (θ : ℝ) :
    2 * Real.sin (θ / 2) ^ 2 ≤ ‖ray r θ - 1‖ ^ 2 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, Real.cos_sq']
    ring
  have hnorm : ‖ray r θ - 1‖ ^ 2 = (r - 1) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    rw [ray, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [hnorm, hcos]; nlinarith [sq_nonneg (r - 1), sq_nonneg (Real.sin (θ / 2))]

private lemma norm_deriv_atomic_rpow_le_of_sin_ge {r θ u p : ℝ}
    (hr0 : 0 ≤ r) (hr_half : 1 / 2 ≤ r) (hr1 : r < 1) (hp₀ : 0 < p)
    (hu_pos : 0 < u) (hsin : u / Real.pi ≤ Real.sin (θ / 2)) :
    ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p ≤ Real.pi ^ (2 * p) * u ^ (-2 * p) := by
  have hz : ray r θ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_ray hr0]; exact hr1
  have hup : 0 < u / Real.pi := div_pos hu_pos Real.pi_pos
  have hnorm_le : ‖deriv atomicDiskSingularInner (ray r θ)‖ ≤ (Real.pi / u) ^ 2 := by
    calc ‖deriv atomicDiskSingularInner (ray r θ)‖
        ≤ 2 / ‖ray r θ - 1‖ ^ 2 := norm_deriv_atomicDiskSingularInner_le hz
      _ ≤ 2 / (2 * Real.sin (θ / 2) ^ 2) := div_le_div_of_nonneg_left zero_le_two
          (mul_pos zero_lt_two (sq_pos_of_pos (hup.trans_le hsin)))
          (two_mul_sin_sq_le_norm_ray_sub_one_sq hr_half θ)
      _ ≤ 2 / (2 * (u / Real.pi) ^ 2) := div_le_div_of_nonneg_left zero_le_two (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hup.le hsin 2) zero_le_two)
      _ = (Real.pi / u) ^ 2 := by field_simp [hu_pos.ne', Real.pi_pos.ne']
  calc ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p
      ≤ ((Real.pi / u) ^ 2) ^ p := Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp₀.le
    _ = Real.pi ^ (2 * p) * u ^ (-2 * p) := by
        rw [← Real.rpow_natCast (Real.pi / u) 2,
          ← Real.rpow_mul (div_nonneg Real.pi_pos.le hu_pos.le),
          Nat.cast_ofNat, Real.div_rpow Real.pi_pos.le hu_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hu_pos.le, neg_mul]

/-- **Sub-threshold Hardy regularity of $S'$ ($0 < p < 1 / 2$)**: for every $0 < p < 1 / 2$, the
derivative of $S(z) = \exp\left(\frac{z + 1}{z - 1}\right)$ belongs to $H^p(\mathbb{D})$. -/
theorem memDiskHardySpace_deriv_atomicDiskSingularInner {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1 / 2) : MemDiskHardySpace (deriv atomicDiskSingularInner) p := by
  rw [memDiskHardySpace_iff]; have hdiff_dS := differentiableOn_deriv_atomicDiskSingularInner
  refine ⟨hdiff_dS, hp₀, max 8 ((1 / (1 - 2 * p)) ^ (1 / p)),
    le_max_of_le_left (by norm_num), fun r hr ↦ ?_⟩
  by_cases hr_half : r < 1 / 2
  · refine (diskIntegralMeanLp_le_of_norm_le_const (r := r) hp₀ (by norm_num) fun θ _ ↦ ?_).trans
      (le_max_left _ _)
    have hz : ray r θ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_ray hr.1]; linarith
    have hsub : 1 / 2 ≤ ‖ray r θ - 1‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (ray r θ); rw [norm_one, norm_ray hr.1, norm_sub_rev] at h
      linarith
    exact (norm_deriv_atomicDiskSingularInner_le hz).trans ((div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_left₀ (by positivity) hsub 2)).trans_eq (by norm_num))
  · push Not at hr_half; refine le_trans ?_ (le_max_right _ _); rw [diskIntegralMeanLp_def]
    have hcont_f : Continuous (fun θ : ℝ ↦ ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p) :=
      (Real.continuous_rpow_const hp₀.le).comp <| continuous_norm.comp <|
        hdiff_dS.continuousOn.comp_continuous (by fun_prop) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_ray hr.1]; exact hr.2
    have hae_union : (Set.Ioc (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
        Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) := by
      have h1 : Set.Ioo (0 : ℝ) (2 * Real.pi) \ {Real.pi} =
          Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨h0, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h0, ·⟩) (⟨·, h2⟩),
          fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith [Real.pi_pos]⟩, h1.ne⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [Real.pi_pos], h2⟩, h1.ne'⟩)⟩
      exact Ioo_ae_eq_Ioc.symm.trans
        (h1 ▸ (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (by simp))).symm)
    have hneg2p : -1 < -2 * p := by linarith
    have hi_base : IntervalIntegrable (fun u : ℝ ↦ u ^ (-2 * p)) volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' hneg2p
    have hint1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
      (hi_base.const_mul (Real.pi ^ (2 * p)))
    have hint2 : IntegrableOn (fun θ : ℝ ↦ Real.pi ^ (2 * p) * (2 * Real.pi - θ) ^ (-2 * p))
        (Set.Ioo Real.pi (2 * Real.pi)) volume := by
      have hcomp := (hi_base.comp_sub_left (2 * Real.pi)).symm
      rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
        (hcomp.const_mul _)
    have hbound1 : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p ≤ Real.pi ^ (2 * p) * θ ^ (-2 * p) :=
      fun θ hθ ↦ norm_deriv_atomic_rpow_le_of_sin_ge hr.1 hr_half hr.2 hp₀ hθ.1
        ((le_of_eq (by field_simp [Real.pi_pos.ne'])).trans
          (Real.mul_le_sin (by linarith [hθ.1]) (by linarith [hθ.2])))
    have hbound2 : ∀ θ ∈ Set.Ioo Real.pi (2 * Real.pi),
        ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p ≤
          Real.pi ^ (2 * p) * (2 * Real.pi - θ) ^ (-2 * p) := fun θ hθ ↦ by
      have hsin_eq : Real.sin (θ / 2) = Real.sin ((2 * Real.pi - θ) / 2) := by
        rw [show θ / 2 = Real.pi - (2 * Real.pi - θ) / 2 by ring, Real.sin_pi_sub]
      exact norm_deriv_atomic_rpow_le_of_sin_ge hr.1 hr_half hr.2 hp₀ (by linarith [hθ.2])
        (hsin_eq ▸ (le_of_eq (by field_simp [Real.pi_pos.ne'])).trans
          (Real.mul_le_sin (by linarith [hθ.2]) (by linarith [hθ.1])))
    have hval1 : (∫ θ in Set.Ioo 0 Real.pi, Real.pi ^ (2 * p) * θ ^ (-2 * p)) =
        Real.pi / (1 - 2 * p) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl hneg2p), Real.zero_rpow (by linarith), sub_zero, mul_div_assoc',
        ← Real.rpow_add Real.pi_pos, show 2 * p + (-2 * p + 1) = 1 by ring, Real.rpow_one,
        show -2 * p + 1 = 1 - 2 * p by ring]
    have hval2 : (∫ θ in Set.Ioo Real.pi (2 * Real.pi),
        Real.pi ^ (2 * p) * (2 * Real.pi - θ) ^ (-2 * p)) = Real.pi / (1 - 2 * p) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-2 * p)) (2 * Real.pi),
        sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring,
        ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, hval1]
    have hdisj_u : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ioo Real.pi (2 * Real.pi)) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo 0 Real.pi) (h2 : _ ∈ Set.Ioo _ _) ↦
        lt_irrefl _ (h1.2.trans h2.1)
    have hf_Ioc : IntegrableOn (fun θ : ℝ ↦ ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p)
        (Set.Ioc 0 (2 * Real.pi)) volume := hcont_f.integrableOn_Ioc
    have hf1 : IntegrableOn (fun θ : ℝ ↦ ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p)
        (Set.Ioo 0 Real.pi) volume :=
      hf_Ioc.mono_set fun x hx ↦ ⟨hx.1, hx.2.le.trans (by linarith [Real.pi_pos])⟩
    have hf2 : IntegrableOn (fun θ : ℝ ↦ ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p)
        (Set.Ioo Real.pi (2 * Real.pi)) volume :=
      hf_Ioc.mono_set fun x hx ↦ ⟨Real.pi_pos.trans hx.1, hx.2.le⟩
    have hint_tot : (∫ θ in Set.Ioc 0 (2 * Real.pi),
        ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p) ≤ 2 * Real.pi / (1 - 2 * p) := by
      rw [setIntegral_congr_set hae_union, setIntegral_union hdisj_u measurableSet_Ioo hf1 hf2]
      have hi1 := setIntegral_mono_on hf1 hint1 measurableSet_Ioo hbound1
      have hi2 := setIntegral_mono_on hf2 hint2 measurableSet_Ioo hbound2
      rw [hval1] at hi1; rw [hval2] at hi2; exact (add_le_add hi1 hi2).trans_eq (by ring)
    have hmean_le : (2 * Real.pi)⁻¹ * (∫ θ in Set.Ioc 0 (2 * Real.pi),
        ‖deriv atomicDiskSingularInner (ray r θ)‖ ^ p) ≤ 1 / (1 - 2 * p) :=
      (mul_le_mul_of_nonneg_left hint_tot (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
        (by field_simp [Real.pi_pos.ne'])
    exact Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p))
      hmean_le (one_div_pos.mpr hp₀).le

/-- **Sharpness of $p > 1 / 2$ in the Ahern–Clark / Gröhn–Nicolau theorem**: the atomic singular
inner function $S(z) = \exp\left(\frac{z + 1}{z - 1}\right)$ is an inner function on $\mathbb{D}$
that is not a Blaschke product, yet satisfies $S' \in H^p(\mathbb{D})$ for every $0 < p < 1 / 2$. -/
theorem atomicDiskSingularInner_sharpness :
    IsDiskInnerFunction atomicDiskSingularInner ∧
      (¬ ∃ (ι : Type) (z : ι → ℂ), IsDiskBlaschkeProductWithZeros atomicDiskSingularInner z) ∧
      ∀ {p : ℝ}, 0 < p → p < 1 / 2 → MemDiskHardySpace (deriv atomicDiskSingularInner) p :=
  ⟨isDiskInnerFunction_atomicDiskSingularInner,
    not_exists_isDiskBlaschkeProductWithZeros_atomicDiskSingularInner,
    fun hp₀ hp₁ ↦ memDiskHardySpace_deriv_atomicDiskSingularInner hp₀ hp₁⟩
end AtomicSingularSharpness

end Complex
