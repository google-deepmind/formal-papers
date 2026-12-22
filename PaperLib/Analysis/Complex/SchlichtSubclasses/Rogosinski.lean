module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Möbius Disc-Target Subordination Maps and Rogosinski's Convex Subordination Theorem

This module develops two foundational tools in geometric function theory on the open unit disc
`Metric.ball (0 : ℂ) 1`:

1. **Möbius disc-target subordination maps** (`PaperLib.Complex.moebiusDiscSubord`): for
   $M > 0$ and $|a| < M$, the Möbius transformation
   $$q_{M, a}(z) = M \frac{M z + a}{M + \overline{a} z}$$
   maps `Metric.ball (0 : ℂ) 1` biholomorphically onto `Metric.ball (0 : ℂ) M` with
   $q_{M, a}(0) = a$, characterizing bounded origin-preserving holomorphic functions via
   subordination $g \prec q_{M, 0}$.
2. **Rogosinski's convex subordination coefficient theorem** (Rogosinski 1943): whenever $q$ is
   holomorphic and injective on `Metric.ball (0 : ℂ) 1` with $q(0) = 0$ and real-convex image
   $q(B(0, 1))$, every holomorphic function $p \prec q$ on `Metric.ball (0 : ℂ) 1` satisfies
   $$\left|\frac{p^{(n)}(0)}{n!}\right| \le |q'(0)| \qquad \forall n \ge 1,$$
   proved via root-of-unity averaging, character orthogonality, holomorphic $n$-th root
   extraction on $B(0, 1)$, and the univalent subordination characterization. In particular, every
   function subordinate to $q \in \mathcal{C}$ (`Complex.IsConvexAnalytic`) has all
   positive-index Taylor coefficients bounded in modulus by $1$. Sharpness is witnessed by
   $p(z) = q(z^n)$, while the Koebe function $k(z) = z / (1 - z)^2 \prec k(z)$ shows that
   convexity of $q(B(0, 1))$ cannot be omitted.

## Main definitions

- `PaperLib.Complex.moebiusDiscSubord`: the Möbius disc-target subordination map $q_{M, a}$.

## Main results

- `PaperLib.Complex.differentiableOn_moebiusDiscSubord`,
  `PaperLib.Complex.injOn_moebiusDiscSubord`, `PaperLib.Complex.image_moebiusDiscSubord_ball`,
  `PaperLib.Complex.convex_image_moebiusDiscSubord_ball`,
  `PaperLib.Complex.deriv_moebiusDiscSubord_zero_left`,
  `PaperLib.Complex.isSubordinate_moebiusDiscSubord_zero_iff`: mapping, convexity, derivative,
  and subordination properties of $q_{M, a}$.
- `PaperLib.Complex.IsSubordinate.rogosinski_norm_taylorCoeffZero_le`,
  `PaperLib.Complex.IsSubordinate.rogosinski_norm_taylorCoeffZero_le_one_coeff`,
  `PaperLib.Complex.IsConvexAnalytic.rogosinski_norm_taylorCoeffZero_le_one`: Rogosinski's
  convex subordination coefficient bound and its specialization to `Complex.IsConvexAnalytic`.
- `PaperLib.Complex.isSubordinate_comp_pow_ball`,
  `PaperLib.Complex.norm_taylorCoeffZero_comp_pow_self`,
  `PaperLib.Complex.koebe_rogosinski_nonconvex_counterexample`: sharpness for $z \mapsto q(z^n)$
  and non-convex failure for the Koebe function $z / (1 - z)^2$.

## References

- Werner Rogosinski, *On the Coefficients of Subordinate Functions*, Proc. London Math. Soc.
  s2-48 (1945), no. 1, 48–82, doi:10.1112/plms/s2-48.1.48.
- Sanford S. Miller and Petru T. Mocanu, *Differential subordinations and univalent functions*,
  Michigan Math. J. 28 (1981), no. 2, 157–172, doi:10.1307/mmj/1029002507.
- Derek K. Thomas, Nikola Tuneski, and Allu Vasudevarao, *Univalent Functions*, De Gruyter,
  2018, doi:10.1515/9783110560961.
- Marvin Rosenblum and James Rovnyak, *Topics in Hardy Classes and Univalent Functions*,
  Birkhäuser, 1994, doi:10.1007/978-3-0348-8520-1.
- Glenn Schober, *Univalent Functions-Selected Topics*, Springer, 1975,
  doi:10.1007/bfb0077279.
* Hesam Mahzoon, Rahim Kargar, *Further results for a subclass of univalent functions related
  with differential equation*, arXiv:1901.02408 (2019) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal

namespace PaperLib.Complex

open _root_.Complex

/-! ### Möbius disc-target subordination map $q_{M, a}$ -/

section DiscSubordMap

/-- The Möbius disc-target subordination map
$q_{M, a}(z) = M \frac{M z + a}{M + \overline{a} z}$ for $M \in \mathbb{R}$ and
$a, z \in \mathbb{C}$. When $0 < M$ and $|a| < M$, it maps `Metric.ball (0 : ℂ) 1`
biholomorphically onto `Metric.ball (0 : ℂ) M` sending `0` to `a`. -/
noncomputable def moebiusDiscSubord (M : ℝ) (a z : ℂ) : ℂ :=
  (M : ℂ) * (((M : ℂ) * z + a) / ((M : ℂ) + starRingEnd ℂ a * z))

/-- Definitional formula for `PaperLib.Complex.moebiusDiscSubord M a` as a function `ℂ → ℂ`. -/
theorem moebiusDiscSubord_def (M : ℝ) (a : ℂ) :
    moebiusDiscSubord M a = fun z : ℂ ↦
      (M : ℂ) * (((M : ℂ) * z + a) / ((M : ℂ) + starRingEnd ℂ a * z)) := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Complex.moebiusDiscSubord`. -/
@[simp, grind =]
theorem moebiusDiscSubord_apply (M : ℝ) (a z : ℂ) :
    moebiusDiscSubord M a z =
      (M : ℂ) * (((M : ℂ) * z + a) / ((M : ℂ) + starRingEnd ℂ a * z)) := by
  rfl

/-- When `M ≠ 0`, `PaperLib.Complex.moebiusDiscSubord M a` evaluates to `a` at the origin. -/
theorem moebiusDiscSubord_zero_right {M : ℝ} (hM : M ≠ 0) (a : ℂ) :
    moebiusDiscSubord M a 0 = a := by
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM
  rw [moebiusDiscSubord_apply, mul_zero, zero_add, mul_zero, add_zero, mul_div_cancel₀ _ hMc]

/-- When `M ≠ 0` and `a = 0`, `PaperLib.Complex.moebiusDiscSubord M 0 z` simplifies to
`(M : ℂ) * z`. -/
theorem moebiusDiscSubord_zero_left {M : ℝ} (hM : M ≠ 0) (z : ℂ) :
    moebiusDiscSubord M 0 z = (M : ℂ) * z := by
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM
  rw [moebiusDiscSubord_apply, map_zero, zero_mul, add_zero, add_zero, mul_div_cancel_left₀ _ hMc]

private lemma moebiusDiscSubord_eq_mul_moebius {M : ℝ} (hM : M ≠ 0) (a : ℂ) :
    moebiusDiscSubord M a = fun z : ℂ ↦
      (M : ℂ) * ((z - -(a / (M : ℂ))) / (1 - starRingEnd ℂ (-(a / (M : ℂ))) * z)) := by
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM
  ext z
  rw [moebiusDiscSubord_apply]
  congr 1
  have ha_eq : a = (M : ℂ) * (a / (M : ℂ)) := (mul_div_cancel₀ a hMc).symm
  have hconj : starRingEnd ℂ a = (M : ℂ) * starRingEnd ℂ (a / (M : ℂ)) := by
    rw [map_div₀, conj_ofReal, mul_div_cancel₀ _ hMc]
  have hnum : (M : ℂ) * z + a = (M : ℂ) * (z - -(a / (M : ℂ))) := by
    nth_rw 1 [ha_eq]
    ring
  have hden : (M : ℂ) + starRingEnd ℂ a * z =
      (M : ℂ) * (1 - starRingEnd ℂ (-(a / (M : ℂ))) * z) := by
    rw [hconj, map_neg]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hMc]

private lemma norm_neg_div_lt_one {M : ℝ} {a : ℂ} (hM : 0 < M) (ha : ‖a‖ < M) :
    ‖-(a / (M : ℂ))‖ < 1 := by
  rw [norm_neg, norm_div, norm_real, Real.norm_of_nonneg hM.le, div_lt_one hM]
  exact ha

/-- For `0 < M` and `‖a‖ < M`, `PaperLib.Complex.moebiusDiscSubord M a` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_moebiusDiscSubord {M : ℝ} {a : ℂ} (hM : 0 < M) (ha : ‖a‖ < M) :
    DifferentiableOn ℂ (moebiusDiscSubord M a) (Metric.ball 0 1) := by
  rw [moebiusDiscSubord_eq_mul_moebius hM.ne' a]
  exact (differentiableOn_const (M : ℂ)).mul
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (norm_neg_div_lt_one hM ha))

/-- For `0 < M` and `‖a‖ < M`, `PaperLib.Complex.moebiusDiscSubord M a` is injective on
`Metric.ball (0 : ℂ) 1`. -/
theorem injOn_moebiusDiscSubord {M : ℝ} {a : ℂ} (hM : 0 < M) (ha : ‖a‖ < M) :
    Set.InjOn (moebiusDiscSubord M a) (Metric.ball 0 1) := by
  rw [moebiusDiscSubord_eq_mul_moebius hM.ne' a]
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
  have hinj :=
    (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (norm_neg_div_lt_one hM ha)).injOn
  intro z₁ hz₁ z₂ hz₂ heq
  exact hinj hz₁ hz₂ (mul_left_cancel₀ hMc heq)

/-- For `0 < M` and `‖a‖ < M`, `PaperLib.Complex.moebiusDiscSubord M a` maps
`Metric.ball (0 : ℂ) 1` onto `Metric.ball (0 : ℂ) M`. -/
theorem image_moebiusDiscSubord_ball {M : ℝ} {a : ℂ} (hM : 0 < M) (ha : ‖a‖ < M) :
    moebiusDiscSubord M a '' Metric.ball 0 1 = Metric.ball 0 M := by
  have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM.ne'
  let b : ℂ := a / (M : ℂ)
  have hb_neg : ‖-b‖ < 1 := norm_neg_div_lt_one hM ha
  have hb : ‖b‖ < 1 := by simpa using hb_neg
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [moebiusDiscSubord_eq_mul_moebius hM.ne' a]
    have hφz : (z - -b) / (1 - starRingEnd ℂ (-b) * z) ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb_neg hz
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hM.le]
    simpa [b] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hφz) hM
  · intro hw
    let u : ℂ := w / (M : ℂ)
    have hu : u ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hM.le, div_lt_one hM]
      exact mem_ball_zero_iff.mp hw
    let z : ℂ := (u - b) / (1 - starRingEnd ℂ b * u)
    have hz : z ∈ Metric.ball (0 : ℂ) 1 :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hb hu
    refine ⟨z, hz, ?_⟩
    rw [moebiusDiscSubord_eq_mul_moebius hM.ne' a]
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hb hu
    dsimp only at hinv
    change (M : ℂ) * ((z - -b) / (1 - starRingEnd ℂ (-b) * z)) = w
    rw [hinv]
    exact mul_div_cancel₀ w hMc

/-- For `0 < M` and `‖a‖ < M`, the image of `Metric.ball (0 : ℂ) 1` under
`PaperLib.Complex.moebiusDiscSubord M a` is convex over `ℝ`. -/
theorem convex_image_moebiusDiscSubord_ball {M : ℝ} {a : ℂ} (hM : 0 < M) (ha : ‖a‖ < M) :
    Convex ℝ (moebiusDiscSubord M a '' Metric.ball 0 1) := by
  rw [image_moebiusDiscSubord_ball hM ha]
  exact convex_ball 0 M

/-- When `M ≠ 0`, the derivative of `PaperLib.Complex.moebiusDiscSubord M 0` at `0` equals
`(M : ℂ)`. -/
theorem deriv_moebiusDiscSubord_zero_left {M : ℝ} (hM : M ≠ 0) :
    deriv (moebiusDiscSubord M 0) 0 = (M : ℂ) := by
  rw [funext (moebiusDiscSubord_zero_left hM)]
  simp

/-- For `0 < M` and a function `g` holomorphic on `Metric.ball (0 : ℂ) 1`, `g` is subordinate to
`PaperLib.Complex.moebiusDiscSubord M 0` if and only if `g 0 = 0` and `‖g z‖ < M` for every
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_moebiusDiscSubord_zero_iff {M : ℝ} (hM : 0 < M) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    IsSubordinate g (moebiusDiscSubord M 0) ↔
      g 0 = 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ < M := by
  have ha0 : ‖(0 : ℂ)‖ < M := by simpa using hM
  rw [isSubordinate_iff_of_injOn hg (differentiableOn_moebiusDiscSubord hM ha0)
      (injOn_moebiusDiscSubord hM ha0),
    moebiusDiscSubord_zero_right hM.ne' 0, image_moebiusDiscSubord_ball hM ha0,
    Set.image_subset_iff]
  simp only [Set.subset_def, mem_preimage, mem_ball_zero_iff]

end DiscSubordMap

/-! ### Rogosinski's convex subordination coefficient theorem -/

section Rogosinski

private noncomputable def rootOfUnityExp (n j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (j : ℂ) / (n : ℂ))

private lemma rootOfUnityExp_eq_exp_ofReal_mul_I (n j : ℕ) :
    rootOfUnityExp n j = Complex.exp (((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * I) := by
  rw [rootOfUnityExp]
  congr 1
  push_cast
  ring

private lemma norm_rootOfUnityExp (n j : ℕ) : ‖rootOfUnityExp n j‖ = 1 := by
  rw [rootOfUnityExp_eq_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

private lemma rootOfUnityExp_eq_pow (n j : ℕ) :
    rootOfUnityExp n j = rootOfUnityExp n 1 ^ j := by
  rw [rootOfUnityExp, rootOfUnityExp, ← exp_natCast_mul]
  congr 1
  ring

private lemma rootOfUnityExp_one_pow_self {n : ℕ} (hn : 1 ≤ n) :
    rootOfUnityExp n 1 ^ n = 1 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← rootOfUnityExp_eq_pow, rootOfUnityExp, mul_div_cancel_right₀ _ hnc,
    Complex.exp_two_pi_mul_I]

private lemma rootOfUnityExp_one_pow_ne_one_of_not_dvd {n m : ℕ} (hn : 1 ≤ n) (hndvd : ¬ n ∣ m) :
    rootOfUnityExp n 1 ^ m ≠ 1 := by
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let r : ℕ := m % n
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hr_lt : r < n := Nat.mod_lt m hn_pos
  have hpow : rootOfUnityExp n 1 ^ m = rootOfUnityExp n r := by
    conv_lhs => rw [← Nat.div_add_mod m n]
    rw [pow_add, pow_mul, rootOfUnityExp_one_pow_self hn, one_pow, one_mul,
      ← rootOfUnityExp_eq_pow]
  rw [hpow, rootOfUnityExp_eq_exp_ofReal_mul_I]
  intro hexp
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have him : (((2 * Real.pi * (r : ℝ) / (n : ℝ) : ℝ) : ℂ) * I).im =
      ((k : ℂ) * (2 * Real.pi * I)).im := congrArg im hk
  have hre_eq : 2 * Real.pi * (r : ℝ) / (n : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using him
  have hdiv : (r : ℝ) / (n : ℝ) = (k : ℝ) := by
    apply mul_left_cancel₀ Real.two_pi_pos.ne'
    rw [← mul_div_assoc, hre_eq]
    ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    rw [← hdiv]
    exact div_pos (Nat.cast_pos.mpr hr_pos) hnr_pos
  have hk_lt : (k : ℝ) < 1 := by
    rw [← hdiv, div_lt_one hnr_pos]
    exact_mod_cast hr_lt
  have hk0 : 0 < k := by exact_mod_cast hk_pos
  have hk1 : k < 1 := by exact_mod_cast hk_lt
  omega

private lemma sum_rootOfUnityExp_pow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((n : ℂ))⁻¹ * ∑ j ∈ Finset.range n, rootOfUnityExp n j ^ m =
      if n ∣ m then 1 else 0 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ∀ j ∈ Finset.range n, rootOfUnityExp n j ^ (n * k) = 1 := fun j _ ↦ by
      rw [rootOfUnityExp_eq_pow, ← pow_mul, show j * (n * k) = n * (j * k) by ring,
        pow_mul, rootOfUnityExp_one_pow_self hn, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hnc]
  · let ω : ℂ := rootOfUnityExp n 1 ^ m
    have hω_ne : ω - 1 ≠ 0 := sub_ne_zero.mpr (rootOfUnityExp_one_pow_ne_one_of_not_dvd hn hdvd)
    have hω_pow : ω ^ n = 1 := by
      dsimp only [ω]
      rw [← pow_mul, mul_comm, pow_mul, rootOfUnityExp_one_pow_self hn, one_pow]
    have hrew : ∑ j ∈ Finset.range n, rootOfUnityExp n j ^ m =
        ∑ j ∈ Finset.range n, ω ^ j := Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [ω]
      rw [rootOfUnityExp_eq_pow, ← pow_mul, mul_comm, pow_mul]
    have hgeom : (∑ j ∈ Finset.range n, ω ^ j) * (ω - 1) = 0 := by
      rw [geom_sum_mul, hω_pow, sub_self]
    rw [hrew, (mul_eq_zero.mp hgeom).resolve_right hω_ne, mul_zero]

private lemma exists_mem_ball_pow_eq {n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, z ^ n = w := by
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨0, mem_ball_self one_pos, zero_pow (by omega)⟩
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let z : ℂ := Complex.exp (Complex.log w / (n : ℂ))
    refine ⟨z, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      dsimp only [z]
      rw [Complex.norm_exp, Real.exp_lt_one_iff, ← ofReal_natCast, div_ofReal_re, Complex.log_re]
      exact div_neg_of_neg_of_pos
        (Real.log_neg (norm_pos_iff.mpr hw0) (mem_ball_zero_iff.mp hw)) hnr_pos
    · dsimp only [z]
      rw [← exp_natCast_mul, mul_div_cancel₀ _ hnc, Complex.exp_log hw0]

private lemma differentiableOn_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z)) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]
      exact_mod_cast hρ
    have hlim : Tendsto (fun k : ℕ ↦ ‖a k * ((ρ : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).summable.tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun k ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨k, rfl⟩)
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  have hfp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 :=
    { r_le := hrad
      r_pos := zero_lt_one
      hasSum := fun {y} hy ↦ by
        rw [heball] at hy
        rw [zero_add]
        exact (hsum y hy).congr_fun fun k ↦ by
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  rw [← heball]
  exact hfp.analyticOnNhd.differentiableOn

/-- **Rogosinski's Convex Subordination Coefficient Theorem** (Rogosinski 1943). If `p` and `q`
are holomorphic on `Metric.ball (0 : ℂ) 1`, `q` is injective on `Metric.ball (0 : ℂ) 1` with
`q 0 = 0` and real-convex image `q '' Metric.ball 0 1`, and `IsSubordinate p q`, then for every
integer `1 ≤ n`, `‖taylorCoeffZero p n‖ ≤ ‖deriv q 0‖`. -/
theorem IsSubordinate.rogosinski_norm_taylorCoeffZero_le {p q : ℂ → ℂ} (hsub : IsSubordinate p q)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) (hq : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hinj : Set.InjOn q (Metric.ball 0 1)) (hq0 : q 0 = 0)
    (hconv : Convex ℝ (q '' Metric.ball 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ ‖deriv q 0‖ := by
  have hp0 : p 0 = 0 := hsub.map_zero_eq.trans hq0
  let G : ℂ → ℂ := fun z ↦ ((n : ℂ))⁻¹ * ∑ j ∈ Finset.range n, p (rootOfUnityExp n j * z)
  have hrot_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ j : ℕ,
      rootOfUnityExp n j * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz j ↦ by
    rw [mem_ball_zero_iff, norm_mul, norm_rootOfUnityExp, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hG_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ∈ q '' Metric.ball 0 1 := fun z hz ↦ by
    have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcomb := hconv.sum_mem (t := Finset.range n) (w := fun _ ↦ ((n : ℝ))⁻¹)
      (z := fun j ↦ p (rootOfUnityExp n j * z))
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hnr_ne])
      (fun j _ ↦ hsub.image_subset ⟨rootOfUnityExp n j * z, hrot_mem z hz j, rfl⟩)
    have heq : ∑ j ∈ Finset.range n, ((n : ℝ))⁻¹ • p (rootOfUnityExp n j * z) = G z := by
      simp only [G, Complex.real_smul, ofReal_inv, ofReal_natCast, Finset.mul_sum]
    rwa [heq] at hcomb
  let a : ℕ → ℂ := fun k ↦ taylorCoeffZero p (k * n)
  have hG_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * (z ^ n) ^ k) (G z) := fun z hz ↦ by
    have hsum_j : ∀ j ∈ Finset.range n,
        HasSum (fun m : ℕ ↦ taylorCoeffZero p m * (rootOfUnityExp n j * z) ^ m)
          (p (rootOfUnityExp n j * z)) :=
      fun j _ ↦ hasSum_taylorCoeffZero_mul_pow hp (hrot_mem z hz j)
    have havg : HasSum
        (fun m : ℕ ↦ (if n ∣ m then taylorCoeffZero p m else 0) * z ^ m) (G z) := by
      refine ((hasSum_sum hsum_j).mul_left ((n : ℂ))⁻¹).congr_fun fun m ↦ ?_
      have hpull : ((n : ℂ))⁻¹ *
          ∑ j ∈ Finset.range n, taylorCoeffZero p m * (rootOfUnityExp n j * z) ^ m =
          taylorCoeffZero p m * (((n : ℂ))⁻¹ * ∑ j ∈ Finset.range n, rootOfUnityExp n j ^ m) *
            z ^ m := by
        have hterm : ∑ j ∈ Finset.range n, taylorCoeffZero p m * (rootOfUnityExp n j * z) ^ m =
            ∑ j ∈ Finset.range n, (taylorCoeffZero p m * z ^ m) * rootOfUnityExp n j ^ m :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
        rw [hterm, ← Finset.mul_sum]
        ring
      rw [hpull, sum_rootOfUnityExp_pow hn m]
      split_ifs <;> ring
    have hinj_mul : Function.Injective (fun k : ℕ ↦ k * n) :=
      fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by omega) h
    have hreindex : HasSum (fun k : ℕ ↦
        (if n ∣ k * n then taylorCoeffZero p (k * n) else 0) * z ^ (k * n)) (G z) :=
      (hinj_mul.hasSum_iff (f := fun m ↦ (if n ∣ m then taylorCoeffZero p m else 0) * z ^ m)
        fun m hm ↦ by
          split_ifs with hdvd
          · obtain ⟨k, rfl⟩ := hdvd
            exact absurd ⟨k, mul_comm k n⟩ hm
          · simp).mpr havg
    exact hreindex.congr_fun fun k ↦ by
      simp [a, mul_comm k n, pow_mul]
  let h : ℂ → ℂ := fun w ↦ ∑' k : ℕ, a k * w ^ k
  have hh_spec : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * w ^ k) (h w) ∧ h w ∈ q '' Metric.ball 0 1 := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := exists_mem_ball_pow_eq hn hw
    have hs := hG_sum z hz
    have htsum : h (z ^ n) = G z := hs.tsum_eq
    rw [htsum]
    exact ⟨hs, hG_mem z hz⟩
  have hh_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * w ^ k) (h w) :=
    fun w hw ↦ (hh_spec w hw).1
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    differentiableOn_of_hasSum_on_ball hh_sum
  have hh0 : h 0 = 0 := by
    have hc0 := taylorCoeffZero_eq_of_hasSum_on_ball hh_sum 0
    simpa [a, hp0] using hc0
  have hh1 : deriv h 0 = taylorCoeffZero p n := by
    have hc1 := taylorCoeffZero_eq_of_hasSum_on_ball hh_sum 1
    simpa [a] using hc1
  have hh_img : h '' Metric.ball 0 1 ⊆ q '' Metric.ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hh_spec w hw).2
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp
    (isSubordinate_of_injOn hh_diff hq hinj (hh0.trans hq0.symm) hh_img)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hω_d : HasDerivAt ω (deriv ω 0) 0 :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hq_d : HasDerivAt q (deriv q 0) (ω 0) := by
    rw [hω.map_zero]
    exact (hq.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hchain : deriv h 0 = deriv q 0 * deriv ω 0 := by
    rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_mem)).deriv_eq]
    exact (hq_d.comp 0 hω_d).deriv
  have hω_le : ‖deriv ω 0‖ ≤ 1 := by
    simpa [dslope_same] using hω.norm_dslope_le_one h0_mem
  rw [← hh1, hchain, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hω_le

/-- Equivalent `taylorCoeffZero` formulation of Rogosinski's convex subordination bound: under
the hypotheses of `PaperLib.Complex.IsSubordinate.rogosinski_norm_taylorCoeffZero_le`,
`‖taylorCoeffZero p n‖ ≤ ‖taylorCoeffZero q 1‖` for every `1 ≤ n`. -/
theorem IsSubordinate.rogosinski_norm_taylorCoeffZero_le_one_coeff {p q : ℂ → ℂ}
    (hsub : IsSubordinate p q) (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hinj : Set.InjOn q (Metric.ball 0 1))
    (hq0 : q 0 = 0) (hconv : Convex ℝ (q '' Metric.ball 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ ‖taylorCoeffZero q 1‖ := by
  rw [taylorCoeffZero_one]
  exact IsSubordinate.rogosinski_norm_taylorCoeffZero_le hsub hp hq hinj hq0 hconv hn

/-- **Rogosinski's bound for functions subordinate to the analytic convex class $\mathcal{C}$.**
If `IsConvexAnalytic q`, `p` is holomorphic on `Metric.ball (0 : ℂ) 1`, and `IsSubordinate p q`,
then `‖taylorCoeffZero p n‖ ≤ 1` for every `1 ≤ n`. -/
theorem IsConvexAnalytic.rogosinski_norm_taylorCoeffZero_le_one {q p : ℂ → ℂ}
    (hq : IsConvexAnalytic q) (hsub : IsSubordinate p q)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1)) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero p n‖ ≤ 1 := by
  have hle := IsSubordinate.rogosinski_norm_taylorCoeffZero_le hsub hp
    hq.isNormalizedAnalytic.differentiableOn hq.isSchlicht.injOn
    hq.isNormalizedAnalytic.map_zero hq.convex_image_ball hn
  rwa [hq.isNormalizedAnalytic.deriv_zero, norm_one] at hle

/-- For every `q : ℂ → ℂ` and every integer `1 ≤ n`, `z ↦ q (z ^ n)` is subordinate to `q` on
`Metric.ball (0 : ℂ) 1`. -/
theorem isSubordinate_comp_pow_ball {q : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) :
    IsSubordinate (fun z ↦ q (z ^ n)) q := by
  refine isSubordinate_iff.mpr ⟨fun z ↦ z ^ n, isSchwarzMap_iff.mpr ⟨?_, ?_, ?_⟩, fun _ _ ↦ rfl⟩
  · exact differentiableOn_id.pow n
  · intro z hz
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
  · exact zero_pow (by omega)

/-- Sharpness of Rogosinski's bound: for every holomorphic `q` on `Metric.ball (0 : ℂ) 1` with
`q 0 = 0` and every `1 ≤ n`, the subordinate function `z ↦ q (z ^ n)` attains equality
`‖taylorCoeffZero (fun z ↦ q (z ^ n)) n‖ = ‖deriv q 0‖`. -/
theorem norm_taylorCoeffZero_comp_pow_self {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (fun z ↦ q (z ^ n)) n‖ = ‖deriv q 0‖ := by
  let ψ : ℂ → ℂ := dslope q 0
  have hψ : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hq
  have hq_eq : ∀ w : ℂ, q w = w * ψ w := fun w ↦ by
    have h := sub_smul_dslope q 0 w
    rw [sub_zero, smul_eq_mul, hq0, sub_zero] at h
    exact h.symm
  let c : ℕ → ℂ := fun m ↦ if m ≠ 0 ∧ n ∣ m then taylorCoeffZero ψ (m / n - 1) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ c m * z ^ m) (q (z ^ n)) := fun z hz ↦ by
    have hzn : z ^ n ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by omega)
    have hs := ((hasSum_taylorCoeffZero_mul_pow hψ hzn).mul_left (z ^ n)).congr_fun fun k ↦ by
      rw [← pow_mul, show z ^ n * (taylorCoeffZero ψ k * z ^ (n * k)) =
        taylorCoeffZero ψ k * z ^ ((k + 1) * n) by rw [add_mul, one_mul, pow_add]; ring]
    rw [hq_eq (z ^ n)]
    have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) * n) := fun k₁ k₂ h ↦
      Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by omega) h)
    refine (hinj.hasSum_iff (f := fun m ↦ c m * z ^ m) fun m hm ↦ ?_).mp (hs.congr_fun fun k ↦ ?_)
    · dsimp only [c]
      split_ifs with hcond
      · obtain ⟨hm0, j, rfl⟩ := hcond
        have hj : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ hm0 (by simp [hj0])
        exact absurd ⟨j - 1, by dsimp only; rw [Nat.sub_add_cancel hj, mul_comm]⟩ hm
      · simp
    · dsimp only [Function.comp_apply, c]
      have hne : (k + 1) * n ≠ 0 := mul_ne_zero (Nat.succ_ne_zero k) (by omega)
      have hdvd : n ∣ (k + 1) * n := dvd_mul_left n (k + 1)
      have hdiv : (k + 1) * n / n - 1 = k := by
        rw [Nat.mul_div_cancel _ (by omega), Nat.add_sub_cancel]
      simp [hne, hdvd, hdiv]
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum n
  have hcn : c n = deriv q 0 := by
    have hn0 : n ≠ 0 := by omega
    have hdiv : n / n - 1 = 0 := by rw [Nat.div_self (by omega)]
    simp [c, hn0, hdiv, ψ, dslope_same]
  rw [hcoeff, hcn]

/-- **Hypothesis sharpness (convexity cannot be dropped):** the starlike non-convex Koebe function
`k z = z / (1 - z) ^ 2` is holomorphic and injective on `Metric.ball (0 : ℂ) 1`, vanishes at `0`,
and satisfies `IsSubordinate k k`, yet `‖deriv k 0‖ = 1 < 2 = ‖taylorCoeffZero k 2‖`. -/
theorem koebe_rogosinski_nonconvex_counterexample :
    let k : ℂ → ℂ := fun z ↦ z / (1 - z) ^ 2
    DifferentiableOn ℂ k (Metric.ball 0 1) ∧ Set.InjOn k (Metric.ball 0 1) ∧ k 0 = 0 ∧
      IsSubordinate k k ∧ ‖deriv k 0‖ < ‖taylorCoeffZero k 2‖ := by
  intro k
  have hk_eq : k = koebeFun := koebeFun_def.symm
  have hk_sch : IsSchlicht k := hk_eq ▸ isSchlicht_koebeFun
  refine ⟨hk_sch.differentiableOn, hk_sch.injOn, hk_sch.map_zero, IsSubordinate.refl k, ?_⟩
  have hk_rot : rotatedKoebeFun 0 = k := by
    ext z
    rw [rotatedKoebeFun_zero, ← hk_eq]
  have ha2 : taylorCoeffZero k 2 = 2 := by
    rw [taylorCoeffZero_def, show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat, ← hk_rot,
      iteratedDeriv_two_rotatedKoebeFun_zero 0, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [hk_sch.deriv_zero, ha2, norm_one, Complex.norm_ofNat]
  norm_num

end Rogosinski

end PaperLib.Complex
