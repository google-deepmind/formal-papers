module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Frostman

import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Stolz-Angle Denominator Bounds and Horocycle Estimates for Frostman Shifts

This helper module establishes the geometric and norm inequalities supporting the Mortini–Nicolau
Stolz-angle Frostman shift theorem on $H^\infty_b(B(0, 1))$ (`Complex.HInftyBanachAlg`):

1. **Stolz-angle denominator geometry**: for every $\zeta \in \partial B(0, 1)$, aperture $A \ge 1$,
   $a \in \Gamma_A(\zeta)$, and $z \in B(0, 1)$,
   $\|1 - \bar{a} z\| \ge \frac{1}{32 A^2}(\|\zeta - a\| + \|\zeta - z\|)$.
2. **Blaschke product norm bounds**: two-sided comparisons between $1 - \|B(z)\|^2$,
   $-2 \log \|B(z)\|$, and the series $\sum_k (1 - \|b_{a_k}(z)\|^2)$, together with Frostman
   shift distortion.
3. **Boundary unimodularity along horocycles and off vertices**: for a Blaschke product $B$ whose
   zeros lie in a finite union of Stolz angles with vertices $\zeta_1, \dots, \zeta_m$,
   $\|B_w(z)\|$ converges to $1$ uniformly away from $\{\zeta_1, \dots, \zeta_m\}$ and
   approaches $1$ along the horocycle $1 - \|z\|^2 = \|\zeta_i - z\|^2$ at each vertex
   $\zeta_i$.
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

open PaperLib.Complex

section StolzGeometry

private lemma norm_conj_add_ge_of_mem_stolzAngle_one {A : ℝ} (hA : 1 ≤ A)
    {a z : ℂ} (ha : a ∈ stolzAngle 1 A) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / (2 * A)) * (‖1 - a‖ + ‖1 - z‖) ≤ ‖starRingEnd ℂ (1 - a) + (1 - z)‖ := by
  have hA_pos : 0 < A := by linarith
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have ha_ball : ‖a‖ < 1 := mem_ball_zero_iff.mp ha.1
  have hz_ball : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha_stolz : ‖1 - a‖ < A * (1 - ‖a‖) := by
    rw [norm_sub_rev]; exact (mem_stolzAngle_iff.mp ha).2
  set u : ℂ := 1 - a
  set v : ℂ := 1 - z
  have h1 : 1 - ‖a‖ ≤ u.re := by
    change 1 - ‖a‖ ≤ (1 - a).re
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm a]
  have hure_gt : ‖u‖ / A < u.re := lt_of_lt_of_le ((div_lt_iff₀ hA_pos).mpr (by linarith)) h1
  have hvre_pos : 0 < v.re := by
    change 0 < (1 - z).re
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm z]
  have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hv_sq : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him_sq : u.im ^ 2 ≤ (1 - 1 / A ^ 2) * ‖u‖ ^ 2 := by
    have hre_sq : (‖u‖ / A) ^ 2 ≤ u.re ^ 2 :=
      pow_le_pow_left₀ (by positivity) hure_gt.le 2
    rw [div_pow] at hre_sq
    have : ‖u‖ ^ 2 / A ^ 2 = (1 / A ^ 2) * ‖u‖ ^ 2 := by ring
    linarith
  have hnn_half : 0 ≤ 1 - 1 / (2 * A ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hsqrt_le : Real.sqrt (1 - 1 / A ^ 2) ≤ 1 - 1 / (2 * A ^ 2) := by
    refine (Real.sqrt_le_iff).mpr ⟨hnn_half, ?_⟩
    have hsq : (1 - 1 / (2 * A ^ 2)) ^ 2 = 1 - 1 / A ^ 2 + 1 / (4 * A ^ 4) := by field_simp; ring
    linarith [show (0 : ℝ) ≤ 1 / (4 * A ^ 4) by positivity]
  have huim_abs : |u.im| ≤ (1 - 1 / (2 * A ^ 2)) * ‖u‖ := by
    have h1' : |u.im| ≤ Real.sqrt ((1 - 1 / A ^ 2) * ‖u‖ ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt him_sq
    rw [Real.sqrt_mul (by rw [sub_nonneg, div_le_one (by positivity)]; exact hA2),
      Real.sqrt_sq (norm_nonneg u)] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg u))
  have hlhs_nn : 0 ≤ (1 / (2 * A)) * (‖u‖ + ‖v‖) := by positivity
  rw [← sq_le_sq₀ hlhs_nn (norm_nonneg _)]
  have hnorm_sum : ‖starRingEnd ℂ u + v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (u.re * v.re) - 2 * (u.im * v.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    linarith [hu_sq, hv_sq,
      show (u.re + v.re) * (u.re + v.re) + (-u.im + v.im) * (-u.im + v.im) =
        (u.re ^ 2 + u.im ^ 2) + (v.re ^ 2 + v.im ^ 2) +
          2 * (u.re * v.re) - 2 * (u.im * v.im) by ring]
  have hcross : 2 * (u.im * v.im) ≤ (1 - 1 / (2 * A ^ 2)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hle1 : u.im * v.im ≤ |u.im| * |v.im| := by rw [← abs_mul]; exact le_abs_self _
    have hle2 : |u.im| * |v.im| ≤ (1 - 1 / (2 * A ^ 2)) * (‖u‖ * ‖v‖) := by
      calc |u.im| * |v.im|
          ≤ ((1 - 1 / (2 * A ^ 2)) * ‖u‖) * ‖v‖ :=
            mul_le_mul huim_abs (Complex.abs_im_le_norm v) (abs_nonneg _)
              (mul_nonneg hnn_half (norm_nonneg _))
        _ = (1 - 1 / (2 * A ^ 2)) * (‖u‖ * ‖v‖) := by ring
    have h2uv : 2 * (‖u‖ * ‖v‖) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have h0 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
      linarith [show (‖u‖ - ‖v‖) ^ 2 = ‖u‖ ^ 2 - 2 * (‖u‖ * ‖v‖) + ‖v‖ ^ 2 by ring]
    have h3 : 2 * (u.im * v.im) ≤ (1 - 1 / (2 * A ^ 2)) * (2 * (‖u‖ * ‖v‖)) := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2uv hnn_half)
  have hre_prod : 0 ≤ u.re * v.re :=
    mul_nonneg (lt_of_le_of_lt (by positivity) hure_gt).le hvre_pos.le
  have hsq_half : (1 / 2 : ℝ) * (‖u‖ + ‖v‖) ^ 2 ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h0 : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    linarith [show (‖u‖ - ‖v‖) ^ 2 = ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 by ring,
      show (‖u‖ + ‖v‖) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 by ring]
  have hfin : (1 / (2 * A)) ^ 2 * (‖u‖ + ‖v‖) ^ 2 =
      (1 / (2 * A ^ 2)) * ((1 / 2 : ℝ) * (‖u‖ + ‖v‖) ^ 2) := by ring
  have hmul_half : (1 / (2 * A ^ 2)) * ((1 / 2 : ℝ) * (‖u‖ + ‖v‖) ^ 2) ≤
      (1 / (2 * A ^ 2)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hsq_half (by positivity)
  have hdiff : (1 / (2 * A ^ 2)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) - (1 - 1 / (2 * A ^ 2)) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
  rw [mul_pow, hfin, hnorm_sum]
  linarith [hmul_half, hdiff, hcross, hre_prod]

private lemma norm_one_sub_conj_mul_ge_of_mem_stolzAngle_one {A : ℝ} (hA : 1 ≤ A)
    {a z : ℂ} (ha : a ∈ stolzAngle 1 A) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / (32 * A ^ 2)) * (‖1 - a‖ + ‖1 - z‖) ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  have hA_pos : 0 < A := by linarith
  have ha_ball : ‖a‖ < 1 := mem_ball_zero_iff.mp ha.1
  have hz_ball : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha_stolz : ‖1 - a‖ < A * (1 - ‖a‖) := by
    rw [norm_sub_rev]; exact (mem_stolzAngle_iff.mp ha).2
  set u : ℂ := 1 - a
  set v : ℂ := 1 - z
  have hu_le2 : ‖u‖ ≤ 2 := (norm_sub_le 1 a).trans (by rw [norm_one]; linarith)
  have hv_le2 : ‖v‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
  have hsum_ge : (1 / (2 * A)) * (‖u‖ + ‖v‖) ≤ ‖starRingEnd ℂ u + v‖ :=
    norm_conj_add_ge_of_mem_stolzAngle_one hA ha hz
  have h1az_eq : 1 - starRingEnd ℂ a * z = starRingEnd ℂ u + v - starRingEnd ℂ u * v := by
    dsimp [u, v]; rw [map_sub, map_one]; ring
  have h1az_eq2 : 1 - starRingEnd ℂ a * z = v + starRingEnd ℂ u * z := by
    dsimp [u, v]; rw [map_sub, map_one]; ring
  by_cases hv_small : ‖v‖ ≤ 1 / (4 * A)
  · have htri : ‖starRingEnd ℂ u + v‖ - ‖starRingEnd ℂ u * v‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
      rw [h1az_eq]; exact norm_sub_norm_le _ _
    have hprod : ‖starRingEnd ℂ u * v‖ ≤ (1 / (4 * A)) * ‖u‖ := by
      rw [norm_mul, norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right hv_small (norm_nonneg u)
    have hA_le : 1 / (32 * A ^ 2) ≤ 1 / (4 * A) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hstep : (1 / (4 * A)) * (‖u‖ + ‖v‖) ≤ ‖1 - starRingEnd ℂ a * z‖ := by
      linarith [show (1 / (2 * A)) * (‖u‖ + ‖v‖) - (1 / (4 * A)) * ‖u‖ =
        (1 / (4 * A)) * (‖u‖ + ‖v‖) + (1 / (4 * A)) * ‖v‖ by ring,
        mul_nonneg (show (0 : ℝ) ≤ 1 / (4 * A) by positivity) (norm_nonneg v)]
    exact (mul_le_mul_of_nonneg_right hA_le (by positivity)).trans hstep
  · push Not at hv_small
    by_cases hu_small : ‖u‖ ≤ 1 / (8 * A)
    · have htri : ‖v‖ - ‖starRingEnd ℂ u * z‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
        have h1 := norm_sub_norm_le v (-(starRingEnd ℂ u * z))
        rw [sub_neg_eq_add, norm_neg, ← h1az_eq2] at h1
        exact h1
      have huz : ‖starRingEnd ℂ u * z‖ ≤ ‖u‖ := by
        rw [norm_mul, norm_conj]; exact mul_le_of_le_one_right (norm_nonneg u) hz_ball.le
      have huv : ‖u‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        have hhalf : 1 / (8 * A) = (1 / 2 : ℝ) * (1 / (4 * A)) := by ring
        linarith
      have hA_le : 1 / (32 * A ^ 2) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hstep : (1 / 3 : ℝ) * (‖u‖ + ‖v‖) ≤ ‖1 - starRingEnd ℂ a * z‖ := by linarith
      exact (mul_le_mul_of_nonneg_right hA_le (by positivity)).trans hstep
    · push Not at hu_small
      have hden_ge : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ a * z)
        rw [norm_one, norm_mul, norm_conj] at htri
        linarith [mul_le_mul_of_nonneg_left hz_ball.le (norm_nonneg a)]
      have h1a_gt : 1 / (8 * A ^ 2) < 1 - ‖a‖ := by
        have h1' : ‖u‖ / A < 1 - ‖a‖ := (div_lt_iff₀ hA_pos).mpr (by linarith)
        have h2' : 1 / (8 * A ^ 2) < ‖u‖ / A := by
          rw [div_lt_div_iff₀ (by positivity) hA_pos]
          have h1'' : 1 < (8 * A) * ‖u‖ := by
            have := mul_lt_mul_of_pos_left hu_small (show (0 : ℝ) < 8 * A by positivity)
            rwa [mul_one_div_cancel (by positivity)] at this
          nlinarith
        exact h2'.trans h1'
      have hbound : (1 / (32 * A ^ 2)) * (‖u‖ + ‖v‖) ≤ 1 / (8 * A ^ 2) := by
        calc (1 / (32 * A ^ 2)) * (‖u‖ + ‖v‖)
            ≤ (1 / (32 * A ^ 2)) * 4 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 / (8 * A ^ 2) := by ring
      linarith

/-- **Stolz-angle denominator lower bound**: for any boundary vertex $\zeta$ ($\|\zeta\| = 1$),
aperture $A \ge 1$, zero $a \in \Gamma_A(\zeta)$, and interior point $z \in B(0, 1)$,
$\|1 - \bar{a} z\| \ge \frac{1}{32 A^2}(\|\zeta - a\| + \|\zeta - z\|)$. -/
theorem norm_one_sub_conj_mul_ge_of_mem_stolzAngle {A : ℝ} (hA : 1 ≤ A)
    {ζ a z : ℂ} (hζ : ‖ζ‖ = 1) (ha : a ∈ stolzAngle ζ A) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / (32 * A ^ 2)) * (‖ζ - a‖ + ‖ζ - z‖) ≤ ‖1 - starRingEnd ℂ a * z‖ := by
  let a' : ℂ := starRingEnd ℂ ζ * a
  let z' : ℂ := starRingEnd ℂ ζ * z
  have hζc : ‖starRingEnd ℂ ζ‖ = 1 := by rw [norm_conj, hζ]
  have hζmul : starRingEnd ℂ ζ * ζ = 1 := by
    rw [Complex.conj_mul', hζ]; norm_num
  have ha'_norm : ‖a'‖ = ‖a‖ := by dsimp [a']; rw [norm_mul, hζc, one_mul]
  have hz'_norm : ‖z'‖ = ‖z‖ := by dsimp [z']; rw [norm_mul, hζc, one_mul]
  have h1a' : ‖1 - a'‖ = ‖ζ - a‖ := by
    rw [show (1 : ℂ) - a' = starRingEnd ℂ ζ * (ζ - a) by dsimp [a']; rw [mul_sub, hζmul],
      norm_mul, hζc, one_mul]
  have h1z' : ‖1 - z'‖ = ‖ζ - z‖ := by
    rw [show (1 : ℂ) - z' = starRingEnd ℂ ζ * (ζ - z) by dsimp [z']; rw [mul_sub, hζmul],
      norm_mul, hζc, one_mul]
  have hden : 1 - starRingEnd ℂ a' * z' = 1 - starRingEnd ℂ a * z := by
    dsimp [a', z']
    rw [map_mul, Complex.conj_conj]
    have hmul : ζ * starRingEnd ℂ ζ = 1 := by rw [mul_comm, hζmul]
    calc 1 - (ζ * starRingEnd ℂ a) * (starRingEnd ℂ ζ * z)
        = 1 - (ζ * starRingEnd ℂ ζ) * (starRingEnd ℂ a * z) := by ring
      _ = 1 - starRingEnd ℂ a * z := by rw [hmul, one_mul]
  have ha' : a' ∈ stolzAngle 1 A := by
    rw [mem_stolzAngle_iff, mem_ball_zero_iff, ha'_norm, norm_sub_rev, h1a']
    refine ⟨mem_ball_zero_iff.mp ha.1, ?_⟩
    rw [norm_sub_rev]; exact (mem_stolzAngle_iff.mp ha).2
  have hz' : z' ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz'_norm]; exact mem_ball_zero_iff.mp hz
  have hmain := norm_one_sub_conj_mul_ge_of_mem_stolzAngle_one hA ha' hz'
  rwa [h1a', h1z', hden] at hmain

/-- Triangle-inequality upper bound $\|1 - \bar{a} z\| \le \|\zeta - a\| + \|\zeta - z\|$ for any
unimodular $\zeta$ and $a, z \in B(0, 1)$. -/
theorem norm_one_sub_conj_mul_le_add {ζ a z : ℂ} (hζ : ‖ζ‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖1 - starRingEnd ℂ a * z‖ ≤ ‖ζ - a‖ + ‖ζ - z‖ := by
  have hζc : ‖starRingEnd ℂ ζ‖ = 1 := by rw [norm_conj, hζ]
  have hζmul : starRingEnd ℂ ζ * ζ = 1 := by rw [Complex.conj_mul', hζ]; norm_num
  have heq : 1 - starRingEnd ℂ a * z =
      starRingEnd ℂ ζ * (ζ - z) + starRingEnd ℂ (ζ - a) * z := by
    rw [map_sub, mul_sub, hζmul]; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hζc, one_mul, norm_mul, norm_conj]
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  linarith [mul_le_of_le_one_right (norm_nonneg (ζ - a)) hz_le]

/-- Deduplication and uniform-aperture normalization for `HasZerosInFiniteStolzUnion`: whenever
$B$ vanishes at least once in $B(0, 1)$ and satisfies `HasZerosInFiniteStolzUnion B`, its zeros
are covered by Stolz angles of a single uniform aperture $A \ge 1$ at pairwise distinct vertices
$\zeta_1, \dots, \zeta_m \in \partial B(0, 1)$ ($m \ge 1$). -/
theorem exists_injective_stolz_cover {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hS : HasZerosInFiniteStolzUnion B) (h0 : ∃ z : ball (0 : ℂ) 1, B.val z = 0) :
    ∃ (m : ℕ) (_ : 0 < m) (ζ : Fin m → ℂ) (A : ℝ),
      Function.Injective ζ ∧ (∀ i, ‖ζ i‖ = 1) ∧ 1 ≤ A ∧
        ∀ z : ball (0 : ℂ) 1, B.val z = 0 → ∃ i : Fin m, z.val ∈ stolzAngle (ζ i) A := by
  classical
  rcases (hasZerosInFiniteStolzUnion_iff.mp hS) with ⟨m₀, ζ₀, α₀, hζ₀, hcov₀⟩
  obtain ⟨z₀, hz₀⟩ := h0
  have hz₀_mem := hcov₀ z₀ hz₀
  rw [Set.mem_iUnion] at hz₀_mem
  obtain ⟨i₀, _⟩ := hz₀_mem
  have hm₀_pos : 0 < m₀ := Fin.pos i₀
  let V : Finset ℂ := Finset.univ.image ζ₀
  have hV_ne : V.Nonempty := ⟨ζ₀ i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩⟩
  let e := V.equivFin.symm
  let ζ : Fin V.card → ℂ := fun j ↦ (e j).val
  let A : ℝ := max 1 (Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ α₀)
  refine ⟨V.card, Finset.card_pos.mpr hV_ne, ζ, A, ?_, ?_, le_max_left _ _, ?_⟩
  · intro j₁ j₂ hj
    exact e.injective (Subtype.ext hj)
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e j).property
    dsimp [ζ]; rw [← hi]; exact hζ₀ i
  · intro z hz
    have hmem := hcov₀ z hz
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hζi : ζ₀ i ∈ V := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    refine ⟨V.equivFin ⟨ζ₀ i, hζi⟩, ?_⟩
    have hζ_eq : ζ (V.equivFin ⟨ζ₀ i, hζi⟩) = ζ₀ i := by
      dsimp [ζ, e]; simp
    rw [hζ_eq, mem_stolzAngle_iff]
    refine ⟨(mem_stolzAngle_iff.mp hi).1, ?_⟩
    have hα_le : α₀ i ≤ A :=
      (Finset.le_sup' α₀ (Finset.mem_univ i)).trans (le_max_right _ _)
    have h1z : 0 ≤ 1 - ‖z.val‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp z.property).le
    exact (mem_stolzAngle_iff.mp hi).2.trans_le (mul_le_mul_of_nonneg_right hα_le h1z)

end StolzGeometry

section BlaschkeNormBounds

/-- Explicit identity $1 - \|b_a^{\mathrm{norm}}(z)\|^2 = (1 - \|a\|^2)(1 - \|z\|^2) /
\|1 - \bar{a} z\|^2$ for $a, z \in B(0, 1)$. -/
theorem one_sub_sq_norm_normalizedBlaschkeFactor {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖normalizedBlaschkeFactor a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz'.le ha'
  rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
    TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
    one_sub_div (pow_ne_zero 2 hden_pos.ne'),
    TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  ring

/-- Multipliability of the normalized Blaschke factors of any Blaschke sequence at every interior
point $z \in B(0, 1)$. -/
theorem multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq {ι : Type*} {a : ι → ℂ}
    (ha : IsBlaschkeSeq a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Multipliable (fun k : ι ↦ normalizedBlaschkeFactor (a k) z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hsum : Summable (fun k : ι ↦ ‖normalizedBlaschkeFactor (a k) z - 1‖) := by
    refine (ha.2.mul_left ((1 + ‖z‖) / (1 - ‖z‖))).of_norm_bounded_eventually ?_
    filter_upwards [ha.2.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have hk0 : a k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk; linarith
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hak : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha.1 k)
    have hden_pos :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz_lt.le hak
    have hden_ge : 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ (a k) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (a k) * z)
      rw [norm_one, norm_mul, norm_conj] at htri
      nlinarith [mul_le_mul_of_nonneg_right hak.le (norm_nonneg z)]
    have hunit : ‖starRingEnd ℂ (a k) / (‖a k‖ : ℂ)‖ = 1 := by
      have hapos : 0 < ‖a k‖ := norm_pos_iff.mpr hk0
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
    have hnum_le : ‖1 + (starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) * z‖ ≤ 1 + ‖z‖ :=
      (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul])
    have ha_nn : 0 ≤ 1 - ‖a k‖ := sub_nonneg.mpr hak.le
    rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor hk0 (norm_ne_zero_iff.mp hden_pos.ne'),
      norm_div, norm_mul, Complex.norm_of_nonneg ha_nn, div_le_iff₀ hden_pos]
    calc (1 - ‖a k‖) * ‖1 + starRingEnd ℂ (a k) / ↑‖a k‖ * z‖
        ≤ (1 - ‖a k‖) * (1 + ‖z‖) := mul_le_mul_of_nonneg_left hnum_le ha_nn
      _ = (((1 + ‖z‖) / (1 - ‖z‖)) * (1 - ‖a k‖)) * (1 - ‖z‖) := by field_simp [h1z_pos.ne']
      _ ≤ (((1 + ‖z‖) / (1 - ‖z‖)) * (1 - ‖a k‖)) * ‖1 - starRingEnd ℂ (a k) * z‖ :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
  simpa using multipliable_one_add_of_summable hsum

/-- Summability of $1 - \|b_{a_k}^{\mathrm{norm}}(z)\|^2$ for any Blaschke sequence $a$ and
$z \in B(0, 1)$. -/
theorem summable_one_sub_sq_norm_normalizedBlaschkeFactor {ι : Type*} {a : ι → ℂ}
    (ha : IsBlaschkeSeq a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Summable (fun k : ι ↦ 1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  refine (ha.2.mul_left (4 / (1 - ‖z‖) ^ 2)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k) hz]
    have hak : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha.1 k)
    exact div_nonneg (mul_nonneg (by nlinarith [norm_nonneg (a k)]) (by nlinarith [norm_nonneg z]))
      (sq_nonneg _)
  · rw [one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k) hz]
    have hak : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha.1 k)
    have hden_ge : 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ (a k) * z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (a k) * z)
      rw [norm_one, norm_mul, norm_conj] at htri
      nlinarith [mul_le_mul_of_nonneg_right hak.le (norm_nonneg z)]
    have hden_sq : (1 - ‖z‖) ^ 2 ≤ ‖1 - starRingEnd ℂ (a k) * z‖ ^ 2 :=
      pow_le_pow_left₀ h1z_pos.le hden_ge 2
    have hnum_le : (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2) ≤ 4 * (1 - ‖a k‖) := by
      have h1 : 1 - ‖a k‖ ^ 2 ≤ 2 * (1 - ‖a k‖) := by nlinarith [norm_nonneg (a k)]
      have h2 : 1 - ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
      have h2_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hz_lt]
      calc (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2)
          ≤ (2 * (1 - ‖a k‖)) * 2 :=
            mul_le_mul h1 h2 h2_nn (by linarith [sub_nonneg.mpr hak.le])
        _ = 4 * (1 - ‖a k‖) := by ring
    calc (1 - ‖a k‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ (a k) * z‖ ^ 2
        ≤ 4 * (1 - ‖a k‖) / (1 - ‖z‖) ^ 2 :=
          div_le_div₀ (by linarith [sub_nonneg.mpr hak.le]) hnum_le (pow_pos h1z_pos 2) hden_sq
      _ = 4 / (1 - ‖z‖) ^ 2 * (1 - ‖a k‖) := by ring

private lemma finset_one_sub_sum_le_prod {ι : Type*} (s : Finset ι)
    {x : ι → ℝ} (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1) :
    1 - ∑ k ∈ s, x k ≤ ∏ k ∈ s, (1 - x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have h1a : 0 ≤ 1 - x a := sub_nonneg.mpr (hx1 a)
    have hprod_nn : 0 ≤ ∏ k ∈ t, (1 - x k) :=
      Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hx1 k)
    by_cases hS : 1 - ∑ k ∈ t, x k ≤ 0
    · have : 1 - (x a + ∑ k ∈ t, x k) ≤ 0 := by linarith [hx0 a]
      exact this.trans (mul_nonneg h1a hprod_nn)
    · push Not at hS
      have hmul : (1 - x a) * (1 - ∑ k ∈ t, x k) ≤ (1 - x a) * ∏ k ∈ t, (1 - x k) :=
        mul_le_mul_of_nonneg_left ih h1a
      have hsum_nn : 0 ≤ ∑ k ∈ t, x k := Finset.sum_nonneg fun k _ ↦ hx0 k
      nlinarith [mul_nonneg (hx0 a) hsum_nn]

/-- Lower bound $1 - \sum'_k (1 - \|b_{a_k}^{\mathrm{norm}}(z)\|^2) \le \|B(z)\|^2$ for any
infinite Blaschke product $B_{u, a}$ at $z \in B(0, 1)$. -/
theorem one_sub_tsum_le_sq_norm_blaschkeSeqMap {ι : Type*} (u : Circle) {a : ι → ℂ}
    (ha : IsBlaschkeSeq a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ∑' k : ι, (1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2) ≤ ‖blaschkeSeqMap u a z‖ ^ 2 := by
  classical
  have hm := multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq ha hz
  have hsum := summable_one_sub_sq_norm_normalizedBlaschkeFactor ha hz
  have hprod_sq : HasProd (fun k : ι ↦ ‖normalizedBlaschkeFactor (a k) z‖ ^ 2)
      (‖blaschkeSeqMap u a z‖ ^ 2) := by
    have hnorm : HasProd (fun k : ι ↦ ‖normalizedBlaschkeFactor (a k) z‖)
        ‖blaschkeSeqMap u a z‖ := by
      rw [blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
      simpa only [HasProd, Function.comp_def, norm_prod] using
        continuous_norm.continuousAt.tendsto.comp hm.hasProd
    have hsq := ((continuous_pow 2).continuousAt.tendsto.comp hnorm)
    simpa only [HasProd, Function.comp_def, Finset.prod_pow] using hsq
  have hlhs : Tendsto (fun s : Finset ι ↦
      1 - ∑ k ∈ s, (1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2)) atTop
      (𝓝 (1 - ∑' k : ι, (1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2))) :=
    tendsto_const_nhds.sub hsum.hasSum
  refine le_of_tendsto_of_tendsto hlhs hprod_sq (Eventually.of_forall fun s ↦ ?_)
  have hfac_le : ∀ k : ι, ‖normalizedBlaschkeFactor (a k) z‖ ≤ 1 := fun k ↦ by
    rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
    exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz (ha.1 k)).le
  have hx0 : ∀ k : ι, 0 ≤ 1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2 := fun k ↦ by
    nlinarith [hfac_le k, norm_nonneg (normalizedBlaschkeFactor (a k) z)]
  have hx1 : ∀ k : ι, 1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2 ≤ 1 := fun k ↦ by
    nlinarith [sq_nonneg ‖normalizedBlaschkeFactor (a k) z‖]
  simpa only [sub_sub_cancel] using finset_one_sub_sum_le_prod s hx0 hx1

/-- Upper bound $\sum'_k (1 - \|b_{a_k}^{\mathrm{norm}}(z)\|^2) \le -2 \log \|B(z)\|$ whenever
$B_{u, a}(z) \ne 0$ at $z \in B(0, 1)$. -/
theorem tsum_one_sub_sq_norm_le_two_neg_log_norm {ι : Type*} (u : Circle) {a : ι → ℂ}
    (ha : IsBlaschkeSeq a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hne : blaschkeSeqMap u a z ≠ 0) :
    ∑' k : ι, (1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2) ≤
      -2 * Real.log ‖blaschkeSeqMap u a z‖ := by
  have hm := multipliable_normalizedBlaschkeFactor_of_isBlaschkeSeq ha hz
  have hsum := summable_one_sub_sq_norm_normalizedBlaschkeFactor ha hz
  have hnorm_pos : 0 < ‖blaschkeSeqMap u a z‖ := norm_pos_iff.mpr hne
  have hfac_pos : ∀ k : ι, 0 < ‖normalizedBlaschkeFactor (a k) z‖ := fun k ↦ by
    refine norm_pos_iff.mpr fun hk0 ↦ hne ?_
    rw [blaschkeSeqMap_def, tprod_of_exists_eq_zero ⟨k, hk0⟩, mul_zero]
  have hfac_le : ∀ k : ι, ‖normalizedBlaschkeFactor (a k) z‖ ≤ 1 := fun k ↦ by
    rw [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
    exact (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz (ha.1 k)).le
  have hnorm_hasProd : HasProd (fun k : ι ↦ ‖normalizedBlaschkeFactor (a k) z‖)
      ‖blaschkeSeqMap u a z‖ := by
    rw [blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
    simpa only [HasProd, Function.comp_def, norm_prod] using
      continuous_norm.continuousAt.tendsto.comp hm.hasProd
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  have hprod_ge : ‖blaschkeSeqMap u a z‖ ≤ ∏ k ∈ s, ‖normalizedBlaschkeFactor (a k) z‖ := by
    refine le_of_tendsto hnorm_hasProd ?_
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst (fun k _ ↦ (hfac_pos k).le)
      (fun k _ _ ↦ hfac_le k)
  have hterm : ∀ k ∈ s, 1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2 ≤
      -2 * Real.log ‖normalizedBlaschkeFactor (a k) z‖ := fun k _ ↦ by
    have hlog := Real.log_le_sub_one_of_pos (pow_pos (hfac_pos k) 2)
    rw [Real.log_pow] at hlog; push_cast at hlog; linarith
  calc ∑ k ∈ s, (1 - ‖normalizedBlaschkeFactor (a k) z‖ ^ 2)
      ≤ ∑ k ∈ s, (-2 * Real.log ‖normalizedBlaschkeFactor (a k) z‖) := Finset.sum_le_sum hterm
    _ = -2 * ∑ k ∈ s, Real.log ‖normalizedBlaschkeFactor (a k) z‖ := by rw [← Finset.mul_sum]
    _ = -2 * Real.log (∏ k ∈ s, ‖normalizedBlaschkeFactor (a k) z‖) := by
        rw [Real.log_prod fun k _ ↦ (hfac_pos k).ne']
    _ ≤ -2 * Real.log ‖blaschkeSeqMap u a z‖ := by
        have hlog_le := Real.log_le_log hnorm_pos hprod_ge
        linarith

/-- Modulus comparison for Frostman shifts:
$1 - \|B_w(z)\|^2 \le \frac{1 + \|w\|}{1 - \|w\|}(1 - \|B(z)\|^2)$. -/
theorem one_sub_sq_norm_frostmanShift_le (w : ball (0 : ℂ) 1)
    (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (hB : ‖B‖ ≤ 1) (z : ball (0 : ℂ) 1) :
    1 - ‖(frostmanShift w B hB).val z‖ ^ 2 ≤
      ((1 + ‖w.val‖) / (1 - ‖w.val‖)) * (1 - ‖B.val z‖ ^ 2) := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  have hBz : ‖B.val z‖ ≤ 1 := (BoundedContinuousFunction.norm_coe_le_norm B.val z).trans hB
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hBz hw_lt
  have hden_ge : 1 - ‖w.val‖ ≤ ‖1 - starRingEnd ℂ w.val * B.val z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ w.val * B.val z)
    rw [norm_one, norm_mul, norm_conj] at htri
    nlinarith [mul_le_mul_of_nonneg_left hBz (norm_nonneg w.val)]
  rw [coe_frostmanShift_apply, norm_div, div_pow,
    one_sub_div (pow_ne_zero 2 hden_pos.ne'),
    TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
  have h1w_pos : 0 < 1 - ‖w.val‖ := sub_pos.mpr hw_lt
  have h1B_nn : 0 ≤ 1 - ‖B.val z‖ ^ 2 := by nlinarith [norm_nonneg (B.val z)]
  have h1w2_nn : 0 ≤ 1 - ‖w.val‖ ^ 2 := by nlinarith [norm_nonneg w.val]
  have hfrac : (1 - ‖w.val‖ ^ 2) / ‖1 - starRingEnd ℂ w.val * B.val z‖ ^ 2 ≤
      (1 + ‖w.val‖) / (1 - ‖w.val‖) := by
    have hden_sq : (1 - ‖w.val‖) ^ 2 ≤ ‖1 - starRingEnd ℂ w.val * B.val z‖ ^ 2 :=
      pow_le_pow_left₀ h1w_pos.le hden_ge 2
    calc (1 - ‖w.val‖ ^ 2) / ‖1 - starRingEnd ℂ w.val * B.val z‖ ^ 2
        ≤ (1 - ‖w.val‖ ^ 2) / (1 - ‖w.val‖) ^ 2 :=
          div_le_div_of_nonneg_left h1w2_nn (pow_pos h1w_pos 2) hden_sq
      _ = (1 + ‖w.val‖) / (1 - ‖w.val‖) := by
          have : 1 - ‖w.val‖ ^ 2 = (1 + ‖w.val‖) * (1 - ‖w.val‖) := by ring
          rw [this, sq]; field_simp [h1w_pos.ne']
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hfrac h1B_nn |>.trans_eq (mul_comm _ _)

theorem exists_norm_frostmanShift_gt_away_from_vertices {u : Circle} {a : ℕ → ℂ}
    (ha : IsBlaschkeSeq a) {m : ℕ} {ζ : Fin m → ℂ} {A : ℝ} (hζ : ∀ i, ‖ζ i‖ = 1) (hA : 1 ≤ A)
    (hcov : ∀ k : ℕ, ∃ i : Fin m, a k ∈ stolzAngle (ζ i) A)
    (w : ball (0 : ℂ) 1) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ z : ball (0 : ℂ) 1, r₀ ≤ ‖z.val‖ →
      (∀ i : Fin m, δ ≤ ‖ζ i - z.val‖) →
      1 - ε < ‖(frostmanShift w (blaschkeSeqHInfty u ha)
        (norm_blaschkeSeqHInfty_le_one u ha)).val z‖ := by
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  set Cw : ℝ := (1 + ‖w.val‖) / (1 - ‖w.val‖)
  have hCw_pos : 0 < Cw := div_pos (by linarith [norm_nonneg w.val]) (sub_pos.mpr hw_lt)
  set S₀ : ℝ := ∑' k : ℕ, (1 - ‖a k‖)
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (ha.1 k)).le
  set K : ℝ := Cw * (2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (S₀ + 1)
  have hK_pos : 0 < K := by positivity
  set η : ℝ := min (1 / 2) (ε / (4 * K))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  refine ⟨1 - η, ⟨by linarith, by linarith⟩, fun z hz_norm hz_away ↦ ?_⟩
  have hterm : ∀ k : ℕ, 1 - ‖normalizedBlaschkeFactor (a k) z.val‖ ^ 2 ≤
      (2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (1 - ‖z.val‖ ^ 2) * (1 - ‖a k‖) := fun k ↦ by
    obtain ⟨i, hi⟩ := hcov k
    have hden_ge : δ / (32 * A ^ 2) ≤ ‖1 - starRingEnd ℂ (a k) * z.val‖ := by
      have h1 := norm_one_sub_conj_mul_ge_of_mem_stolzAngle hA (hζ i) hi z.property
      have h2 : δ ≤ ‖ζ i - a k‖ + ‖ζ i - z.val‖ :=
        (hz_away i).trans (le_add_of_nonneg_left (norm_nonneg _))
      calc δ / (32 * A ^ 2) = (1 / (32 * A ^ 2)) * δ := by ring
        _ ≤ (1 / (32 * A ^ 2)) * (‖ζ i - a k‖ + ‖ζ i - z.val‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ ‖1 - starRingEnd ℂ (a k) * z.val‖ := h1
    rw [one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k) z.property]
    have hak : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha.1 k)
    have h1a : 1 - ‖a k‖ ^ 2 ≤ 2 * (1 - ‖a k‖) := by nlinarith [norm_nonneg (a k)]
    have h1z_nn : 0 ≤ 1 - ‖z.val‖ ^ 2 := by
      nlinarith [norm_nonneg z.val, mem_ball_zero_iff.mp z.property]
    have hnum_le : (1 - ‖a k‖ ^ 2) * (1 - ‖z.val‖ ^ 2) ≤ 2 * (1 - ‖a k‖) * (1 - ‖z.val‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h1a h1z_nn
    have hden_sq : (δ / (32 * A ^ 2)) ^ 2 ≤ ‖1 - starRingEnd ℂ (a k) * z.val‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    calc (1 - ‖a k‖ ^ 2) * (1 - ‖z.val‖ ^ 2) / ‖1 - starRingEnd ℂ (a k) * z.val‖ ^ 2
        ≤ (2 * (1 - ‖a k‖) * (1 - ‖z.val‖ ^ 2)) / (δ / (32 * A ^ 2)) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq
      _ = (2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (1 - ‖z.val‖ ^ 2) * (1 - ‖a k‖) := by
          field_simp [hδ.ne', (by positivity : A ≠ 0)]
  have htsum_le : ∑' k : ℕ, (1 - ‖normalizedBlaschkeFactor (a k) z.val‖ ^ 2) ≤
      (2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (1 - ‖z.val‖ ^ 2) * S₀ := by
    have h1 := Summable.tsum_le_tsum hterm
      (summable_one_sub_sq_norm_normalizedBlaschkeFactor ha z.property)
      (ha.2.mul_left _)
    rwa [tsum_mul_left] at h1
  have hB_sq : 1 - (2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (1 - ‖z.val‖ ^ 2) * S₀ ≤
      ‖(blaschkeSeqHInfty u ha).val z‖ ^ 2 := by
    have hlow := one_sub_tsum_le_sq_norm_blaschkeSeqMap u ha z.property
    rw [coe_blaschkeSeqHInfty_apply]; linarith
  have hBw_le := one_sub_sq_norm_frostmanShift_le w (blaschkeSeqHInfty u ha)
    (norm_blaschkeSeqHInfty_le_one u ha) z
  have h1z2 : 1 - ‖z.val‖ ^ 2 ≤ 2 * η := by
    have : 1 - ‖z.val‖ ≤ η := by linarith
    nlinarith [norm_nonneg z.val, mem_ball_zero_iff.mp z.property]
  have hBw_sub : 1 - ‖(frostmanShift w (blaschkeSeqHInfty u ha)
      (norm_blaschkeSeqHInfty_le_one u ha)).val z‖ ^ 2 ≤ ε / 2 := by
    calc 1 - ‖(frostmanShift w (blaschkeSeqHInfty u ha)
            (norm_blaschkeSeqHInfty_le_one u ha)).val z‖ ^ 2
        ≤ Cw * (1 - ‖(blaschkeSeqHInfty u ha).val z‖ ^ 2) := hBw_le
      _ ≤ Cw * ((2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (1 - ‖z.val‖ ^ 2) * S₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hCw_pos.le
      _ ≤ Cw * ((2 * (32 * A ^ 2) ^ 2 / δ ^ 2) * (2 * η) * (S₀ + 1)) := by
          gcongr; linarith
      _ = 2 * K * η := by dsimp [K]; ring
      _ ≤ 2 * K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp [hK_pos.ne']; ring
  set x : ℝ := ‖(frostmanShift w (blaschkeSeqHInfty u ha)
      (norm_blaschkeSeqHInfty_le_one u ha)).val z‖
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hx_le1 : x ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm (frostmanShift w (blaschkeSeqHInfty u ha)
      (norm_blaschkeSeqHInfty_le_one u ha)).val z).trans
      (norm_frostmanShift_le_one w (blaschkeSeqHInfty u ha) (norm_blaschkeSeqHInfty_le_one u ha))
  have hsq_le : x ^ 2 ≤ x := by nlinarith
  linarith

private lemma horocycle_props {ζ : ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < Real.pi) :
    let z : ℂ := ζ * ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2)
    z ∈ ball (0 : ℂ) 1 ∧ 1 - ‖z‖ ^ 2 = ‖ζ - z‖ ^ 2 ∧ 0 < ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ t / 2 := by
  intro z
  have hcos_lt : Real.cos t < 1 := by
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
    nlinarith [sq_pos_of_pos hsin_pos]
  have hz_sq : ‖z‖ ^ 2 = (1 + Real.cos t) / 2 := by
    dsimp [z]
    rw [norm_mul, hζ, one_mul, norm_div, Complex.norm_ofNat, div_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_add]
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hζz_sq : ‖ζ - z‖ ^ 2 = (1 - Real.cos t) / 2 := by
    have heq : ζ - z = ζ * ((1 - Complex.exp ((t : ℂ) * Complex.I)) / 2) := by
      dsimp [z]; ring
    rw [heq, norm_mul, hζ, one_mul, norm_div, Complex.norm_ofNat, div_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_sub]
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hz_lt1 : ‖z‖ < 1 := by
    rw [← sq_lt_sq₀ (norm_nonneg z) zero_le_one, one_pow, hz_sq]; linarith
  have hζz_pos : 0 < ‖ζ - z‖ := by
    have hsq_pos : 0 < ‖ζ - z‖ ^ 2 := by rw [hζz_sq]; linarith
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at hsq_pos; simp at hsq_pos)
  have hζz_le : ‖ζ - z‖ ≤ t / 2 := by
    have hcos_ge : 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have hsin_le : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith)
      have hsin_nn : 0 ≤ Real.sin (t / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
      have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul' (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this
        nlinarith [Real.cos_sq_add_sin_sq (t / 2)]
      nlinarith [pow_le_pow_left₀ hsin_nn hsin_le 2]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hζz_sq]
    nlinarith
  exact ⟨mem_ball_zero_iff.mpr hz_lt1, by linarith, hζz_pos, hζz_le⟩

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑' k : {k : ℕ // N ≤ k}, f k.val) atTop (𝓝 0) := by
  have h1 := hf.hasSum.tendsto_sum_nat
  have hsub : ∀ N : ℕ, ∑' k : {k : ℕ // N ≤ k}, f k.val =
      (∑' k : ℕ, f k) - ∑ k ∈ Finset.range N, f k := fun N ↦ by
    have hsplit := Summable.tsum_add_tsum_compl (s := (Finset.range N : Set ℕ))
      (hf.subtype _) (hf.subtype _)
    have hhead : ∑' k : {k : ℕ // k ∈ (Finset.range N : Set ℕ)}, f k.val =
        ∑ k ∈ Finset.range N, f k := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.range N) f
    have htail_eq : ∑' k : {k : ℕ // k ∈ ((Finset.range N : Set ℕ))ᶜ}, f k.val =
        ∑' k : {k : ℕ // N ≤ k}, f k.val := by
      let eqv : {k : ℕ // k ∈ ((Finset.range N : Set ℕ))ᶜ} ≃ {k : ℕ // N ≤ k} :=
        Equiv.subtypeEquivRight fun k ↦ by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
      exact Equiv.tsum_eq eqv (fun k : {k : ℕ // N ≤ k} ↦ f k.val)
    linarith
  simp_rw [hsub]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub h1

theorem exists_horocycle_norm_frostmanShift_gt {u : Circle} {a : ℕ → ℂ}
    (ha : IsBlaschkeSeq a) {m : ℕ} {ζ : Fin m → ℂ} {A : ℝ}
    (hζ_inj : Function.Injective ζ) (hζ : ∀ i, ‖ζ i‖ = 1) (hA : 1 ≤ A)
    (hcov : ∀ k : ℕ, ∃ i : Fin m, a k ∈ stolzAngle (ζ i) A)
    (w : ball (0 : ℂ) 1) (i₀ : Fin m) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ball (0 : ℂ) 1, 1 - ‖z.val‖ ^ 2 = ‖ζ i₀ - z.val‖ ^ 2 ∧
      1 - ε < ‖(frostmanShift w (blaschkeSeqHInfty u ha)
        (norm_blaschkeSeqHInfty_le_one u ha)).val z‖ := by
  classical
  have hw_lt : ‖w.val‖ < 1 := mem_ball_zero_iff.mp w.property
  set Cw : ℝ := (1 + ‖w.val‖) / (1 - ‖w.val‖)
  have hCw_pos : 0 < Cw := div_pos (by linarith [norm_nonneg w.val]) (sub_pos.mpr hw_lt)
  set C_A : ℝ := 2 * (32 * A ^ 2) ^ 2
  have hCA_pos : 0 < C_A := by positivity
  -- Positive gap Δ between ζ i₀ and all other ζ j (j ≠ i₀)
  let others : Finset (Fin m) := Finset.univ.erase i₀
  obtain ⟨Δ, hΔ_pos, hΔ_le⟩ : ∃ Δ : ℝ, 0 < Δ ∧ ∀ j : Fin m, j ≠ i₀ → Δ ≤ ‖ζ j - ζ i₀‖ := by
    by_cases hne : others.Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := others.exists_min_image (fun j ↦ ‖ζ j - ζ i₀‖) hne
      have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀).1
      refine ⟨‖ζ j₀ - ζ i₀‖, norm_sub_pos_iff.mpr fun h ↦ hj₀_ne (hζ_inj h), fun j hj ↦ ?_⟩
      exact hmin j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    · refine ⟨1, zero_lt_one, fun j hj ↦
        False.elim (hne ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩)⟩
  -- Choose N so that the tail Blaschke sum is small
  obtain ⟨N, hN⟩ := ((tendsto_tsum_tail_zero ha.2).eventually (gt_mem_nhds
    (show (0 : ℝ) < ε / (4 * Cw * C_A) by positivity))).exists
  -- Bound the finite head sum ∑_{k < N} 2 / (1 - ‖a k‖)
  set H : ℝ := ∑ k ∈ Finset.range N, (2 / (1 - ‖a k‖))
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun k _ ↦
    div_nonneg (by norm_num) (sub_nonneg.mpr (mem_ball_zero_iff.mp (ha.1 k)).le)
  -- Pick t ∈ (0, π) sufficiently small
  set t : ℝ := min (Real.pi / 2) (min (Δ / 2) (Real.sqrt (ε / (4 * Cw * (H + 1)))))
  have ht_pos : 0 < t :=
    lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
  have ht_lt_pi : t < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  set z₀ : ℂ := ζ i₀ * ((1 + Complex.exp ((t : ℂ) * Complex.I)) / 2)
  obtain ⟨hz₀_ball, hz₀_horo, hz₀_pos, hz₀_le⟩ := horocycle_props (hζ i₀) ht_pos ht_lt_pi
  have ht_le_Delta : t ≤ Δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_sqrt : t ≤ Real.sqrt (ε / (4 * Cw * (H + 1))) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h1z2_le : 1 - ‖z₀‖ ^ 2 ≤ t ^ 2 / 4 := by
    rw [hz₀_horo]
    have := pow_le_pow_left₀ (norm_nonneg _) hz₀_le 2
    linarith [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
  have h1z2_le_Delta : 1 - ‖z₀‖ ^ 2 ≤ (Δ / 2) ^ 2 := by
    have : t ^ 2 ≤ (Δ / 2) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_le_Delta 2
    nlinarith
  have h1z2_le_H : (1 - ‖z₀‖ ^ 2) * H ≤ ε / (4 * Cw) := by
    have ht2 : t ^ 2 ≤ ε / (4 * Cw * (H + 1)) := by
      have := pow_le_pow_left₀ ht_pos.le ht_le_sqrt 2
      rwa [Real.sq_sqrt (by positivity)] at this
    calc (1 - ‖z₀‖ ^ 2) * H
        ≤ (t ^ 2 / 4) * (H + 1) := by
          have : 0 ≤ 1 - ‖z₀‖ ^ 2 := by rw [hz₀_horo]; exact sq_nonneg _
          nlinarith
      _ ≤ (ε / (4 * Cw * (H + 1))) * (H + 1) := by
          have : t ^ 2 / 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
          nlinarith [show (0 : ℝ) < H + 1 by linarith]
      _ = ε / (4 * Cw) := by field_simp [hCw_pos.ne', (show H + 1 ≠ 0 by linarith)]
  -- Split the Blaschke sum into k < N and k ≥ N
  have hsum_all : Summable (fun k ↦ 1 - ‖normalizedBlaschkeFactor (a k) z₀‖ ^ 2) :=
    summable_one_sub_sq_norm_normalizedBlaschkeFactor ha hz₀_ball
  have hsplit := Summable.tsum_add_tsum_compl (s := (Finset.range N : Set ℕ))
    (hsum_all.subtype _) (hsum_all.subtype _)
  have hhead_le : ∑' k : {k : ℕ // k ∈ (Finset.range N : Set ℕ)},
      (1 - ‖normalizedBlaschkeFactor (a k.val) z₀‖ ^ 2) ≤ (1 - ‖z₀‖ ^ 2) * H := by
    rw [tsum_fintype]
    have hsum_eq : ∑ b : {k : ℕ // k ∈ (Finset.range N : Set ℕ)},
        (1 - ‖normalizedBlaschkeFactor (a b.val) z₀‖ ^ 2) =
        ∑ k ∈ Finset.range N, (1 - ‖normalizedBlaschkeFactor (a k) z₀‖ ^ 2) :=
      Finset.sum_coe_sort (Finset.range N)
        (fun k ↦ 1 - ‖normalizedBlaschkeFactor (a k) z₀‖ ^ 2)
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k) hz₀_ball]
    have hak : ‖a k‖ < 1 := mem_ball_zero_iff.mp (ha.1 k)
    have h1a_pos : 0 < 1 - ‖a k‖ := sub_pos.mpr hak
    have hden_ge : 1 - ‖a k‖ ≤ ‖1 - starRingEnd ℂ (a k) * z₀‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (a k) * z₀)
      rw [norm_one, norm_mul, norm_conj] at htri
      nlinarith [mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz₀_ball).le (norm_nonneg (a k))]
    have hden_sq : (1 - ‖a k‖) ^ 2 ≤ ‖1 - starRingEnd ℂ (a k) * z₀‖ ^ 2 :=
      pow_le_pow_left₀ h1a_pos.le hden_ge 2
    have h1z_nn : 0 ≤ 1 - ‖z₀‖ ^ 2 := by rw [hz₀_horo]; exact sq_nonneg _
    have h1a2 : 1 - ‖a k‖ ^ 2 ≤ 2 * (1 - ‖a k‖) := by nlinarith [norm_nonneg (a k)]
    calc (1 - ‖a k‖ ^ 2) * (1 - ‖z₀‖ ^ 2) / ‖1 - starRingEnd ℂ (a k) * z₀‖ ^ 2
        ≤ (2 * (1 - ‖a k‖) * (1 - ‖z₀‖ ^ 2)) / (1 - ‖a k‖) ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1a2 h1z_nn)
            (pow_pos h1a_pos 2) hden_sq
      _ = (1 - ‖z₀‖ ^ 2) * (2 / (1 - ‖a k‖)) := by field_simp [h1a_pos.ne']
  have htail_le : ∑' k : {k : ℕ // k ∈ ((Finset.range N : Set ℕ))ᶜ},
      (1 - ‖normalizedBlaschkeFactor (a k.val) z₀‖ ^ 2) ≤
        C_A * ∑' k : {k : ℕ // N ≤ k}, (1 - ‖a k.val‖) := by
    have heq_t : ∑' k : {k : ℕ // k ∈ ((Finset.range N : Set ℕ))ᶜ},
        (1 - ‖normalizedBlaschkeFactor (a k.val) z₀‖ ^ 2) =
        ∑' k : {k : ℕ // N ≤ k}, (1 - ‖normalizedBlaschkeFactor (a k.val) z₀‖ ^ 2) := by
      let eqv : {k : ℕ // k ∈ ((Finset.range N : Set ℕ))ᶜ} ≃ {k : ℕ // N ≤ k} :=
        Equiv.subtypeEquivRight fun k ↦ by
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
      exact Equiv.tsum_eq eqv
        (fun k : {k : ℕ // N ≤ k} ↦ 1 - ‖normalizedBlaschkeFactor (a k.val) z₀‖ ^ 2)
    rw [heq_t, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum_all.subtype _) ((ha.2.subtype _).mul_left C_A)
    obtain ⟨j, hj⟩ := hcov k.val
    rw [one_sub_sq_norm_normalizedBlaschkeFactor (ha.1 k.val) hz₀_ball]
    have hak : ‖a k.val‖ < 1 := mem_ball_zero_iff.mp (ha.1 k.val)
    have h1a2 : 1 - ‖a k.val‖ ^ 2 ≤ 2 * (1 - ‖a k.val‖) := by nlinarith [norm_nonneg (a k.val)]
    have hden_ge := norm_one_sub_conj_mul_ge_of_mem_stolzAngle hA (hζ j) hj hz₀_ball
    have hden_j : (1 / (32 * A ^ 2)) * ‖ζ j - z₀‖ ≤ ‖1 - starRingEnd ℂ (a k.val) * z₀‖ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (by positivity)).trans hden_ge
    have hratio : (1 - ‖z₀‖ ^ 2) / ‖ζ j - z₀‖ ^ 2 ≤ 1 := by
      by_cases hji : j = i₀
      · subst hji; rw [hz₀_horo, div_self (pow_ne_zero 2 hz₀_pos.ne')]
      · have hdist : Δ / 2 ≤ ‖ζ j - z₀‖ := by
          have htri := norm_sub_le_norm_sub_add_norm_sub (ζ j) z₀ (ζ i₀)
          rw [norm_sub_rev z₀ (ζ i₀)] at htri
          have hgap := hΔ_le j hji
          have hz_le_d : ‖ζ i₀ - z₀‖ ≤ Δ / 2 := hz₀_le.trans (by linarith)
          linarith
        have hsq : (Δ / 2) ^ 2 ≤ ‖ζ j - z₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hdist 2
        rw [div_le_one (lt_of_lt_of_le (by positivity) hsq)]
        exact h1z2_le_Delta.trans hsq
    have hζjz_pos : 0 < ‖ζ j - z₀‖ := by
      by_cases hji : j = i₀
      · subst hji; exact hz₀_pos
      · have htri := norm_sub_le_norm_sub_add_norm_sub (ζ j) z₀ (ζ i₀)
        rw [norm_sub_rev z₀ (ζ i₀)] at htri
        have hgap := hΔ_le j hji
        have hz_le_d : ‖ζ i₀ - z₀‖ ≤ Δ / 2 := hz₀_le.trans (by linarith)
        linarith
    have hden_sq : ((1 / (32 * A ^ 2)) * ‖ζ j - z₀‖) ^ 2 ≤ ‖1 - starRingEnd ℂ (a k.val) * z₀‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_j 2
    have h1z_nn : 0 ≤ 1 - ‖z₀‖ ^ 2 := by rw [hz₀_horo]; exact sq_nonneg _
    calc (1 - ‖a k.val‖ ^ 2) * (1 - ‖z₀‖ ^ 2) / ‖1 - starRingEnd ℂ (a k.val) * z₀‖ ^ 2
        ≤ (2 * (1 - ‖a k.val‖) * (1 - ‖z₀‖ ^ 2)) / ((1 / (32 * A ^ 2)) * ‖ζ j - z₀‖) ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1a2 h1z_nn)
            (by positivity) hden_sq
      _ = C_A * (1 - ‖a k.val‖) * ((1 - ‖z₀‖ ^ 2) / ‖ζ j - z₀‖ ^ 2) := by
          dsimp [C_A]; field_simp [(by positivity : A ≠ 0), hζjz_pos.ne']
      _ ≤ C_A * (1 - ‖a k.val‖) * 1 :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg hCA_pos.le (sub_nonneg.mpr hak.le))
      _ = C_A * (1 - ‖a k.val‖) := mul_one _
  have hsum_tot : ∑' k : ℕ, (1 - ‖normalizedBlaschkeFactor (a k) z₀‖ ^ 2) < ε / (2 * Cw) := by
    have htail_lt : C_A * ∑' k : {k : ℕ // N ≤ k}, (1 - ‖a k.val‖) < ε / (4 * Cw) := by
      calc C_A * ∑' k : {k : ℕ // N ≤ k}, (1 - ‖a k.val‖)
          < C_A * (ε / (4 * Cw * C_A)) := mul_lt_mul_of_pos_left hN hCA_pos
        _ = ε / (4 * Cw) := by field_simp [hCA_pos.ne', hCw_pos.ne']
    have hhalf : ε / (4 * Cw) + ε / (4 * Cw) = ε / (2 * Cw) := by
      field_simp [hCw_pos.ne']; ring
    linarith [hsplit, hhead_le, htail_le, h1z2_le_H, hhalf]
  refine ⟨⟨z₀, hz₀_ball⟩, hz₀_horo, ?_⟩
  have hB_sq := one_sub_tsum_le_sq_norm_blaschkeSeqMap u ha hz₀_ball
  have hBw_le := one_sub_sq_norm_frostmanShift_le w (blaschkeSeqHInfty u ha)
    (norm_blaschkeSeqHInfty_le_one u ha) ⟨z₀, hz₀_ball⟩
  have hBw_sub : 1 - ‖(frostmanShift w (blaschkeSeqHInfty u ha)
      (norm_blaschkeSeqHInfty_le_one u ha)).val ⟨z₀, hz₀_ball⟩‖ ^ 2 < ε / 2 := by
    have h1 : 1 - ‖(blaschkeSeqHInfty u ha).val ⟨z₀, hz₀_ball⟩‖ ^ 2 < ε / (2 * Cw) := by
      rw [coe_blaschkeSeqHInfty_apply]; linarith
    calc 1 - ‖(frostmanShift w (blaschkeSeqHInfty u ha)
            (norm_blaschkeSeqHInfty_le_one u ha)).val ⟨z₀, hz₀_ball⟩‖ ^ 2
        ≤ Cw * (1 - ‖(blaschkeSeqHInfty u ha).val ⟨z₀, hz₀_ball⟩‖ ^ 2) := hBw_le
      _ < Cw * (ε / (2 * Cw)) := mul_lt_mul_of_pos_left h1 hCw_pos
      _ = ε / 2 := by field_simp [hCw_pos.ne']
  set x : ℝ := ‖(frostmanShift w (blaschkeSeqHInfty u ha)
      (norm_blaschkeSeqHInfty_le_one u ha)).val ⟨z₀, hz₀_ball⟩‖
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hx_le1 : x ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm (frostmanShift w (blaschkeSeqHInfty u ha)
      (norm_blaschkeSeqHInfty_le_one u ha)).val ⟨z₀, hz₀_ball⟩).trans
      (norm_frostmanShift_le_one w (blaschkeSeqHInfty u ha) (norm_blaschkeSeqHInfty_le_one u ha))
  have hsq_le : x ^ 2 ≤ x := by nlinarith
  linarith

end BlaschkeNormBounds

end Complex
