module

public import PaperLib.Analysis.Complex.BekolleBonami.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

/-!
# Dyadic Grid Geometry, Enclosing Arcs, and Hyperbolic Distance Comparison

Compares continuous hyperbolic geometry on `Metric.ball (0 : ℂ) 1` with rotated dyadic grids
$\mathcal{D}(\alpha)$: minimal spanning circle arcs $P(z, \zeta)$, the quadratic hyperbolic
distance, pointwise comparison and boundary sharpness witnesses, smallest enclosing dyadic arcs
$P_{\mathcal{D}(\alpha)}(I)$, predecessor tail-measure decay, and the expected dyadic hyperbolic
distance bound over $\alpha \in [0, 1]$.

## Main declarations

* `Complex.turnDist`, `Complex.minSpanningArcLen`, `Complex.minSpanningArcStart`,
  `Complex.log_minSpanningArcLen_div_min_le_hyperbolicDist`, `Complex.quadraticHyperbolicDist`,
  `Complex.hyperbolicDist_le_dyadicHyperbolicDist`,
  `Complex.dyadicHyperbolicDist_boundary_pair_ge_and_hyperbolicDist_le`.
* `Complex.enclosingDyadicGen`, `Complex.enclosingDyadicIdx`, `Complex.enclosingDyadicLen`,
  `Complex.two_inv_pow_dyadicLCAGen_le_enclosingDyadicLen`,
  `Complex.volume_enclosingDyadicLen_eq_le`, `Complex.integral_dyadicHyperbolicDist_le`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Pointwise Real

/-! ### Minimal spanning circle arc and hyperbolic distance comparison -/

lemma exp_two_pi_I_eq_iff {t₁ t₂ : ℝ} :
    Complex.exp (2 * Real.pi * I * t₁) = Complex.exp (2 * Real.pi * I * t₂) ↔
      ∃ m : ℤ, t₁ = t₂ + m := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  have h2piI : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact exists_congr fun m ↦ ⟨fun hm ↦ Complex.ofReal_injective <| mul_left_cancel₀ h2piI
    (hm.trans (by push_cast; ring)), fun hm ↦ by subst hm; push_cast; ring⟩

/-- Containment criterion for normalized circle arcs when the outer arc has length `< 1`. -/
lemma circleArc_subset_iff_of_lt_one {a len b l : ℝ} (hl : 0 < l) (hlen : len < 1) :
    circleArc b l ⊆ circleArc a len ↔ ∃ m : ℤ, a + m ≤ b ∧ b + l ≤ a + len + m := by
  refine ⟨fun hsub ↦ ?_, fun ⟨m, hm1, hm2⟩ ζ hζ ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_circleArc_iff.mp hζ
    exact mem_circleArc_iff.mpr ⟨t - m, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      exp_two_pi_I_eq_iff.mpr ⟨m, by ring⟩⟩⟩
  obtain ⟨t₀, ht₀, heq₀⟩ := mem_circleArc_iff.mp
    (hsub (mem_circleArc_iff.mpr ⟨b, ⟨le_rfl, by linarith⟩, rfl⟩))
  obtain ⟨m₀, hbm₀⟩ := exp_two_pi_I_eq_iff.mp heq₀
  refine ⟨m₀, by linarith [ht₀.1], ?_⟩; by_contra! hgt
  obtain ⟨t₁, ht₁, heq₁⟩ := mem_circleArc_iff.mp
    (hsub (mem_circleArc_iff.mpr ⟨a + len + m₀, ⟨by linarith [ht₀.2], hgt⟩, rfl⟩))
  obtain ⟨m₁, htm₁⟩ := exp_two_pi_I_eq_iff.mp heq₁
  have : m₀ < m₁ := by exact_mod_cast (by linarith [ht₁.2] : (m₀ : ℝ) < m₁)
  have : m₁ < m₀ + 1 := by exact_mod_cast (by linarith [ht₁.1] : (m₁ : ℝ) < m₀ + 1)
  omega

/-- Normalized circle turn distance in `[0, 1 / 2]` between `argProj z` and `argProj ζ`. -/
noncomputable def turnDist (z ζ : ℂ) : ℝ :=
  min |argTurn z - argTurn ζ| (1 - |argTurn z - argTurn ζ|)

lemma turnDist_def (z ζ : ℂ) :
    turnDist z ζ = min |argTurn z - argTurn ζ| (1 - |argTurn z - argTurn ζ|) := rfl

@[simp, grind =] lemma turnDist_self (z : ℂ) : turnDist z z = 0 := by simp [turnDist_def]

lemma turnDist_comm (z ζ : ℂ) : turnDist z ζ = turnDist ζ z := by
  rw [turnDist_def, turnDist_def, abs_sub_comm]

lemma turnDist_nonneg (z ζ : ℂ) : 0 ≤ turnDist z ζ := by
  obtain ⟨_, _⟩ := argTurn_mem_Ico z; obtain ⟨_, _⟩ := argTurn_mem_Ico ζ
  exact le_min (abs_nonneg _)
    (by linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |argTurn z - argTurn ζ| ≤ 1)])

lemma turnDist_le_half (z ζ : ℂ) : turnDist z ζ ≤ 1 / 2 := by
  rcases le_total |argTurn z - argTurn ζ| (1 / 2) with h | h <;>
    [exact (min_le_left _ _).trans h; exact (min_le_right _ _).trans (by linarith)]

private noncomputable def shiftedTurnShift (z ζ : ℂ) : ℤ :=
  if 1 / 2 < argTurn z - argTurn ζ then 1 else if 1 / 2 < argTurn ζ - argTurn z then -1 else 0

private noncomputable def shiftedTurn (z ζ : ℂ) : ℝ := argTurn ζ + shiftedTurnShift z ζ

private lemma abs_argTurn_sub_shiftedTurn (z ζ : ℂ) :
    |argTurn z - shiftedTurn z ζ| = turnDist z ζ := by
  obtain ⟨_, _⟩ := argTurn_mem_Ico z; obtain ⟨_, _⟩ := argTurn_mem_Ico ζ
  dsimp [shiftedTurn, shiftedTurnShift]; rw [turnDist_def]; split_ifs <;> push_cast
  · rw [abs_of_neg (by linarith), abs_of_pos (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_pos (by linarith), abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  · have hle : |argTurn z - argTurn ζ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [add_zero, min_eq_left (by linarith)]

private lemma turnDist_le_abs_sub_add_int (z ζ : ℂ) (k : ℤ) :
    turnDist z ζ ≤ |argTurn z - (argTurn ζ + k)| := by
  obtain ⟨_, _⟩ := argTurn_mem_Ico z; obtain ⟨_, _⟩ := argTurn_mem_Ico ζ
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    rw [abs_of_nonneg (by linarith), turnDist_def]
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (argTurn z - argTurn ζ)])
  · simp [turnDist_def]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    rw [abs_of_nonpos (by linarith), turnDist_def]
    exact (min_le_right _ _).trans (by linarith [le_abs_self (argTurn z - argTurn ζ)])

/-- Normalized length of the minimal circle arc $P(z, \zeta)$ containing `pointArc z` and
`pointArc ζ`. -/
noncomputable def minSpanningArcLen (z ζ : ℂ) : ℝ :=
  min 1 (max (max (1 - ‖z‖) (1 - ‖ζ‖))
    (turnDist z ζ + (1 - ‖z‖) / 2 + (1 - ‖ζ‖) / 2))

lemma minSpanningArcLen_def (z ζ : ℂ) : minSpanningArcLen z ζ =
    min 1 (max (max (1 - ‖z‖) (1 - ‖ζ‖))
      (turnDist z ζ + (1 - ‖z‖) / 2 + (1 - ‖ζ‖) / 2)) := rfl

/-- Starting turn of the minimal circle arc $P(z, \zeta)$ containing `pointArc z` and
`pointArc ζ`. -/
noncomputable def minSpanningArcStart (z ζ : ℂ) : ℝ :=
  min (argTurn z - (1 - ‖z‖) / 2)
    (argTurn ζ + ((if 1 / 2 < argTurn z - argTurn ζ then (1 : ℤ)
      else if 1 / 2 < argTurn ζ - argTurn z then -1 else 0 : ℤ) : ℝ) - (1 - ‖ζ‖) / 2)

lemma minSpanningArcStart_def (z ζ : ℂ) : minSpanningArcStart z ζ =
    min (argTurn z - (1 - ‖z‖) / 2)
      (argTurn ζ + ((if 1 / 2 < argTurn z - argTurn ζ then (1 : ℤ)
        else if 1 / 2 < argTurn ζ - argTurn z then -1 else 0 : ℤ) : ℝ) -
        (1 - ‖ζ‖) / 2) := rfl

lemma minSpanningArcLen_comm (z ζ : ℂ) : minSpanningArcLen z ζ = minSpanningArcLen ζ z := by
  rw [minSpanningArcLen_def, minSpanningArcLen_def, max_comm (1 - ‖z‖), turnDist_comm z ζ]
  congr 2; ring

@[simp, grind =] lemma minSpanningArcLen_self (z : ℂ) : minSpanningArcLen z z = 1 - ‖z‖ := by
  rw [minSpanningArcLen_def, turnDist_self, max_self, zero_add, add_halves, max_self,
    min_eq_right (by linarith [norm_nonneg z])]

lemma max_one_sub_norm_le_minSpanningArcLen {z ζ : ℂ} :
    max (1 - ‖z‖) (1 - ‖ζ‖) ≤ minSpanningArcLen z ζ :=
  le_min (max_le (by linarith [norm_nonneg z]) (by linarith [norm_nonneg ζ])) (le_max_left _ _)

lemma minSpanningArcLen_pos {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < minSpanningArcLen z ζ :=
  lt_of_lt_of_le (sub_pos.mpr (mem_ball_zero_iff.mp hz))
    ((le_max_left _ _).trans max_one_sub_norm_le_minSpanningArcLen)

lemma minSpanningArcLen_le_one (z ζ : ℂ) : minSpanningArcLen z ζ ≤ 1 := min_le_left _ _

private lemma pointArc_subset_minSpanningArc_aux {a L : ℝ} {w : ℂ} (s : ℝ)
    (hs : circleArc s (1 - ‖w‖) = pointArc w) (hlo : a ≤ s)
    (hhi : L < 1 → s + (1 - ‖w‖) ≤ a + L) : pointArc w ⊆ circleArc a (min 1 L) := by
  rcases le_or_gt 1 L with h1 | hlt
  · rw [min_eq_left h1, circleArc_len_one, pointArc_def]; exact circleArc_subset_sphere
  · rw [min_eq_right hlt.le, ← hs]; intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_circleArc_iff.mp hu
    exact mem_circleArc_iff.mpr ⟨t, ⟨hlo.trans ht.1, by linarith [ht.2, hhi hlt]⟩, rfl⟩

/-- `pointArc z` is contained in the minimal spanning circle arc of `z` and `ζ`. -/
theorem pointArc_subset_minSpanningArc_left (z ζ : ℂ) :
    pointArc z ⊆ circleArc (minSpanningArcStart z ζ) (minSpanningArcLen z ζ) := by
  refine pointArc_subset_minSpanningArc_aux (pointArcStart z) rfl (min_le_left _ _) fun _ ↦ ?_
  rw [minSpanningArcStart_def, ← sub_le_iff_le_add]
  refine le_min ?_ ?_
  · linarith [(le_max_left (1 - ‖z‖) (1 - ‖ζ‖)).trans
      (le_max_left _ (turnDist z ζ + (1 - ‖z‖) / 2 + (1 - ‖ζ‖) / 2)), pointArcStart_def z]
  · change _ ≤ shiftedTurn z ζ - (1 - ‖ζ‖) / 2
    linarith [le_max_right (max (1 - ‖z‖) (1 - ‖ζ‖))
        (turnDist z ζ + (1 - ‖z‖) / 2 + (1 - ‖ζ‖) / 2), abs_argTurn_sub_shiftedTurn z ζ,
      le_abs_self (argTurn z - shiftedTurn z ζ), pointArcStart_def z]

/-- `pointArc ζ` is contained in the minimal spanning circle arc of `z` and `ζ`. -/
theorem pointArc_subset_minSpanningArc_right (z ζ : ℂ) :
    pointArc ζ ⊆ circleArc (minSpanningArcStart z ζ) (minSpanningArcLen z ζ) := by
  refine pointArc_subset_minSpanningArc_aux (shiftedTurn z ζ - (1 - ‖ζ‖) / 2) ?_
    (min_le_right _ _) fun _ ↦ ?_
  · rw [pointArc_def, ← circleArc_add_int (pointArcStart ζ) (shiftedTurnShift z ζ)]
    congr 1; rw [pointArcStart_def]; dsimp [shiftedTurn]; ring
  · rw [minSpanningArcStart_def, ← sub_le_iff_le_add]
    refine le_min ?_ ?_
    · linarith [le_max_right (max (1 - ‖z‖) (1 - ‖ζ‖))
          (turnDist z ζ + (1 - ‖z‖) / 2 + (1 - ‖ζ‖) / 2),
        abs_argTurn_sub_shiftedTurn z ζ, neg_le_abs (argTurn z - shiftedTurn z ζ)]
    · change _ ≤ shiftedTurn z ζ - (1 - ‖ζ‖) / 2
      linarith [(le_max_right (1 - ‖z‖) (1 - ‖ζ‖)).trans
        (le_max_left _ (turnDist z ζ + (1 - ‖z‖) / 2 + (1 - ‖ζ‖) / 2))]

/-- Minimality of `minSpanningArcLen z ζ` among circle arcs of normalized length `len ≤ 1`
containing both `pointArc z` and `pointArc ζ` (`z, ζ ∈ ball 0 1`). -/
theorem minSpanningArcLen_le_of_subset {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) {a len : ℝ} (hlen1 : len ≤ 1)
    (hsub_z : pointArc z ⊆ circleArc a len) (hsub_ζ : pointArc ζ ⊆ circleArc a len) :
    minSpanningArcLen z ζ ≤ len := by
  rcases eq_or_lt_of_le hlen1 with rfl | hlt
  · exact minSpanningArcLen_le_one z ζ
  · rw [pointArc_def] at hsub_z hsub_ζ
    obtain ⟨m₁, _, _⟩ :=
      (circleArc_subset_iff_of_lt_one (sub_pos.mpr (mem_ball_zero_iff.mp hz)) hlt).mp hsub_z
    obtain ⟨m₂, _, _⟩ :=
      (circleArc_subset_iff_of_lt_one (sub_pos.mpr (mem_ball_zero_iff.mp hζ)) hlt).mp hsub_ζ
    rw [pointArcStart_def] at *; have hd := turnDist_le_abs_sub_add_int z ζ (m₁ - m₂)
    push_cast at hd
    have : |argTurn z - (argTurn ζ + ((m₁ : ℝ) - m₂))| ≤
        len - (1 - ‖z‖) / 2 - (1 - ‖ζ‖) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (min_le_right _ _).trans (max_le (max_le (by linarith) (by linarith)) (by linarith))

private lemma norm_mul_argProj (z : ℂ) : (‖z‖ : ℂ) * argProj z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [argProj_of_ne_zero hz,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

lemma norm_exp_two_pi_I_sub_le (t₁ t₂ : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂)‖ ≤
      2 * Real.pi * |t₁ - t₂| := by
  rw [show Complex.exp (2 * Real.pi * I * t₁) - Complex.exp (2 * Real.pi * I * t₂) =
      Complex.exp (((2 * Real.pi * t₂ : ℝ) : ℂ) * I) *
        (Complex.exp (I * ((2 * Real.pi * (t₁ - t₂) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> (push_cast; ring),
    norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)])

private lemma four_mul_turnDist_le_norm_argProj_sub (z ζ : ℂ) :
    4 * turnDist z ζ ≤ ‖argProj z - argProj ζ‖ := by
  have hexp_ζ : argProj ζ = Complex.exp (2 * Real.pi * I * shiftedTurn z ζ) :=
    (exp_two_pi_I_mul_argTurn ζ).symm.trans <|
      exp_two_pi_I_eq_iff.mpr ⟨-shiftedTurnShift z ζ, by dsimp [shiftedTurn]; push_cast; ring⟩
  rw [← exp_two_pi_I_mul_argTurn z, hexp_ζ,
    show Complex.exp (2 * Real.pi * I * argTurn z) -
        Complex.exp (2 * Real.pi * I * shiftedTurn z ζ) =
      Complex.exp (((2 * Real.pi * shiftedTurn z ζ : ℝ) : ℂ) * I) *
        (Complex.exp (I * ((2 * Real.pi * (argTurn z - shiftedTurn z ζ) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> (push_cast; ring),
    norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two,
    show 2 * Real.pi * (argTurn z - shiftedTurn z ζ) / 2 =
      Real.pi * (argTurn z - shiftedTurn z ζ) by ring]
  have hd := turnDist_le_half z ζ
  have habs : |Real.sin (Real.pi * (argTurn z - shiftedTurn z ζ))| =
      Real.sin (Real.pi * turnDist z ζ) := by
    rw [← abs_argTurn_sub_shiftedTurn z ζ] at hd ⊢
    rcases le_total 0 (argTurn z - shiftedTurn z ζ) with h0 | h0
    · rw [abs_of_nonneg h0] at hd ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos]))
    · rw [abs_of_nonpos h0] at hd ⊢
      rw [show Real.pi * (argTurn z - shiftedTurn z ζ) =
          -(Real.pi * -(argTurn z - shiftedTurn z ζ)) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (neg_nonneg.mpr h0)) (by nlinarith [Real.pi_pos]))
  rw [habs]
  have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (turnDist_nonneg z ζ))
    (by nlinarith [Real.pi_pos])
  linarith [show 2 / Real.pi * (Real.pi * turnDist z ζ) = 2 * turnDist z ζ by
    field_simp [Real.pi_ne_zero]]

/-- **Minimal spanning arc hyperbolic comparison**:
`Real.log (minSpanningArcLen z ζ / min (1 - ‖z‖) (1 - ‖ζ‖)) ≤
  4 * (1 + TauCeti.hyperbolicDist z ζ)`. -/
theorem log_minSpanningArcLen_div_min_le_hyperbolicDist {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    Real.log (minSpanningArcLen z ζ / min (1 - ‖z‖) (1 - ‖ζ‖)) ≤
      4 * (1 + TauCeti.hyperbolicDist z ζ) := by
  have hzn := mem_ball_zero_iff.mp hz; have hζn := mem_ball_zero_iff.mp hζ
  set l₁ := 1 - ‖z‖; set l₂ := 1 - ‖ζ‖; set d := turnDist z ζ
  set P := minSpanningArcLen z ζ
  have hmin_pos : 0 < min l₁ l₂ := lt_min (sub_pos.mpr hzn) (sub_pos.mpr hζn)
  have hP_pos : 0 < P := minSpanningArcLen_pos hz
  have hP_le : P ≤ l₁ + l₂ + d := (min_le_right _ _).trans <|
    max_le (max_le (by linarith [turnDist_nonneg z ζ]) (by linarith [turnDist_nonneg z ζ]))
      (by linarith)
  have hP_sq : P ^ 2 ≤ 8 * (2 * l₁ * l₂ + ‖z - ζ‖ ^ 2) := by
    by_cases hrad : 1 / 2 ≤ ‖z‖ ∧ 1 / 2 ≤ ‖ζ‖
    · have h1 : ‖z - ζ‖ ^ 2 = ‖z‖ ^ 2 + ‖ζ‖ ^ 2 - 2 * (z * conj ζ).re := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.normSq_sub z ζ
      have h2 : ‖argProj z - argProj ζ‖ ^ 2 = 2 - 2 * (argProj z * conj (argProj ζ)).re := by
        have hs := Complex.normSq_sub (argProj z) (argProj ζ)
        simp only [Complex.normSq_eq_norm_sq, norm_argProj, one_pow] at hs; linarith
      have hre : (z * conj ζ).re = ‖z‖ * ‖ζ‖ * (argProj z * conj (argProj ζ)).re := by
        nth_rw 1 [← norm_mul_argProj z, ← norm_mul_argProj ζ]
        rw [map_mul, Complex.conj_ofReal, show (‖z‖ : ℂ) * argProj z *
            ((‖ζ‖ : ℂ) * conj (argProj ζ)) = ((‖z‖ * ‖ζ‖ : ℝ) : ℂ) *
              (argProj z * conj (argProj ζ)) by push_cast; ring, Complex.re_ofReal_mul]
      have hl_sq : (l₁ - l₂) ^ 2 = (‖z‖ - ‖ζ‖) ^ 2 := by
        change (1 - ‖z‖ - (1 - ‖ζ‖)) ^ 2 = _; ring
      have hd_sq : 16 * d ^ 2 ≤ ‖argProj z - argProj ζ‖ ^ 2 := by
        nlinarith [four_mul_turnDist_le_norm_argProj_sub z ζ, turnDist_nonneg z ζ]
      have hprod : 4 * d ^ 2 ≤ ‖z‖ * ‖ζ‖ * ‖argProj z - argProj ζ‖ ^ 2 := by
        nlinarith [show 1 / 4 ≤ ‖z‖ * ‖ζ‖ by nlinarith [hrad.1, hrad.2],
          sq_nonneg ‖argProj z - argProj ζ‖]
      nlinarith [h1, h2, hre, hl_sq, sq_nonneg (l₁ - l₂),
        sq_nonneg (l₁ - d), sq_nonneg (l₂ - d)]
    · have hhalf : 1 / 2 ≤ l₁ + l₂ := by
        push Not at hrad; rcases lt_or_ge ‖z‖ (1 / 2) with hlt | hge
        · linarith [show l₁ = 1 - ‖z‖ from rfl]
        · linarith [hrad hge, show l₂ = 1 - ‖ζ‖ from rfl]
      have hdiff : (l₁ - l₂) ^ 2 ≤ ‖z - ζ‖ ^ 2 := by
        rw [show (l₁ - l₂) ^ 2 = |‖z‖ - ‖ζ‖| ^ 2 by
          rw [sq_abs]; change (1 - ‖z‖ - (1 - ‖ζ‖)) ^ 2 = _; ring]
        nlinarith [abs_norm_sub_norm_le z ζ, abs_nonneg (‖z‖ - ‖ζ‖)]
      nlinarith [turnDist_le_half z ζ, sq_nonneg (l₁ - l₂)]
  have hdef : (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) ≤ 4 * (l₁ * l₂) := by
    have hz1 : 1 - ‖z‖ ^ 2 ≤ 2 * l₁ := by
      change _ ≤ 2 * (1 - ‖z‖); nlinarith [norm_nonneg z]
    have hζ1 : 1 - ‖ζ‖ ^ 2 ≤ 2 * l₂ := by
      change _ ≤ 2 * (1 - ‖ζ‖); nlinarith [norm_nonneg ζ]
    nlinarith [show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z],
      show 0 ≤ 1 - ‖ζ‖ ^ 2 by nlinarith [norm_nonneg ζ]]
  have hcosh : 2 * l₁ * l₂ + ‖z - ζ‖ ^ 2 ≤
      2 * l₁ * l₂ * Real.exp (2 * TauCeti.hyperbolicDist z ζ) := by
    have hce : Real.cosh (2 * TauCeti.hyperbolicDist z ζ) ≤
        Real.exp (2 * TauCeti.hyperbolicDist z ζ) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_exp.mpr (by linarith [TauCeti.hyperbolicDist_nonneg z ζ] :
        -(2 * TauCeti.hyperbolicDist z ζ) ≤ 2 * TauCeti.hyperbolicDist z ζ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hce (by positivity))
    rw [TauCeti.cosh_two_mul_hyperbolicDist hzn hζn]
    have hdiv : ‖z - ζ‖ ^ 2 / (2 * (l₁ * l₂)) ≤
        2 * ‖z - ζ‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2)) := by
      rw [show ‖z - ζ‖ ^ 2 / (2 * (l₁ * l₂)) =
          2 * ‖z - ζ‖ ^ 2 / (4 * (l₁ * l₂)) by
        rw [show (4 : ℝ) * (l₁ * l₂) = 2 * (2 * (l₁ * l₂)) by ring,
          mul_div_mul_left _ _ two_ne_zero]]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg ζ])) hdef
    nlinarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * (l₁ * l₂)),
      div_mul_cancel₀ (‖z - ζ‖ ^ 2) (by positivity : 2 * (l₁ * l₂) ≠ 0)]
  have hquot : P / min l₁ l₂ ≤ 16 * Real.exp (2 * TauCeti.hyperbolicDist z ζ) := by
    rw [div_le_iff₀ hmin_pos]
    have h1 : P ^ 2 ≤
        16 * (min l₁ l₂ * max l₁ l₂) * Real.exp (2 * TauCeti.hyperbolicDist z ζ) := by
      rw [min_mul_max]; linarith
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (max_one_sub_norm_le_minSpanningArcLen (z := z) (ζ := ζ)) hmin_pos.le)
      (Real.exp_pos (2 * TauCeti.hyperbolicDist z ζ)).le
    nlinarith [hP_pos]
  have hlog := Real.log_le_log (div_pos hP_pos hmin_pos) hquot
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
    show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow] at hlog
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    TauCeti.hyperbolicDist_nonneg z ζ]

/-- Quadratic-logarithmic hyperbolic distance `(1 / 2) * log ((1 + ρ^2) / (1 - ρ^2))`. -/
noncomputable def quadraticHyperbolicDist (z ζ : ℂ) : ℝ :=
  1 / 2 * Real.log ((1 + TauCeti.pseudoHyperbolicExpr z ζ ^ 2) /
    (1 - TauCeti.pseudoHyperbolicExpr z ζ ^ 2))

lemma quadraticHyperbolicDist_def (z ζ : ℂ) :
    quadraticHyperbolicDist z ζ = 1 / 2 * Real.log ((1 + TauCeti.pseudoHyperbolicExpr z ζ ^ 2) /
      (1 - TauCeti.pseudoHyperbolicExpr z ζ ^ 2)) := rfl

@[simp, grind =] lemma quadraticHyperbolicDist_self (z : ℂ) :
    quadraticHyperbolicDist z z = 0 := by simp [quadraticHyperbolicDist_def]

/-- Two-sided comparison between `quadraticHyperbolicDist` and `TauCeti.hyperbolicDist`. -/
theorem quadraticHyperbolicDist_comparison {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    quadraticHyperbolicDist z ζ ≤ TauCeti.hyperbolicDist z ζ ∧
      TauCeti.hyperbolicDist z ζ ≤ quadraticHyperbolicDist z ζ + Real.log 2 / 2 ∧
      1 / 2 * (1 + quadraticHyperbolicDist z ζ) ≤ 1 + TauCeti.hyperbolicDist z ζ ∧
      1 + TauCeti.hyperbolicDist z ζ ≤ 2 * (1 + quadraticHyperbolicDist z ζ) := by
  set r := TauCeti.pseudoHyperbolicExpr z ζ
  have hr0 := TauCeti.pseudoHyperbolicExpr_nonneg z ζ
  have hr1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hζ
  have h1mr : 0 < 1 - r := by linarith
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hnum2 : 0 < 1 + r ^ 2 := by positivity
  have hhyp : TauCeti.hyperbolicDist z ζ = 1 / 2 * Real.log ((1 + r) / (1 - r)) := by
    rw [TauCeti.hyperbolicDist_def, Real.artanh_eq_half_log ⟨by linarith, hr1.le⟩]
  have hq_def : quadraticHyperbolicDist z ζ = 1 / 2 * Real.log ((1 + r ^ 2) / (1 - r ^ 2)) := rfl
  have hq_nn : 0 ≤ quadraticHyperbolicDist z ζ :=
    hq_def ▸ mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div h1mr2).mpr (by nlinarith)))
  have hlo := Real.log_le_log (div_pos hnum2 h1mr2) <|
    show (1 + r ^ 2) / (1 - r ^ 2) ≤ (1 + r) / (1 - r) from
      (div_le_div_iff₀ h1mr2 h1mr).mpr (by nlinarith [sq_nonneg r])
  have hhi := Real.log_le_log (div_pos (by linarith) h1mr) <|
    show (1 + r) / (1 - r) ≤ 2 * ((1 + r ^ 2) / (1 - r ^ 2)) by
      rw [mul_div_assoc', div_le_div_iff₀ h1mr h1mr2]
      nlinarith [sq_nonneg (1 - r),
        show 2 * (1 + r ^ 2) * (1 - r) - (1 + r) * (1 - r ^ 2) = (1 - r) * (1 - r) ^ 2 by ring]
  rw [Real.log_mul two_ne_zero (div_pos hnum2 h1mr2).ne'] at hhi
  exact ⟨by rw [hq_def, hhyp]; linarith, by rw [hq_def, hhyp]; linarith, by linarith,
    by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]⟩

lemma norm_sub_le_via_argProj {z ζ : ℂ} (hz : ‖z‖ < 1) (hζ : ‖ζ‖ < 1) :
    ‖z - ζ‖ ≤ (1 - ‖z‖) + ‖argProj z - argProj ζ‖ + (1 - ‖ζ‖) := by
  have hsub : ∀ w : ℂ, ‖w‖ < 1 → ‖w - argProj w‖ = 1 - ‖w‖ := fun w _ ↦ by
    nth_rw 1 [← norm_mul_argProj w]
    rw [show (‖w‖ : ℂ) * argProj w - argProj w = ((‖w‖ - 1 : ℝ) : ℂ) * argProj w by
        push_cast; ring, norm_mul, norm_argProj, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith), neg_sub]
  rw [show z - ζ = (z - argProj z) + ((argProj z - argProj ζ) - (ζ - argProj ζ)) by ring]
  exact ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)).trans_eq
    (by rw [hsub z hz, hsub ζ hζ]; ring)

/-- Universal bound `TauCeti.hyperbolicDist z ζ ≤ 6 * (1 + dyadicHyperbolicDist α z ζ)`. -/
theorem hyperbolicDist_le_dyadicHyperbolicDist (α : ℝ) {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    TauCeti.hyperbolicDist z ζ ≤ 6 * (1 + dyadicHyperbolicDist α z ζ) := by
  have hzn := mem_ball_zero_iff.mp hz; have hζn := mem_ball_zero_iff.mp hζ
  set m := dyadicLCAGen α z ζ; set N := max (dyadicGen z) (dyadicGen ζ)
  set j := dyadicIdx α z / 2 ^ (dyadicGen z - m)
  have hm_z := (dyadicLCAGen_le_min α z ζ).trans (min_le_left _ _)
  have hm_ζ := (dyadicLCAGen_le_min α z ζ).trans (min_le_right _ _)
  have hz_arc := dyadicArc_subset_ancestor α hm_z (dyadicIdx α z)
    (mem_carlesonTopHalf_iff.mp (dyadicTopHalf_def α (1 / 2) _ _ ▸
      mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz)).2.1
  have hζ_arc : argProj ζ ∈ dyadicArc α m j := by
    rw [show j = dyadicIdx α ζ / 2 ^ (dyadicGen ζ - m) from dyadicLCAGen_spec α z ζ]
    exact dyadicArc_subset_ancestor α hm_ζ (dyadicIdx α ζ)
      (mem_carlesonTopHalf_iff.mp (dyadicTopHalf_def α (1 / 2) _ _ ▸
        mem_dyadicTopHalf_dyadicGen_dyadicIdx α hζ)).2.1
  rw [dyadicArc_def, mem_circleArc_iff] at hz_arc hζ_arc
  obtain ⟨t₁, ht₁, heq₁⟩ := hz_arc; obtain ⟨t₂, ht₂, heq₂⟩ := hζ_arc
  have harg : ‖argProj z - argProj ζ‖ ≤ 8 * (2 : ℝ)⁻¹ ^ m := by
    rw [heq₁, heq₂]
    exact (norm_exp_two_pi_I_sub_le t₁ t₂).trans (mul_le_mul (by linarith [Real.pi_lt_four])
      (abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩)
      (abs_nonneg _) (by norm_num))
  have hnorm_sub : ‖z - ζ‖ ≤ 10 * (2 : ℝ)⁻¹ ^ m := by
    have hzr := (dyadicGen_radial_spec hz).2.trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hm_z)
    have hζr := (dyadicGen_radial_spec hζ).2.trans
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hm_ζ)
    linarith [norm_sub_le_via_argProj hzn hζn]
  have hrad : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → dyadicGen w ≤ N →
      (2 : ℝ)⁻¹ ^ (N + 1) ≤ 1 - ‖w‖ ^ 2 := fun {w} hw hwN ↦ by
    have hr := (dyadicGen_radial_spec hw).1
    have hp : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen w := by
      rw [show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen w =
          (2 : ℝ)⁻¹ ^ (dyadicGen w + 1) by rw [pow_succ']; ring]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hwN 1)
    nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hdef_ge : (2 : ℝ)⁻¹ ^ (2 * N + 2) ≤ (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
    rw [show 2 * N + 2 = (N + 1) + (N + 1) by omega, pow_add]
    exact mul_le_mul (hrad hz (le_max_left _ _)) (hrad hζ (le_max_right _ _))
      (by positivity) (by nlinarith [norm_nonneg z])
  have hm_N : m ≤ N := hm_z.trans (le_max_left _ _)
  have hexp_le : Real.exp (2 * TauCeti.hyperbolicDist z ζ) ≤ (2 : ℝ) ^ (11 + 2 * (N - m)) := by
    have hexp2 : Real.exp (2 * TauCeti.hyperbolicDist z ζ) ≤
        2 * Real.cosh (2 * TauCeti.hyperbolicDist z ζ) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(2 * TauCeti.hyperbolicDist z ζ))]
    rw [TauCeti.cosh_two_mul_hyperbolicDist hzn hζn] at hexp2
    have hsq : ‖z - ζ‖ ^ 2 ≤ 100 * (2 : ℝ)⁻¹ ^ (2 * m) :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2).trans_eq
        (by rw [mul_pow, ← pow_mul, mul_comm m 2]; norm_num)
    have hdiv := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq zero_le_two)
      (by positivity) hdef_ge
    rw [show 2 * (100 * (2 : ℝ)⁻¹ ^ (2 * m)) / (2 : ℝ)⁻¹ ^ (2 * N + 2) =
        800 * (2 : ℝ) ^ (2 * (N - m)) by
      rw [show (2 : ℝ)⁻¹ ^ (2 * N + 2) =
          (2 : ℝ)⁻¹ ^ (2 * m) * (2 : ℝ)⁻¹ ^ (2 * (N - m)) * (1 / 4) by
        rw [← pow_add, show 2 * m + 2 * (N - m) = 2 * N by omega,
          show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_add], inv_pow, inv_pow]
      field_simp; ring] at hdiv
    have h11 : (2 : ℝ) ^ (11 + 2 * (N - m)) = 2048 * (2 : ℝ) ^ (2 * (N - m)) := by
      rw [pow_add]; norm_num
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 2 * (N - m))]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog
  rw [show ((N - m : ℕ) : ℝ) = dyadicHyperbolicDist α z ζ
    from (dyadicHyperbolicDist_def α z ζ).symm] at hlog
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    dyadicHyperbolicDist_nonneg α z ζ]

/-- **Sharpness witness**: for any `α : ℝ` and `1 ≤ k`, the pair straddling the root ray at
`α` has `dyadicHyperbolicDist α z_k ζ_k = k` while `TauCeti.hyperbolicDist z_k ζ_k ≤ π`. -/
theorem dyadicHyperbolicDist_boundary_pair_ge_and_hyperbolicDist_le (α : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    let z_k : ℂ := ((1 - (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * I * ((α + (2 : ℝ)⁻¹ ^ (k + 2) : ℝ) : ℂ))
    let ζ_k : ℂ := ((1 - (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * I * ((α - (2 : ℝ)⁻¹ ^ (k + 2) : ℝ) : ℂ))
    z_k ∈ ball (0 : ℂ) 1 ∧ ζ_k ∈ ball (0 : ℂ) 1 ∧
      dyadicHyperbolicDist α z_k ζ_k = (k : ℝ) ∧
      (k : ℝ) ≤ dyadicHyperbolicDist α z_k ζ_k ∧
      TauCeti.hyperbolicDist z_k ζ_k ≤ Real.pi := by
  intro z_k ζ_k; have hp_k : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
  have hr_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ k := sub_pos.mpr
    ((pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num) hk).trans_lt (by norm_num))
  have hpt : ∀ t : ℝ, ‖((1 - (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * I * (t : ℂ))‖ = 1 - (2 : ℝ)⁻¹ ^ k ∧
      argProj (((1 - (2 : ℝ)⁻¹ ^ k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (t : ℂ))) =
        Complex.exp (2 * Real.pi * I * (t : ℂ)) := fun t ↦ by
    have he : 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I := by
      push_cast; ring
    exact ⟨by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, he,
        norm_exp_ofReal_mul_I, mul_one],
      by rw [argProj_mul_ofReal (Complex.exp_ne_zero _) hr_pos, he, argProj_exp_mul_I]⟩
  obtain ⟨hnorm_z, harg_z⟩ := hpt (α + (2 : ℝ)⁻¹ ^ (k + 2))
  obtain ⟨hnorm_ζ, harg_ζ⟩ := hpt (α - (2 : ℝ)⁻¹ ^ (k + 2))
  have hz_ball : z_k ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hnorm_z]; linarith)
  have hζ_ball : ζ_k ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by rw [hnorm_ζ]; linarith)
  have hq : (2 : ℝ)⁻¹ ^ (k + 2) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
    rw [pow_add, show (2 : ℝ)⁻¹ ^ 2 = 1 / 4 by norm_num]; ring
  have hz_tile : z_k ∈ dyadicTopHalf α (1 / 2) k 0 := by
    rw [dyadicTopHalf_def, mem_carlesonTopHalf_iff, Nat.cast_zero, zero_div, add_zero]
    exact ⟨hz_ball, mem_circleArc_iff.mpr ⟨_, ⟨by linarith, by linarith⟩, harg_z⟩,
      by rw [hnorm_z]; linarith, by rw [hnorm_z]; linarith⟩
  have hζ_tile : ζ_k ∈ dyadicTopHalf α (1 / 2) k (2 ^ k - 1) := by
    rw [dyadicTopHalf_def, mem_carlesonTopHalf_iff]
    have hidx : ((2 ^ k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k = 1 - (2 : ℝ)⁻¹ ^ k := by
      rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, inv_pow]; field_simp
    exact ⟨hζ_ball, mem_circleArc_iff.mpr ⟨α + 1 - (2 : ℝ)⁻¹ ^ (k + 2),
      ⟨by rw [hidx]; linarith, by rw [hidx]; linarith⟩,
      harg_ζ.trans (exp_two_pi_I_eq_iff.mpr ⟨-1, by push_cast; ring⟩)⟩,
      by rw [hnorm_ζ]; linarith, by rw [hnorm_ζ]; linarith⟩
  obtain ⟨hgz, hiz⟩ :=
    eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf (Nat.two_pow_pos k) hz_tile
  obtain ⟨hgζ, hiζ⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf
    (Nat.sub_lt (Nat.two_pow_pos k) one_pos) hζ_tile
  have hlca : dyadicLCAGen α z_k ζ_k = 0 := by
    by_contra hm_pos
    have hm_le : dyadicLCAGen α z_k ζ_k ≤ k := by
      simpa [← hgz, ← hgζ] using dyadicLCAGen_le_min α z_k ζ_k
    have hspec := dyadicLCAGen_spec α z_k ζ_k
    rw [← hgz, ← hgζ, ← hiz, ← hiζ, Nat.zero_div] at hspec
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
      (by omega : k - dyadicLCAGen α z_k ζ_k ≤ k - 1)
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by nth_rw 1 [show k = (k - 1) + 1 by omega, pow_succ']
    have := Nat.div_pos (by omega : 2 ^ (k - dyadicLCAGen α z_k ζ_k) ≤ 2 ^ k - 1)
      (Nat.two_pow_pos _)
    omega
  have hdyad : dyadicHyperbolicDist α z_k ζ_k = (k : ℝ) := by
    rw [dyadicHyperbolicDist_def, ← hgz, ← hgζ, max_self, hlca, Nat.sub_zero]
  have hdiff : ‖z_k - ζ_k‖ ≤ Real.pi * (2 : ℝ)⁻¹ ^ k := by
    dsimp [z_k, ζ_k]; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hexp :=
      norm_exp_two_pi_I_sub_le (α + (2 : ℝ)⁻¹ ^ (k + 2)) (α - (2 : ℝ)⁻¹ ^ (k + 2))
    rw [show (α + (2 : ℝ)⁻¹ ^ (k + 2)) - (α - (2 : ℝ)⁻¹ ^ (k + 2)) =
        2 * (2 : ℝ)⁻¹ ^ (k + 2) by ring, abs_of_pos (by positivity)] at hexp
    nlinarith [mul_le_mul (by linarith : 1 - (2 : ℝ)⁻¹ ^ k ≤ 1) hexp (norm_nonneg _)
      zero_le_one, Real.pi_pos, hq]
  have hsqrt : (2 : ℝ)⁻¹ ^ k ≤ Real.sqrt ((1 - ‖z_k‖ ^ 2) * (1 - ‖ζ_k‖ ^ 2)) := by
    rw [← Real.sqrt_sq hp_k.le, sq]
    exact Real.sqrt_le_sqrt (mul_le_mul (by change _ ≤ 1 - ‖z_k‖ ^ 2; rw [hnorm_z]; nlinarith)
      (by change _ ≤ 1 - ‖ζ_k‖ ^ 2; rw [hnorm_ζ]; nlinarith) hp_k.le
      (by change 0 ≤ 1 - ‖z_k‖ ^ 2; rw [hnorm_z]; nlinarith))
  exact ⟨hz_ball, hζ_ball, hdyad, hdyad.ge,
    (TauCeti.hyperbolicDist_le_div_sqrt (mem_ball_zero_iff.mp hz_ball)
      (mem_ball_zero_iff.mp hζ_ball)).trans <| (div_le_div₀ (by positivity) hdiff hp_k
        hsqrt).trans_eq (mul_div_cancel_right₀ _ hp_k.ne')⟩

/-! ### Smallest enclosing dyadic arc and averaged dyadic hyperbolic distance -/

/-- Generation of the smallest dyadic arc $P_{\mathcal{D}(\alpha)}(I)$ in $\mathcal{D}(\alpha)$
containing `circleArc a len` (equal to `0` when `len ≤ 0`). -/
noncomputable def enclosingDyadicGen (α a len : ℝ) : ℕ := by
  classical exact Finset.sup (Finset.filter (fun m ↦ ∃ j < 2 ^ m,
    circleArc a len ⊆ dyadicArc α m j) (Finset.Iic ⌊len⁻¹⌋₊)) id

lemma enclosingDyadicGen_def (α a len : ℝ) : enclosingDyadicGen α a len = by
    classical exact Finset.sup (Finset.filter (fun m ↦ ∃ j < 2 ^ m,
      circleArc a len ⊆ dyadicArc α m j) (Finset.Iic ⌊len⁻¹⌋₊)) id := rfl

/-- Angular index of the smallest dyadic arc $P_{\mathcal{D}(\alpha)}(I)$ containing
`circleArc a len`. -/
noncomputable def enclosingDyadicIdx (α a len : ℝ) : ℕ :=
  ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ enclosingDyadicGen α a len⌋₊

lemma enclosingDyadicIdx_def (α a len : ℝ) : enclosingDyadicIdx α a len =
    ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ enclosingDyadicGen α a len⌋₊ := rfl

/-- Normalized length `2⁻¹ ^ enclosingDyadicGen α a len` of $P_{\mathcal{D}(\alpha)}(I)$. -/
noncomputable def enclosingDyadicLen (α a len : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ enclosingDyadicGen α a len

lemma enclosingDyadicLen_def (α a len : ℝ) :
    enclosingDyadicLen α a len = (2 : ℝ)⁻¹ ^ enclosingDyadicGen α a len := rfl

/-- Locates the generation-`m` dyadic arc containing `exp (2 * π * I * a)`. -/
lemma floor_turn_idx_lt_and_mem (α a : ℝ) (m : ℕ) :
    let j := ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ m⌋₊
    j < 2 ^ m ∧ α + (j : ℝ) / (2 : ℝ) ^ m + ⌊a - α⌋ ≤ a ∧
      a < α + ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m + ⌊a - α⌋ ∧
      Complex.exp (2 * Real.pi * I * a) ∈ dyadicArc α m j := by
  intro j; set f := a - α - ⌊a - α⌋; have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le _)
  have hj_lt : j < 2 ^ m := (Nat.floor_lt (mul_nonneg hf0 hp.le)).mpr
    ((mul_lt_mul_of_pos_right (by linarith [Int.lt_floor_add_one (a - α)] : f < 1) hp).trans_eq
      (by push_cast; ring))
  have hk_le : (j : ℝ) / (2 : ℝ) ^ m ≤ f :=
    (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hf0 hp.le))
  have hk_lt : f < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    rw [lt_div_iff₀ hp]; push_cast; exact Nat.lt_floor_add_one _
  have hstep :
      (j : ℝ) / (2 : ℝ) ^ m + (2 : ℝ)⁻¹ ^ m = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    push_cast; rw [inv_pow]; field_simp
  exact ⟨hj_lt, by linarith, by linarith, dyadicArc_def _ _ _ ▸ mem_circleArc_iff.mpr
    ⟨α + f, ⟨by linarith, by linarith⟩,
      exp_two_pi_I_eq_iff.mpr ⟨⌊a - α⌋, by linarith⟩⟩⟩

lemma enclosingDyadicIdx_lt_two_pow (α a len : ℝ) :
    enclosingDyadicIdx α a len < 2 ^ enclosingDyadicGen α a len :=
  (floor_turn_idx_lt_and_mem α a (enclosingDyadicGen α a len)).1

lemma enclosingDyadicLen_pos (α a len : ℝ) : 0 < enclosingDyadicLen α a len := by
  rw [enclosingDyadicLen_def]; positivity

lemma enclosingDyadicLen_le_one (α a len : ℝ) : enclosingDyadicLen α a len ≤ 1 := by
  rw [enclosingDyadicLen_def]; exact pow_le_one₀ (by positivity) (by norm_num)

private lemma two_inv_pow_lt_one {m : ℕ} (hm : m ≠ 0) : (2 : ℝ)⁻¹ ^ m < 1 :=
  (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    (Nat.one_le_iff_ne_zero.mpr hm)).trans_lt (by norm_num)

private lemma len_le_two_inv_pow_of_subset {α a len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1)
    {m j : ℕ} (hsub : circleArc a len ⊆ dyadicArc α m j) : len ≤ (2 : ℝ)⁻¹ ^ m := by
  rcases eq_or_ne m 0 with rfl | hm_pos
  · simpa using hlen1
  · rw [dyadicArc_def] at hsub
    obtain ⟨_, hk1, hk2⟩ :=
      (circleArc_subset_iff_of_lt_one hlen0 (two_inv_pow_lt_one hm_pos)).mp hsub
    linarith

/-- Every `circleArc a len` is contained in its enclosing dyadic arc. -/
theorem circleArc_subset_enclosingDyadicArc (α a len : ℝ) :
    circleArc a len ⊆
      dyadicArc α (enclosingDyadicGen α a len) (enclosingDyadicIdx α a len) := by
  classical
  let S := Finset.filter (fun m ↦ ∃ j < 2 ^ m, circleArc a len ⊆ dyadicArc α m j)
    (Finset.Iic ⌊len⁻¹⌋₊)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), 0, by norm_num,
    by simpa [dyadicArc_def, circleArc_len_one] using circleArc_subset_sphere⟩
  obtain ⟨m, hmS, hmsup⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
  have hgen : enclosingDyadicGen α a len = m := (enclosingDyadicGen_def α a len).trans hmsup
  by_cases hlen : 0 < len
  · obtain ⟨j, hj_lt, hsub⟩ := (Finset.mem_filter.mp hmS).2
    obtain ⟨hj0_lt, _, _, hmem0⟩ := floor_turn_idx_lt_and_mem α a m
    have hjeq : j = ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ m⌋₊ := by_contra fun hne ↦
      Set.disjoint_left.mp (disjoint_dyadicArc α hj_lt hj0_lt hne)
        (hsub (mem_circleArc_iff.mpr ⟨a, ⟨le_rfl, by linarith⟩, rfl⟩)) hmem0
    rw [enclosingDyadicIdx_def, hgen, ← hjeq]; exact hsub
  · rw [circleArc_empty_of_nonpos (not_lt.mp hlen)]; exact Set.empty_subset _

/-- Maximality of `enclosingDyadicGen` among dyadic arcs containing `circleArc a len`. -/
theorem le_enclosingDyadicGen_of_subset {α a len : ℝ} (hlen : 0 < len) {m j : ℕ}
    (hj : j < 2 ^ m) (hsub : circleArc a len ⊆ dyadicArc α m j) :
    m ≤ enclosingDyadicGen α a len := by
  classical
  rcases eq_or_ne m 0 with rfl | hm_pos
  · exact Nat.zero_le _
  · obtain ⟨_, _, hk2⟩ :=
      (circleArc_subset_iff_of_lt_one hlen (two_inv_pow_lt_one hm_pos)).mp
        (dyadicArc_def _ _ _ ▸ hsub)
    have hm_fl : m ≤ ⌊len⁻¹⌋₊ := Nat.le_floor <|
      (show (m : ℝ) ≤ (2 : ℝ) ^ m by exact_mod_cast Nat.lt_two_pow_self.le).trans
        ((le_inv_comm₀ (by positivity) hlen).mpr (by rw [← inv_pow]; linarith))
    exact enclosingDyadicGen_def α a len ▸ Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hm_fl, j, hj, hsub⟩)

lemma len_le_enclosingDyadicLen (α a : ℝ) {len : ℝ} (hlen1 : len ≤ 1) :
    len ≤ enclosingDyadicLen α a len := by
  by_cases hlen0 : 0 < len
  · exact enclosingDyadicLen_def α a len ▸
      len_le_two_inv_pow_of_subset hlen0 hlen1 (circleArc_subset_enclosingDyadicArc α a len)
  · linarith [enclosingDyadicLen_pos α a len]

/-- Every `carlesonSquare a len` (`len ≤ 1`) is contained in its enclosing dyadic square. -/
theorem carlesonSquare_subset_enclosingDyadicSquare (α a : ℝ) {len : ℝ} (hlen1 : len ≤ 1) :
    carlesonSquare a len ⊆
      dyadicSquare α (enclosingDyadicGen α a len) (enclosingDyadicIdx α a len) := fun _ hz ↦
  let ⟨hzb, hza, hzr⟩ := mem_carlesonSquare_iff.mp hz
  ⟨hzb, circleArc_subset_enclosingDyadicArc α a len hza,
    hzr.trans (len_le_enclosingDyadicLen α a hlen1)⟩

/-- **Predecessor containment for the minimal spanning arc** (`z, ζ ∈ ball 0 1`). -/
theorem two_inv_pow_dyadicLCAGen_le_enclosingDyadicLen (α : ℝ) {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    enclosingDyadicGen α (minSpanningArcStart z ζ) (minSpanningArcLen z ζ) ≤
        dyadicLCAGen α z ζ ∧
      (2 : ℝ)⁻¹ ^ dyadicLCAGen α z ζ ≤
        enclosingDyadicLen α (minSpanningArcStart z ζ) (minSpanningArcLen z ζ) := by
  set a := minSpanningArcStart z ζ; set len := minSpanningArcLen z ζ
  set m := enclosingDyadicGen α a len; set j := enclosingDyadicIdx α a len
  have hj_lt := enclosingDyadicIdx_lt_two_pow α a len
  have hsub_P := circleArc_subset_enclosingDyadicArc α a len
  have hpt : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 → pointArc w ⊆ dyadicArc α m j →
      m ≤ dyadicGen w ∧ dyadicIdx α w / 2 ^ (dyadicGen w - m) = j := fun {w} hw hsub_w ↦ by
    have hm_le : m ≤ dyadicGen w := by
      have hlen_m := len_le_two_inv_pow_of_subset (sub_pos.mpr (mem_ball_zero_iff.mp hw))
        (by linarith [norm_nonneg w]) (pointArc_def w ▸ hsub_w)
      have hrad := (dyadicGen_radial_spec hw).1
      rw [show (1 - 1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ dyadicGen w =
          (2 : ℝ)⁻¹ ^ (dyadicGen w + 1) by rw [pow_succ']; ring] at hrad
      by_contra! hgt
      linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        (show dyadicGen w + 1 ≤ m from hgt)]
    have harg_m : argProj w ∈ dyadicArc α m j := hsub_w (mem_carlesonTopHalf_pointArc hw).2.1
    have harg_anc := dyadicArc_subset_ancestor α hm_le (dyadicIdx α w)
      (mem_carlesonTopHalf_iff.mp (dyadicTopHalf_def α (1 / 2) _ _ ▸
        mem_dyadicTopHalf_dyadicGen_dyadicIdx α hw)).2.1
    have hanc_lt : dyadicIdx α w / 2 ^ (dyadicGen w - m) < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_of_le hm_le]
      exact dyadicIdx_lt_two_pow α w
    exact ⟨hm_le, by_contra fun hne ↦
      Set.disjoint_left.mp (disjoint_dyadicArc α hanc_lt hj_lt hne) harg_anc harg_m⟩
  obtain ⟨hm_z, hj_z⟩ := hpt hz ((pointArc_subset_minSpanningArc_left z ζ).trans hsub_P)
  obtain ⟨hm_ζ, hj_ζ⟩ := hpt hζ ((pointArc_subset_minSpanningArc_right z ζ).trans hsub_P)
  have hm_lca := le_dyadicLCAGen (le_min hm_z hm_ζ) (hj_z.trans hj_ζ.symm)
  exact ⟨hm_lca, enclosingDyadicLen_def α a len ▸
    pow_le_pow_of_le_one (by positivity) (by norm_num) hm_lca⟩

/-- Measurability of `α ↦ enclosingDyadicGen α a len`. -/
lemma measurable_enclosingDyadicGen (a len : ℝ) :
    Measurable (fun α ↦ enclosingDyadicGen α a len) := by
  classical
  by_cases hlen : 0 < len
  · have hmeas_m : ∀ m : ℕ, MeasurableSet
        {α : ℝ | ∃ j < 2 ^ m, circleArc a len ⊆ dyadicArc α m j} := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm_pos
      · convert MeasurableSet.univ using 1
        exact Set.eq_univ_iff_forall.mpr fun α ↦ ⟨0, zero_lt_one, by
          simpa [dyadicArc_def, circleArc_len_one] using circleArc_subset_sphere⟩
      · rw [show {α : ℝ | ∃ j < 2 ^ m, circleArc a len ⊆ dyadicArc α m j} =
            ⋃ j ∈ Finset.range (2 ^ m), ⋃ k : ℤ, Icc (a + len - (j : ℝ) / (2 : ℝ) ^ m -
              (2 : ℝ)⁻¹ ^ m - k) (a - (j : ℝ) / (2 : ℝ) ^ m - k) by
          ext α; simp only [mem_ofPred_eq, dyadicArc_def,
            circleArc_subset_iff_of_lt_one hlen (two_inv_pow_lt_one hm_pos),
            mem_iUnion, Finset.mem_range, mem_Icc, exists_prop]
          exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
            ⟨fun h ↦ ⟨by linarith, by linarith⟩,
              fun h ↦ ⟨by linarith, by linarith⟩⟩]
        exact Finset.measurableSet_biUnion _ fun _ _ ↦
          MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    refine measurable_to_countable' fun n ↦ ?_
    rw [show (fun α ↦ enclosingDyadicGen α a len) ⁻¹' {n} =
        {α : ℝ | ∃ j < 2 ^ n, circleArc a len ⊆ dyadicArc α n j} ∩
          {α : ℝ | ∃ j < 2 ^ (n + 1), circleArc a len ⊆ dyadicArc α (n + 1) j}ᶜ by
      ext α; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff]
      refine ⟨fun hn ↦ ⟨hn ▸ ⟨enclosingDyadicIdx α a len,
          enclosingDyadicIdx_lt_two_pow α a len, circleArc_subset_enclosingDyadicArc α a len⟩,
        fun ⟨j, hj, hsub⟩ ↦ by linarith [le_enclosingDyadicGen_of_subset hlen hj hsub]⟩,
        fun ⟨⟨j, hj, hsub⟩, hnot⟩ ↦ le_antisymm (by_contra fun hgt ↦
          hnot ⟨enclosingDyadicIdx α a len / 2 ^ (enclosingDyadicGen α a len - (n + 1)),
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
              rw [← pow_add, Nat.add_sub_of_le (not_le.mp hgt)]
              exact enclosingDyadicIdx_lt_two_pow α a len),
            (circleArc_subset_enclosingDyadicArc α a len).trans
              (dyadicArc_subset_ancestor α (not_le.mp hgt) _)⟩)
          (le_enclosingDyadicGen_of_subset hlen hj hsub)⟩]
    exact (hmeas_m n).inter (hmeas_m (n + 1)).compl
  · rw [show (fun α ↦ enclosingDyadicGen α a len) = fun _ ↦ 0 by
      ext α; rw [enclosingDyadicGen_def, Nat.floor_of_nonpos (inv_nonpos.mpr (not_lt.mp hlen))]
      exact Nat.le_zero.mp (Finset.sup_le fun _ hm ↦ by simp_all)]
    exact measurable_const

/-- Measurability of `α ↦ enclosingDyadicLen α a len`. -/
lemma measurable_enclosingDyadicLen (a len : ℝ) :
    Measurable (fun α ↦ enclosingDyadicLen α a len) :=
  (Measurable.of_discrete (f := fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m)).comp
    (measurable_enclosingDyadicGen a len)

private lemma volume_shift_mod_one_le (β : ℝ) {len : ℝ} (hlen1 : len ≤ 1) :
    volume {α ∈ Icc (0 : ℝ) 1 | ∃ z : ℤ, β - z < α ∧ α < β + len - z} ≤
      ENNReal.ofReal len := by
  set u := β - ⌊β⌋; have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le β)
  have hu1 : u < 1 := by linarith [Int.lt_floor_add_one β]
  have hsub : {α ∈ Icc (0 : ℝ) 1 | ∃ z : ℤ, β - z < α ∧ α < β + len - z} ⊆
      ({1} ∪ Ioo u (min 1 (u + len))) ∪ Ico 0 (max 0 (u + len - 1)) := by
    rintro α ⟨⟨hα0, hα1⟩, z, hz1, hz2⟩
    rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · exact Or.inl (Or.inl rfl)
    · set z' : ℤ := z - ⌊β⌋
      have hbz : β - (z : ℝ) = u - (z' : ℝ) := by simp only [u, z']; push_cast; ring
      have : (-1 : ℤ) < z' := by exact_mod_cast (by linarith : (-1 : ℝ) < z')
      have : z' < 2 := by exact_mod_cast (by linarith : (z' : ℝ) < 2)
      rcases (by omega : z' = 0 ∨ z' = 1) with hz0 | hz1' <;>
        [exact Or.inl (Or.inr ⟨by rw [hz0, Int.cast_zero, sub_zero] at hbz; linarith,
          lt_min hα_lt (by rw [hz0, Int.cast_zero, sub_zero] at hbz; linarith)⟩);
         exact Or.inr ⟨hα0, lt_max_of_lt_right (by rw [hz1', Int.cast_one] at hbz; linarith)⟩]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans <|
    (add_le_add (measure_union_le _ _) le_rfl).trans ?_)
  rw [Real.volume_singleton, zero_add, Real.volume_Ioo, Real.volume_Ico, sub_zero]
  rcases le_total 1 (u + len) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [min_eq_right h, max_eq_left (by linarith), ENNReal.ofReal_zero, add_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Dyadic predecessor tail-measure bound (normalized turn)**
. -/
theorem volume_enclosingDyadicLen_eq_le (a : ℝ) {len : ℝ} (hlen0 : 0 < len) (hlen1 : len ≤ 1)
    {N k : ℕ} (hN_hi : len < 2 * (2 : ℝ)⁻¹ ^ N) (hkN : k ≤ N) :
    volume {α ∈ Icc (0 : ℝ) 1 | enclosingDyadicLen α a len = (2 : ℝ) ^ ((k : ℤ) - N)} ≤
      ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ k) := by
  set m := N - k
  have hpow_target : (2 : ℝ) ^ ((k : ℤ) - N) = (2 : ℝ)⁻¹ ^ m := by
    rw [show (k : ℤ) - (N : ℤ) = -((N - k : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, inv_pow]
  have hsub :
      {α ∈ Icc (0 : ℝ) 1 | enclosingDyadicLen α a len = (2 : ℝ) ^ ((k : ℤ) - N)} ⊆
      ⋃ j ∈ Finset.range (2 ^ (m + 1)), {α ∈ Icc (0 : ℝ) 1 | ∃ z : ℤ,
        a - (j : ℝ) / (2 : ℝ) ^ (m + 1) - z < α ∧
          α < a - (j : ℝ) / (2 : ℝ) ^ (m + 1) + len - z} := by
    rintro α ⟨hα_mem, hlen_eq⟩; rw [hpow_target, enclosingDyadicLen_def] at hlen_eq
    have hm_eq := (pow_right_strictAnti₀ (by positivity) (by norm_num)).injective hlen_eq
    obtain ⟨hj'_lt, hk_le, _, _⟩ := floor_turn_idx_lt_and_mem α a (m + 1)
    set j' := ⌊(a - α - ⌊a - α⌋) * (2 : ℝ) ^ (m + 1)⌋₊; set q : ℤ := ⌊a - α⌋
    have hgt : α + ((j' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) + q < a + len := by
      by_contra! hle
      have hsub_arc : circleArc a len ⊆ dyadicArc α (m + 1) j' := by
        rw [dyadicArc_def, circleArc_subset_iff_of_lt_one hlen0
          (two_inv_pow_lt_one (Nat.succ_ne_zero m))]
        refine ⟨q, hk_le, ?_⟩
        rw [show (2 : ℝ)⁻¹ ^ m.succ = (2 : ℝ)⁻¹ ^ (m + 1) from rfl]
        have : (j' : ℝ) / (2 : ℝ) ^ (m + 1) + (2 : ℝ)⁻¹ ^ (m + 1) =
            ((j' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by push_cast; rw [inv_pow]; field_simp
        linarith
      linarith [le_enclosingDyadicGen_of_subset hlen0 hj'_lt hsub_arc]
    rw [mem_iUnion₂]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj'_lt) with hlt_pow | heq_pow
    · exact ⟨j' + 1, Finset.mem_range.mpr hlt_pow, hα_mem, q, by linarith, by linarith⟩
    · have h1 : ((j' + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = 1 := by
        rw [show j' + 1 = j'.succ from rfl, heq_pow]; push_cast; exact div_self (by positivity)
      exact ⟨0, Finset.mem_range.mpr (Nat.two_pow_pos _), hα_mem, q + 1,
        by rw [Nat.cast_zero, zero_div]; push_cast; linarith,
        by rw [Nat.cast_zero, zero_div]; push_cast; linarith⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hsum : ∑ j ∈ Finset.range (2 ^ (m + 1)),
      volume {α ∈ Icc (0 : ℝ) 1 | ∃ z : ℤ, a - (j : ℝ) / (2 : ℝ) ^ (m + 1) - z < α ∧
        α < a - (j : ℝ) / (2 : ℝ) ^ (m + 1) + len - z} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1) * len) :=
    (Finset.sum_le_sum fun (j : ℕ) _ ↦
      volume_shift_mod_one_le (a - (j : ℝ) / (2 : ℝ) ^ (m + 1)) hlen1).trans_eq <| by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show ((2 ^ (m + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; norm_cast,
        ← ENNReal.ofReal_mul (by positivity)]
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmul : (2 : ℝ) ^ (m + 1) * (2 * (2 : ℝ)⁻¹ ^ N) = 4 * (2 : ℝ)⁻¹ ^ k := by
    rw [show (2 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ k by
      rw [← pow_add, show m + k = N by omega], pow_succ', inv_pow]; field_simp; ring
  linarith [mul_le_mul_of_nonneg_left hN_hi.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1))]

private lemma sum_mul_two_inv_pow_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (2 : ℝ)⁻¹ ^ k ≤ 2 := by
  let g : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 2) * (2 : ℝ)⁻¹ ^ k
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc 2 N)
    (t := Finset.range (N + 1)) (f := fun k : ℕ ↦ (k : ℝ) * (2 : ℝ)⁻¹ ^ k)
    (fun k hk ↦ Finset.mem_range.mpr (by linarith [(Finset.mem_Icc.mp hk).2]))
    (fun _ _ _ ↦ by positivity)
  have htele : ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (2 : ℝ)⁻¹ ^ k = g 0 - g (N + 1) :=
    (Finset.sum_congr rfl fun k _ ↦ by dsimp [g]; rw [pow_succ']; push_cast; ring).trans
      (Finset.sum_range_sub' g (N + 1))
  linarith [show g 0 = 2 by simp [g], show 0 ≤ g (N + 1) by dsimp [g]; positivity]

/-- Logarithmic predecessor-ratio bound `∫ α in Icc 0 1, logb 2 (P_α(I) / |I|) ≤ 9`. -/
lemma integral_logb_enclosingDyadicLen_le (a : ℝ) {len : ℝ} (hlen0 : 0 < len)
    (hlen1 : len ≤ 1) :
    IntegrableOn (fun α ↦ Real.logb 2 (enclosingDyadicLen α a len / len)) (Icc (0 : ℝ) 1)
        volume ∧
      ∫ α in Icc (0 : ℝ) 1, Real.logb 2 (enclosingDyadicLen α a len / len) ≤ 9 := by
  classical
  have hex : ∃ N : ℕ, (2 : ℝ)⁻¹ ^ N ≤ len :=
    (exists_pow_lt_of_lt_one hlen0 (by norm_num : (2 : ℝ)⁻¹ < 1)).imp fun _ h ↦ h.le
  set N := Nat.find hex; have hN_lo : (2 : ℝ)⁻¹ ^ N ≤ len := Nat.find_spec hex
  have hN_hi : len < 2 * (2 : ℝ)⁻¹ ^ N := by
    rcases eq_or_ne N 0 with h0 | hpos
    · rw [h0, pow_zero]; linarith
    · obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have := not_le.mp (Nat.find_min hex (show M < N by omega)); rw [hM, pow_succ']; linarith
  have hnn : ∀ α, 0 ≤ Real.logb 2 (enclosingDyadicLen α a len / len) := fun α ↦
    Real.logb_nonneg (by norm_num) ((one_le_div hlen0).mpr (len_le_enclosingDyadicLen α a hlen1))
  have hm_le_N : ∀ α, enclosingDyadicGen α a len ≤ N := fun α ↦ by
    have hle : (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ enclosingDyadicGen α a len :=
      hN_lo.trans (enclosingDyadicLen_def α a len ▸ len_le_enclosingDyadicLen α a hlen1)
    by_contra! hgt
    linarith [pow_lt_pow_right_of_lt_one₀ (by positivity : (0 : ℝ) < 2⁻¹) (by norm_num) hgt]
  have hle_k0 : ∀ α, Real.logb 2 (enclosingDyadicLen α a len / len) ≤
      ((N - enclosingDyadicGen α a len : ℕ) : ℝ) := fun α ↦ by
    set m := enclosingDyadicGen α a len
    have hquot : enclosingDyadicLen α a len / len ≤ (2 : ℝ) ^ (N - m) :=
      (div_le_div₀ (by positivity) (enclosingDyadicLen_def α a len).le
        (by positivity) hN_lo).trans_eq <| by
        rw [show (2 : ℝ)⁻¹ ^ N = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ ^ (N - m) by
          rw [← pow_add, Nat.add_sub_of_le (hm_le_N α)], inv_pow, inv_pow]; field_simp
    exact (Real.logb_le_logb_of_le (by norm_num) (div_pos (enclosingDyadicLen_pos α a len) hlen0)
      hquot).trans_eq (by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one])
  have hf_int : IntegrableOn (fun α ↦ Real.logb 2 (enclosingDyadicLen α a len / len))
      (Icc (0 : ℝ) 1) volume :=
    Integrable.mono' (integrableOn_const (C := (N : ℝ)) (hs := by simp))
      ((Real.measurable_log.div_const _).comp
        ((measurable_enclosingDyadicLen a len).div_const len)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α ↦ by
        rw [Real.norm_of_nonneg (hnn α)]
        exact (hle_k0 α).trans (by exact_mod_cast Nat.sub_le N _))
  let E : ℕ → Set ℝ :=
    fun k ↦ {α : ℝ | enclosingDyadicLen α a len = (2 : ℝ) ^ ((k : ℤ) - N)}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_eq_fun (measurable_enclosingDyadicLen a len) measurable_const
  have hpt : ∀ α, ENNReal.ofReal (Real.logb 2 (enclosingDyadicLen α a len / len)) ≤
      1 + ∑ k ∈ Finset.Icc 2 N, (E k).indicator (fun _ ↦ (k : ℝ≥0∞)) α := fun α ↦ by
    set m := enclosingDyadicGen α a len; set k₀ := N - m; have hmN := hm_le_N α
    by_cases hk2 : 2 ≤ k₀
    · have hx_mem : α ∈ E k₀ := by
        change enclosingDyadicLen α a len = (2 : ℝ) ^ ((k₀ : ℤ) - N)
        rw [enclosingDyadicLen_def, show (k₀ : ℤ) - (N : ℤ) = -((m : ℕ) : ℤ) by omega,
          zpow_neg, zpow_natCast, inv_pow]
      exact (ENNReal.ofReal_le_ofReal (hle_k0 α)).trans <| le_add_self.trans' <|
        le_trans (by rw [indicator_of_mem hx_mem, ENNReal.ofReal_natCast])
          (Finset.single_le_sum (f := fun k ↦ (E k).indicator (fun _ ↦ (k : ℝ≥0∞)) α)
            (fun _ _ ↦ zero_le) (Finset.mem_Icc.mpr ⟨hk2, by omega⟩))
    · have hk1 : ((N - m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k₀ ≤ 1)
      exact (ENNReal.ofReal_le_ofReal ((hle_k0 α).trans hk1)).trans
        (by rw [ENNReal.ofReal_one]; exact le_self_add)
  refine ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hnn)]
  calc ∫⁻ α in Icc (0 : ℝ) 1,
        ENNReal.ofReal (Real.logb 2 (enclosingDyadicLen α a len / len))
      ≤ 1 + ∑ k ∈ Finset.Icc 2 N, (k : ℝ≥0∞) * volume (Icc (0 : ℝ) 1 ∩ E k) := by
        refine (lintegral_mono hpt).trans_eq ?_
        rw [lintegral_add_left measurable_const, setLIntegral_one, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one,
          lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hE_meas k)]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_indicator (hE_meas k), Measure.restrict_restrict (hE_meas k),
          setLIntegral_const, Set.inter_comm]
    _ ≤ ENNReal.ofReal (1 + ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (4 * (2 : ℝ)⁻¹ ^ k)) := by
        rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        exact mul_le_mul_right
          (volume_enclosingDyadicLen_eq_le a hlen0 hlen1 hN_hi (Finset.mem_Icc.mp hk).2) _
    _ ≤ ENNReal.ofReal 9 := ENNReal.ofReal_le_ofReal <| by
        rw [show ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (4 * (2 : ℝ)⁻¹ ^ k) =
            4 * ∑ k ∈ Finset.Icc 2 N, (k : ℝ) * (2 : ℝ)⁻¹ ^ k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        linarith [sum_mul_two_inv_pow_le_two N]

/-- Measurability of `α ↦ dyadicHyperbolicDist α z ζ`. -/
lemma measurable_dyadicHyperbolicDist_left (z ζ : ℂ) :
    Measurable (fun α ↦ dyadicHyperbolicDist α z ζ) := by
  have hm_idx : ∀ w : ℂ, Measurable (fun α ↦ dyadicIdx α w) := fun w ↦ by
    rw [show (fun α ↦ dyadicIdx α w) = fun α ↦ ⌊(argTurn w - α - ⌊argTurn w - α⌋) *
      (2 : ℝ) ^ dyadicGen w⌋₊ from funext fun α ↦ dyadicIdx_def α w]
    exact Nat.measurable_floor.comp <| ((measurable_const.sub measurable_id).sub
      ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
        (Int.measurable_floor.comp (measurable_const.sub measurable_id)))).mul_const _
  let F : ℕ × ℕ → ℝ := fun p ↦ ((max (dyadicGen z) (dyadicGen ζ) - Finset.sup
    (Finset.filter (fun m ↦ p.1 / 2 ^ (dyadicGen z - m) = p.2 / 2 ^ (dyadicGen ζ - m))
      (Finset.Iic (min (dyadicGen z) (dyadicGen ζ)))) id : ℕ) : ℝ)
  rw [show (fun α ↦ dyadicHyperbolicDist α z ζ) =
      F ∘ fun α ↦ (dyadicIdx α z, dyadicIdx α ζ) by
    ext α; simp [F, dyadicHyperbolicDist_def, dyadicLCAGen_def]]
  exact (Measurable.of_discrete (f := F)).comp ((hm_idx z).prodMk (hm_idx ζ))

/-- `IntegrableOn` and set-integral bound for `dyadicHyperbolicDist · z ζ` over `Icc 0 1`. -/
lemma integrableOn_and_integral_dyadicHyperbolicDist_le {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun α ↦ dyadicHyperbolicDist α z ζ) (Icc (0 : ℝ) 1) volume ∧
      ∫ α in Icc (0 : ℝ) 1, dyadicHyperbolicDist α z ζ ≤
        (9 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) := by
  set a := minSpanningArcStart z ζ; set len := minSpanningArcLen z ζ
  have hlen0 : 0 < len := minSpanningArcLen_pos hz
  have hmin_pos : 0 < min (1 - ‖z‖) (1 - ‖ζ‖) :=
    lt_min (sub_pos.mpr (mem_ball_zero_iff.mp hz)) (sub_pos.mpr (mem_ball_zero_iff.mp hζ))
  have hf_int : IntegrableOn (fun α ↦ dyadicHyperbolicDist α z ζ) (Icc (0 : ℝ) 1) volume :=
    Integrable.mono' (integrableOn_const (C := ((max (dyadicGen z) (dyadicGen ζ) : ℕ) : ℝ))
      (hs := by simp)) (measurable_dyadicHyperbolicDist_left z ζ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α ↦ by
        rw [Real.norm_of_nonneg (dyadicHyperbolicDist_nonneg α z ζ), dyadicHyperbolicDist_def]
        exact_mod_cast Nat.sub_le _ _)
  obtain ⟨hlog_int, hlog_le⟩ :=
    integral_logb_enclosingDyadicLen_le a hlen0 (minSpanningArcLen_le_one z ζ)
  have hpt : ∀ α : ℝ, dyadicHyperbolicDist α z ζ ≤
      Real.logb 2 (enclosingDyadicLen α a len / len) +
        Real.logb 2 (len / min (1 - ‖z‖) (1 - ‖ζ‖)) := fun α ↦ by
    rw [dyadicHyperbolicDist_eq_logb]
    refine (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div₀ (enclosingDyadicLen_pos α a len).le
        (two_inv_pow_dyadicLCAGen_le_enclosingDyadicLen α hz hζ).2 hmin_pos
        (min_le_min (dyadicGen_radial_spec hz).2 (dyadicGen_radial_spec hζ).2))).trans_eq ?_
    rw [show enclosingDyadicLen α a len / min (1 - ‖z‖) (1 - ‖ζ‖) =
        (enclosingDyadicLen α a len / len) * (len / min (1 - ‖z‖) (1 - ‖ζ‖)) by
        field_simp [hlen0.ne'], Real.logb_mul (div_pos (enclosingDyadicLen_pos α a len) hlen0).ne'
        (div_pos hlen0 hmin_pos).ne']
  have hspan : Real.logb 2 (len / min (1 - ‖z‖) (1 - ‖ζ‖)) ≤
      (4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) := by
    rw [Real.logb, div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      (log_minSpanningArcLen_div_min_le_hyperbolicDist hz hζ)
  refine ⟨hf_int, (setIntegral_mono hf_int (hlog_int.add (integrableOn_const (hs := by simp)))
    hpt).trans ?_⟩
  rw [Pi.add_def, integral_add hlog_int (integrableOn_const (hs := by simp)), setIntegral_const,
    Measure.real_def, Real.volume_Icc, smul_eq_mul,
    show (ENNReal.ofReal ((1 : ℝ) - 0)).toReal = 1 by norm_num, one_mul]
  nlinarith [hlog_le, hspan, TauCeti.hyperbolicDist_nonneg z ζ]

/-- **Averaged dyadic hyperbolic distance bound**
. -/
theorem integral_dyadicHyperbolicDist_le {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    IntervalIntegrable (fun α ↦ dyadicHyperbolicDist α z ζ) volume 0 1 ∧
      ∫ α in (0 : ℝ)..1, dyadicHyperbolicDist α z ζ ≤
        (9 + 4 / Real.log 2) * (1 + TauCeti.hyperbolicDist z ζ) :=
  let ⟨hf_int, _⟩ := integrableOn_and_integral_dyadicHyperbolicDist_le hz hζ
  ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (hf_int.mono_set Ioc_subset_Icc_self),
    by rwa [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]⟩

end Complex
