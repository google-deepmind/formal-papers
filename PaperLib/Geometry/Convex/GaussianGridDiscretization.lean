module

public import PaperLib.Geometry.IsotropicConvex.GaussianSandwiched
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian Grid Discretization and Annealing for Log-Concave Densities

This module establishes analytical discretization, box truncation, Lipschitz regularity, and
annealing properties for Gaussian-sandwiched log-concave functions
`MeasureTheory.IsGaussianSandwichedLogConcave` on real inner product and Euclidean spaces.

## Main Results

- `MeasureTheory.IsGaussianSandwichedLogConcave.abs_log_add_norm_sq_sub_le` and
  `MeasureTheory.IsGaussianSandwichedLogConcave.abs_log_sub_le_on_ball`: global Lipschitz bound
  for $x \mapsto \ln g(x) + \lVert x \rVert^2 / 2$ and ball Lipschitz bound for $\ln g$.
- `MeasureTheory.centeredBox`, `MeasureTheory.centeredGridCoord`,
  `MeasureTheory.centeredGridPoint`, `MeasureTheory.centeredGridCell`: centered hypercube and
  uniform midpoint grid definitions with measurability, compactness, and convexity API.
- `MeasureTheory.IsGaussianSandwichedLogConcave.integral_compl_centeredBox_le` and
  `MeasureTheory.IsGaussianSandwichedLogConcave.integral_compl_centeredBox_le_eps`: tail integral
  decay outside centered boxes.
- `MeasureTheory.setIntegral_centeredBox_eq_sum_centeredGridCell`,
  `MeasureTheory.volume_centeredGridCell_real`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.abs_log_sub_centeredGridPoint_le`, and
  `MeasureTheory.IsGaussianSandwichedLogConcave.abs_gridSum_sub_integral_le`: Riemann-sum
  discretization error bounds for Gaussian-sandwiched log-concave integrals.
- `MeasureTheory.annealedLogConcave`, `MeasureTheory.IsGaussianSandwichedLogConcave.annealed`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.strongConvexOn_neg_log_annealed`,
  `MeasureTheory.annealedLogConcave_ratio_bounds`, and
  `MeasureTheory.sum_exp_neg_norm_sq_centeredGridPoint`: Gaussian annealing family, strong
  convexity of the annealed potential, pointwise ratio bounds, and product factorization of the
  discrete Gaussian normalizing sum.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Global Lipschitzness of Log-Ratio -/

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma log_add_norm_sq_sub_ge {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (x y : E) :
    -2 * Real.sqrt R * ‖y - x‖ ≤
      (Real.log (g y) + ‖y‖ ^ 2 / 2) - (Real.log (g x) + ‖x‖ ^ 2 / 2) := by
  have hR : 0 ≤ R := hg.nonneg_radius
  set d := ‖y - x‖ with hd_def
  have hd0 : 0 ≤ d := norm_nonneg _
  by_cases hd : Real.sqrt R ≤ d
  · have hx := abs_le.mp (hg.abs_log_add_norm_sq_div_two_le x)
    have hy := abs_le.mp (hg.abs_log_add_norm_sq_div_two_le y)
    have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR
    have hmul : R ≤ Real.sqrt R * d := by
      calc R = Real.sqrt R * Real.sqrt R := hsq.symm
        _ ≤ Real.sqrt R * d := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg R)
    linarith
  · push Not at hd
    by_cases hd_eq : d = 0
    · have hyx : y = x := sub_eq_zero.mp (norm_eq_zero.mp hd_eq)
      subst hyx
      simp [hd_eq]
    · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_eq)
      have hsqrt_pos : 0 < Real.sqrt R := lt_trans hd_pos hd
      set t : ℝ := 2 * Real.sqrt R / d with ht_def
      have ht_gt_one : 1 < t := by
        rw [ht_def, one_lt_div hd_pos]
        linarith
      have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt_one
      set a : ℝ := 1 - 1 / t
      set b : ℝ := 1 / t
      have ha : 0 ≤ a := by
        have : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht_gt_one.le
        linarith
      have hb : 0 ≤ b := by positivity
      have hab : a + b = 1 := by ring
      set z : E := x + t • (y - x)
      have hy_eq : a • x + b • z = y := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        calc a • x + b • z
            = (1 - 1 / t) • x + (1 / t) • (x + t • (y - x)) := rfl
          _ = (1 - 1 / t) • x + (1 / t) • x + ((1 / t) * t) • (y - x) := by
              rw [smul_add, smul_smul, add_assoc]
          _ = (1 - 1 / t + 1 / t) • x + (1 : ℝ) • (y - x) := by
              rw [← add_smul, one_div_mul_cancel ht_ne]
          _ = y := by
              have h1 : 1 - 1 / t + 1 / t = (1 : ℝ) := by ring
              rw [h1, one_smul, one_smul, add_sub_cancel]
      have hconc := hg.concaveOn_log.2 (Set.mem_univ x) (Set.mem_univ z) ha hb hab
      rw [hy_eq] at hconc
      have hconc' : b * (Real.log (g z) - Real.log (g x)) ≤
          Real.log (g y) - Real.log (g x) := by
        have : a * Real.log (g x) + b * Real.log (g z) ≤ Real.log (g y) := hconc
        dsimp only [a] at this
        linarith
      have hz_env := (abs_le.mp (hg.abs_log_add_norm_sq_div_two_le z)).1
      have hx_env := (abs_le.mp (hg.abs_log_add_norm_sq_div_two_le x)).2
      have hnorm_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y - x⟫ + t ^ 2 * d ^ 2 := by
        have h1 := @norm_add_sq_real E _ _ x (t • (y - x))
        rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at h1
        change ‖x + t • (y - x)‖ ^ 2 = _
        nlinarith [h1, hd_def]
      have hnorm_y : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + d ^ 2 := by
        have h1 := @norm_add_sq_real E _ _ x (y - x)
        rw [add_sub_cancel] at h1
        nlinarith [h1, hd_def]
      have hdiff_zx : -2 * R - t * ⟪x, y - x⟫ - t ^ 2 * d ^ 2 / 2 ≤
          Real.log (g z) - Real.log (g x) := by
        linarith [hz_env, hx_env, hnorm_z]
      have hmul_b : b * (-2 * R - t * ⟪x, y - x⟫ - t ^ 2 * d ^ 2 / 2) ≤
          Real.log (g y) - Real.log (g x) :=
        le_trans (mul_le_mul_of_nonneg_left hdiff_zx hb) hconc'
      have hb_simp :
          b * (-2 * R - t * ⟪x, y - x⟫ - t ^ 2 * d ^ 2 / 2) =
            -2 * Real.sqrt R * d - ⟪x, y - x⟫ := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR
        dsimp only [b]
        rw [ht_def]
        field_simp [ht_ne, hd_ne, hsqrt_pos.ne']
        nlinarith [hsq]
      have hyx_norm : (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 = ⟪x, y - x⟫ + d ^ 2 / 2 := by
        linarith [hnorm_y]
      nlinarith [hmul_b, hb_simp, hyx_norm, sq_nonneg d]

/-- Global Lipschitz bound for the log-ratio $x \mapsto \ln g(x) + \lVert x \rVert^2 / 2$ of a
Gaussian-sandwiched log-concave function with envelope radius $R$. -/
theorem IsGaussianSandwichedLogConcave.abs_log_add_norm_sq_sub_le
    {R : ℝ} {g : E → ℝ} (hg : IsGaussianSandwichedLogConcave R g) (x y : E) :
    |(Real.log (g x) + ‖x‖ ^ 2 / 2) - (Real.log (g y) + ‖y‖ ^ 2 / 2)| ≤
      2 * Real.sqrt R * ‖x - y‖ := by
  rw [abs_le]
  constructor
  · have h := log_add_norm_sq_sub_ge hg y x
    linarith
  · have h := log_add_norm_sq_sub_ge hg x y
    rw [norm_sub_rev] at h
    linarith

/-- Local Lipschitz bound for $\ln g$ on the closed ball of radius $L$ for a Gaussian-sandwiched
log-concave function with envelope radius $R$. -/
theorem IsGaussianSandwichedLogConcave.abs_log_sub_le_on_ball
    {R L : ℝ} (hL : 0 ≤ L) {g : E → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    {x y : E} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) :
    |Real.log (g x) - Real.log (g y)| ≤ (L + 2 * Real.sqrt R) * ‖x - y‖ := by
  have h1 := hg.abs_log_add_norm_sq_sub_le x y
  have hsplit : Real.log (g x) - Real.log (g y) =
      ((Real.log (g x) + ‖x‖ ^ 2 / 2) - (Real.log (g y) + ‖y‖ ^ 2 / 2)) -
        (‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2) := by ring
  have hquad : |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| ≤ L * ‖x - y‖ := by
    have hfac : ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2 = ((‖x‖ + ‖y‖) / 2) * (‖x‖ - ‖y‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have hsum : (‖x‖ + ‖y‖) / 2 ≤ L := by linarith
    have hrev : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    calc ((‖x‖ + ‖y‖) / 2) * |‖x‖ - ‖y‖|
        ≤ L * |‖x‖ - ‖y‖| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left hrev hL
  calc |Real.log (g x) - Real.log (g y)|
      = |((Real.log (g x) + ‖x‖ ^ 2 / 2) - (Real.log (g y) + ‖y‖ ^ 2 / 2)) -
          (‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2)| := by rw [hsplit]
    _ ≤ |(Real.log (g x) + ‖x‖ ^ 2 / 2) - (Real.log (g y) + ‖y‖ ^ 2 / 2)| +
          |‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 / 2| := abs_sub _ _
    _ ≤ 2 * Real.sqrt R * ‖x - y‖ + L * ‖x - y‖ := add_le_add h1 hquad
    _ = (L + 2 * Real.sqrt R) * ‖x - y‖ := by ring

end Lipschitz

/-! ### 2. Centered Box and Grid Definitions -/

section BoxAndGrid

/-- The centered closed hypercube $[-L, L]^m$ in $\mathbb{R}^m$. -/
def centeredBox (m : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L}

/-- Definitional unfolding of `MeasureTheory.centeredBox`. -/
theorem centeredBox_def (m : ℕ) (L : ℝ) :
    centeredBox m L = {x | ∀ i : Fin m, x i ∈ Set.Icc (-L) L} := by
  rfl

/-- Membership criterion for `MeasureTheory.centeredBox`. -/
@[simp]
theorem mem_centeredBox_iff {m : ℕ} {L : ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ centeredBox m L ↔ ∀ i : Fin m, x i ∈ Set.Icc (-L) L := by
  rfl

/-- The centered hypercube `MeasureTheory.centeredBox` is Borel measurable. -/
theorem measurableSet_centeredBox (m : ℕ) (L : ℝ) : MeasurableSet (centeredBox m L) := by
  have heq : centeredBox m L =
      ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) ⁻¹' Set.Icc (-L) L := by
    ext x
    simp [centeredBox_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

/-- The centered hypercube `MeasureTheory.centeredBox` is compact. -/
theorem isCompact_centeredBox (m : ℕ) (L : ℝ) : IsCompact (centeredBox m L) := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₜ (Fin m → ℝ) :=
    (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  have hpre : centeredBox m L = e ⁻¹' (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-L) L) := by
    ext x
    simp only [mem_centeredBox_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rfl
  rw [hpre]
  exact e.isClosedEmbedding.isCompact_preimage (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The centered hypercube `MeasureTheory.centeredBox` is convex. -/
theorem convex_centeredBox (m : ℕ) (L : ℝ) : Convex ℝ (centeredBox m L) := by
  intro x hx y hy a b ha hb hab
  rw [mem_centeredBox_iff] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (convex_Icc (-L) L) hxi hyi ha hb hab

/-- Midpoint coordinate of the $a$-th subinterval in a uniform $N$-bin partition of $[-L, L]$. -/
def centeredGridCoord (L : ℝ) (N : ℕ) (a : Fin N) : ℝ :=
  -L + ((a : ℝ) + 1 / 2) * (2 * L / (N : ℝ))

/-- Definitional unfolding of `MeasureTheory.centeredGridCoord`. -/
theorem centeredGridCoord_def (L : ℝ) (N : ℕ) (a : Fin N) :
    centeredGridCoord L N a = -L + ((a : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) := by
  rfl

/-- Midpoint of the $k$-th cell in the uniform $N^m$ grid on $[-L, L]^m$. -/
def centeredGridPoint (m : ℕ) (L : ℝ) (N : ℕ) (k : Fin m → Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ centeredGridCoord L N (k i)

/-- Definitional unfolding of `MeasureTheory.centeredGridPoint`. -/
theorem centeredGridPoint_def (m : ℕ) (L : ℝ) (N : ℕ) (k : Fin m → Fin N) :
    centeredGridPoint m L N k = WithLp.toLp 2 fun i ↦ centeredGridCoord L N (k i) := by
  rfl

/-- Coordinate evaluation of `MeasureTheory.centeredGridPoint`. -/
@[simp]
theorem centeredGridPoint_apply (m : ℕ) (L : ℝ) (N : ℕ) (k : Fin m → Fin N) (i : Fin m) :
    centeredGridPoint m L N k i = centeredGridCoord L N (k i) := by
  rfl

/-- Every grid midpoint lies inside the centered box $[-L, L]^m$ when $L \ge 0$ and $N > 0$. -/
theorem centeredGridPoint_mem_centeredBox {m N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L)
    (k : Fin m → Fin N) : centeredGridPoint m L N k ∈ centeredBox m L := by
  rw [mem_centeredBox_iff]
  intro i
  rw [centeredGridPoint_apply, centeredGridCoord_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : 0 ≤ 2 * L / (N : ℝ) := by positivity
  have hki_nonneg : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
  have hki_le : (k i : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (k i).isLt
  constructor
  · nlinarith
  · have hmul : ((k i : ℝ) + 1 / 2) * (2 * L / (N : ℝ)) ≤ (N : ℝ) * (2 * L / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hstep
    have hcancel : (N : ℝ) * (2 * L / (N : ℝ)) = 2 * L := mul_div_cancel₀ _ hN_pos.ne'
    linarith

/-- Closed grid cell indexed by $k : \mathrm{Fin}\, m \to \mathrm{Fin}\, N$ inside $[-L, L]^m$. -/
def centeredGridCell (m : ℕ) (L : ℝ) (N : ℕ) (k : Fin m → Fin N) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i ∈ Set.Icc (-L + (k i : ℝ) * (2 * L / (N : ℝ)))
    (-L + ((k i : ℝ) + 1) * (2 * L / (N : ℝ)))}

/-- Definitional unfolding of `MeasureTheory.centeredGridCell`. -/
theorem centeredGridCell_def (m : ℕ) (L : ℝ) (N : ℕ) (k : Fin m → Fin N) :
    centeredGridCell m L N k =
      {x | ∀ i : Fin m, x i ∈ Set.Icc (-L + (k i : ℝ) * (2 * L / (N : ℝ)))
        (-L + ((k i : ℝ) + 1) * (2 * L / (N : ℝ)))} := by
  rfl

/-- Every grid cell `MeasureTheory.centeredGridCell` is Borel measurable. -/
theorem measurableSet_centeredGridCell (m : ℕ) (L : ℝ) (N : ℕ) (k : Fin m → Fin N) :
    MeasurableSet (centeredGridCell m L N k) := by
  have heq : centeredGridCell m L N k = ⋂ i : Fin m,
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) ⁻¹'
        Set.Icc (-L + (k i : ℝ) * (2 * L / (N : ℝ)))
          (-L + ((k i : ℝ) + 1) * (2 * L / (N : ℝ))) := by
    ext x
    simp [centeredGridCell_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

end BoxAndGrid

/-! ### 3. Gaussian Tail and Box Truncation Bounds -/

section TailBounds

private lemma integral_exp_neg_sq_div_two :
    ∫ u : ℝ, Real.exp (-u ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  have heq : (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) = fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u
    congr 1
    ring
  rw [heq, h]
  congr 1
  ring

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) volume := by
  have heq : (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) = fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
    ext u
    congr 1
    ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num)

private lemma integral_Ioi_exp_neg_sq_div_two_le {L : ℝ} (hL : 1 ≤ L) :
    ∫ u in Set.Ioi L, Real.exp (-u ^ 2 / 2) ≤ Real.exp (-L ^ 2 / 2) := by
  have hderiv : ∀ u ∈ Set.Ici L,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (u * Real.exp (-u ^ 2 / 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
      have hp := (hasDerivAt_pow 2 u).neg.div_const (2 : ℝ)
      convert hp using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2))
        (-(Real.exp (-u ^ 2 / 2) * (-u))) u :=
      h1.exp.neg
    convert h2 using 1
    ring
  have htend : Filter.Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have h2 : Filter.Tendsto (fun t : ℝ ↦ t ^ 2 / 2) Filter.atTop Filter.atTop :=
        h1.atTop_div_const (by norm_num)
      simpa only [Function.comp_def, neg_div] using Filter.tendsto_neg_atTop_atBot.comp h2
    have h3 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hsq
    simpa only [neg_zero] using h3.neg
  have hnonneg : ∀ u ∈ Set.Ioi L, 0 ≤ u * Real.exp (-u ^ 2 / 2) := by
    intro u hu
    have hu_pos : 0 ≤ u := le_trans (by linarith) (le_of_lt hu)
    positivity
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-u ^ 2 / 2)) (Set.Ioi L) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have heval : ∫ u in Set.Ioi L, u * Real.exp (-u ^ 2 / 2) = Real.exp (-L ^ 2 / 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
    ring
  calc ∫ u in Set.Ioi L, Real.exp (-u ^ 2 / 2)
      ≤ ∫ u in Set.Ioi L, u * Real.exp (-u ^ 2 / 2) := by
        refine setIntegral_mono_on integrable_exp_neg_sq_div_two.integrableOn hint_rhs
          measurableSet_Ioi fun u hu ↦ ?_
        have hu1 : 1 ≤ u := le_trans hL (le_of_lt hu)
        nlinarith [Real.exp_pos (-u ^ 2 / 2)]
    _ = Real.exp (-L ^ 2 / 2) := heval

private lemma integral_abs_gt_exp_neg_sq_div_two_le {L : ℝ} (hL : 1 ≤ L) :
    ∫ u in {u : ℝ | L < |u|}, Real.exp (-u ^ 2 / 2) ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-L ^ 2 / 2) := by
  have hset : {u : ℝ | L < |u|} = Set.Iio (-L) ∪ Set.Ioi L := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-L)) (Set.Ioi L) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_Iio, Set.mem_Ioi] at hu1 hu2
    linarith
  rw [hset, setIntegral_union hdisj measurableSet_Ioi
    integrable_exp_neg_sq_div_two.integrableOn integrable_exp_neg_sq_div_two.integrableOn]
  have hsymm : ∫ u in Set.Iio (-L), Real.exp (-u ^ 2 / 2) =
      ∫ u in Set.Ioi L, Real.exp (-u ^ 2 / 2) := by
    have hpre : Set.Iio (-L) = (fun u : ℝ ↦ -u) ⁻¹' Set.Ioi L := by
      ext u
      simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hpre]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (Set.Ioi L)
    simpa only [neg_sq] using h1
  rw [hsymm]
  have htail := integral_Ioi_exp_neg_sq_div_two_le hL
  have htwo : 2 ≤ Real.sqrt (2 * Real.pi) := by
    have hpi : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt hpi
  nlinarith [Real.exp_pos (-L ^ 2 / 2)]

private lemma integral_coord_tail_stdGaussian {m : ℕ} {L : ℝ} (hL : 1 ≤ L) (i : Fin m) :
    ∫ x in {x : EuclideanSpace ℝ (Fin m) | L < |x i|}, Real.exp (-‖x‖ ^ 2 / 2) ≤
      (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2) := by
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp : MeasurePreserving e.symm volume (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  have hpre : {x : EuclideanSpace ℝ (Fin m) | L < |x i|} =
      e.symm ⁻¹' {y : Fin m → ℝ | L < |y i|} := by
    ext x
    simp [e]
  have hmeas_y : MeasurableSet {y : Fin m → ℝ | L < |y i|} :=
    measurableSet_Ioi.preimage ((continuous_abs.comp (continuous_apply i)).measurable)
  rw [hpre]
  have htrans : ∫ x in e.symm ⁻¹' {y : Fin m → ℝ | L < |y i|}, Real.exp (-‖x‖ ^ 2 / 2) =
      ∫ y in {y : Fin m → ℝ | L < |y i|},
        Real.exp (-‖e y‖ ^ 2 / 2) ∂(Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) := by
    have h1 := hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun y : Fin m → ℝ ↦ Real.exp (-‖e y‖ ^ 2 / 2)) {y : Fin m → ℝ | L < |y i|}
    simpa only [MeasurableEquiv.apply_symm_apply] using h1
  rw [htrans, ← integral_indicator hmeas_y]
  let φ : Fin m → ℝ → ℝ := fun j u ↦
    if j = i then Set.indicator {t : ℝ | L < |t|} (fun t ↦ Real.exp (-t ^ 2 / 2)) u
    else Real.exp (-u ^ 2 / 2)
  have hpoint : ∀ y : Fin m → ℝ,
      Set.indicator {y : Fin m → ℝ | L < |y i|} (fun y ↦ Real.exp (-‖e y‖ ^ 2 / 2)) y =
        ∏ j : Fin m, φ j (y j) := by
    intro y
    have hnorm : ‖e y‖ ^ 2 = ∑ j : Fin m, (y j) ^ 2 := by
      simp [e, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hexp : Real.exp (-‖e y‖ ^ 2 / 2) = ∏ j : Fin m, Real.exp (-(y j) ^ 2 / 2) := by
      rw [hnorm, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
    by_cases hy : L < |y i|
    · rw [Set.indicator_of_mem hy, hexp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [φ]
      split_ifs with hji
      · subst hji
        rw [Set.indicator_of_mem hy]
      · rfl
    · have hy' : y ∉ {y : Fin m → ℝ | L < |y i|} := hy
      have hyi' : y i ∉ {t : ℝ | L < |t|} := hy
      rw [Set.indicator_of_notMem hy']
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [φ, Set.indicator_of_notMem hyi']
  simp_rw [hpoint]
  rw [integral_fintype_prod_eq_prod]
  have hfactor : ∀ j : Fin m,
      ∫ u : ℝ, φ j u ≤
        if j = i then Real.sqrt (2 * Real.pi) * Real.exp (-L ^ 2 / 2)
        else Real.sqrt (2 * Real.pi) := by
    intro j
    dsimp only [φ]
    split_ifs with hji
    · have hmeas1 : MeasurableSet {t : ℝ | L < |t|} :=
        measurableSet_Ioi.preimage continuous_abs.measurable
      rw [integral_indicator hmeas1]
      exact integral_abs_gt_exp_neg_sq_div_two_le hL
    · rw [integral_exp_neg_sq_div_two]
  have hnonneg : ∀ j : Fin m, 0 ≤ ∫ u : ℝ, φ j u := by
    intro j
    refine integral_nonneg fun u ↦ ?_
    dsimp only [φ]
    split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) u
    · exact (Real.exp_pos _).le
  have hprod_le : ∏ j : Fin m, ∫ u : ℝ, φ j u ≤
      ∏ j : Fin m, (if j = i then Real.sqrt (2 * Real.pi) * Real.exp (-L ^ 2 / 2)
        else Real.sqrt (2 * Real.pi)) :=
    Finset.prod_le_prod₀ (fun j _ ↦ hnonneg j) (fun j _ ↦ hfactor j)
  have hprod_eq :
      ∏ j : Fin m, (if j = i then Real.sqrt (2 * Real.pi) * Real.exp (-L ^ 2 / 2)
        else Real.sqrt (2 * Real.pi)) =
        (Real.sqrt (2 * Real.pi)) ^ m * Real.exp (-L ^ 2 / 2) := by
    have hsplit : ∀ j : Fin m,
        (if j = i then Real.sqrt (2 * Real.pi) * Real.exp (-L ^ 2 / 2)
          else Real.sqrt (2 * Real.pi)) =
          Real.sqrt (2 * Real.pi) * (if j = i then Real.exp (-L ^ 2 / 2) else 1) := by
      intro j
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite_eq']
    simp
  have hpow : (Real.sqrt (2 * Real.pi)) ^ m = (2 * Real.pi) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  calc ∏ j : Fin m, ∫ u : ℝ, φ j u
      ≤ ∏ j : Fin m, (if j = i then Real.sqrt (2 * Real.pi) * Real.exp (-L ^ 2 / 2)
          else Real.sqrt (2 * Real.pi)) := hprod_le
    _ = (Real.sqrt (2 * Real.pi)) ^ m * Real.exp (-L ^ 2 / 2) := hprod_eq
    _ = (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2) := by rw [hpow]

/-- Tail integral decay outside `MeasureTheory.centeredBox m L` for a Gaussian-sandwiched
log-concave density when $L \ge 1$. -/
theorem IsGaussianSandwichedLogConcave.integral_compl_centeredBox_le
    {m : ℕ} {R L : ℝ} (hL : 1 ≤ L) {g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) :
    ∫ x in (centeredBox m L)ᶜ, g x ≤
      (m : ℝ) * (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (R - L ^ 2 / 2) := by
  have hgauss_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖x‖ ^ 2 / 2)) volume :=
    (isGaussianSandwichedLogConcave_zero_stdGaussian (E := EuclideanSpace ℝ (Fin m))).integrable
  have hcompl_eq : (centeredBox m L)ᶜ =
      ⋃ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | L < |x i|} := by
    ext x
    simp only [Set.mem_compl_iff, mem_centeredBox_iff, Set.mem_Icc, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_forall, not_and_or, not_le, lt_abs]
    refine exists_congr fun i ↦ ?_
    constructor
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
  have hdom : ∫ x in (centeredBox m L)ᶜ, g x ≤
      Real.exp R * ∫ x in (centeredBox m L)ᶜ, Real.exp (-‖x‖ ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hg.integrable.integrableOn
      (hgauss_int.const_mul (Real.exp R)).integrableOn
      (measurableSet_centeredBox m L).compl fun x _ ↦ ?_
    have hle := hg.le_exp x
    have hsplit : Real.exp (R - ‖x‖ ^ 2 / 2) = Real.exp R * Real.exp (-‖x‖ ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hunion : ∫ x in (centeredBox m L)ᶜ, Real.exp (-‖x‖ ^ 2 / 2) ≤
      ∑ i : Fin m, ∫ x in {x : EuclideanSpace ℝ (Fin m) | L < |x i|},
        Real.exp (-‖x‖ ^ 2 / 2) := by
    have hmeas_i : ∀ i : Fin m, MeasurableSet {x : EuclideanSpace ℝ (Fin m) | L < |x i|} :=
      fun i ↦ measurableSet_Ioi.preimage
        (continuous_abs.comp (PiLp.continuous_apply 2 _ i)).measurable
    let ind : Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun i ↦
      Set.indicator {x : EuclideanSpace ℝ (Fin m) | L < |x i|} (fun y ↦ Real.exp (-‖y‖ ^ 2 / 2))
    rw [← integral_indicator (measurableSet_centeredBox m L).compl]
    have hsum_int :
        ∑ i : Fin m, ∫ x in {x : EuclideanSpace ℝ (Fin m) | L < |x i|},
            Real.exp (-‖x‖ ^ 2 / 2) =
          ∫ x, ∑ i : Fin m, ind i x := by
      rw [integral_finsetSum _ fun i _ ↦ hgauss_int.indicator (hmeas_i i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (integral_indicator (hmeas_i i)).symm
    rw [hsum_int]
    refine integral_mono (hgauss_int.indicator (measurableSet_centeredBox m L).compl)
      (integrable_finsetSum _ fun i _ ↦ hgauss_int.indicator (hmeas_i i)) fun x ↦ ?_
    by_cases hx : x ∈ (centeredBox m L)ᶜ
    · rw [Set.indicator_of_mem hx]
      rw [hcompl_eq, Set.mem_iUnion] at hx
      rcases hx with ⟨i₀, hi₀⟩
      calc Real.exp (-‖x‖ ^ 2 / 2)
          = ind i₀ x := by
            simp only [ind]
            rw [Set.indicator_of_mem hi₀]
        _ ≤ ∑ i : Fin m, ind i x :=
            Finset.single_le_sum (f := fun i ↦ ind i x)
              (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x)
              (Finset.mem_univ i₀)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x
  have hsum_bound : ∑ i : Fin m, ∫ x in {x : EuclideanSpace ℝ (Fin m) | L < |x i|},
      Real.exp (-‖x‖ ^ 2 / 2) ≤
      (m : ℝ) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2)) := by
    calc ∑ i : Fin m, ∫ x in {x : EuclideanSpace ℝ (Fin m) | L < |x i|},
            Real.exp (-‖x‖ ^ 2 / 2)
        ≤ ∑ _i : Fin m, ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2)) :=
          Finset.sum_le_sum fun i _ ↦ integral_coord_tail_stdGaussian hL i
      _ = (m : ℝ) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2)) := by
          simp
  have hcomb : Real.exp R * ((m : ℝ) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2))) =
      (m : ℝ) * (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (R - L ^ 2 / 2) := by
    have hexp : Real.exp R * Real.exp (-L ^ 2 / 2) = Real.exp (R - L ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp R * ((m : ℝ) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2)))
        = (m : ℝ) * (2 * Real.pi) ^ ((m : ℝ) / 2) * (Real.exp R * Real.exp (-L ^ 2 / 2)) := by
          ring
      _ = (m : ℝ) * (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (R - L ^ 2 / 2) := by rw [hexp]
  calc ∫ x in (centeredBox m L)ᶜ, g x
      ≤ Real.exp R * ∫ x in (centeredBox m L)ᶜ, Real.exp (-‖x‖ ^ 2 / 2) := hdom
    _ ≤ Real.exp R * ((m : ℝ) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-L ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left (le_trans hunion hsum_bound) (Real.exp_pos R).le
    _ = (m : ℝ) * (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (R - L ^ 2 / 2) := hcomb

/-- Relative box truncation error bound $\int_{[-L, L]^m{}^c} g \le (\varepsilon / 10) \int g$
at box half-width $L = 4 (m + R + \varepsilon^{-1} + 1)$. -/
theorem IsGaussianSandwichedLogConcave.integral_compl_centeredBox_le_eps
    {m : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g) :
    let L := 4 * ((m : ℝ) + R + ε⁻¹ + 1)
    ∫ x in (centeredBox m L)ᶜ, g x ≤ (ε / 10) * ∫ x, g x := by
  intro L
  set S : ℝ := (m : ℝ) + R + ε⁻¹ + 1 with hS_def
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hS_ge : 2 ≤ S := by linarith
  have hL_ge : 1 ≤ L := by change 1 ≤ 4 * S; linarith
  have htail := hg.integral_compl_centeredBox_le hL_ge
  have hge := hg.integral_ge
  rw [finrank_euclideanSpace_fin] at hge
  set u : ℝ := L ^ 2 / 2 - 2 * R with hu_def
  have hu_ge : 7 * S ^ 2 ≤ u := by
    have hL_eq : L = 4 * S := rfl
    rw [hu_def, hL_eq]
    nlinarith
  have hexp_half : 1 + u / 2 ≤ Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  have hexp_u : 10 * (m : ℝ) * ε⁻¹ ≤ Real.exp u := by
    have hsq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hlow : (1 + u / 2) ^ 2 ≤ Real.exp u := by
      rw [hsq, sq]
      exact mul_self_le_mul_self (by nlinarith) hexp_half
    have hS2 : 4 ≤ S ^ 2 := by nlinarith
    have h1 : 7 * S ^ 2 / 2 ≤ 1 + u / 2 := by linarith
    have h2 : (7 * S ^ 2 / 2) ^ 2 ≤ (1 + u / 2) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hpoly : 10 * S ^ 2 ≤ (1 + u / 2) ^ 2 := by
      have h3 : 10 * S ^ 2 ≤ (7 * S ^ 2 / 2) ^ 2 := by nlinarith
      linarith
    have hm_le : (m : ℝ) ≤ S := by linarith
    have hinv_le : ε⁻¹ ≤ S := by linarith
    have hm_inv : (m : ℝ) * ε⁻¹ ≤ S ^ 2 := by
      rw [sq]
      exact mul_le_mul hm_le hinv_le (by positivity) (by linarith)
    nlinarith
  have hscalar : (m : ℝ) * Real.exp (R - L ^ 2 / 2) ≤ (ε / 10) * Real.exp (-R) := by
    have hpos1 : 0 < Real.exp u := Real.exp_pos u
    have hmul : (m : ℝ) * Real.exp (R - L ^ 2 / 2) * Real.exp u = (m : ℝ) * Real.exp (-R) := by
      rw [mul_assoc, ← Real.exp_add, hu_def]
      congr 2
      ring
    have h1 : (m : ℝ) * Real.exp (-R) ≤ (ε / 10) * Real.exp (-R) * Real.exp u := by
      have h2 : 10 * (m : ℝ) ≤ ε * Real.exp u := by
        have h3 := mul_le_mul_of_nonneg_left hexp_u hε.le
        have hcancel : ε * (10 * (m : ℝ) * ε⁻¹) = 10 * (m : ℝ) := by
          field_simp [hε.ne']
        linarith
      nlinarith [Real.exp_pos (-R)]
    have h3 : (m : ℝ) * Real.exp (R - L ^ 2 / 2) * Real.exp u ≤
        (ε / 10) * Real.exp (-R) * Real.exp u := by
      linarith
    exact le_of_mul_le_mul_right h3 hpos1
  have hpi_nonneg : 0 ≤ (2 * Real.pi) ^ ((m : ℝ) / 2) := by positivity
  calc ∫ x in (centeredBox m L)ᶜ, g x
      ≤ (m : ℝ) * (2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (R - L ^ 2 / 2) := htail
    _ = (2 * Real.pi) ^ ((m : ℝ) / 2) * ((m : ℝ) * Real.exp (R - L ^ 2 / 2)) := by ring
    _ ≤ (2 * Real.pi) ^ ((m : ℝ) / 2) * ((ε / 10) * Real.exp (-R)) :=
        mul_le_mul_of_nonneg_left hscalar hpi_nonneg
    _ = (ε / 10) * ((2 * Real.pi) ^ ((m : ℝ) / 2) * Real.exp (-R)) := by ring
    _ ≤ (ε / 10) * ∫ x, g x := mul_le_mul_of_nonneg_left hge (by positivity)

end TailBounds

/-! ### 4. Grid Cell Volume and Riemann Sum Discretization -/

section Discretization

private lemma volume_coord_eq_zero {m : ℕ} (i : Fin m) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin m) | x i = c} = 0 := by
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp : MeasurePreserving e.symm volume (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  let s : Fin m → Set ℝ := fun j ↦ if j = i then {c} else Set.univ
  have hpre : {x : EuclideanSpace ℝ (Fin m) | x i = c} = e.symm ⁻¹' Set.univ.pi s := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, s]
    constructor
    · intro hx j
      split_ifs with hji
      · subst hji
        simpa [e] using hx
      · trivial
    · intro h
      have hi := h i
      simpa [e] using hi
  rw [hpre, hmp.measure_preimage_emb e.symm.measurableEmbedding, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [s]

private lemma ae_eq_set_Ico_Icc_box {m : ℕ} (a b : Fin m → ℝ) :
    ({x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Ico (a i) (b i)} :
      Set (EuclideanSpace ℝ (Fin m))) =ᵐ[volume]
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
  have hsub : {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Ico (a i) (b i)} ⊆
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (a i) (b i)} := by
    intro x hx i
    exact ⟨(hx i).1, (hx i).2.le⟩
  have hdiff : {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (a i) (b i)} \
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Ico (a i) (b i)} ⊆
      ⋃ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | x i = b i} := by
    intro x ⟨hcc, hco⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, not_forall, not_and_or, not_lt, not_le] at hco
    rcases hco with ⟨i, hi | hi⟩
    · exact absurd (hcc i).1 (not_le.mpr hi)
    · exact Set.mem_iUnion.mpr ⟨i, le_antisymm (hcc i).2 hi⟩
  have hnull : volume ({x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Icc (a i) (b i)} \
      {x : EuclideanSpace ℝ (Fin m) | ∀ i, x i ∈ Set.Ico (a i) (b i)}) = 0 := by
    refine measure_mono_null hdiff ?_
    exact measure_iUnion_null fun i ↦ volume_coord_eq_zero i (b i)
  exact measure_symmDiff_eq_zero_iff.mp <| by
    rw [symmDiff_def, Set.sdiff_eq_empty.mpr hsub, Set.empty_union]
    exact hnull

/-- Decomposition of the integral over `MeasureTheory.centeredBox` into the sum of integrals over
the uniform grid cells `MeasureTheory.centeredGridCell`. -/
theorem setIntegral_centeredBox_eq_sum_centeredGridCell
    {m N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : IntegrableOn f (centeredBox m L) volume) :
    ∫ x in centeredBox m L, f x =
      ∑ k : Fin m → Fin N, ∫ x in centeredGridCell m L N k, f x := by
  set h : ℝ := 2 * L / (N : ℝ) with hh_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := by positivity
  let openBox : Set (EuclideanSpace ℝ (Fin m)) :=
    {x | ∀ i : Fin m, x i ∈ Set.Ico (-L) L}
  let openCell : (Fin m → Fin N) → Set (EuclideanSpace ℝ (Fin m)) := fun k ↦
    {x | ∀ i : Fin m, x i ∈ Set.Ico (-L + (k i : ℝ) * h) (-L + ((k i : ℝ) + 1) * h)}
  have hbox_ae : openBox =ᵐ[volume] centeredBox m L :=
    ae_eq_set_Ico_Icc_box (fun _ ↦ -L) (fun _ ↦ L)
  have hcell_ae : ∀ k, openCell k =ᵐ[volume] centeredGridCell m L N k := fun k ↦
    ae_eq_set_Ico_Icc_box (fun i ↦ -L + (k i : ℝ) * h) (fun i ↦ -L + ((k i : ℝ) + 1) * h)
  have hmeas_cell : ∀ k, MeasurableSet (openCell k) := by
    intro k
    have heq : openCell k = ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) ⁻¹'
        Set.Ico (-L + (k i : ℝ) * h) (-L + ((k i : ℝ) + 1) * h) := by
      ext x
      simp [openCell]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
      (PiLp.continuous_apply 2 _ i).measurable
  have hunion : openBox = ⋃ k ∈ (Finset.univ : Finset (Fin m → Fin N)), openCell k := by
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, openBox, openCell,
      Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · intro hx
      have hcoord : ∀ i : Fin m, ∃ a : Fin N,
          -L + (a : ℝ) * h ≤ x i ∧ x i < -L + ((a : ℝ) + 1) * h := by
        intro i
        have hxi := hx i
        set q : ℝ := (x i + L) / h
        have hq0 : 0 ≤ q := div_nonneg (by linarith) hh_pos.le
        have hqN : q < (N : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          have hNh : (N : ℝ) * h = 2 * L := mul_div_cancel₀ _ hN_pos.ne'
          linarith
        have hfl_lt : Nat.floor q < N := by
          exact_mod_cast (Nat.floor_le hq0).trans_lt hqN
        refine ⟨⟨Nat.floor q, hfl_lt⟩, ?_, ?_⟩
        · have hle : ((Nat.floor q : ℕ) : ℝ) ≤ q := Nat.floor_le hq0
          have hmul := mul_le_mul_of_nonneg_right hle hh_pos.le
          rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
          linarith
        · have hlt : q < ((Nat.floor q : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one q
          have hmul := mul_lt_mul_of_pos_right hlt hh_pos
          rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
          linarith
      choose k hk using hcoord
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩ i
      have hki := hk i
      have hki_nonneg : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
      have hki_le : (k i : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (k i).isLt
      have hNh : (N : ℝ) * h = 2 * L := mul_div_cancel₀ _ hN_pos.ne'
      constructor
      · nlinarith
      · have hmul : ((k i : ℝ) + 1) * h ≤ (N : ℝ) * h :=
          mul_le_mul_of_nonneg_right hki_le hh_pos.le
        linarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m → Fin N))) openCell := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hex : ∃ i : Fin m, k₁ i ≠ k₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have h1 := hx1 i
    have h2 := hx2 i
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
    · have hle : ((k₁ i : ℕ) : ℝ) + 1 ≤ ((k₂ i : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul : (((k₁ i : ℕ) : ℝ) + 1) * h ≤ ((k₂ i : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [h1.2, h2.1]
    · have hle : ((k₂ i : ℕ) : ℝ) + 1 ≤ ((k₁ i : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul : (((k₂ i : ℕ) : ℝ) + 1) * h ≤ ((k₁ i : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right hle hh_pos.le
      linarith [h2.2, h1.1]
  have hf_open : IntegrableOn f openBox volume := hf.congr_set_ae hbox_ae
  have hf_cell : ∀ k ∈ (Finset.univ : Finset (Fin m →
    Fin N)), IntegrableOn f (openCell k) volume := by
    intro k _
    refine hf_open.mono_set ?_
    rw [hunion]
    exact Set.subset_biUnion_of_mem (Finset.mem_univ k)
  rw [← setIntegral_congr_set hbox_ae, hunion,
    integral_biUnion_finset _ (fun k _ ↦ hmeas_cell k) hdisj hf_cell]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact setIntegral_congr_set (hcell_ae k)

/-- The real Lebesgue volume of each uniform grid cell `MeasureTheory.centeredGridCell` is
$(2L/N)^m$. -/
theorem volume_centeredGridCell_real
    {m N : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 < L) (k : Fin m → Fin N) :
    volume.real (centeredGridCell m L N k) = (2 * L / (N : ℝ)) ^ m := by
  let e := MeasurableEquiv.toLp 2 (Fin m → ℝ)
  have hmp : MeasurePreserving e.symm volume (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)
  set h : ℝ := 2 * L / (N : ℝ)
  have hh_nonneg : 0 ≤ h := by positivity
  let s : Fin m → Set ℝ := fun i ↦ Set.Icc (-L + (k i : ℝ) * h) (-L + ((k i : ℝ) + 1) * h)
  have hpre : centeredGridCell m L N k = e.symm ⁻¹' Set.univ.pi s := by
    ext x
    simp only [centeredGridCell_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, s, h]
    rfl
  have hvol : volume (centeredGridCell m L N k) = (ENNReal.ofReal h) ^ m := by
    rw [hpre, hmp.measure_preimage_emb e.symm.measurableEmbedding, Measure.pi_pi]
    have hfac : ∀ i : Fin m, volume (s i) = ENNReal.ofReal h := by
      intro i
      rw [Real.volume_Icc]
      congr 1
      ring
    simp [hfac]
  rw [Measure.real, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh_nonneg]

private lemma norm_le_sqrt_mul_of_abs_le {m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ i : Fin m, |x i| ≤ c) :
    ‖x‖ ≤ Real.sqrt m * c := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt m * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin m, c ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (m : ℝ) * c ^ 2 := by simp
  nlinarith [norm_nonneg x, Real.sqrt_nonneg m, mul_nonneg (Real.sqrt_nonneg m) hc]

/-- Local log-density oscillation bound between a box point $x \in [-L, L]^m$ and a nearby grid
midpoint `MeasureTheory.centeredGridPoint`. -/
theorem IsGaussianSandwichedLogConcave.abs_log_sub_centeredGridPoint_le
    {m N : ℕ} (hN : 0 < N) {R L : ℝ} (hL : 0 < L)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    (k : Fin m → Fin N) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ centeredBox m L)
    (hnear : ∀ i : Fin m, |x i - centeredGridPoint m L N k i| ≤ 2 * L / (N : ℝ)) :
    |Real.log (g x) - Real.log (g (centeredGridPoint m L N k))| ≤
      (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L / (N : ℝ)) := by
  have hck_mem : centeredGridPoint m L N k ∈ centeredBox m L :=
    centeredGridPoint_mem_centeredBox hN hL.le k
  have hx_norm : ‖x‖ ≤ Real.sqrt m * L :=
    norm_le_sqrt_mul_of_abs_le hL.le fun i ↦ abs_le.mpr (hx i)
  have hck_norm : ‖centeredGridPoint m L N k‖ ≤ Real.sqrt m * L :=
    norm_le_sqrt_mul_of_abs_le hL.le fun i ↦ abs_le.mpr (hck_mem i)
  have hdiff_norm : ‖x - centeredGridPoint m L N k‖ ≤ Real.sqrt m * (2 * L / (N : ℝ)) := by
    refine norm_le_sqrt_mul_of_abs_le (by positivity) fun i ↦ ?_
    simpa only [PiLp.sub_apply] using hnear i
  have hlip := hg.abs_log_sub_le_on_ball (by positivity : 0 ≤ Real.sqrt m * L) hx_norm hck_norm
  have hcoef : 0 ≤ Real.sqrt m * L + 2 * Real.sqrt R := by positivity
  calc |Real.log (g x) - Real.log (g (centeredGridPoint m L N k))|
      ≤ (Real.sqrt m * L + 2 * Real.sqrt R) * ‖x - centeredGridPoint m L N k‖ := hlip
    _ ≤ (Real.sqrt m * L + 2 * Real.sqrt R) * (Real.sqrt m * (2 * L / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hdiff_norm hcoef
    _ = (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L / (N : ℝ)) := by ring

/-- Relative Riemann-sum discretization error bound for integrating a Gaussian-sandwiched
log-concave function on the uniform midpoint grid over $[-L, L]^m$. -/
theorem IsGaussianSandwichedLogConcave.abs_gridSum_sub_integral_le
    {m N : ℕ} (hN : 0 < N) {R ε L : ℝ}
    (hR : 0 ≤ R) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : L = 4 * ((m : ℝ) + R + ε⁻¹ + 1))
    (hstep : (Real.sqrt m * L + 2 * Real.sqrt R) * Real.sqrt m * (2 * L / (N : ℝ)) ≤ ε / 10)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : IsGaussianSandwichedLogConcave R g) :
    |(2 * L / (N : ℝ)) ^ m * ∑ k : Fin m → Fin N, g (centeredGridPoint m L N k) - ∫ x, g x| ≤
      (ε / 3) * ∫ x, g x := by
  have hL_pos : 0 < L := by
    rw [hL]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
    linarith
  set h : ℝ := 2 * L / (N : ℝ) with hh_def
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := by positivity
  set S_grid : ℝ := h ^ m * ∑ k : Fin m → Fin N, g (centeredGridPoint m L N k)
  set I_box : ℝ := ∫ x in centeredBox m L, g x
  set I_compl : ℝ := ∫ x in (centeredBox m L)ᶜ, g x
  set I : ℝ := ∫ x, g x
  have hI_split : I_box + I_compl = I :=
    integral_add_compl (measurableSet_centeredBox m L) hg.integrable
  have hcompl_le : I_compl ≤ (ε / 10) * I := by
    have h1 := hg.integral_compl_centeredBox_le_eps hR hε hε1
    simpa only [← hL] using h1
  have hcompl_nonneg : 0 ≤ I_compl :=
    setIntegral_nonneg (measurableSet_centeredBox m L).compl fun x _ ↦ hg.nonneg x
  have hbox_nonneg : 0 ≤ I_box :=
    setIntegral_nonneg (measurableSet_centeredBox m L) fun x _ ↦ hg.nonneg x
  have hcell_bounds : ∀ k : Fin m → Fin N,
      Real.exp (-(ε / 10)) * (h ^ m * g (centeredGridPoint m L N k)) ≤
        ∫ x in centeredGridCell m L N k, g x ∧
      ∫ x in centeredGridCell m L N k, g x ≤
        Real.exp (ε / 10) * (h ^ m * g (centeredGridPoint m L N k)) := by
    intro k
    have hpt : ∀ x ∈ centeredGridCell m L N k,
        Real.exp (-(ε / 10)) * g (centeredGridPoint m L N k) ≤ g x ∧
        g x ≤ Real.exp (ε / 10) * g (centeredGridPoint m L N k) := by
      intro x hx
      have hx_box : x ∈ centeredBox m L := by
        rw [mem_centeredBox_iff]
        intro i
        have hxi := hx i
        have hki_nonneg : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
        have hki_le : (k i : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (k i).isLt
        have hNh : (N : ℝ) * h = 2 * L := mul_div_cancel₀ _ hN_pos.ne'
        constructor
        · nlinarith [hxi.1]
        · have hmul : ((k i : ℝ) + 1) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right hki_le hh_pos.le
          linarith [hxi.2]
      have hnear : ∀ i : Fin m, |x i - centeredGridPoint m L N k i| ≤ h := by
        intro i
        have hxi := hx i
        rw [centeredGridPoint_apply, centeredGridCoord_def, abs_le]
        constructor <;> linarith [hxi.1, hxi.2]
      have hlog := le_trans (hg.abs_log_sub_centeredGridPoint_le hN hL_pos k hx_box hnear) hstep
      have hlog_lr := abs_le.mp hlog
      have hgx_pos : 0 < g x := hg.pos x
      have hgc_pos : 0 < g (centeredGridPoint m L N k) := hg.pos _
      constructor
      · have h1 := Real.exp_le_exp.mpr (show Real.log (g (centeredGridPoint m L N k)) +
            (-(ε / 10)) ≤ Real.log (g x) by linarith [hlog_lr.1])
        rw [Real.exp_add, Real.exp_log hgc_pos, Real.exp_log hgx_pos, mul_comm] at h1
        exact h1
      · have h2 := Real.exp_le_exp.mpr (show Real.log (g x) ≤
            Real.log (g (centeredGridPoint m L N k)) + ε / 10 by linarith [hlog_lr.2])
        rw [Real.exp_add, Real.exp_log hgc_pos, Real.exp_log hgx_pos, mul_comm] at h2
        exact h2
    have hfin : volume (centeredGridCell m L N k) < ⊤ := by
      have hsub : centeredGridCell m L N k ⊆ centeredBox m L := by
        intro x hx
        rw [mem_centeredBox_iff]
        intro i
        have hxi := hx i
        have hki_nonneg : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
        have hki_le : (k i : ℝ) + 1 ≤ (N : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (k i).isLt
        have hNh : (N : ℝ) * h = 2 * L := mul_div_cancel₀ _ hN_pos.ne'
        constructor
        · nlinarith [hxi.1]
        · have hmul : ((k i : ℝ) + 1) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right hki_le hh_pos.le
          linarith [hxi.2]
      exact lt_of_le_of_lt (measure_mono hsub) (isCompact_centeredBox m L).measure_lt_top
    have hvol := volume_centeredGridCell_real hN hL_pos k
    have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin m) ↦ c)
        (centeredGridCell m L N k) volume :=
      fun c ↦ integrableOn_const hfin.ne
    constructor
    · have hle := setIntegral_mono_on (hconst_int _) hg.integrable.integrableOn
        (measurableSet_centeredGridCell m L N k) (fun x hx ↦ (hpt x hx).1)
      rw [setIntegral_const, smul_eq_mul, hvol] at hle
      linarith
    · have hle := setIntegral_mono_on hg.integrable.integrableOn (hconst_int _)
        (measurableSet_centeredGridCell m L N k) (fun x hx ↦ (hpt x hx).2)
      rw [setIntegral_const, smul_eq_mul, hvol] at hle
      linarith
  have hbox_eq : I_box = ∑ k : Fin m → Fin N, ∫ x in centeredGridCell m L N k, g x :=
    setIntegral_centeredBox_eq_sum_centeredGridCell hN hL_pos hg.integrable.integrableOn
  have hS_lower : Real.exp (-(ε / 10)) * S_grid ≤ I_box := by
    rw [hbox_eq]
    have hsum : ∑ k : Fin m → Fin N,
        Real.exp (-(ε / 10)) * (h ^ m * g (centeredGridPoint m L N k)) =
          Real.exp (-(ε / 10)) * S_grid := by
      simp only [S_grid, ← Finset.mul_sum]
    rw [← hsum]
    exact Finset.sum_le_sum fun k _ ↦ (hcell_bounds k).1
  have hS_upper : I_box ≤ Real.exp (ε / 10) * S_grid := by
    rw [hbox_eq]
    have hsum : ∑ k : Fin m → Fin N,
        Real.exp (ε / 10) * (h ^ m * g (centeredGridPoint m L N k)) =
          Real.exp (ε / 10) * S_grid := by
      simp only [S_grid, ← Finset.mul_sum]
    rw [← hsum]
    exact Finset.sum_le_sum fun k _ ↦ (hcell_bounds k).2
  have hS_nonneg : 0 ≤ S_grid :=
    mul_nonneg (pow_nonneg hh_pos.le m) (Finset.sum_nonneg fun k _ ↦ hg.nonneg _)
  have hI_nonneg : 0 ≤ I := hg.integral_pos.le
  have hexp_neg : 1 - ε / 10 ≤ Real.exp (-(ε / 10)) := by
    linarith [Real.add_one_le_exp (-(ε / 10))]
  rw [abs_le]
  constructor
  · have h1 : Real.exp (-(ε / 10)) * I_box ≤ S_grid := by
      have hmul := mul_le_mul_of_nonneg_left hS_upper (Real.exp_pos (-(ε / 10))).le
      have hcancel : Real.exp (-(ε / 10)) * (Real.exp (ε / 10) * S_grid) = S_grid := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      linarith
    have h2 : (1 - ε / 10) * I_box ≤ S_grid :=
      le_trans (mul_le_mul_of_nonneg_right hexp_neg hbox_nonneg) h1
    have h3 : (1 - ε / 10) * I ≤ I_box := by linarith
    have h4 : (1 - ε / 10) * ((1 - ε / 10) * I) ≤ S_grid :=
      le_trans (mul_le_mul_of_nonneg_left h3 (by linarith)) h2
    nlinarith
  · have h1 : (1 - ε / 10) * S_grid ≤ I := by
      have h2 := le_trans (mul_le_mul_of_nonneg_right hexp_neg hS_nonneg) hS_lower
      linarith
    nlinarith

end Discretization

/-! ### 5. Annealed Log-Concave Family and Product Normalization -/

section AnnealingDef

variable {E : Type*} [Norm E]

/-- The Gaussian-annealed log-concave interpolation
$g_\beta(x) = g(x)^\beta \exp(-(1 - \beta)\lVert x \rVert^2 / 2)$. -/
def annealedLogConcave (β : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  g x ^ β * Real.exp (-(1 - β) * ‖x‖ ^ 2 / 2)

/-- Definitional unfolding of `MeasureTheory.annealedLogConcave`. -/
theorem annealedLogConcave_def (β : ℝ) (g : E → ℝ) (x : E) :
    annealedLogConcave β g x = g x ^ β * Real.exp (-(1 - β) * ‖x‖ ^ 2 / 2) := by
  rfl

/-- At inverse temperature $\beta = 0$, the annealed density is the standard Gaussian kernel. -/
@[simp]
theorem annealedLogConcave_zero (g : E → ℝ) (x : E) :
    annealedLogConcave 0 g x = Real.exp (-‖x‖ ^ 2 / 2) := by
  simp [annealedLogConcave_def]

/-- At inverse temperature $\beta = 1$, the annealed density recovers $g(x)$. -/
@[simp]
theorem annealedLogConcave_one (g : E → ℝ) (x : E) :
    annealedLogConcave 1 g x = g x := by
  simp [annealedLogConcave_def, Real.rpow_one]

private lemma log_annealedLogConcave {β : ℝ} {g : E → ℝ} {x : E} (hgx : 0 < g x) :
    Real.log (annealedLogConcave β g x) = β * Real.log (g x) - (1 - β) * ‖x‖ ^ 2 / 2 := by
  rw [annealedLogConcave_def, Real.log_mul (Real.rpow_pos_of_pos hgx β).ne' (Real.exp_pos _).ne',
    Real.log_rpow hgx, Real.log_exp]
  ring

end AnnealingDef

section AnnealingNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convexOn_half_norm_sq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
          abs_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hjensen : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have ha' : a * (1 - a) = a * b := by rw [← hab]; ring
      have hb' : b * (1 - b) = a * b := by rw [← hab]; ring
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  dsimp only [smul_eq_mul]
  linarith

/-- For $\beta \in [0, 1]$, the annealed density `MeasureTheory.annealedLogConcave` remains
Gaussian-sandwiched log-concave with the same envelope radius $R$. -/
theorem IsGaussianSandwichedLogConcave.annealed {R β : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsGaussianSandwichedLogConcave R (annealedLogConcave β g) := by
  rw [isGaussianSandwichedLogConcave_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [annealedLogConcave_def]
    exact mul_pos (Real.rpow_pos_of_pos (hg.pos x) β) (Real.exp_pos _)
  · have heq : (fun x : E ↦ Real.log (annealedLogConcave β g x)) =
        (fun x : E ↦ β • Real.log (g x)) + (fun x : E ↦ -((1 - β) • (‖x‖ ^ 2 / 2))) := by
      ext x
      simp only [Pi.add_apply, smul_eq_mul, log_annealedLogConcave (hg.pos x)]
      ring
    rw [heq]
    exact (hg.concaveOn_log.smul hβ0).add (convexOn_half_norm_sq.smul (by linarith)).neg
  · intro x
    have hlog : Real.log (annealedLogConcave β g x) + ‖x‖ ^ 2 / 2 =
        β * (Real.log (g x) + ‖x‖ ^ 2 / 2) := by
      rw [log_annealedLogConcave (hg.pos x)]
      ring
    rw [hlog, abs_mul, abs_of_nonneg hβ0]
    calc β * |Real.log (g x) + ‖x‖ ^ 2 / 2|
        ≤ 1 * R := mul_le_mul hβ1 (hg.abs_log_add_norm_sq_div_two_le x) (abs_nonneg _) zero_le_one
      _ = R := one_mul R

/-- Pointwise multiplicative ratio bounds between two annealing levels $\beta_1 \le \beta_2$. -/
theorem annealedLogConcave_ratio_bounds {R β₁ β₂ : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (hβ : β₁ ≤ β₂) (x : E) :
    Real.exp (-(β₂ - β₁) * R) ≤ annealedLogConcave β₂ g x / annealedLogConcave β₁ g x ∧
      annealedLogConcave β₂ g x / annealedLogConcave β₁ g x ≤ Real.exp ((β₂ - β₁) * R) := by
  have hgx : 0 < g x := hg.pos x
  have hpos1 : 0 < annealedLogConcave β₁ g x := by
    rw [annealedLogConcave_def]
    exact mul_pos (Real.rpow_pos_of_pos hgx β₁) (Real.exp_pos _)
  have hpos2 : 0 < annealedLogConcave β₂ g x := by
    rw [annealedLogConcave_def]
    exact mul_pos (Real.rpow_pos_of_pos hgx β₂) (Real.exp_pos _)
  have hratio : annealedLogConcave β₂ g x / annealedLogConcave β₁ g x =
      Real.exp ((β₂ - β₁) * (Real.log (g x) + ‖x‖ ^ 2 / 2)) := by
    have hlog : Real.log (annealedLogConcave β₂ g x / annealedLogConcave β₁ g x) =
        (β₂ - β₁) * (Real.log (g x) + ‖x‖ ^ 2 / 2) := by
      rw [Real.log_div hpos2.ne' hpos1.ne', log_annealedLogConcave hgx,
        log_annealedLogConcave hgx]
      ring
    rw [← hlog, Real.exp_log (div_pos hpos2 hpos1)]
  rw [hratio]
  have hbd := abs_le.mp (hg.abs_log_add_norm_sq_div_two_le x)
  have hd : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hβ
  constructor
  · exact Real.exp_le_exp.mpr (by nlinarith [hbd.1])
  · exact Real.exp_le_exp.mpr (by nlinarith [hbd.2])

end AnnealingNormed

section AnnealingInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For $\beta \ge 0$, the negative log-density $x \mapsto -\ln g_\beta(x)$ is
$(1 - \beta)$-strongly convex on $E$. -/
theorem IsGaussianSandwichedLogConcave.strongConvexOn_neg_log_annealed
    {R β : ℝ} {g : E → ℝ} (hg : IsGaussianSandwichedLogConcave R g)
    (hβ0 : 0 ≤ β) :
    StrongConvexOn Set.univ (1 - β) (fun x ↦ -Real.log (annealedLogConcave β g x)) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : E ↦ -Real.log (annealedLogConcave β g x) - (1 - β) / 2 * ‖x‖ ^ 2) =
      fun x : E ↦ β • (-Real.log (g x)) := by
    ext x
    simp only [log_annealedLogConcave (hg.pos x), smul_eq_mul]
    ring
  rw [heq]
  exact hg.concaveOn_log.neg.smul hβ0

end AnnealingInner

/-- Product factorization of the discrete standard Gaussian sum over
`MeasureTheory.centeredGridPoint`. -/
theorem sum_exp_neg_norm_sq_centeredGridPoint (m : ℕ) (L : ℝ) (N : ℕ) :
    (∑ k : Fin m → Fin N, Real.exp (-‖centeredGridPoint m L N k‖ ^ 2 / 2)) =
      (∑ a : Fin N, Real.exp (-(centeredGridCoord L N a) ^ 2 / 2)) ^ m := by
  have hterm : ∀ k : Fin m → Fin N,
      Real.exp (-‖centeredGridPoint m L N k‖ ^ 2 / 2) =
        ∏ i : Fin m, Real.exp (-(centeredGridCoord L N (k i)) ^ 2 / 2) := by
    intro k
    have hnorm : ‖centeredGridPoint m L N k‖ ^ 2 =
        ∑ i : Fin m, (centeredGridCoord L N (k i)) ^ 2 := by
      simp [centeredGridPoint_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) a ↦ Real.exp (-(centeredGridCoord L N a) ^ 2 / 2))]
  simp

end MeasureTheory
