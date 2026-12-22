module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Analysis.UnitBallSpace.WeightedMeasure

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Multivariate Taylor Expansion and Weighted Parseval Identity on the Unit Ball

Develops the multivariate Taylor coefficient operator `Complex.ballTaylorCoeff` on the open
Euclidean unit ball `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`, proves the exact weighted
$L^2$-Parseval identity and inner-product polarization against `Complex.weightedBallMeasure n s`
($s > -1$) via homogeneous polynomial expansion and monotone convergence, establishes kernel-weight
summability and holomorphic reconstruction from weighted $\ell^2$ Taylor data, and supplies a
concrete non-vacuity witness on $\mathbb{C}^2$.

## Main declarations

* `Complex.ballTaylorCoeff`, `Complex.ballTaylorCoeff_def`, `Complex.ballTaylorCoeff_zero_fun`,
  `Complex.ballTaylorCoeff_zero_index`, `Complex.ballTaylorCoeff_congr`,
  `Complex.hasSum_ballTaylorCoeff`, `Complex.existsUnique_hasSum_ball_monomial`,
  `Complex.ballTaylorCoeff_add`, `Complex.ballTaylorCoeff_sub`,
  `Complex.ballTaylorCoeff_const_smul`, `Complex.ballTaylorCoeff_monomial`: multivariate Taylor
  coefficients and global monomial expansion on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`.
* `Complex.lintegral_norm_sq_weightedBallMeasure_eq_tsum`,
  `Complex.memLp_weightedBallMeasure_iff_summable`,
  `Complex.integral_norm_sq_weightedBallMeasure_eq_tsum`,
  `Complex.integral_conj_mul_weightedBallMeasure_eq_tsum`: exact weighted $L^2$-Parseval identity,
  $L^2$-membership criterion, and inner-product polarization.
* `Complex.summable_norm_monomial_sq_div_monomialWeight`,
  `Complex.differentiableOn_tsum_of_summable_mul_monomialWeight`,
  `Complex.exists_nontrivial_weightedBallMeasure_fin_two`: diagonal Bergman kernel summability,
  holomorphic reconstruction from weighted $\ell^2$ Taylor data, and a non-vacuity witness on
  $\mathbb{C}^2$.

## References

* Jingbo Xia, Congquan Yan, Danjun Zhao, Jingming Zhu, *Roots and Logarithms of Multipliers*,
  arXiv:2405.14401 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Multivariate Taylor Coefficients and Weighted Parseval Identity -/

section BallTaylorAndParseval

/-- Canonical multivariate Taylor coefficient of `f : EuclideanSpace ℂ (Fin n) → ℂ` at `0` for
multi-index `α : Fin n → ℕ`. -/
noncomputable def ballTaylorCoeff {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (α : Fin n → ℕ) : ℂ :=
  holomorphicTaylorCoeff (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 α

/-- Definitional unfolding of `Complex.ballTaylorCoeff`. -/
theorem ballTaylorCoeff_def {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) (α : Fin n → ℕ) :
    ballTaylorCoeff f α =
      holomorphicTaylorCoeff (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) 0 α := by
  rw [ballTaylorCoeff]

/-- At multi-index `0`, `Complex.ballTaylorCoeff f 0` equals `f 0`. -/
@[simp, grind =]
theorem ballTaylorCoeff_zero_index {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ) :
    ballTaylorCoeff f 0 = f 0 := by
  rw [ballTaylorCoeff_def, holomorphicTaylorCoeff_zero]; simp

private lemma mem_ball_equiv_symm_iff {n : ℕ} {z : Fin n → ℂ} :
    (EuclideanSpace.equiv (Fin n) ℂ).symm z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 ↔
      ∑ j, ‖z j‖ ^ 2 < 1 := by
  rw [mem_ball_zero_iff]
  have hsq : ‖(EuclideanSpace.equiv (Fin n) ℂ).symm z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  constructor <;> intro h
  · rw [← hsq]; nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm z)]
  · rw [← hsq] at h; nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin n) ℂ).symm z)]

private lemma differentiableOn_comp_equiv_symm {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    DifferentiableOn ℂ (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm)
      {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} :=
  hf.comp (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable.differentiableOn
    fun _ hz ↦ mem_ball_equiv_symm_iff.mpr hz

/-- If `f` and `g` agree on `ball 0 1`, they have identical Taylor coefficients at `0`. -/
theorem ballTaylorCoeff_congr {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hfg : EqOn f g (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) (α : Fin n → ℕ) :
    ballTaylorCoeff f α = ballTaylorCoeff g α := by
  rw [ballTaylorCoeff_def, ballTaylorCoeff_def, holomorphicTaylorCoeff_def,
    holomorphicTaylorCoeff_def]
  have hev : (f ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      (g ∘ (EuclideanSpace.equiv (Fin n) ℂ).symm) := by
    filter_upwards [(isOpen_euclideanUnitBall n).mem_nhds (by simp : (0 : Fin n → ℂ) ∈ _)]
      with z hz
    exact hfg (mem_ball_equiv_symm_iff.mpr hz)
  rw [(hev.iteratedFDeriv ℂ (∑ j, α j)).eq_of_nhds]

/-- **Global multivariate Taylor expansion on the complex unit ball.** -/
theorem hasSum_ballTaylorCoeff {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : EuclideanSpace ℂ (Fin n)) 1))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) :
    HasSum (fun α : Fin n → ℕ ↦ ballTaylorCoeff f α * ∏ j, z j ^ α j) (f z) := by
  have hz' : EuclideanSpace.equiv (Fin n) ℂ z ∈ {w : Fin n → ℂ | ∑ j, ‖w j‖ ^ 2 < 1} :=
    mem_ball_equiv_symm_iff.mp (by simpa using hz)
  have hs := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
    (isOpen_euclideanUnitBall n) (isCompleteReinhardt_euclideanUnitBall n)
    (differentiableOn_comp_equiv_symm hf) hz'
  refine (hs.congr_fun fun α ↦ ?_).trans_eq (by simp)
  rw [smul_eq_mul, mul_comm]; rfl

/-- **Existence and uniqueness of the monomial expansion on the complex unit ball.** -/
theorem existsUnique_hasSum_ball_monomial {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : EuclideanSpace ℂ (Fin n)) 1)) :
    ∃! c : (Fin n → ℕ) → ℂ,
      ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        HasSum (fun α : Fin n → ℕ ↦ c α * ∏ j, z j ^ α j) (f z) := by
  refine ⟨ballTaylorCoeff f, fun z hz ↦ hasSum_ballTaylorCoeff hf hz, fun c hc ↦ ?_⟩
  have hu := existsUnique_hasSum_monomial_of_isCompleteReinhardt
    (nonempty_euclideanUnitBall n) (isOpen_euclideanUnitBall n)
    (isCompleteReinhardt_euclideanUnitBall n) (differentiableOn_comp_equiv_symm hf)
  refine hu.unique (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · exact (hc _ (mem_ball_equiv_symm_iff.mpr hz)).congr_fun fun α ↦ by
      rw [smul_eq_mul, mul_comm]; rfl
  · exact (hasSum_ballTaylorCoeff hf (mem_ball_equiv_symm_iff.mpr hz)).congr_fun fun α ↦ by
      rw [smul_eq_mul, mul_comm]; rfl

private lemma ballTaylorCoeff_eq_of_hasSum {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    {c : (Fin n → ℕ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      HasSum (fun β : Fin n → ℕ ↦ c β * ∏ j, z j ^ β j) (f z)) (α : Fin n → ℕ) :
    ballTaylorCoeff f α = c α :=
  congr_fun ((existsUnique_hasSum_ball_monomial hf).unique
    (fun _ hz ↦ hasSum_ballTaylorCoeff hf hz) hc) α

/-- The Taylor coefficients of the zero function all vanish. -/
@[simp, grind =]
theorem ballTaylorCoeff_zero_fun {n : ℕ} (α : Fin n → ℕ) :
    ballTaylorCoeff (0 : EuclideanSpace ℂ (Fin n) → ℂ) α = 0 :=
  ballTaylorCoeff_eq_of_hasSum (c := 0) (differentiableOn_const 0) (fun _ _ ↦ by simp) α

/-- Additivity of `Complex.ballTaylorCoeff` on holomorphic functions on the unit ball. -/
theorem ballTaylorCoeff_add {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) (α : Fin n → ℕ) :
    ballTaylorCoeff (f + g) α = ballTaylorCoeff f α + ballTaylorCoeff g α :=
  ballTaylorCoeff_eq_of_hasSum (c := fun β ↦ ballTaylorCoeff f β + ballTaylorCoeff g β)
    (hf.add hg) (fun z hz ↦
      ((hasSum_ballTaylorCoeff hf hz).add (hasSum_ballTaylorCoeff hg hz)).congr_fun fun _ ↦ by
        ring) α

/-- Subtractivity of `Complex.ballTaylorCoeff` on holomorphic functions on the unit ball. -/
theorem ballTaylorCoeff_sub {n : ℕ} {f g : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1)) (α : Fin n → ℕ) :
    ballTaylorCoeff (f - g) α = ballTaylorCoeff f α - ballTaylorCoeff g α :=
  ballTaylorCoeff_eq_of_hasSum (c := fun β ↦ ballTaylorCoeff f β - ballTaylorCoeff g β)
    (hf.sub hg) (fun z hz ↦
      ((hasSum_ballTaylorCoeff hf hz).sub (hasSum_ballTaylorCoeff hg hz)).congr_fun fun _ ↦ by
        ring) α

/-- Scalar homogeneity of `Complex.ballTaylorCoeff` on holomorphic functions on the unit ball. -/
theorem ballTaylorCoeff_const_smul {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (c : ℂ) (α : Fin n → ℕ) :
    ballTaylorCoeff (c • f) α = c * ballTaylorCoeff f α :=
  ballTaylorCoeff_eq_of_hasSum (c := fun β ↦ c * ballTaylorCoeff f β) (hf.const_smul c)
    (fun z hz ↦ ((hasSum_ballTaylorCoeff hf hz).mul_left c).congr_fun fun _ ↦ by ring) α

private lemma differentiable_ball_monomial {n : ℕ} (β : Fin n → ℕ) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ β j) := by
  have hprod : ∀ s : Finset (Fin n),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j ∈ s, z j ^ β j) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((EuclideanSpace.proj (𝕜 := ℂ) a).differentiable.pow (β a)).mul ih
  exact hprod Finset.univ

/-- The `α`-th Taylor coefficient of the monomial `z ↦ ∏ j, z j ^ β j` is `1` if `α = β` and `0`
otherwise. -/
@[simp]
theorem ballTaylorCoeff_monomial {n : ℕ} (α β : Fin n → ℕ) :
    ballTaylorCoeff (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j, z j ^ β j) α =
      if α = β then 1 else 0 := by
  classical
  exact ballTaylorCoeff_eq_of_hasSum (c := fun γ ↦ if γ = β then (1 : ℂ) else 0)
    (differentiable_ball_monomial β).differentiableOn (fun z _ ↦
      (hasSum_ite_eq β (∏ j, z j ^ β j)).congr_fun fun γ ↦ by
        split_ifs with h <;> [subst h; skip] <;> simp) α

private def degFinset (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter (fun α ↦ ∑ j, α j = m)

private lemma mem_degFinset {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ degFinset n m ↔ ∑ j, α j = m := by
  simp only [degFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have hle : α j ≤ ∑ i, α i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private lemma disjoint_degFinset {n m₁ m₂ : ℕ} (h : m₁ ≠ m₂) :
    Disjoint (degFinset n m₁) (degFinset n m₂) := by
  rw [Finset.disjoint_left]; intro α h1 h2
  exact h ((mem_degFinset.mp h1).symm.trans (mem_degFinset.mp h2))

private lemma hasSum_homogeneous_slice {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ h (ball 0 1)) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball 0 1)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ (∑ α ∈ degFinset n m, ballTaylorCoeff h α * ∏ j, z j ^ α j) * ζ ^ m)
      (h (ζ • z)) := by
  have hζz : ζ • z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hζ).trans_lt (mem_ball_zero_iff.mp hz)
  have hsum_deg : HasSum
      (fun α : Fin n → ℕ ↦ (ballTaylorCoeff h α * ∏ j, z j ^ α j) * ζ ^ (∑ j, α j))
      (h (ζ • z)) := (hasSum_ballTaylorCoeff hf hζz).congr_fun fun α ↦ by
    have hc : ∀ j : Fin n, (ζ • z) j ^ α j = ζ ^ α j * z j ^ α j := fun j ↦ by
      change (ζ * z j) ^ α j = _; rw [mul_pow]
    simp_rw [hc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  let e : (Σ m : ℕ, {α // α ∈ degFinset n m}) ≃ (Fin n → ℕ) :=
    { toFun := fun p ↦ p.2.val
      invFun := fun α ↦ ⟨∑ j, α j, ⟨α, mem_degFinset.mpr rfl⟩⟩
      left_inv := fun ⟨m, ⟨α, hα⟩⟩ ↦ by
        have hm := mem_degFinset.mp hα; subst hm; rfl
      right_inv := fun _ ↦ rfl }
  have hsigma : HasSum (fun p : Σ m : ℕ, {α // α ∈ degFinset n m} ↦
      (ballTaylorCoeff h p.2.val * ∏ j, z j ^ p.2.val j) * ζ ^ p.1) (h (ζ • z)) :=
    (e.hasSum_iff.mpr hsum_deg).congr_fun fun ⟨m, ⟨α, hα⟩⟩ ↦ by
      simp [e, mem_degFinset.mp hα]
  refine hsigma.sigma fun m ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_coe_sort (degFinset n m)]
  exact hasSum_fintype _

private lemma norm_homogeneous_poly_le {n : ℕ} {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ h (ball 0 1)) {r R M : ℝ} (hr0 : 0 < r) (hrR : r < R) (hR1 : R < 1)
    (hM : ∀ w ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R, ‖h w‖ ≤ M)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r) (m : ℕ) :
    ‖∑ α ∈ degFinset n m, ballTaylorCoeff h α * ∏ j, z j ^ α j‖ ≤ M * (r / R) ^ m := by
  have hR0 : 0 < R := hr0.trans hrR
  have hz_ball : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (hrR.trans hR1))
  let g : ℂ → ℂ := fun ζ ↦ h (ζ • z)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (1 / r)) :=
    hf.comp (differentiable_id.smul_const z).differentiableOn fun ζ hζ ↦ by
      rw [mem_ball_zero_iff] at hζ ⊢; rw [norm_smul]
      calc ‖ζ‖ * ‖z‖ ≤ ‖ζ‖ * r :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)
        _ < (1 / r) * r := mul_lt_mul_of_pos_right hζ hr0
        _ = 1 := one_div_mul_cancel hr0.ne'
  have h1r : 1 ≤ 1 / r := one_le_one_div hr0 (hrR.trans hR1).le
  have hcoeff_eq : (∑ α ∈ degFinset n m, ballTaylorCoeff h α * ∏ j, z j ^ α j) =
      (m.factorial : ℂ)⁻¹ * iteratedDeriv m g 0 := by
    let g1 : EuclideanSpace ℂ (Fin 1) → ℂ := fun w ↦ g (w 0)
    have hg1_diff : DifferentiableOn ℂ g1 (ball (0 : EuclideanSpace ℂ (Fin 1)) 1) :=
      (hg_diff.mono (ball_subset_ball h1r)).comp
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable.differentiableOn
        fun w hw ↦ mem_ball_zero_iff.mpr
          ((PiLp.norm_apply_le w 0).trans_lt (mem_ball_zero_iff.mp hw))
    let e1 : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
    have hc1 : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1,
        HasSum (fun γ : Fin 1 → ℕ ↦
          (∑ α ∈ degFinset n (γ 0), ballTaylorCoeff h α * ∏ j, z j ^ α j) * ∏ j, w j ^ γ j)
          (g1 w) := fun w hw ↦ by
      have hw0 : ‖w 0‖ ≤ 1 := (PiLp.norm_apply_le w 0).trans (mem_ball_zero_iff.mp hw).le
      exact (e1.hasSum_iff.mpr (hasSum_homogeneous_slice hf hz_ball hw0)).congr_fun fun γ ↦ by
        simp [e1]
    have hc2 : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1,
        HasSum (fun γ : Fin 1 → ℕ ↦
          (((γ 0).factorial : ℂ)⁻¹ * iteratedDeriv (γ 0) g 0) * ∏ j, w j ^ γ j)
          (g1 w) := fun w hw ↦ by
      have hw0 : w 0 ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((PiLp.norm_apply_le w 0).trans_lt (mem_ball_zero_iff.mp hw))
      have hs : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * iteratedDeriv k g 0) * w 0 ^ k)
          (g1 w) :=
        (Complex.hasSum_taylorSeries_on_ball (hg_diff.mono (ball_subset_ball h1r)) hw0).congr_fun
          fun k ↦ by simp only [sub_zero, smul_eq_mul]; ring
      exact (e1.hasSum_iff.mpr hs).congr_fun fun γ ↦ by simp [e1]
    exact congr_fun ((existsUnique_hasSum_ball_monomial hg1_diff).unique hc1 hc2) (fun _ ↦ m)
  rw [hcoeff_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hRr0 : 0 < R / r := div_pos hR0 hr0
  have hRr_lt : R / r < 1 / r := div_lt_div_of_pos_right hR1 hr0
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hRr0
    ⟨hg_diff.mono (ball_subset_ball hRr_lt.le),
      hg_diff.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hRr_lt))⟩
    fun ζ hζ ↦ hM (ζ • z) (by
      rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.mp hζ]
      calc (R / r) * ‖z‖ ≤ (R / r) * r :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hRr0.le
        _ = R := div_mul_cancel₀ R hr0.ne')
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  calc (m.factorial : ℝ)⁻¹ * ‖iteratedDeriv m g 0‖
      ≤ (m.factorial : ℝ)⁻¹ * (m.factorial * M / (R / r) ^ m) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
    _ = M * (r / R) ^ m := by
        rw [div_pow, div_pow, div_div_eq_mul_div]; field_simp [hfac.ne', hR0.ne', hr0.ne']

private lemma lintegral_norm_sq_ball_r_eq_tsum {n : ℕ} {s r : ℝ} (hs : -1 < s) (hr0 : 0 < r)
    (hr1 : r < 1) {h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ h (ball 0 1)) :
    ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) r, ‖h z‖ₑ ^ 2 ∂weightedBallMeasure n s =
      ∑' α : Fin n → ℕ, ‖ballTaylorCoeff h α‖ₑ ^ 2 *
        ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) r,
          ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂weightedBallMeasure n s := by
  have : IsFiniteMeasure (weightedBallMeasure n s) := isFiniteMeasure_weightedBallMeasure hs
  let μ := (weightedBallMeasure n s).restrict (ball (0 : EuclideanSpace ℂ (Fin n)) r)
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  have hq0 : 0 ≤ r / R := div_nonneg hr0.le hR0.le
  have hq1 : r / R < 1 := (div_lt_one hR0).mpr hrR
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) R).exists_bound_of_continuousOn
      (hf.continuousOn.mono (closedBall_subset_ball hR1))
  have hM0 : 0 ≤ M := (norm_nonneg (h 0)).trans (hM 0 (mem_closedBall_self hR0.le))
  let A : ℕ → Finset (Fin n → ℕ) := fun N ↦ (Finset.range N).biUnion (degFinset n)
  let S : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun N z ↦
    ∑ α ∈ A N, ballTaylorCoeff h α * ∏ j, z j ^ α j
  have hS_split : ∀ N z, S N z =
      ∑ m ∈ Finset.range N, ∑ α ∈ degFinset n m, ballTaylorCoeff h α * ∏ j, z j ^ α j := fun N z ↦
    Finset.sum_biUnion fun _ _ _ _ hm ↦ disjoint_degFinset hm
  let B : ℝ := M * (1 - r / R)⁻¹
  have hS_le : ∀ N, ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) r, ‖S N z‖ ≤ B := fun N z hz ↦ by
    rw [hS_split]
    calc ‖∑ m ∈ Finset.range N, ∑ α ∈ degFinset n m, ballTaylorCoeff h α * ∏ j, z j ^ α j‖
        ≤ ∑ m ∈ Finset.range N, M * (r / R) ^ m := (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun m _ ↦
            norm_homogeneous_poly_le hf hr0 hrR hR1 hM (ball_subset_closedBall hz) m
      _ = M * ∑ m ∈ Finset.range N, (r / R) ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (1 - r / R)⁻¹ := mul_le_mul_of_nonneg_left
          (((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (Finset.range N)
            (fun _ _ ↦ pow_nonneg hq0 _)).trans_eq (tsum_geometric_of_lt_one hq0 hq1)) hM0
  have hdom : Tendsto (fun N ↦ ∫ z, ‖S N z‖ ^ 2 ∂μ) atTop (𝓝 (∫ z, ‖h z‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun N ↦ (by fun_prop : Continuous (fun z ↦ ‖S N z‖ ^ 2)).aestronglyMeasurable)
      (integrable_const (B ^ 2))
      (fun N ↦ ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_le N z hz) 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
        have hs1 :=
          hasSum_homogeneous_slice hf (ball_subset_ball hr1.le hz) (by simp : ‖(1 : ℂ)‖ ≤ 1)
        simp only [one_pow, mul_one, one_smul] at hs1
        have ht : Tendsto (fun N ↦ S N z) atTop (𝓝 (h z)) := by
          simpa only [← hS_split] using hs1.tendsto_sum_nat
        exact (ht.norm).pow 2)
  have horth : ∀ N, ∫ z, ‖S N z‖ ^ 2 ∂μ =
      ∑ α ∈ A N, ‖ballTaylorCoeff h α‖ ^ 2 * ∫ z, ‖∏ j, z j ^ α j‖ ^ 2 ∂μ := fun N ↦ by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    have hsum_int : ∀ (F : Finset (Fin n → ℕ)) (g : (Fin n → ℕ) → EuclideanSpace ℂ (Fin n) → ℂ),
        (∀ γ ∈ F, Integrable (g γ) μ) →
        Integrable (fun z ↦ ∑ γ ∈ F, g γ z) μ ∧
          ∫ z, (∑ γ ∈ F, g γ z) ∂μ = ∑ γ ∈ F, ∫ z, g γ z ∂μ := fun F g hg ↦ by
      classical
      induction F using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have ⟨hi, heq⟩ := ih fun γ hγ ↦ hg γ (Finset.mem_insert_of_mem hγ)
        have ha' := hg a (Finset.mem_insert_self _ _)
        simp_rw [Finset.sum_insert ha]
        exact ⟨ha'.add hi, (integral_add ha' hi).trans (by rw [heq])⟩
    have hexp : ∀ z : EuclideanSpace ℂ (Fin n), ((‖S N z‖ ^ 2 : ℝ) : ℂ) =
        ∑ α ∈ A N, ∑ β ∈ A N, (ballTaylorCoeff h α * (starRingEnd ℂ) (ballTaylorCoeff h β)) *
          ((∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j)) := fun z ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj']; dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [map_mul]; ring
    have hint : ∀ α β, Integrable (fun z : EuclideanSpace ℂ (Fin n) ↦
        (ballTaylorCoeff h α * (starRingEnd ℂ) (ballTaylorCoeff h β)) *
          ((∏ j, z j ^ α j) * (starRingEnd ℂ) (∏ j, z j ^ β j))) μ := fun α β ↦
      ((integrable_monomial_mul_conj_weightedBallMeasure hs α β).restrict).const_mul _
    simp_rw [hexp]
    rw [(hsum_int (A N) _ fun α _ ↦ (hsum_int (A N) _ fun β _ ↦ hint α β).1).2]
    push_cast
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [(hsum_int (A N) _ fun β _ ↦ hint α β).2, Finset.sum_eq_single α]
    · rw [integral_const_mul, Complex.mul_conj', ← integral_complex_ofReal]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only; rw [Complex.ofReal_pow, Complex.mul_conj'])
    · intro β _ hβα
      rw [integral_const_mul, integral_monomial_mul_conj_ball_eq_zero s r hβα.symm, mul_zero]
    · intro hnot; exact (hnot hα).elim
  have hh_int : Integrable (fun z ↦ ‖h z‖ ^ 2) μ := Integrable.of_bound
    (((hf.continuousOn.mono (ball_subset_ball hr1.le)).norm.pow 2).aestronglyMeasurable
      measurableSet_ball)
    (M ^ 2) (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hM z (ball_subset_closedBall (ball_subset_ball hrR.le hz))) 2)
  have hLHS : Tendsto
      (fun N ↦ ∑ α ∈ A N, ‖ballTaylorCoeff h α‖ₑ ^ 2 * ∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂μ)
      atTop (𝓝 (∫⁻ z, ‖h z‖ₑ ^ 2 ∂μ)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (by simpa only [horth] using hdom)
    rw [ofReal_integral_eq_lintegral_ofReal hh_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
      show (∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂μ) = ∫⁻ z, ‖h z‖ₑ ^ 2 ∂μ from
        lintegral_congr fun z ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]] at h1
    refine h1.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_monomial_sq_weightedBallMeasure hs α).restrict
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; exact lintegral_congr fun z ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hRHS : Tendsto
      (fun N ↦ ∑ α ∈ A N, ‖ballTaylorCoeff h α‖ₑ ^ 2 * ∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂μ)
      atTop (𝓝 (∑' α, ‖ballTaylorCoeff h α‖ₑ ^ 2 * ∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂μ)) := by
    let g : (Fin n → ℕ) → ℝ≥0∞ := fun α ↦
      ‖ballTaylorCoeff h α‖ₑ ^ 2 * ∫⁻ z, ‖∏ j, z j ^ α j‖ₑ ^ 2 ∂μ
    have hsup : (⨆ N, ∑ α ∈ A N, g α) = ∑' α, g α := by
      refine le_antisymm (iSup_le fun N ↦ sum_le_tsum (A N)) ?_
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      let M₀ : ℕ := (F.sup fun α ↦ ∑ j, α j) + 1
      have hsub : F ⊆ A M₀ := fun α hα ↦ Finset.mem_biUnion.mpr
        ⟨∑ j, α j, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := fun α ↦ ∑ j, α j) hα)),
          mem_degFinset.mpr rfl⟩
      exact (Finset.sum_le_sum_of_subset hsub).trans (le_iSup (fun N ↦ ∑ α ∈ A N, g α) M₀)
    rw [← hsup]
    exact tendsto_atTop_iSup fun _ _ hm ↦ Finset.sum_le_sum_of_subset
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hm))
  exact tendsto_nhds_unique hLHS hRHS

private lemma finset_sum_iSup_monotone {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ i, Monotone (fun k ↦ f k i)) :
    (∑ i ∈ s, ⨆ k, f k i) = ⨆ k, ∑ i ∈ s, f k i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    simp_rw [Finset.sum_insert ha]
    refine le_antisymm ?_
      (iSup_le fun k ↦ add_le_add (le_iSup (fun k ↦ f k a) k)
        (le_iSup (fun k ↦ ∑ i ∈ s, f k i) k))
    rw [ENNReal.iSup_add]; refine iSup_le fun k₁ ↦ ?_
    rw [ENNReal.add_iSup]; refine iSup_le fun k₂ ↦ ?_
    exact (add_le_add (hf a (le_max_left k₁ k₂))
      (Finset.sum_le_sum fun i _ ↦ hf i (le_max_right k₁ k₂))).trans
        (le_iSup (fun k ↦ f k a + ∑ i ∈ s, f k i) (max k₁ k₂))

private lemma tsum_iSup_monotone {ι : Type*} (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ i, Monotone (fun k ↦ f k i)) :
    (⨆ k, ∑' i, f k i) = ∑' i, ⨆ k, f k i := by
  refine le_antisymm (iSup_le fun k ↦ tsum_le_tsum fun i ↦ le_iSup (fun k ↦ f k i) k) ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  rw [finset_sum_iSup_monotone s f hf]
  exact iSup_le fun k ↦ (sum_le_tsum s).trans (le_iSup (fun k ↦ ∑' i, f k i) k)

/-- **Exact weighted $L^2$-Parseval identity on the complex unit ball (in `ℝ≥0∞`).** -/
theorem lintegral_norm_sq_weightedBallMeasure_eq_tsum {n : ℕ} {s : ℝ} (hs : -1 < s)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ h (ball 0 1)) :
    ∫⁻ z, ‖h z‖ₑ ^ 2 ∂weightedBallMeasure n s =
      ∑' α : Fin n → ℕ, ‖ballTaylorCoeff h α‖ₑ ^ 2 * ENNReal.ofReal (monomialWeight n s α) := by
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr0 : ∀ k, 0 < r k := fun k ↦ by
    dsimp [r]; have : (0 : ℝ) < k + 2 := by positivity
    rw [sub_pos, div_lt_one this]; linarith
  have hr1 : ∀ k, r k < 1 := fun k ↦ by
    dsimp [r]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < k + 2)]
  have hrmono : Monotone r := fun k₁ k₂ hk ↦ by
    dsimp [r]
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < k₁ + 2)
      (show (k₁ : ℝ) + 2 ≤ k₂ + 2 by exact_mod_cast Nat.add_le_add_right hk 2)]
  have hrlim : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  have hball_iSup : ∀ (g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞),
      (∀ k, AEMeasurable ((ball (0 : EuclideanSpace ℂ (Fin n)) (r k)).indicator g)
        (weightedBallMeasure n s)) →
      (⨆ k, ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) (r k), g z ∂weightedBallMeasure n s) =
        ∫⁻ z, g z ∂weightedBallMeasure n s := fun g hgm ↦ by
    have ht1 : Tendsto (fun k ↦ ∫⁻ z in ball 0 (r k), g z ∂weightedBallMeasure n s) atTop
        (𝓝 (∫⁻ z in ball 0 1, g z ∂weightedBallMeasure n s)) := by
      simp_rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_tendsto_of_tendsto_of_monotone hgm
        (Eventually.of_forall fun z k₁ k₂ hk ↦
          indicator_le_indicator_of_subset (ball_subset_ball (hrmono hk)) (fun _ ↦ bot_le) z)
        (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1
      · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          ((tendsto_order.mp hrlim).1 ‖z‖ (mem_ball_zero_iff.mp hz))
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ by
          rw [indicator_of_mem hz, indicator_of_mem (mem_ball_zero_iff.mpr (hN k hk))]
      · have hnot : ∀ k, (ball (0 : EuclideanSpace ℂ (Fin n)) (r k)).indicator g z = 0 := fun k ↦
          indicator_of_notMem (fun hk ↦ hz (ball_subset_ball (hr1 k).le hk)) g
        simp_rw [indicator_of_notMem hz, hnot]; exact tendsto_const_nhds
    have ht2 : Tendsto (fun k ↦ ∫⁻ z in ball 0 (r k), g z ∂weightedBallMeasure n s) atTop
        (𝓝 (⨆ k, ∫⁻ z in ball 0 (r k), g z ∂weightedBallMeasure n s)) :=
      tendsto_atTop_iSup fun _ _ hk ↦ lintegral_mono_set (ball_subset_ball (hrmono hk))
    have hrest : (weightedBallMeasure n s).restrict (ball 0 1) = weightedBallMeasure n s :=
      Measure.restrict_eq_self_of_ae_mem (ae_mem_ball_weightedBallMeasure n s)
    exact (tendsto_nhds_unique ht2 ht1).trans (by rw [hrest])
  have hLHS := hball_iSup (fun z ↦ ‖h z‖ₑ ^ 2) fun k ↦
    ((aestronglyMeasurable_weightedBallMeasure_of_continuousOn
      hf.continuousOn).eNorm.pow_const 2).indicator measurableSet_ball
  rw [← hLHS]
  simp_rw [fun k ↦ lintegral_norm_sq_ball_r_eq_tsum hs (hr0 k) (hr1 k) hf]
  rw [tsum_iSup_monotone _ fun α k₁ k₂ hk ↦
    mul_le_mul_right (lintegral_mono_set (ball_subset_ball (hrmono hk))) _]
  refine tsum_congr fun α ↦ ?_
  rw [← ENNReal.mul_iSup, ← lintegral_norm_monomial_sq_weightedBallMeasure n hs α]
  congr 1
  exact hball_iSup (fun z ↦ ‖∏ j, z j ^ α j‖ₑ ^ 2) fun k ↦
    ((((by fun_prop : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦
      ∏ j, z j ^ α j)).eNorm.measurable.pow_const 2).indicator measurableSet_ball).aemeasurable)

/-- **Exact $L^2$-membership criterion on the complex unit ball.** -/
theorem memLp_weightedBallMeasure_iff_summable {n : ℕ} {s : ℝ} (hs : -1 < s)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ h (ball 0 1)) :
    MemLp h 2 (weightedBallMeasure n s) ↔
      Summable (fun α : Fin n → ℕ ↦ ‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α) := by
  have haesm := aestronglyMeasurable_weightedBallMeasure_of_continuousOn (s := s) hf.continuousOn
  have hlt : MemLp h 2 (weightedBallMeasure n s) ↔
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂weightedBallMeasure n s < ⊤ := by
    simpa [ENNReal.rpow_two] using
      memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) haesm
  have hnn : ∀ α : Fin n → ℕ, 0 ≤ ‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α :=
    fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
  have hterm : ∀ α : Fin n → ℕ,
      ‖ballTaylorCoeff h α‖ₑ ^ 2 * ENNReal.ofReal (monomialWeight n s α) =
        ENNReal.ofReal (‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α) := fun α ↦ by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlt, lintegral_norm_sq_weightedBallMeasure_eq_tsum hs hf]
  simp_rw [hterm]
  constructor
  · intro hlt'
    have hnn_sum : Summable (fun α ↦ (‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α).toNNReal) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hlt'.ne)
    exact (NNReal.summable_coe.mpr hnn_sum).congr fun α ↦ Real.coe_toNNReal _ (hnn α)
  · exact Summable.tsum_ofReal_lt_top

/-- **Exact weighted Bochner $L^2$-Parseval identity on the complex unit ball.** -/
theorem integral_norm_sq_weightedBallMeasure_eq_tsum {n : ℕ} {s : ℝ} (hs : -1 < s)
    {h : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ h (ball 0 1))
    (hm : MemLp h 2 (weightedBallMeasure n s)) :
    ∫ z, ‖h z‖ ^ 2 ∂weightedBallMeasure n s =
      ∑' α : Fin n → ℕ, ‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α := by
  have hsum := (memLp_weightedBallMeasure_iff_summable hs hf).mp hm
  have hnn : ∀ α : Fin n → ℕ, 0 ≤ ‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α :=
    fun α ↦ mul_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hm.integrable_norm_pow (by norm_num)).aestronglyMeasurable,
    show (∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2) ∂weightedBallMeasure n s) =
      ∫⁻ z, ‖h z‖ₑ ^ 2 ∂weightedBallMeasure n s from
      lintegral_congr fun z ↦ by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)],
    lintegral_norm_sq_weightedBallMeasure_eq_tsum hs hf]
  have hterm : ∀ α : Fin n → ℕ,
      ‖ballTaylorCoeff h α‖ₑ ^ 2 * ENNReal.ofReal (monomialWeight n s α) =
        ENNReal.ofReal (‖ballTaylorCoeff h α‖ ^ 2 * monomialWeight n s α) := fun α ↦ by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ENNReal.toReal_ofReal (tsum_nonneg hnn)]

/-- **Exact weighted $L^2$-inner-product Parseval identity (polarization).** -/
theorem integral_conj_mul_weightedBallMeasure_eq_tsum {n : ℕ} {s : ℝ} (hs : -1 < s)
    {f g : EuclideanSpace ℂ (Fin n) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hfm : MemLp f 2 (weightedBallMeasure n s)) (hgm : MemLp g 2 (weightedBallMeasure n s)) :
    ∫ z, (starRingEnd ℂ) (f z) * g z ∂weightedBallMeasure n s =
      ∑' α : Fin n → ℕ,
        (starRingEnd ℂ) (ballTaylorCoeff f α) * ballTaylorCoeff g α *
          (monomialWeight n s α : ℂ) := by
  have hpol : ∀ u v : ℂ, (starRingEnd ℂ) u * v = (4 : ℂ)⁻¹ *
      ((((‖u + v‖ ^ 2 : ℝ) : ℂ) - ((‖u - v‖ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((‖u + Complex.I * v‖ ^ 2 : ℝ) : ℂ) -
          ((‖u - Complex.I * v‖ ^ 2 : ℝ) : ℂ))) := fun u v ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    apply Complex.ext <;> simp <;> ring
  have hterm : ∀ (u : EuclideanSpace ℂ (Fin n) → ℂ),
      DifferentiableOn ℂ u (ball 0 1) → MemLp u 2 (weightedBallMeasure n s) →
      Integrable (fun z ↦ ((‖u z‖ ^ 2 : ℝ) : ℂ)) (weightedBallMeasure n s) ∧
        Summable (fun α ↦ ((‖ballTaylorCoeff u α‖ ^ 2 * monomialWeight n s α : ℝ) : ℂ)) ∧
        ((∫ z, ‖u z‖ ^ 2 ∂weightedBallMeasure n s : ℝ) : ℂ) =
          ∑' α, ((‖ballTaylorCoeff u α‖ ^ 2 * monomialWeight n s α : ℝ) : ℂ) := fun u hu hmu ↦ by
    have hsu := (memLp_weightedBallMeasure_iff_summable hs hu).mp hmu
    exact ⟨(hmu.integrable_norm_pow (by norm_num)).ofReal, Complex.ofRealCLM.summable hsu, by
      rw [integral_norm_sq_weightedBallMeasure_eq_tsum hs hu hmu, Complex.ofReal_tsum]⟩
  obtain ⟨hi₁, hc₁, he₁⟩ := hterm (f + g) (hf.add hg) (hfm.add hgm)
  obtain ⟨hi₂, hc₂, he₂⟩ := hterm (f - g) (hf.sub hg) (hfm.sub hgm)
  obtain ⟨hi₃, hc₃, he₃⟩ := hterm (f + Complex.I • g)
    (hf.add (hg.const_smul Complex.I)) (hfm.add (hgm.const_smul Complex.I))
  obtain ⟨hi₄, hc₄, he₄⟩ := hterm (f - Complex.I • g)
    (hf.sub (hg.const_smul Complex.I)) (hfm.sub (hgm.const_smul Complex.I))
  have hLHS : ∫ z, (starRingEnd ℂ) (f z) * g z ∂weightedBallMeasure n s = (4 : ℂ)⁻¹ *
      ((((∫ z, ‖(f + g) z‖ ^ 2 ∂weightedBallMeasure n s : ℝ) : ℂ) -
          ((∫ z, ‖(f - g) z‖ ^ 2 ∂weightedBallMeasure n s : ℝ) : ℂ)) -
        Complex.I * (((∫ z, ‖(f + Complex.I • g) z‖ ^ 2 ∂weightedBallMeasure n s : ℝ) : ℂ) -
          ((∫ z, ‖(f - Complex.I • g) z‖ ^ 2 ∂weightedBallMeasure n s : ℝ) : ℂ))) := by
    rw [show (fun z ↦ (starRingEnd ℂ) (f z) * g z) = fun z ↦ (4 : ℂ)⁻¹ *
        ((((‖(f + g) z‖ ^ 2 : ℝ) : ℂ) - ((‖(f - g) z‖ ^ 2 : ℝ) : ℂ)) -
          Complex.I * (((‖(f + Complex.I • g) z‖ ^ 2 : ℝ) : ℂ) -
            ((‖(f - Complex.I • g) z‖ ^ 2 : ℝ) : ℂ))) from funext fun z ↦ hpol (f z) (g z),
      integral_const_mul]
    congr 1
    rw [integral_sub
        (f := fun z ↦ ((‖(f + g) z‖ ^ 2 : ℝ) : ℂ) - ((‖(f - g) z‖ ^ 2 : ℝ) : ℂ))
        (g := fun z ↦ Complex.I * (((‖(f + Complex.I • g) z‖ ^ 2 : ℝ) : ℂ) -
          ((‖(f - Complex.I • g) z‖ ^ 2 : ℝ) : ℂ)))
        (hi₁.sub hi₂) ((hi₃.sub hi₄).const_mul Complex.I),
      integral_sub hi₁ hi₂, integral_const_mul, integral_sub hi₃ hi₄,
      integral_complex_ofReal, integral_complex_ofReal,
      integral_complex_ofReal, integral_complex_ofReal]
  rw [hLHS, he₁, he₂, he₃, he₄, ← hc₁.tsum_sub hc₂, ← hc₃.tsum_sub hc₄, ← tsum_mul_left,
    ← (hc₁.sub hc₂).tsum_sub ((hc₃.sub hc₄).mul_left Complex.I), ← tsum_mul_left]
  refine tsum_congr fun α ↦ ?_
  rw [ballTaylorCoeff_add hf hg α, ballTaylorCoeff_sub hf hg α,
    ballTaylorCoeff_add hf (hg.const_smul Complex.I) α,
    ballTaylorCoeff_sub hf (hg.const_smul Complex.I) α,
    ballTaylorCoeff_const_smul hg Complex.I α, hpol (ballTaylorCoeff f α) (ballTaylorCoeff g α)]
  push_cast; ring

end BallTaylorAndParseval

/-! ### Kernel Weight Summability, Holomorphic Reconstruction, and Non-Vacuity -/

section KernelAndReconstruction

private lemma multinomial_sum_degFinset (n m : ℕ) (x : Fin n → ℝ) :
    ∑ α ∈ degFinset n m, ((m.factorial : ℝ) / (∏ j, (α j).factorial : ℝ)) * ∏ j, x j ^ α j =
      (∑ j : Fin n, x j) ^ m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      have h0 : degFinset 0 0 = {0} := by ext α; simp [mem_degFinset, Subsingleton.elim α 0]
      simp [h0]
    | succ m =>
      have hemp : degFinset 0 (m + 1) = ∅ := by ext α; simp [mem_degFinset]
      simp [hemp]
  | succ n ih =>
    let S := (Finset.range (m + 1)).sigma (fun k ↦ degFinset n (m - k))
    have hbij : ∑ α ∈ degFinset (n + 1) m,
          ((m.factorial : ℝ) / (∏ j, (α j).factorial : ℝ)) * ∏ j, x j ^ α j =
        ∑ p ∈ S, ((m.factorial : ℝ) / ((p.1.factorial : ℝ) * (∏ i, (p.2 i).factorial : ℝ))) *
          (x 0 ^ p.1 * ∏ i, x i.succ ^ p.2 i) := by
      refine Finset.sum_bij (fun α _ ↦ ⟨α 0, fun i ↦ α i.succ⟩) ?_ ?_ ?_ ?_
      · intro α hα
        rw [mem_degFinset, Fin.sum_univ_succ] at hα
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
          mem_degFinset.mpr (by dsimp; omega)⟩
      · intro α₁ _ α₂ _ h; ext j
        refine Fin.cases (congrArg Sigma.fst h) (fun i ↦ ?_) j
        exact congr_fun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) i
      · rintro ⟨k, β⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, mem_degFinset] at hp; dsimp at hp
        exact ⟨Fin.cons k β, mem_degFinset.mpr (by rw [Fin.sum_univ_succ]; simp; omega),
          Sigma.ext rfl (heq_of_eq (by ext i; simp))⟩
      · intro α _; rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rw [hbij, Finset.sum_sigma, Fin.sum_univ_succ, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← ih (m - k) (fun i ↦ x i.succ), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hk_ne : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
    have hmk_ne : ((m - k).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos (m - k))).ne'
    have hβ_ne : (∏ i : Fin n, (β i).factorial : ℝ) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (β i))).ne'
    field_simp [hk_ne, hmk_ne, hβ_ne]; rw [← hchoose]; ring

/-- **Kernel weight summability on the complex unit ball.** -/
theorem summable_norm_monomial_sq_div_monomialWeight {n : ℕ} {s : ℝ} (hs : -1 < s)
    {w : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < 1) :
    Summable (fun α : Fin n → ℕ ↦ ‖∏ j, w j ^ α j‖ ^ 2 / monomialWeight n s α) := by
  have hfac_n : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hGs : 0 < Real.Gamma (s + 1) := Real.Gamma_pos_of_pos (by linarith)
  let a : ℕ → ℝ := fun m ↦
    (Real.Gamma ((n : ℝ) + (m : ℝ) + s + 1) /
      ((n.factorial : ℝ) * Real.Gamma (s + 1) * (m.factorial : ℝ))) * (‖w‖ ^ 2) ^ m
  have ha_nonneg : ∀ m, 0 ≤ a m := fun m ↦ by
    dsimp [a]
    have : 0 < Real.Gamma ((n : ℝ) + (m : ℝ) + s + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m])
    positivity
  have hdeg_sum : ∀ m : ℕ,
      ∑ α ∈ degFinset n m, ‖∏ j, w j ^ α j‖ ^ 2 / monomialWeight n s α = a m := fun m ↦ by
    have hterm : ∀ α ∈ degFinset n m, ‖∏ j, w j ^ α j‖ ^ 2 / monomialWeight n s α =
        (Real.Gamma ((n : ℝ) + (m : ℝ) + s + 1) /
          ((n.factorial : ℝ) * Real.Gamma (s + 1) * (m.factorial : ℝ))) *
          (((m.factorial : ℝ) / (∏ j, (α j).factorial : ℝ)) * ∏ j, (‖w j‖ ^ 2) ^ α j) := by
      intro α hα
      rw [monomialWeight_def, mem_degFinset.mp hα, norm_prod, ← Finset.prod_pow]
      simp_rw [norm_pow, ← pow_mul, mul_comm _ 2, pow_mul]
      have hG : 0 < Real.Gamma ((n : ℝ) + (m : ℝ) + s + 1) :=
        Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m])
      have hfac_α : 0 < (∏ j : Fin n, (α j).factorial : ℝ) :=
        Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α j))
      field_simp [hfac_n.ne', hGs.ne', (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne',
        hfac_α.ne', hG.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      multinomial_sum_degFinset n m (fun j ↦ ‖w j‖ ^ 2), ← EuclideanSpace.norm_sq_eq]
  have ha_summable : Summable a := by
    let r : ℝ := (‖w‖ ^ 2 + 1) / 2
    have hw2_lt : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    refine summable_of_ratio_norm_eventually_le (r := r) (by dsimp [r]; linarith) ?_
    have hlim : Tendsto (fun m : ℕ ↦ ((n : ℝ) + (m : ℝ) + s + 1) / ((m : ℝ) + 1) * ‖w‖ ^ 2)
        atTop (𝓝 (‖w‖ ^ 2)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((n : ℝ) + s) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have h1 : Tendsto (fun m : ℕ ↦ 1 + ((n : ℝ) + s) / ((m : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using tendsto_const_nhds.add h0
      simpa using (h1.congr fun m ↦ by
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hm1]; ring).mul_const (‖w‖ ^ 2)
    filter_upwards [(tendsto_order.mp hlim).2 r (by dsimp [r]; linarith)] with m hm
    rw [Real.norm_of_nonneg (ha_nonneg (m + 1)), Real.norm_of_nonneg (ha_nonneg m)]
    have ha_step : a (m + 1) = (((n : ℝ) + (m : ℝ) + s + 1) / ((m : ℝ) + 1) * ‖w‖ ^ 2) * a m := by
      dsimp only [a]
      rw [show (n : ℝ) + ((m + 1 : ℕ) : ℝ) + s + 1 = ((n : ℝ) + (m : ℝ) + s + 1) + 1 by
            push_cast; ring,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]),
        Nat.factorial_succ, pow_succ]
      push_cast
      field_simp [hfac_n.ne', hGs.ne', (by positivity : (m : ℝ) + 1 ≠ 0),
        (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
    rw [ha_step]; exact mul_le_mul_of_nonneg_right hm.le (ha_nonneg m)
  refine summable_of_sum_le (c := ∑' m, a m)
    (fun α ↦ div_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le) fun F ↦ ?_
  let M := (F.sup fun α ↦ ∑ j, α j) + 1
  have hsub : F ⊆ (Finset.range M).biUnion (degFinset n) := fun α hα ↦
    Finset.mem_biUnion.mpr ⟨∑ j, α j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun α ↦ ∑ j, α j) hα)),
      mem_degFinset.mpr rfl⟩
  calc ∑ α ∈ F, ‖∏ j, w j ^ α j‖ ^ 2 / monomialWeight n s α
      ≤ ∑ α ∈ (Finset.range M).biUnion (degFinset n),
          ‖∏ j, w j ^ α j‖ ^ 2 / monomialWeight n s α :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ ↦
          div_nonneg (sq_nonneg _) (monomialWeight_pos hs α).le
    _ = ∑ m ∈ Finset.range M, a m := by
        rw [Finset.sum_biUnion fun _ _ _ _ h ↦ disjoint_degFinset h]
        exact Finset.sum_congr rfl fun m _ ↦ hdeg_sum m
    _ ≤ ∑' m, a m := ha_summable.sum_le_tsum (Finset.range M) fun m _ ↦ ha_nonneg m

/-- **Holomorphic reconstruction from weighted $\ell^2$ Taylor data.** -/
theorem differentiableOn_tsum_of_summable_mul_monomialWeight {n : ℕ} {s : ℝ} (hs : -1 < s)
    {c : (Fin n → ℕ) → ℂ}
    (hc : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * monomialWeight n s α)) :
    let h : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ∑' α : Fin n → ℕ, c α * ∏ j, z j ^ α j
    DifferentiableOn ℂ h (ball (0 : EuclideanSpace ℂ (Fin n)) 1) ∧
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        HasSum (fun α : Fin n → ℕ ↦ c α * ∏ j, z j ^ α j) (h z)) ∧
      (∀ α : Fin n → ℕ, ballTaylorCoeff h α = c α) ∧
      MemLp h 2 (weightedBallMeasure n s) := by
  intro h
  have hnorm_sum : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      Summable (fun α : Fin n → ℕ ↦ ‖c α * ∏ j, z j ^ α j‖) := fun z hz ↦ by
    have hk := summable_norm_monomial_sq_div_monomialWeight hs (mem_ball_zero_iff.mp hz)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) ((hc.add hk).div_const 2)
    have hw := monomialWeight_pos hs α
    have hsw := Real.sqrt_pos.mpr hw
    have hsq : 0 ≤ (‖c α‖ * Real.sqrt (monomialWeight n s α) -
        ‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) ^ 2 := sq_nonneg _
    have hprod : (‖c α‖ * Real.sqrt (monomialWeight n s α)) *
        (‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) = ‖c α * ∏ j, z j ^ α j‖ := by
      rw [norm_mul]; field_simp [hsw.ne']
    have h1 : (‖c α‖ * Real.sqrt (monomialWeight n s α)) ^ 2 =
        ‖c α‖ ^ 2 * monomialWeight n s α := by rw [mul_pow, Real.sq_sqrt hw.le]
    have h2 : (‖∏ j, z j ^ α j‖ / Real.sqrt (monomialWeight n s α)) ^ 2 =
        ‖∏ j, z j ^ α j‖ ^ 2 / monomialWeight n s α := by rw [div_pow, Real.sq_sqrt hw.le]
    nlinarith
  have hhasSum : ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      HasSum (fun α : Fin n → ℕ ↦ c α * ∏ j, z j ^ α j) (h z) := fun z hz ↦
    (hnorm_sum z hz).of_norm.hasSum
  have hsub_conv : {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} ⊆ monomialConvDomain c := by
    rw [monomialConvDomain_def]
    refine interior_maximal (fun z hz ↦ ?_) (isOpen_euclideanUnitBall n)
    refine (hnorm_sum _ (mem_ball_equiv_symm_iff.mpr hz)).congr fun α ↦ ?_
    change ‖c α * ∏ j, z j ^ α j‖ = ‖(∏ j, z j ^ α j) • c α‖
    rw [smul_eq_mul, mul_comm]
  have hdiff : DifferentiableOn ℂ h (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    have hmaps : MapsTo (EuclideanSpace.equiv (Fin n) ℂ) (ball (0 : EuclideanSpace ℂ (Fin n)) 1)
        {z : Fin n → ℂ | ∑ j, ‖z j‖ ^ 2 < 1} := fun z hz ↦
      mem_ball_equiv_symm_iff.mp (by simpa using hz)
    have hcomp := ((differentiableOn_tsum_monomialConvDomain c).mono hsub_conv).comp
      (EuclideanSpace.equiv (Fin n) ℂ).differentiable.differentiableOn hmaps
    refine hcomp.congr fun z _ ↦ tsum_congr fun α ↦ ?_
    simp only [smul_eq_mul, mul_comm]; rfl
  have hcoeff : ∀ α : Fin n → ℕ, ballTaylorCoeff h α = c α :=
    ballTaylorCoeff_eq_of_hasSum hdiff hhasSum
  exact ⟨hdiff, hhasSum, hcoeff,
    (memLp_weightedBallMeasure_iff_summable hs hdiff).mpr (by simpa only [hcoeff] using hc)⟩

/-- Intended-domain non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` with `s = 0`. -/
theorem exists_nontrivial_weightedBallMeasure_fin_two :
    volume (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) ∧
      ∃ f g : EuclideanSpace ℂ (Fin 2) → ℂ,
        DifferentiableOn ℂ f (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) ∧
        MemLp f 2 (weightedBallMeasure 2 0) ∧ MemLp g 2 (weightedBallMeasure 2 0) ∧
        ∫ z, ‖f z‖ ^ 2 ∂weightedBallMeasure 2 0 = 1 / 3 ∧
        ∫ z, (starRingEnd ℂ) (f z) * g z ∂weightedBallMeasure 2 0 = 0 := by
  have hf_eq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) =
      fun z ↦ ∏ j : Fin 2, z j ^ (Pi.single 0 1 : Fin 2 → ℕ) j := by ext z; simp [Fin.prod_univ_two]
  have hg_eq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1) =
      fun z ↦ ∏ j : Fin 2, z j ^ (Pi.single 1 1 : Fin 2 → ℕ) j := by ext z; simp [Fin.prod_univ_two]
  refine ⟨by simpa [Nat.factorial] using volume_euclideanComplex_ball_eq 2,
    fun z ↦ z 0, fun z ↦ z 1,
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable.differentiableOn,
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable.differentiableOn,
    hf_eq ▸ memLp_monomial_weightedBallMeasure (by norm_num) _,
    hg_eq ▸ memLp_monomial_weightedBallMeasure (by norm_num) _, ?_, ?_⟩
  · have hα : (fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z 0‖ ^ 2) =
        fun z ↦ ‖∏ j : Fin 2, z j ^ (Pi.single 0 1 : Fin 2 → ℕ) j‖ ^ 2 := by
      ext z; simp [Fin.prod_univ_two]
    rw [hα, integral_norm_monomial_sq_weightedBallMeasure 2 (by norm_num) _, monomialWeight_def]
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), add_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, mul_one, Real.Gamma_one]
    rw [show (2 : ℝ) + 1 + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  · have hfun : (fun z : EuclideanSpace ℂ (Fin 2) ↦ (starRingEnd ℂ) (z 0) * z 1) =
        fun z ↦ (∏ j : Fin 2, z j ^ (Pi.single 1 1 : Fin 2 → ℕ) j) *
          (starRingEnd ℂ) (∏ j : Fin 2, z j ^ (Pi.single 0 1 : Fin 2 → ℕ) j) := by
      ext z; simp [Fin.prod_univ_two, mul_comm]
    rw [hfun]
    exact integral_monomial_mul_conj_weightedBallMeasure_eq_zero 0
      (fun h ↦ by have := congr_fun h 0; simp at this)

end KernelAndReconstruction

end Complex


