module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import TauCeti.Analysis.Variational.BoundedSublevels
public import TauCeti.Topology.Semicontinuity.Sequences

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Variational.MinimizingSequence

/-!
# Ricceri's Three Critical Points Theorem

This module develops strict minimax perturbation inequalities, disconnected-sublevel critical point
multiplicity on real Banach spaces via Ekeland's variational principle and the
Ambrosetti--Rabinowitz Mountain Pass theorem, and Ricceri's Three Critical Points Theorem on
reflexive real Banach spaces (B. Ricceri, *On a three critical points theorem*, Arch. Math.
(Basel) 75 (2000), 220--226, Theorem 3).

## Main declarations

- `CalculusOfVariations.bddBelow_range_sub_of_bddBelow_of_bddAbove`,
  `CalculusOfVariations.bddAbove_range_sub`, `CalculusOfVariations.bddAbove_range_iInf_sub`,
  `CalculusOfVariations.bddBelow_range_iSup_sub`, `CalculusOfVariations.iSup_iInf_sub_le`,
  `CalculusOfVariations.le_iInf_iSup_sub`, `CalculusOfVariations.strict_minimax_sub_of_osc_lt`:
  fiber boundedness and preservation of strict minimax gaps under bounded perturbations whose
  oscillation is strictly smaller than the minimax gap.
- `CalculusOfVariations.exists_localMin_and_fderiv_eq_zero_of_isClosed_sublevel`,
  `CalculusOfVariations.exists_two_localMin_of_not_isConnected_sublevel`,
  `CalculusOfVariations.exists_sphere_barrier_of_two_critical_points`,
  `CalculusOfVariations.exists_three_critical_points_of_two_localMin`,
  `CalculusOfVariations.exists_three_critical_points_of_not_isConnected_sublevel`:
  critical-point multiplicity on real Banach spaces from disconnected sublevels and from pairs of
  distinct local minimizers under the Palais--Smale condition.
- `CalculusOfVariations.exists_open_interval_not_isConnected_sublevel`,
  `CalculusOfVariations.exists_open_interval_three_critical_points_of_strict_minimax`,
  `CalculusOfVariations.exists_open_interval_three_critical_points`:
  Ricceri's interval disconnection lemma and Three Critical Points Theorem on reflexive real
  Banach spaces.
- `CalculusOfVariations.exists_ricceri_three_critical_witness`,
  `CalculusOfVariations.not_exists_open_interval_three_critical_points_quad`:
  concrete non-degenerate double-well witness on `EuclideanSpace ℝ (Fin 2)` and quadratic
  sharpness counterexample on `ℝ`.

## References

* Biagio Ricceri, *A multiplicity theorem for a class of nonlocal elliptic equations involving
  even nonlinearities*, arXiv:2607.17969 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace CalculusOfVariations

/-! ### Fiber boundedness and strict minimax under small perturbation -/

section StrictMinimaxPerturbation

variable {X Λ : Type*}

/-- If `x ↦ P x lam` is bounded below and `φ` is bounded above, then `x ↦ P x lam - φ x` is
bounded below. -/
theorem bddBelow_range_sub_of_bddBelow_of_bddAbove {P : X → Λ → ℝ} {φ : X → ℝ} (lam : Λ)
    (hP : BddBelow (range fun x : X ↦ P x lam)) (hφ : BddAbove (range φ)) :
    BddBelow (range fun x : X ↦ P x lam - φ x) := by
  obtain ⟨m, hm⟩ := hP; obtain ⟨M, hM⟩ := hφ
  exact ⟨m - M, by rintro _ ⟨x, rfl⟩; exact sub_le_sub (hm ⟨x, rfl⟩) (hM ⟨x, rfl⟩)⟩

/-- If `lam ↦ P x lam` is bounded above, then `lam ↦ P x lam - φ x` is bounded above. -/
theorem bddAbove_range_sub {P : X → Λ → ℝ} (φ : X → ℝ) (x : X)
    (hP : BddAbove (range fun lam : Λ ↦ P x lam)) :
    BddAbove (range fun lam : Λ ↦ P x lam - φ x) := by
  obtain ⟨M, hM⟩ := hP
  exact ⟨M - φ x, by rintro _ ⟨lam, rfl⟩; exact sub_le_sub_right (hM ⟨lam, rfl⟩) (φ x)⟩

/-- Upper bound for the maximin value of `P x lam - φ x` in terms of `sInf (range φ)`. -/
theorem iSup_iInf_sub_le [Nonempty X] [Nonempty Λ] {P : X → Λ → ℝ} {φ : X → ℝ}
    (hP_x : ∀ lam : Λ, BddBelow (range fun x : X ↦ P x lam))
    (hP_inf : BddAbove (range fun lam : Λ ↦ ⨅ x : X, P x lam))
    (hφ_above : BddAbove (range φ)) (hφ_below : BddBelow (range φ)) :
    (⨆ lam : Λ, ⨅ x : X, (P x lam - φ x)) ≤
      (⨆ lam : Λ, ⨅ x : X, P x lam) - sInf (range φ) := by
  refine ciSup_le fun lam ↦ ?_
  have hsub := bddBelow_range_sub_of_bddBelow_of_bddAbove lam (hP_x lam) hφ_above
  have hle : (⨅ x : X, (P x lam - φ x)) + sInf (range φ) ≤ ⨅ x : X, P x lam :=
    le_ciInf fun x ↦ by linarith [ciInf_le hsub x, csInf_le hφ_below (mem_range_self x)]
  linarith [le_ciSup hP_inf lam]

/-- Upper boundedness of `lam ↦ ⨅ x : X, (P x lam - φ x)` under fiber boundedness of `P` and
boundedness of `φ`. -/
theorem bddAbove_range_iInf_sub [Nonempty X] {P : X → Λ → ℝ} {φ : X → ℝ}
    (hP_x : ∀ lam : Λ, BddBelow (range fun x : X ↦ P x lam))
    (hP_inf : BddAbove (range fun lam : Λ ↦ ⨅ x : X, P x lam))
    (hφ_above : BddAbove (range φ)) (hφ_below : BddBelow (range φ)) :
    BddAbove (range fun lam : Λ ↦ ⨅ x : X, (P x lam - φ x)) := by
  obtain ⟨M, hM⟩ := hP_inf
  refine ⟨M - sInf (range φ), ?_⟩
  rintro _ ⟨lam, rfl⟩
  have hsub := bddBelow_range_sub_of_bddBelow_of_bddAbove lam (hP_x lam) hφ_above
  have hle : (⨅ x : X, (P x lam - φ x)) + sInf (range φ) ≤ ⨅ x : X, P x lam :=
    le_ciInf fun x ↦ by linarith [ciInf_le hsub x, csInf_le hφ_below (mem_range_self x)]
  linarith [hM (mem_range_self lam)]

/-- Lower bound for the minimax value of `P x lam - φ x` in terms of `sSup (range φ)`. -/
theorem le_iInf_iSup_sub [Nonempty X] [Nonempty Λ] {P : X → Λ → ℝ} {φ : X → ℝ}
    (hP_lam : ∀ x : X, BddAbove (range fun lam : Λ ↦ P x lam))
    (hP_sup : BddBelow (range fun x : X ↦ ⨆ lam : Λ, P x lam))
    (hφ_above : BddAbove (range φ)) :
    (⨅ x : X, ⨆ lam : Λ, P x lam) - sSup (range φ) ≤
      ⨅ x : X, ⨆ lam : Λ, (P x lam - φ x) := by
  refine le_ciInf fun x ↦ ?_
  have hsub := bddAbove_range_sub φ x (hP_lam x)
  have hle : (⨆ lam : Λ, P x lam) ≤ (⨆ lam : Λ, (P x lam - φ x)) + sSup (range φ) :=
    ciSup_le fun lam ↦ by linarith [le_ciSup hsub lam, le_csSup hφ_above (mem_range_self x)]
  linarith [ciInf_le hP_sup x]

/-- Lower boundedness of `x ↦ ⨆ lam : Λ, (P x lam - φ x)` under fiber boundedness of `P` and
boundedness of `φ`. -/
theorem bddBelow_range_iSup_sub [Nonempty Λ] {P : X → Λ → ℝ} {φ : X → ℝ}
    (hP_lam : ∀ x : X, BddAbove (range fun lam : Λ ↦ P x lam))
    (hP_sup : BddBelow (range fun x : X ↦ ⨆ lam : Λ, P x lam))
    (hφ_above : BddAbove (range φ)) :
    BddBelow (range fun x : X ↦ ⨆ lam : Λ, (P x lam - φ x)) := by
  obtain ⟨m, hm⟩ := hP_sup
  refine ⟨m - sSup (range φ), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hsub := bddAbove_range_sub φ x (hP_lam x)
  have hle : (⨆ lam : Λ, P x lam) ≤ (⨆ lam : Λ, (P x lam - φ x)) + sSup (range φ) :=
    ciSup_le fun lam ↦ by linarith [le_ciSup hsub lam, le_csSup hφ_above (mem_range_self x)]
  linarith [hm (mem_range_self x)]

/-- **Strict minimax inequality under small oscillation perturbation.** If the oscillation
`sSup (range φ) - sInf (range φ)` of a bounded function `φ : X → ℝ` is strictly smaller than the
minimax gap `(⨅ x : X, ⨆ lam : Λ, P x lam) - (⨆ lam : Λ, ⨅ x : X, P x lam)`, then `P x lam - φ x`
still satisfies the strict minimax inequality. -/
theorem strict_minimax_sub_of_osc_lt [Nonempty X] [Nonempty Λ] {P : X → Λ → ℝ} {φ : X → ℝ}
    (hP_x : ∀ lam : Λ, BddBelow (range fun x : X ↦ P x lam))
    (hP_lam : ∀ x : X, BddAbove (range fun lam : Λ ↦ P x lam))
    (hP_inf : BddAbove (range fun lam : Λ ↦ ⨅ x : X, P x lam))
    (hP_sup : BddBelow (range fun x : X ↦ ⨆ lam : Λ, P x lam))
    (hφ_above : BddAbove (range φ)) (hφ_below : BddBelow (range φ))
    (hosc : sSup (range φ) - sInf (range φ) <
      (⨅ x : X, ⨆ lam : Λ, P x lam) - (⨆ lam : Λ, ⨅ x : X, P x lam)) :
    (⨆ lam : Λ, ⨅ x : X, (P x lam - φ x)) < ⨅ x : X, ⨆ lam : Λ, (P x lam - φ x) := by
  linarith [iSup_iInf_sub_le hP_x hP_inf hφ_above hφ_below, le_iInf_iSup_sub hP_lam hP_sup hφ_above]

end StrictMinimaxPerturbation

/-! ### Disconnected sublevels and three critical points on Banach spaces -/

section SublevelMultiplicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_fderiv_le_of_ball_ekeland {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {y : E} {r γ : ℝ}
    (hr : 0 < r) (hγ : 0 ≤ γ) (hek : ∀ z ∈ ball y r, z ≠ y → φ y ≤ φ z + γ * dist z y) :
    ‖fderiv ℝ φ y‖ ≤ γ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hγ fun v hv ↦ ?_
  have hdir (w : E) (hw : ‖w‖ ≤ 1) : fderiv ℝ φ y w ≤ γ := by
    by_cases hw0 : w = 0
    · simp [hw0, hγ]
    · let t : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℝ) + 1)
      have ht_pos (n : ℕ) : 0 < t n := div_pos (half_pos hr) (by positivity)
      have ht_lim : Tendsto t atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hderiv : HasDerivAt (fun s : ℝ ↦ φ (y - s • w)) (fderiv ℝ φ y (-w)) 0 :=
        (by simpa using (hφ.differentiable one_ne_zero y).hasFDerivAt :
          HasFDerivAt φ (fderiv ℝ φ y) (y - (0 : ℝ) • w)).comp_hasDerivAt 0
          (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_sub y)
      have hslope : Tendsto (fun n : ℕ ↦ (φ (y - t n • w) - φ y) / t n) atTop
          (𝓝 (fderiv ℝ φ y (-w))) :=
        (hderiv.tendsto_slope_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ht_lim (Eventually.of_forall fun n ↦ (ht_pos n).ne'))).congr fun n ↦ by
          simp only [Function.comp_def, zero_add, zero_smul, sub_zero, smul_eq_mul, inv_mul_eq_div]
      have hslope_pos : Tendsto (fun n : ℕ ↦ (φ y - φ (y - t n • w)) / t n) atTop
          (𝓝 (fderiv ℝ φ y w)) := by
        have hneg := hslope.neg
        rw [← map_neg (fderiv ℝ φ y), neg_neg] at hneg
        exact hneg.congr fun n ↦ by rw [← neg_div, neg_sub]
      refine le_of_tendsto' hslope_pos fun n ↦ ?_
      have htn_lt : t n < r := by
        linarith [div_le_self (half_pos hr).le
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)]
      have hz_ball : y - t n • w ∈ ball y r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (ht_pos n)]
        exact (mul_le_of_le_one_right (ht_pos n).le hw).trans_lt htn_lt
      have hstep := hek (y - t n • w) hz_ball
        (fun h ↦ smul_ne_zero (ht_pos n).ne' hw0 (sub_eq_self.mp h))
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (ht_pos n)] at hstep
      have hmul : γ * (t n * ‖w‖) ≤ γ * t n :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (ht_pos n).le hw) hγ
      exact (div_le_iff₀ (ht_pos n)).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_le]
  have hneg := hdir (-v) (by simpa using hv.le)
  rw [map_neg] at hneg
  exact ⟨by linarith, hdir v hv.le⟩

private lemma tendsto_min_inv_sq_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ min a (((n : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ √(min a (((n : ℝ) + 1)⁻¹ ^ 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ ↦ min a (((n : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (lt_min ha (sq_pos_of_pos (inv_pos.mpr (by positivity)))).le)
      (fun _ ↦ min_le_right _ _) (by simpa using h1.pow 2)
  exact ⟨hlim, by simpa only [Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hlim⟩

private lemma shift_isPalaisSmale {φ : E → ℝ} (hps : TauCeti.IsPalaisSmale φ) (x₀ : E) :
    TauCeti.IsPalaisSmale (fun u : E ↦ φ (x₀ + u) - φ x₀) := by
  rw [TauCeti.isPalaisSmale_iff]
  intro c u hu
  rw [TauCeti.isPalaisSmaleSeqAt_iff] at hu
  have hval : Tendsto (φ ∘ fun n ↦ x₀ + u n) atTop (𝓝 (c + φ x₀)) :=
    (hu.1.add_const (φ x₀)).congr fun n ↦ by simp
  have hdf : Tendsto (fun n ↦ ‖fderiv ℝ φ (x₀ + u n)‖) atTop (𝓝 0) :=
    hu.2.congr fun n ↦ by rw [fderiv_sub_const, fderiv_comp_add_left]
  obtain ⟨z, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp (hps (c + φ x₀))
    (fun n ↦ x₀ + u n) (TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨hval, hdf⟩)
  exact ⟨z - x₀, σ, hσ, (hlim.sub_const x₀).congr fun k ↦ by simp⟩

variable [CompleteSpace E]

/-- If `U ⊆ E` is open, `C = {x | φ x ≤ c} ∩ U` is closed and nonempty, and `φ : E → ℝ` is `C^1`,
bounded below, and satisfies the Palais--Smale condition, then `φ` attains a local minimum in `C`
which is a critical point of `φ`. -/
theorem exists_localMin_and_fderiv_eq_zero_of_isClosed_sublevel {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdd : BddBelow (range φ)) (hps : TauCeti.IsPalaisSmale φ) {c : ℝ} {U : Set E}
    (hU : IsOpen U) (hC_closed : IsClosed ({x : E | φ x ≤ c} ∩ U))
    (hC_ne : ({x : E | φ x ≤ c} ∩ U).Nonempty) :
    ∃ x₀ ∈ {x : E | φ x ≤ c} ∩ U, IsLocalMin φ x₀ ∧ fderiv ℝ φ x₀ = 0 := by
  let C : Set E := {x : E | φ x ≤ c} ∩ U
  have hbdd_C : BddBelow (φ '' C) := hbdd.mono (image_subset_range φ C)
  let m : ℝ := sInf (φ '' C)
  obtain ⟨x_init, hx_init⟩ := hC_ne
  have hm_le : m ≤ c := (csInf_le hbdd_C (mem_image_of_mem φ hx_init)).trans hx_init.1
  rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
  · let ε : ℕ → ℝ := fun n ↦ min ((c - m) / 2) (((n : ℝ) + 1)⁻¹ ^ 2)
    have hε_pos (n : ℕ) : 0 < ε n :=
      lt_min (half_pos (sub_pos.mpr hm_lt)) (sq_pos_of_pos (inv_pos.mpr (by positivity)))
    obtain ⟨hε_lim, hsqrt_lim⟩ := tendsto_min_inv_sq_zero (half_pos (sub_pos.mpr hm_lt))
    have hopen : IsOpen (U ∩ {z : E | φ z < c}) :=
      hU.inter (isOpen_lt hφ.continuous continuous_const)
    have hex (n : ℕ) : ∃ y ∈ C, φ y ≤ m + ε n ∧ ‖fderiv ℝ φ y‖ ≤ √(ε n) := by
      obtain ⟨y₀, hy₀_approx, -⟩ := TauCeti.exists_isApproxMinOn ⟨x_init, hx_init⟩ hbdd_C (hε_pos n)
      obtain ⟨y, hyC, hyle, -, hstrict⟩ := TauCeti.ekeland_on_isClosed hC_closed
        (hφ.continuous.lowerSemicontinuous.lowerSemicontinuousOn C) hbdd_C
        (hε_pos n) (Real.sqrt_pos.mpr (hε_pos n)) hy₀_approx.1 hy₀_approx.2
      rw [Real.div_sqrt] at hyle
      have hym : φ y ≤ m + ε n := by
        have hy₀m : φ y₀ ≤ m + ε n := hy₀_approx.2
        nlinarith [Real.sqrt_pos.mpr (hε_pos n), @dist_nonneg _ _ y y₀]
      have hy_lt_c : φ y < c := by linarith [show ε n ≤ (c - m) / 2 from min_le_left _ _]
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen y ⟨hyC.2, mem_ofPred_eq.mpr hy_lt_c⟩
      refine ⟨y, hyC, hym, norm_fderiv_le_of_ball_ekeland (r := r) hφ hr_pos
        (Real.sqrt_nonneg _) fun z hz hzy ↦ ?_⟩
      have hz_mem := hr_sub hz
      have hlt := hstrict z ⟨mem_ofPred_eq.mpr (mem_ofPred_eq.mp hz_mem.2).le, hz_mem.1⟩ hzy
      rw [Real.div_sqrt] at hlt
      exact hlt.le
    choose y hyC hy_val hy_df using hex
    have hy_ps : TauCeti.IsPalaisSmaleSeqAt φ m y := by
      rw [TauCeti.isPalaisSmaleSeqAt_iff]
      exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using (tendsto_const_nhds (x := m)).add hε_lim)
        (fun n ↦ csInf_le hbdd_C (mem_image_of_mem φ (hyC n))) hy_val,
        squeeze_zero (fun _ ↦ norm_nonneg _) hy_df hsqrt_lim⟩
    obtain ⟨x₀, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp (hps m) y hy_ps
    have hx₀C : x₀ ∈ C := hC_closed.isSeqClosed (fun k ↦ hyC (σ k)) hlim
    have hφx₀ : φ x₀ = m :=
      tendsto_nhds_unique ((hφ.continuous.tendsto x₀).comp hlim) (hy_ps.comp_strictMono hσ).1
    have hdfx₀ : fderiv ℝ φ x₀ = 0 := norm_eq_zero.mp <|
      tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).norm.tendsto x₀).comp hlim)
        (hy_ps.comp_strictMono hσ).2
    have hloc : IsLocalMin φ x₀ := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [hopen.mem_nhds ⟨hx₀C.2, mem_ofPred_eq.mpr (hφx₀ ▸ hm_lt)⟩] with z hz
      rw [hφx₀]
      exact csInf_le hbdd_C
        (mem_image_of_mem φ ⟨mem_ofPred_eq.mpr (mem_ofPred_eq.mp hz.2).le, hz.1⟩)
    exact ⟨x₀, hx₀C, hloc, hdfx₀⟩
  · have hx_eq : φ x_init = c :=
      le_antisymm hx_init.1 (hm_eq ▸ csInf_le hbdd_C (mem_image_of_mem φ hx_init))
    have hloc : IsLocalMin φ x_init := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [hU.mem_nhds hx_init.2] with z hz
      by_cases hzc : φ z ≤ c
      · linarith [show m ≤ φ z from csInf_le hbdd_C (mem_image_of_mem φ ⟨hzc, hz⟩)]
      · push Not at hzc; linarith
    exact ⟨x_init, hx_init, hloc, hloc.fderiv_eq_zero⟩

/-- If `{x : E | φ x ≤ c}` is nonempty and not connected, and `φ : E → ℝ` is `C^1`, bounded below,
and satisfies the Palais--Smale condition, then `φ` admits two distinct local minimizers in
`{x : E | φ x ≤ c}` which are critical points of `φ`. -/
theorem exists_two_localMin_of_not_isConnected_sublevel {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdd : BddBelow (range φ)) (hps : TauCeti.IsPalaisSmale φ) {c : ℝ}
    (hS_ne : {x : E | φ x ≤ c}.Nonempty) (hS_nconn : ¬ IsConnected {x : E | φ x ≤ c}) :
    ∃ x₁ x₂ : E, x₁ ≠ x₂ ∧ φ x₁ ≤ c ∧ φ x₂ ≤ c ∧ IsLocalMin φ x₁ ∧ IsLocalMin φ x₂ ∧
      fderiv ℝ φ x₁ = 0 ∧ fderiv ℝ φ x₂ = 0 := by
  let S : Set E := {x : E | φ x ≤ c}
  have hS_closed : IsClosed S := isClosed_Iic.preimage hφ.continuous
  have hnot_pre : ¬ IsPreconnected S := fun hp ↦ hS_nconn ⟨hS_ne, hp⟩
  rw [IsPreconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨U, V, hU, hV, hSUV, hSU_ne, hSV_ne, hdisj_empty⟩ := hnot_pre
  have hdisj : Disjoint (S ∩ U) (S ∩ V) := by
    rw [disjoint_iff_inter_eq_empty]
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hxS, hxU⟩, ⟨-, hxV⟩⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj_empty x ⟨hxS, hxU, hxV⟩
  have hSU_eq : S ∩ U = S \ V := by
    ext x; simp only [mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hxS, hxU⟩ ↦ ⟨hxS, fun hxV ↦ disjoint_left.mp hdisj ⟨hxS, hxU⟩ ⟨hxS, hxV⟩⟩,
      fun ⟨hxS, hxV⟩ ↦ ⟨hxS, (hSUV hxS).resolve_right hxV⟩⟩
  have hSV_eq : S ∩ V = S \ U := by
    ext x; simp only [mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hxS, hxV⟩ ↦ ⟨hxS, fun hxU ↦ disjoint_left.mp hdisj ⟨hxS, hxU⟩ ⟨hxS, hxV⟩⟩,
      fun ⟨hxS, hxU⟩ ↦ ⟨hxS, (hSUV hxS).resolve_left hxU⟩⟩
  obtain ⟨x₁, hx₁, hloc₁, hdf₁⟩ := exists_localMin_and_fderiv_eq_zero_of_isClosed_sublevel hφ hbdd
    hps hU (hSU_eq ▸ hS_closed.sdiff hV) hSU_ne
  obtain ⟨x₂, hx₂, hloc₂, hdf₂⟩ := exists_localMin_and_fderiv_eq_zero_of_isClosed_sublevel hφ hbdd
    hps hV (hSV_eq ▸ hS_closed.sdiff hU) hSV_ne
  exact ⟨x₁, x₂, fun heq ↦ disjoint_left.mp hdisj hx₁ (heq ▸ hx₂),
    hx₁.1, hx₂.1, hloc₁, hloc₂, hdf₁, hdf₂⟩

/-- If `x₁ ≠ x₂` and `φ` has no third critical point at level `φ x₁` around a local minimizer
`x₁` of a `C^1` Palais--Smale functional `φ : E → ℝ`, then `φ` has a strict sphere barrier around
`x₁` of arbitrarily small radius `r < R`. -/
theorem exists_sphere_barrier_of_two_critical_points {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hps : TauCeti.IsPalaisSmale φ) {x₁ x₂ : E} (hx₁₂ : x₁ ≠ x₂) (hloc₁ : IsLocalMin φ x₁)
    (hno3 : ∀ x₃ : E, x₃ ≠ x₁ → x₃ ≠ x₂ → φ x₃ = φ x₁ → fderiv ℝ φ x₃ ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ r α : ℝ, 0 < r ∧ r < R ∧ 0 < α ∧ ∀ z : E, ‖z - x₁‖ = r → φ x₁ + α ≤ φ z := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hloc₁
  have hdist₁₂ : 0 < ‖x₂ - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁₂.symm)
  let r : ℝ := min (R / 2) (min (δ₀ / 2) (‖x₂ - x₁‖ / 3))
  have hr_pos : 0 < r := lt_min (half_pos hR) (lt_min (half_pos hδ₀_pos) (by positivity))
  have hr_lt_R : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hr_half_δ₀ : (3 / 2) * r < δ₀ := by
    linarith [show r ≤ δ₀ / 2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hr_half_dist : (3 / 2) * r < ‖x₂ - x₁‖ := by
    linarith [show r ≤ ‖x₂ - x₁‖ / 3 from (min_le_right _ _).trans (min_le_right _ _)]
  let A : Set E := {z : E | r / 2 ≤ dist z x₁ ∧ dist z x₁ ≤ (3 / 2) * r}
  let Sr : Set E := {z : E | dist z x₁ = r}
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hSr_sub_A : Sr ⊆ A := fun z hz ↦ by
    simp only [Sr, mem_ofPred_eq] at hz
    simp only [A, mem_ofPred_eq, hz]; constructor <;> linarith
  have hSr_ne : Sr.Nonempty := by
    refine ⟨x₁ + (r / ‖x₂ - x₁‖) • (x₂ - x₁), ?_⟩
    simp only [Sr, mem_ofPred_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr_pos hdist₁₂), div_mul_cancel₀ _ hdist₁₂.ne']
  have hA_ge : ∀ z ∈ A, φ x₁ ≤ φ z := fun z hz ↦ hδ₀ (hz.2.trans_lt hr_half_δ₀)
  have hbdd_A : BddBelow (φ '' A) := ⟨φ x₁, by rintro _ ⟨z, hz, hfz⟩; exact hfz ▸ hA_ge z hz⟩
  have hbdd_Sr : BddBelow (φ '' Sr) := hbdd_A.mono (image_mono hSr_sub_A)
  let m : ℝ := sInf (φ '' Sr)
  have hm_ge : φ x₁ ≤ m :=
    le_csInf (hSr_ne.image φ) fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ hA_ge z (hSr_sub_A hz)
  have hm_gt : φ x₁ < m := by
    refine lt_of_le_of_ne hm_ge fun heq ↦ ?_
    let ε : ℕ → ℝ := fun n ↦ min ((r / 4) ^ 2) (((n : ℝ) + 1)⁻¹ ^ 2)
    have hε_pos (n : ℕ) : 0 < ε n :=
      lt_min (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (inv_pos.mpr (by positivity)))
    obtain ⟨hε_lim, hsqrt_lim⟩ :=
      tendsto_min_inv_sq_zero (sq_pos_of_pos (by positivity : 0 < r / 4))
    have hsqrt_le (n : ℕ) : √(ε n) ≤ r / 4 :=
      (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have hex (n : ℕ) : ∃ w ∈ A, φ x₁ ≤ φ w ∧ φ w ≤ φ x₁ + ε n ∧ ‖fderiv ℝ φ w‖ ≤ √(ε n) := by
      obtain ⟨_, ⟨z₀, hz₀_Sr, rfl⟩, hz₀_lt⟩ :=
        exists_lt_of_csInf_lt (hSr_ne.image φ) (heq ▸ lt_add_of_pos_right (φ x₁) (hε_pos n))
      have hz₀_A : z₀ ∈ A := hSr_sub_A hz₀_Sr
      have hz₀_approx : φ z₀ ≤ sInf (φ '' A) + ε n := by
        have h1 : φ x₁ ≤ sInf (φ '' A) :=
          le_csInf ((hSr_ne.mono hSr_sub_A).image φ) fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ hA_ge z hz
        linarith
      obtain ⟨w, hwA, hwle, hwdist, hstrict⟩ := TauCeti.ekeland_on_isClosed hA_closed
        (hφ.continuous.lowerSemicontinuous.lowerSemicontinuousOn A) hbdd_A
        (hε_pos n) (Real.sqrt_pos.mpr (hε_pos n)) hz₀_A hz₀_approx
      rw [Real.div_sqrt] at hwle
      have hwm : φ w ≤ φ x₁ + ε n := by
        nlinarith [Real.sqrt_pos.mpr (hε_pos n), @dist_nonneg _ _ w z₀]
      have hball_A : ball w (r / 4) ⊆ A := by
        intro z hz
        have hzw : dist z w < r / 4 := mem_ball.mp hz
        have hz₀_dist : dist z₀ x₁ = r := hz₀_Sr
        have hw_dist : dist w z₀ ≤ r / 4 := hwdist.trans (hsqrt_le n)
        have htri1 : dist z x₁ ≤ dist z w + (dist w z₀ + dist z₀ x₁) :=
          (dist_triangle z w x₁).trans (add_le_add_right (dist_triangle w z₀ x₁) _)
        have htri2 : dist z₀ x₁ ≤ dist z₀ w + (dist w z + dist z x₁) :=
          (dist_triangle z₀ w x₁).trans (add_le_add_right (dist_triangle w z x₁) _)
        rw [dist_comm z₀ w, dist_comm w z] at htri2
        exact ⟨by linarith, by linarith⟩
      refine ⟨w, hwA, hA_ge w hwA, hwm, norm_fderiv_le_of_ball_ekeland (r := r / 4) hφ
        (by positivity) (Real.sqrt_nonneg _) fun z hz hzw ↦ ?_⟩
      have hlt := hstrict z (hball_A hz) hzw
      rw [Real.div_sqrt] at hlt
      exact hlt.le
    choose w hwA hw_ge hw_le hw_df using hex
    have hw_ps : TauCeti.IsPalaisSmaleSeqAt φ (φ x₁) w := by
      rw [TauCeti.isPalaisSmaleSeqAt_iff]
      exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using (tendsto_const_nhds (x := φ x₁)).add hε_lim) hw_ge hw_le,
        squeeze_zero (fun _ ↦ norm_nonneg _) hw_df hsqrt_lim⟩
    obtain ⟨x₃, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp (hps (φ x₁)) w hw_ps
    have hx₃A : x₃ ∈ A := hA_closed.isSeqClosed (fun k ↦ hwA (σ k)) hlim
    have hφx₃ : φ x₃ = φ x₁ :=
      tendsto_nhds_unique ((hφ.continuous.tendsto x₃).comp hlim) (hw_ps.comp_strictMono hσ).1
    have hdf₃ : fderiv ℝ φ x₃ = 0 := norm_eq_zero.mp <|
      tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).norm.tendsto x₃).comp hlim)
        (hw_ps.comp_strictMono hσ).2
    have hx₃_ne₁ : x₃ ≠ x₁ := fun h1 ↦ by
      have hd : r / 2 ≤ dist x₃ x₁ := hx₃A.1; rw [h1, dist_self] at hd; linarith
    have hx₃_ne₂ : x₃ ≠ x₂ := fun h2 ↦ by
      have hd : dist x₃ x₁ ≤ (3 / 2) * r := hx₃A.2; rw [h2, dist_eq_norm] at hd; linarith
    exact hno3 x₃ hx₃_ne₁ hx₃_ne₂ hφx₃ hdf₃
  refine ⟨r, m - φ x₁, hr_pos, hr_lt_R, sub_pos.mpr hm_gt, fun z hz ↦ ?_⟩
  have hz_Sr : z ∈ Sr := by simp only [Sr, mem_ofPred_eq, dist_eq_norm, hz]
  linarith [csInf_le hbdd_Sr (mem_image_of_mem φ hz_Sr)]

/-- **Segment-bounded Mountain Pass multiplicity.** If a `C^1` Palais--Smale functional
`φ : E → ℝ` on a real Banach space `E` admits two distinct local minimizers `x₁ ≠ x₂` and
satisfies `φ ((1 - t) • x₁ + t • x₂) ≤ M` for all `t ∈ [0, 1]`, then `φ` admits a third critical
point `x₃` distinct from `x₁` and `x₂` with `φ x₃ ≤ M`. -/
theorem exists_three_critical_points_of_two_localMin_le_segment {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hps : TauCeti.IsPalaisSmale φ) {x₁ x₂ : E} (hx₁₂ : x₁ ≠ x₂) (hloc₁ : IsLocalMin φ x₁)
    (hloc₂ : IsLocalMin φ x₂) {M : ℝ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ ((1 - t) • x₁ + t • x₂) ≤ M) :
    ∃ x₃ : E, x₃ ≠ x₁ ∧ x₃ ≠ x₂ ∧ fderiv ℝ φ x₃ = 0 ∧ φ x₃ ≤ M := by
  by_cases hbound : ∃ x₃ : E, x₃ ≠ x₁ ∧ x₃ ≠ x₂ ∧ fderiv ℝ φ x₃ = 0 ∧ φ x₃ ≤ M
  · exact hbound
  · push Not at hbound
    have hx₁_M : φ x₁ ≤ M := by simpa using hseg 0 le_rfl zero_le_one
    have hx₂_M : φ x₂ ≤ M := by simpa using hseg 1 zero_le_one le_rfl
    have hstep {y₁ y₂ : E} (hy₁₂ : y₁ ≠ y₂)
        (hpair : (y₁ = x₁ ∧ y₂ = x₂) ∨ (y₁ = x₂ ∧ y₂ = x₁))
        (hloc : IsLocalMin φ y₁) (hy₁_M : φ y₁ ≤ M) (hle : φ y₂ ≤ φ y₁)
        (hy_seg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ (y₁ + t • (y₂ - y₁)) ≤ M) :
        ∃ x₃ : E, x₃ ≠ x₁ ∧ x₃ ≠ x₂ ∧ fderiv ℝ φ x₃ = 0 ∧ φ x₃ ≤ M := by
      have hdist : 0 < ‖y₂ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy₁₂.symm)
      obtain ⟨r, α, hr_pos, hr_lt, hα_pos, hbarrier⟩ :=
        exists_sphere_barrier_of_two_critical_points hφ hps hy₁₂ hloc
          (fun z hz₁ hz₂ hφz hdfz ↦ by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact not_le_of_gt (hbound z hz₁ hz₂ hdfz) (hφz ▸ hy₁_M)
            · exact not_le_of_gt (hbound z hz₂ hz₁ hdfz) (hφz ▸ hy₁_M))
          (half_pos hdist)
      let ψ : E → ℝ := fun u ↦ φ (y₁ + u) - φ y₁
      let e : E := y₂ - y₁
      have hψ_diff : ContDiff ℝ 1 ψ := by dsimp only [ψ]; fun_prop
      have hψ_ps : TauCeti.IsPalaisSmale ψ := shift_isPalaisSmale hps y₁
      have hmp : TauCeti.HasMountainPassGeometry ψ e r α := by
        refine ⟨hr_pos, hα_pos, hr_lt.trans (half_lt_self hdist), by simp [ψ], ?_, fun u hu ↦ ?_⟩
        · dsimp only [ψ, e]; rw [add_sub_cancel]; linarith
        · dsimp only [ψ]
          have hnorm : ‖(y₁ + u) - y₁‖ = r := by simpa only [add_sub_cancel_left] using hu
          linarith [hbarrier (y₁ + u) hnorm]
      obtain ⟨u₃, hu₃_zero, hu₃_e, hψu₃, hdf_u₃⟩ :=
        hmp.exists_critical_point_of_isPalaisSmale hψ_diff hψ_ps
      have hlevel_le : TauCeti.originMountainPassLevel ψ e ≤ M - φ y₁ := by
        have hle_path := TauCeti.mountainPassLevel_le_pathSupremum hψ_diff.continuous
          (TauCeti.straightLinePath_mem_mountainPassPaths e)
        have hpath_le : TauCeti.pathSupremum ψ (TauCeti.straightLinePath e) ≤ M - φ y₁ := by
          have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
          rw [TauCeti.pathSupremum_le_iff hψ_diff.continuous]
          intro t
          dsimp only [ψ]
          rw [TauCeti.straightLinePath_apply]
          linarith [hy_seg t.val t.property.1 t.property.2]
        exact hle_path.trans hpath_le
      have hfd : fderiv ℝ φ (y₁ + u₃) = 0 := by
        have hcomp : fderiv ℝ ψ u₃ = fderiv ℝ φ (y₁ + u₃) := by
          rw [fderiv_sub_const, fderiv_comp_add_left]
        rwa [hcomp] at hdf_u₃
      have hφ_x₃ : φ (y₁ + u₃) ≤ M := by
        dsimp only [ψ] at hψu₃
        linarith
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨y₁ + u₃, fun h1 ↦ hu₃_zero (add_eq_left.mp h1),
          fun h2 ↦ hu₃_e (eq_sub_of_add_eq' h2), hfd, hφ_x₃⟩
      · exact ⟨y₁ + u₃, fun h2 ↦ hu₃_e (eq_sub_of_add_eq' h2),
          fun h1 ↦ hu₃_zero (add_eq_left.mp h1), hfd, hφ_x₃⟩
    rcases le_total (φ x₂) (φ x₁) with h21 | h12
    · exact hstep hx₁₂ (Or.inl ⟨rfl, rfl⟩) hloc₁ hx₁_M h21 fun t ht0 ht1 ↦ by
        have hcomb : x₁ + t • (x₂ - x₁) = (1 - t) • x₁ + t • x₂ := by module
        rw [hcomb]; exact hseg t ht0 ht1
    · exact hstep hx₁₂.symm (Or.inr ⟨rfl, rfl⟩) hloc₂ hx₂_M h12 fun t ht0 ht1 ↦ by
        have hcomb : x₂ + t • (x₁ - x₂) = (1 - (1 - t)) • x₁ + (1 - t) • x₂ := by module
        rw [hcomb]; exact hseg (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0)

/-- **Mountain Pass multiplicity from two distinct local minimizers.** If a `C^1` Palais--Smale
functional `φ : E → ℝ` on a real Banach space `E` admits two distinct local minimizers `x₁ ≠ x₂`,
then `φ` admits a third critical point `x₃` distinct from `x₁` and `x₂`. -/
theorem exists_three_critical_points_of_two_localMin {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hps : TauCeti.IsPalaisSmale φ) {x₁ x₂ : E} (hx₁₂ : x₁ ≠ x₂) (hloc₁ : IsLocalMin φ x₁)
    (hloc₂ : IsLocalMin φ x₂) :
    ∃ x₃ : E, x₃ ≠ x₁ ∧ x₃ ≠ x₂ ∧ fderiv ℝ φ x₃ = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (show Continuous (fun t : ℝ ↦ φ ((1 - t) • x₁ + t • x₂)) by
      have := hφ.continuous; fun_prop).continuousOn
  obtain ⟨x₃, hx₁₃, hx₂₃, hdf₃, -⟩ := exists_three_critical_points_of_two_localMin_le_segment
    hφ hps hx₁₂ hloc₁ hloc₂ (M := M) fun t ht0 ht1 ↦ hM (mem_image_of_mem _ ⟨ht0, ht1⟩)
  exact ⟨x₃, hx₁₃, hx₂₃, hdf₃⟩

/-- **Three critical points from a disconnected sublevel.** If `φ : E → ℝ` is `C^1`, bounded below,
and satisfies the Palais--Smale condition on a real Banach space `E`, and `{x : E | φ x ≤ c}` is
nonempty and not connected, then `φ` admits three distinct critical points `x₁, x₂, x₃ ∈ E` with
`φ x₁ ≤ c` and `φ x₂ ≤ c`. -/
theorem exists_three_critical_points_of_not_isConnected_sublevel {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdd : BddBelow (range φ)) (hps : TauCeti.IsPalaisSmale φ) {c : ℝ}
    (hS_ne : {x : E | φ x ≤ c}.Nonempty) (hS_nconn : ¬ IsConnected {x : E | φ x ≤ c}) :
    ∃ x₁ x₂ x₃ : E, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ φ x₁ ≤ c ∧ φ x₂ ≤ c ∧
      fderiv ℝ φ x₁ = 0 ∧ fderiv ℝ φ x₂ = 0 ∧ fderiv ℝ φ x₃ = 0 := by
  obtain ⟨x₁, x₂, hx₁₂, hx₁c, hx₂c, hloc₁, hloc₂, hdf₁, hdf₂⟩ :=
    exists_two_localMin_of_not_isConnected_sublevel hφ hbdd hps hS_ne hS_nconn
  obtain ⟨x₃, hx₃₁, hx₃₂, hdf₃⟩ :=
    exists_three_critical_points_of_two_localMin hφ hps hx₁₂ hloc₁ hloc₂
  exact ⟨x₁, x₂, x₃, hx₁₂, hx₃₁.symm, hx₃₂.symm, hx₁c, hx₂c, hdf₁, hdf₂, hdf₃⟩

end SublevelMultiplicity

/-! ### Ricceri's interval disconnection lemma and Three Critical Points Theorem -/

section RicceriTheorem

private lemma concaveOn_Icc_min_le {f : ℝ → ℝ} {α β lam : ℝ} (hconc : ConcaveOn ℝ (Icc α β) f)
    (hlam : lam ∈ Icc α β) : min (f α) (f β) ≤ f lam := by
  have hαβ : α ≤ β := hlam.1.trans hlam.2
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · rw [le_antisymm hlam.2 hlam.1]; exact min_le_left _ _
  · have hden : 0 < β - α := sub_pos.mpr hlt
    let t : ℝ := (lam - α) / (β - α)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlam.1) hden.le
    have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (sub_le_sub_right hlam.2 α))
    have hcomb : (1 - t) • α + t • β = lam := by
      simp only [t, smul_eq_mul]; field_simp [hden.ne']; ring
    have hconc_ineq := hconc.2 (left_mem_Icc.mpr hαβ) (right_mem_Icc.mpr hαβ)
      hs0 ht0 (sub_add_cancel 1 t)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc_ineq
    have h1 : (1 - t) * min (f α) (f β) ≤ (1 - t) * f α :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hs0
    have h2 : t * min (f α) (f β) ≤ t * f β :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    linarith [show ((1 - t) + t) * min (f α) (f β) = min (f α) (f β) by ring]

private lemma concaveOn_subset_Icc {s : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    (hsub : Icc a b ⊆ s) : ConcaveOn ℝ (Icc a b) f :=
  ⟨convex_Icc a b, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hsub hx) (hsub hy) ha hb hab⟩

private lemma concaveOn_Icc_slope_upper {f : ℝ → ℝ} {α β a₁ b₁ lam : ℝ}
    (hconc : ConcaveOn ℝ (Icc α β) f) (hαa₁ : α < a₁) (ha₁lam : a₁ ≤ lam) (hlamb₁ : lam ≤ b₁)
    (hb₁β : b₁ ≤ β) :
    f lam ≤ f a₁ + ((b₁ - a₁) / (a₁ - α)) * max 0 (f a₁ - f α) := by
  have ha₁_pos : 0 < a₁ - α := sub_pos.mpr hαa₁
  rcases eq_or_lt_of_le ha₁lam with rfl | hlt
  · linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hlamb₁) ha₁_pos.le)
      (le_max_left (0 : ℝ) (f a₁ - f α))]
  · have hden : 0 < lam - α := by linarith
    let s : ℝ := (lam - a₁) / (lam - α)
    let t : ℝ := (a₁ - α) / (lam - α)
    have hst : s + t = 1 := by
      dsimp only [s, t]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hcomb : s • α + t • lam = a₁ := by
      simp only [s, t, smul_eq_mul]; field_simp [hden.ne']; ring
    have hconc_ineq := hconc.2 (left_mem_Icc.mpr (by linarith))
      ⟨by linarith, hlamb₁.trans hb₁β⟩ (div_nonneg (sub_nonneg.mpr ha₁lam) hden.le)
      (div_nonneg ha₁_pos.le hden.le) hst
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc_ineq
    have hmul := mul_le_mul_of_nonneg_left hconc_ineq ha₁_pos.le
    have hdiv : ((lam - a₁) * f α + (a₁ - α) * f lam) * ((a₁ - α) / (lam - α)) ≤
        ((lam - α) * f a₁) * ((a₁ - α) / (lam - α)) := by
      calc ((lam - a₁) * f α + (a₁ - α) * f lam) * ((a₁ - α) / (lam - α))
        _ = (a₁ - α) * (s * f α + t * f lam) := by dsimp only [s, t]; ring
        _ ≤ (a₁ - α) * f a₁ := hmul
        _ = ((lam - α) * f a₁) * ((a₁ - α) / (lam - α)) := by field_simp [hden.ne']
    have hprod : (lam - a₁) * f α + (a₁ - α) * f lam ≤ (lam - α) * f a₁ :=
      le_of_mul_le_mul_right hdiv (div_pos ha₁_pos hden)
    have hdiff : (a₁ - α) * (f lam - f a₁) ≤ (b₁ - a₁) * max 0 (f a₁ - f α) :=
      (show (a₁ - α) * (f lam - f a₁) ≤ (lam - a₁) * (f a₁ - f α) by linarith).trans
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr ha₁lam)).trans
          (mul_le_mul_of_nonneg_right (sub_le_sub_right hlamb₁ a₁) (le_max_left _ _)))
    rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀' ha₁_pos]
    exact hdiff

section ReflexiveBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_tendsto_subseq_toWeakSpace_of_isBounded
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {u : ℕ → E} (hbdd : Bornology.IsBounded (range u)) :
    ∃ (x_lim : E) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (σ k))) atTop (𝓝 (toWeakSpace ℝ E x_lim)) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hK : IsCompact (closure (toWeakSpace ℝ E '' closedBall (0 : E) R)) := by
    have hc := TauCeti.isCompact_toWeakSpace_closedBall hE (0 : E) R
    rwa [hc.isClosed.closure_eq]
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK fun n ↦
    mem_closedBall_zero_iff.mpr (hR (u n) (mem_range_self n))

omit [NormedSpace ℝ E] in
private lemma exists_norm_lt_of_Icc_sublevel {h : E → ℝ → ℝ} {α β M : ℝ}
    (hconc : ∀ x : E, ConcaveOn ℝ (Icc α β) (fun lam ↦ h x lam))
    (hcoerc_α : TauCeti.HasBoundedSublevelsOn (fun x ↦ h x α) univ)
    (hcoerc_β : TauCeti.HasBoundedSublevelsOn (fun x ↦ h x β) univ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : E, ∀ lam ∈ Icc α β, h x lam ≤ M → ‖x‖ < R := by
  have hbdd : Bornology.IsBounded
      ({x : E | x ∈ univ ∧ h x α ≤ M} ∪ {x : E | x ∈ univ ∧ h x β ≤ M}) :=
    (hcoerc_α.isBounded_sublevel M).union (hcoerc_β.isBounded_sublevel M)
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨max R₀ 0 + 1, by positivity, fun x lam hlam hxM ↦ ?_⟩
  have hmin : min (h x α) (h x β) ≤ M := (concaveOn_Icc_min_le (hconc x) hlam).trans hxM
  have hmem : x ∈ {z : E | z ∈ univ ∧ h z α ≤ M} ∪ {z : E | z ∈ univ ∧ h z β ≤ M} := by
    rcases min_le_iff.mp hmin with h1 | h2
    · exact Or.inl ⟨mem_univ x, h1⟩
    · exact Or.inr ⟨mem_univ x, h2⟩
  exact (hR₀ x hmem).trans_lt ((le_max_left R₀ 0).trans_lt (lt_add_one _))

/-- **Ricceri's interval disconnection lemma.** On a reflexive real Banach space `E`, if
`h : E → ℝ → ℝ` is concave and continuous in `lam ∈ [α, β]`, continuous and sequentially weakly
lower semicontinuous in `x`, norm-coercive at `α` and `β`, and a real level `c` satisfies
`∀ lam ∈ [α, β], ∃ x, h x lam < c` and `∀ x, ∃ lam ∈ [α, β], c < h x lam`, then there exists an
open subinterval `(a, b) ⊆ [α, β]` such that `{x : E | h x lam ≤ c}` is nonempty and not connected
for every `lam ∈ (a, b)`. -/
theorem exists_open_interval_not_isConnected_sublevel
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {α β c : ℝ} (hαβ : α < β)
    {h : E → ℝ → ℝ} (hconc : ∀ x : E, ConcaveOn ℝ (Icc α β) (fun lam ↦ h x lam))
    (hcont_lam : ∀ x : E, ContinuousOn (fun lam ↦ h x lam) (Icc α β))
    (hcont_x : ∀ lam ∈ Icc α β, Continuous (fun x ↦ h x lam))
    (hwlsc : ∀ lam ∈ Icc α β,
      TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam))
    (hcoerc_α : TauCeti.HasBoundedSublevelsOn (fun x ↦ h x α) univ)
    (hcoerc_β : TauCeti.HasBoundedSublevelsOn (fun x ↦ h x β) univ)
    (hc_low : ∀ lam ∈ Icc α β, ∃ x : E, h x lam < c)
    (hc_high : ∀ x : E, ∃ lam ∈ Icc α β, c < h x lam) :
    ∃ a b : ℝ, α ≤ a ∧ a < b ∧ b ≤ β ∧
      ∀ lam ∈ Ioo a b, {x : E | h x lam ≤ c}.Nonempty ∧ ¬ IsConnected {x : E | h x lam ≤ c} := by
  let AL : ℝ → Set E := fun lam ↦ {x : E | ∀ μ ∈ Icc α lam, h x μ ≤ c}
  let AR : ℝ → Set E := fun lam ↦ {x : E | ∀ μ ∈ Icc lam β, h x μ ≤ c}
  let S : ℝ → Set E := fun lam ↦ {x : E | h x lam ≤ c}
  have hAL_closed (lam : ℝ) (hlam : lam ∈ Icc α β) : IsClosed (AL lam) := by
    have heq : AL lam = ⋂ μ ∈ Icc α lam, {x : E | h x μ ≤ c} := by ext x; simp [AL]
    rw [heq]
    exact isClosed_biInter fun μ hμ ↦ isClosed_Iic.preimage (hcont_x μ ⟨hμ.1, hμ.2.trans hlam.2⟩)
  have hAR_closed (lam : ℝ) (hlam : lam ∈ Icc α β) : IsClosed (AR lam) := by
    have heq : AR lam = ⋂ μ ∈ Icc lam β, {x : E | h x μ ≤ c} := by ext x; simp [AR]
    rw [heq]
    exact isClosed_biInter fun μ hμ ↦ isClosed_Iic.preimage (hcont_x μ ⟨hlam.1.trans hμ.1, hμ.2⟩)
  have hdisj (lam : ℝ) : Disjoint (AL lam) (AR lam) := by
    rw [disjoint_left]
    intro x hxL hxR
    obtain ⟨μ, hμ, hμ_gt⟩ := hc_high x
    rcases le_total μ lam with hle | hge
    · exact not_lt_of_ge (hxL μ ⟨hμ.1, hle⟩) hμ_gt
    · exact not_lt_of_ge (hxR μ ⟨hge, hμ.2⟩) hμ_gt
  have hS_union (lam : ℝ) (hlam : lam ∈ Icc α β) : S lam = AL lam ∪ AR lam := by
    ext x
    simp only [S, AL, AR, mem_ofPred_eq, mem_union]
    refine ⟨fun hxS ↦ ?_, fun hLR ↦ ?_⟩
    · by_contra! hnot
      obtain ⟨⟨μ₁, hμ₁, hgt₁⟩, ⟨μ₂, hμ₂, hgt₂⟩⟩ := hnot
      have hμ₁_lt : μ₁ < lam := lt_of_le_of_ne hμ₁.2 fun heq ↦ by linarith [heq ▸ hgt₁]
      have hlam_lt : lam < μ₂ := lt_of_le_of_ne hμ₂.1 fun heq ↦ by linarith [heq ▸ hgt₂]
      have hmin := concaveOn_Icc_min_le
        (concaveOn_subset_Icc (hconc x) (Icc_subset_Icc hμ₁.1 hμ₂.2))
        ⟨hμ₁_lt.le, hlam_lt.le⟩
      have hlt_min : c < min (h x μ₁) (h x μ₂) := lt_min hgt₁ hgt₂
      linarith
    · rcases hLR with hxL | hxR
      · exact hxL lam ⟨hlam.1, le_rfl⟩
      · exact hxR lam ⟨le_rfl, hlam.2⟩
  let ΛL : Set ℝ := {lam ∈ Icc α β | (AL lam).Nonempty}
  let ΛR : Set ℝ := {lam ∈ Icc α β | (AR lam).Nonempty}
  have hα_mem : α ∈ ΛL := by
    obtain ⟨x, hx⟩ := hc_low α (left_mem_Icc.mpr hαβ.le)
    exact ⟨left_mem_Icc.mpr hαβ.le, x, fun μ hμ ↦ (le_antisymm hμ.2 hμ.1) ▸ hx.le⟩
  have hβ_mem : β ∈ ΛR := by
    obtain ⟨x, hx⟩ := hc_low β (right_mem_Icc.mpr hαβ.le)
    exact ⟨right_mem_Icc.mpr hαβ.le, x, fun μ hμ ↦ (le_antisymm hμ.2 hμ.1) ▸ hx.le⟩
  have hΛ_cover : Icc α β ⊆ ΛL ∪ ΛR := by
    intro lam hlam
    obtain ⟨x, hx⟩ := hc_low lam hlam
    have hxS : x ∈ S lam := hx.le
    rw [hS_union lam hlam] at hxS
    rcases hxS with hxL | hxR
    · exact Or.inl ⟨hlam, x, hxL⟩
    · exact Or.inr ⟨hlam, x, hxR⟩
  have hΛL_closed : IsClosed ΛL := by
    refine isSeqClosed_iff_isClosed.mp fun lam_seq lam_lim hmem htend ↦ ?_
    have hlam_Icc : lam_lim ∈ Icc α β := isClosed_Icc.isSeqClosed (fun n ↦ (hmem n).1) htend
    choose x hxL using fun n ↦ (hmem n).2
    have hbdd_x : Bornology.IsBounded (range x) :=
      (hcoerc_α.isBounded_sublevel c).subset
        (by rintro _ ⟨n, rfl⟩; exact ⟨mem_univ _, hxL n α ⟨le_rfl, (hmem n).1.1⟩⟩)
    obtain ⟨x_lim, σ, hσ, hx_weak⟩ := exists_tendsto_subseq_toWeakSpace_of_isBounded hE hbdd_x
    have hlt_le (μ : ℝ) (hαμ : α ≤ μ) (hμlt : μ < lam_lim) : h x_lim μ ≤ c := by
      have hev : ∀ᶠ k in atTop, μ ≤ lam_seq (σ k) :=
        ((htend.comp hσ.tendsto_atTop).eventually (Ioi_mem_nhds hμlt)).mono fun _ h ↦ le_of_lt h
      have hwlsc_μ : (h x_lim μ : EReal) ≤ liminf (fun k ↦ (h (x (σ k)) μ : EReal)) atTop := by
        simpa only [LinearEquiv.symm_apply_apply] using
          TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal.mp
            (hwlsc μ ⟨hαμ, hμlt.le.trans hlam_Icc.2⟩) (toWeakSpace ℝ E x_lim) hx_weak
      have hliminf_le : liminf (fun k ↦ (h (x (σ k)) μ : EReal)) atTop ≤ (c : EReal) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [hev] with k hk
        exact EReal.coe_le_coe_iff.mpr (hxL (σ k) μ ⟨hαμ, hk⟩)
      exact EReal.coe_le_coe_iff.mp (hwlsc_μ.trans hliminf_le)
    refine ⟨hlam_Icc, x_lim, fun μ hμ ↦ ?_⟩
    rcases lt_or_eq_of_le hμ.2 with hμlt | hμ_eq
    · exact hlt_le μ hμ.1 hμlt
    · rw [hμ_eq]
      rcases eq_or_lt_of_le hlam_Icc.1 with hαeq | hαlt
      · rw [← hαeq]
        have hwlsc_α : (h x_lim α : EReal) ≤ liminf (fun k ↦ (h (x (σ k)) α : EReal)) atTop := by
          simpa only [LinearEquiv.symm_apply_apply] using
            TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal.mp
              (hwlsc α (left_mem_Icc.mpr hαβ.le)) (toWeakSpace ℝ E x_lim) hx_weak
        have hliminf_le : liminf (fun k ↦ (h (x (σ k)) α : EReal)) atTop ≤ (c : EReal) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦
            EReal.coe_le_coe_iff.mpr (hxL (σ k) α ⟨le_rfl, (hmem (σ k)).1.1⟩)).frequently
        exact EReal.coe_le_coe_iff.mp (hwlsc_α.trans hliminf_le)
      · let μ_seq : ℕ → ℝ := fun m ↦ lam_lim - (lam_lim - α) / ((m : ℝ) + 2)
        have hpos : 0 < lam_lim - α := sub_pos.mpr hαlt
        have hpos2 (m : ℕ) : 0 < (lam_lim - α) / ((m : ℝ) + 2) := div_pos hpos (by positivity)
        have hge1 (m : ℕ) : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hμ_mem (m : ℕ) : μ_seq m ∈ Icc α β :=
          ⟨by dsimp [μ_seq]; linarith [div_le_self hpos.le (hge1 m)],
           by dsimp [μ_seq]; linarith [hpos2 m, hlam_Icc.2]⟩
        have hμ_lim : Tendsto μ_seq atTop (𝓝 lam_lim) := by
          have h0 : Tendsto (fun m : ℕ ↦ (lam_lim - α) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [μ_seq] using tendsto_const_nhds.sub h0
        refine le_of_tendsto' ((hcont_lam x_lim lam_lim hlam_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hμ_lim
            (Eventually.of_forall hμ_mem))) fun m ↦ ?_
        exact hlt_le (μ_seq m) (hμ_mem m).1 (by dsimp [μ_seq]; linarith [hpos2 m])
  have hΛR_closed : IsClosed ΛR := by
    refine isSeqClosed_iff_isClosed.mp fun lam_seq lam_lim hmem htend ↦ ?_
    have hlam_Icc : lam_lim ∈ Icc α β := isClosed_Icc.isSeqClosed (fun n ↦ (hmem n).1) htend
    choose x hxR using fun n ↦ (hmem n).2
    have hbdd_x : Bornology.IsBounded (range x) :=
      (hcoerc_β.isBounded_sublevel c).subset
        (by rintro _ ⟨n, rfl⟩; exact ⟨mem_univ _, hxR n β ⟨(hmem n).1.2, le_rfl⟩⟩)
    obtain ⟨x_lim, σ, hσ, hx_weak⟩ := exists_tendsto_subseq_toWeakSpace_of_isBounded hE hbdd_x
    have hgt_le (μ : ℝ) (hlamμ : lam_lim < μ) (hμβ : μ ≤ β) : h x_lim μ ≤ c := by
      have hev : ∀ᶠ k in atTop, lam_seq (σ k) ≤ μ :=
        ((htend.comp hσ.tendsto_atTop).eventually (Iio_mem_nhds hlamμ)).mono fun _ h ↦ le_of_lt h
      have hwlsc_μ : (h x_lim μ : EReal) ≤ liminf (fun k ↦ (h (x (σ k)) μ : EReal)) atTop := by
        simpa only [LinearEquiv.symm_apply_apply] using
          TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal.mp
            (hwlsc μ ⟨hlam_Icc.1.trans hlamμ.le, hμβ⟩) (toWeakSpace ℝ E x_lim) hx_weak
      have hliminf_le : liminf (fun k ↦ (h (x (σ k)) μ : EReal)) atTop ≤ (c : EReal) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [hev] with k hk
        exact EReal.coe_le_coe_iff.mpr (hxR (σ k) μ ⟨hk, hμβ⟩)
      exact EReal.coe_le_coe_iff.mp (hwlsc_μ.trans hliminf_le)
    refine ⟨hlam_Icc, x_lim, fun μ hμ ↦ ?_⟩
    rcases lt_or_eq_of_le hμ.1 with hlamμ | hμ_eq
    · exact hgt_le μ hlamμ hμ.2
    · rw [← hμ_eq]
      rcases eq_or_lt_of_le hlam_Icc.2 with hβeq | hβlt
      · rw [hβeq]
        have hwlsc_β : (h x_lim β : EReal) ≤ liminf (fun k ↦ (h (x (σ k)) β : EReal)) atTop := by
          simpa only [LinearEquiv.symm_apply_apply] using
            TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal.mp
              (hwlsc β (right_mem_Icc.mpr hαβ.le)) (toWeakSpace ℝ E x_lim) hx_weak
        have hliminf_le : liminf (fun k ↦ (h (x (σ k)) β : EReal)) atTop ≤ (c : EReal) :=
          liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦
            EReal.coe_le_coe_iff.mpr (hxR (σ k) β ⟨(hmem (σ k)).1.2, le_rfl⟩)).frequently
        exact EReal.coe_le_coe_iff.mp (hwlsc_β.trans hliminf_le)
      · let μ_seq : ℕ → ℝ := fun m ↦ lam_lim + (β - lam_lim) / ((m : ℝ) + 2)
        have hpos : 0 < β - lam_lim := sub_pos.mpr hβlt
        have hpos2 (m : ℕ) : 0 < (β - lam_lim) / ((m : ℝ) + 2) := div_pos hpos (by positivity)
        have hge1 (m : ℕ) : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hμ_mem (m : ℕ) : μ_seq m ∈ Icc α β :=
          ⟨by dsimp [μ_seq]; linarith [hlam_Icc.1, hpos2 m],
           by dsimp [μ_seq]; linarith [div_le_self hpos.le (hge1 m)]⟩
        have hμ_lim : Tendsto μ_seq atTop (𝓝 lam_lim) := by
          have h0 : Tendsto (fun m : ℕ ↦ (β - lam_lim) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [μ_seq] using tendsto_const_nhds.add h0
        refine le_of_tendsto' ((hcont_lam x_lim lam_lim hlam_Icc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hμ_lim
            (Eventually.of_forall hμ_mem))) fun m ↦ ?_
        exact hgt_le (μ_seq m) (by dsimp [μ_seq]; linarith [hpos2 m]) (hμ_mem m).2
  let b₀ : ℝ := sSup ΛL
  let a₀ : ℝ := sInf ΛR
  have hΛL_bdd : BddAbove ΛL := ⟨β, fun _ h ↦ h.1.2⟩
  have hΛR_bdd : BddBelow ΛR := ⟨α, fun _ h ↦ h.1.1⟩
  have hb₀_mem : b₀ ∈ ΛL := hΛL_closed.csSup_mem ⟨α, hα_mem⟩ hΛL_bdd
  have ha₀_mem : a₀ ∈ ΛR := hΛR_closed.csInf_mem ⟨β, hβ_mem⟩ hΛR_bdd
  have ha₀_le_b₀ : a₀ ≤ b₀ := by
    by_contra! hlt
    have hm_Icc : (b₀ + a₀) / 2 ∈ Icc α β := ⟨by linarith [hb₀_mem.1.1], by linarith [ha₀_mem.1.2]⟩
    rcases hΛ_cover hm_Icc with hmL | hmR
    · linarith [le_csSup hΛL_bdd hmL]
    · linarith [csInf_le hΛR_bdd hmR]
  have ha₀_lt_b₀ : a₀ < b₀ := by
    refine lt_of_le_of_ne ha₀_le_b₀ fun heq ↦ ?_
    obtain ⟨x₀, hx₀_lt⟩ := hc_low b₀ hb₀_mem.1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hcont_lam x₀) b₀ hb₀_mem.1
      (c - h x₀ b₀) (sub_pos.mpr hx₀_lt)
    have hx₀S : x₀ ∈ S b₀ := hx₀_lt.le
    rw [hS_union b₀ hb₀_mem.1] at hx₀S
    rcases hx₀S with hx₀L | hx₀R
    · rcases eq_or_lt_of_le hb₀_mem.1.2 with hb₀β | hb₀β
      · obtain ⟨μ, hμ, hμ_gt⟩ := hc_high x₀
        exact not_lt_of_ge (hx₀L μ ⟨hμ.1, hb₀β ▸ hμ.2⟩) hμ_gt
      · let lam' : ℝ := min β (b₀ + δ / 2)
        have hlam'_gt : b₀ < lam' := lt_min hb₀β (by linarith)
        have hlam'_Icc : lam' ∈ Icc α β := ⟨hb₀_mem.1.1.trans hlam'_gt.le, min_le_left _ _⟩
        have hx₀L' : x₀ ∈ AL lam' := fun μ hμ ↦ by
          rcases le_or_gt μ b₀ with hle | hgt
          · exact hx₀L μ ⟨hμ.1, hle⟩
          · have hdist : dist μ b₀ < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
              have hle' : μ ≤ b₀ + δ / 2 := hμ.2.trans (min_le_right _ _)
              linarith
            have hlt' := hδ μ ⟨hμ.1, hμ.2.trans hlam'_Icc.2⟩ hdist
            rw [Real.dist_eq] at hlt'
            linarith [(abs_lt.mp hlt').2]
        exact not_lt_of_ge (le_csSup hΛL_bdd ⟨hlam'_Icc, x₀, hx₀L'⟩) hlam'_gt
    · have ha₀_Icc : b₀ ∈ Icc α β := hb₀_mem.1
      have hx₀R_a₀ : x₀ ∈ AR a₀ := heq ▸ hx₀R
      rcases eq_or_lt_of_le ha₀_Icc.1 with ha₀α | ha₀α
      · obtain ⟨μ, hμ, hμ_gt⟩ := hc_high x₀
        exact not_lt_of_ge (hx₀R μ ⟨ha₀α ▸ hμ.1, hμ.2⟩) hμ_gt
      · let lam' : ℝ := max α (b₀ - δ / 2)
        have hlam'_lt : lam' < b₀ := max_lt ha₀α (by linarith)
        have hlam'_Icc : lam' ∈ Icc α β := ⟨le_max_left _ _, hlam'_lt.le.trans ha₀_Icc.2⟩
        have hx₀R' : x₀ ∈ AR lam' := fun μ hμ ↦ by
          rcases le_or_gt b₀ μ with hge | hlt
          · exact hx₀R μ ⟨hge, hμ.2⟩
          · have hdist : dist μ b₀ < δ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]
              have hge' : b₀ - δ / 2 ≤ μ := (le_max_right _ _).trans hμ.1
              linarith
            have hlt' := hδ μ ⟨hlam'_Icc.1.trans hμ.1, hμ.2⟩ hdist
            rw [Real.dist_eq] at hlt'
            linarith [(abs_lt.mp hlt').2]
        have ha₀_lt' : lam' < a₀ := heq ▸ hlam'_lt
        exact not_lt_of_ge (csInf_le hΛR_bdd ⟨hlam'_Icc, x₀, hx₀R'⟩) ha₀_lt'
  refine ⟨a₀, b₀, ha₀_mem.1.1, ha₀_lt_b₀, hb₀_mem.1.2, fun lam hlam ↦ ?_⟩
  have hlam_Icc : lam ∈ Icc α β := ⟨ha₀_mem.1.1.trans hlam.1.le, hlam.2.le.trans hb₀_mem.1.2⟩
  obtain ⟨xL, hxL⟩ := hb₀_mem.2
  obtain ⟨xR, hxR⟩ := ha₀_mem.2
  have hxL_lam : xL ∈ AL lam := fun μ hμ ↦ hxL μ ⟨hμ.1, hμ.2.trans hlam.2.le⟩
  have hxR_lam : xR ∈ AR lam := fun μ hμ ↦ hxR μ ⟨hlam.1.le.trans hμ.1, hμ.2⟩
  have hxL_S : xL ∈ S lam := (hS_union lam hlam_Icc).symm ▸ Or.inl hxL_lam
  have hxR_S : xR ∈ S lam := (hS_union lam hlam_Icc).symm ▸ Or.inr hxR_lam
  refine ⟨⟨xL, hxL_S⟩, fun hconn ↦ ?_⟩
  obtain ⟨z, hzS, hz_notR, hz_notL⟩ := hconn.2 (AR lam)ᶜ (AL lam)ᶜ
    (hAR_closed lam hlam_Icc).isOpen_compl (hAL_closed lam hlam_Icc).isOpen_compl
    (fun z (hz : z ∈ S lam) ↦ by
      rw [hS_union lam hlam_Icc] at hz
      rcases hz with hzL | hzR
      · exact Or.inl fun hzR ↦ disjoint_left.mp (hdisj lam) hzL hzR
      · exact Or.inr fun hzL ↦ disjoint_left.mp (hdisj lam) hzL hzR)
    ⟨xL, hxL_S, fun hxL_R ↦ disjoint_left.mp (hdisj lam) hxL_lam hxL_R⟩
    ⟨xR, hxR_S, fun hxR_L ↦ disjoint_left.mp (hdisj lam) hxR_L hxR_lam⟩
  have hzS' : z ∈ S lam := hzS
  rw [hS_union lam hlam_Icc] at hzS'
  rcases hzS' with hzL | hzR
  · exact hz_notL hzL
  · exact hz_notR hzR

private lemma exists_interior_Icc_exhaustion {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_ne : (interior I).Nonempty) :
    ∃ (lam₀ : ℝ) (a b : ℕ → ℝ), lam₀ ∈ interior I ∧
      (∀ n : ℕ, a n < lam₀ ∧ lam₀ < b n ∧ Icc (a n) (b n) ⊆ interior I) ∧
      Antitone a ∧ Monotone b ∧ ∀ y ∈ interior I, ∃ n : ℕ, y ∈ Icc (a n) (b n) := by
  obtain ⟨lam₀, hlam₀⟩ := hI_ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior lam₀ hlam₀
  let ALeft : Set ℝ := {t : ℝ | t ≤ lam₀ ∧ t ∈ interior I}
  let ARight : Set ℝ := {t : ℝ | lam₀ ≤ t ∧ t ∈ interior I}
  have hAL_pt : lam₀ - δ₀ / 2 ∈ ALeft := ⟨by linarith, hδ₀_ball (by
    rw [mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ₀_pos), half_lt_self hδ₀_pos])⟩
  have hAR_pt : lam₀ + δ₀ / 2 ∈ ARight := ⟨by linarith, hδ₀_ball (by
    rw [mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ₀_pos), half_lt_self hδ₀_pos])⟩
  classical
  let a : ℕ → ℝ := fun n ↦
    if BddBelow ALeft then sInf ALeft + (lam₀ - sInf ALeft) / ((n : ℝ) + 2)
    else lam₀ - ((n : ℝ) + 1)
  let b : ℕ → ℝ := fun n ↦
    if BddAbove ARight then sSup ARight - (sSup ARight - lam₀) / ((n : ℝ) + 2)
    else lam₀ + ((n : ℝ) + 1)
  have hseg_left {t : ℝ} (ht : t ∈ ALeft) {z : ℝ} (hz : z ∈ Icc t lam₀) : z ∈ interior I := by
    rcases eq_or_lt_of_le ht.1 with h_eq | hlt
    · exact (le_antisymm hz.2 (h_eq ▸ hz.1)) ▸ hlam₀
    · have hden : 0 < lam₀ - t := sub_pos.mpr hlt
      let u : ℝ := (z - t) / (lam₀ - t)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hz.1) hden.le
      have hu1 : u ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hz.2 t)
      have hcomb : (1 - u) • t + u • lam₀ = z := by
        simp only [u, smul_eq_mul]; field_simp [hden.ne']; ring
      exact hcomb ▸ hI_conv.interior.segment_subset ht.2 hlam₀
        ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, sub_add_cancel 1 u, rfl⟩
  have hseg_right {t : ℝ} (ht : t ∈ ARight) {z : ℝ} (hz : z ∈ Icc lam₀ t) : z ∈ interior I := by
    rcases eq_or_lt_of_le ht.1 with h_eq | hlt
    · exact (le_antisymm (h_eq ▸ hz.2) hz.1) ▸ hlam₀
    · have hden : 0 < t - lam₀ := sub_pos.mpr hlt
      let u : ℝ := (z - lam₀) / (t - lam₀)
      have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hz.1) hden.le
      have hu1 : u ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hz.2 lam₀)
      have hcomb : (1 - u) • lam₀ + u • t = z := by
        simp only [u, smul_eq_mul]; field_simp [hden.ne']; ring
      exact hcomb ▸ hI_conv.interior.segment_subset hlam₀ ht.2
        ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, sub_add_cancel 1 u, rfl⟩
  have ha_mem (n : ℕ) : a n ∈ interior I ∧ a n < lam₀ := by
    dsimp only [a]; split_ifs with hbdd
    · have hpos : 0 < lam₀ - sInf ALeft :=
        sub_pos.mpr ((csInf_le hbdd hAL_pt).trans_lt (by linarith))
      have hstep_pos : 0 < (lam₀ - sInf ALeft) / ((n : ℝ) + 2) := div_pos hpos (by positivity)
      have hstep_lt : (lam₀ - sInf ALeft) / ((n : ℝ) + 2) < lam₀ - sInf ALeft :=
        div_lt_self hpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨t, htL, ht_lt⟩ := exists_lt_of_csInf_lt ⟨_, hAL_pt⟩
        (lt_add_of_pos_right (sInf ALeft) hstep_pos)
      exact ⟨hseg_left htL ⟨ht_lt.le, by linarith⟩, by linarith⟩
    · rw [not_bddBelow_iff] at hbdd
      obtain ⟨t, htL, ht_le⟩ := hbdd (lam₀ - ((n : ℝ) + 1))
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact ⟨hseg_left htL ⟨ht_le.le, by linarith⟩, by linarith⟩
  have hb_mem (n : ℕ) : b n ∈ interior I ∧ lam₀ < b n := by
    dsimp only [b]; split_ifs with hbdd
    · have hpos : 0 < sSup ARight - lam₀ :=
        sub_pos.mpr ((by linarith : lam₀ < lam₀ + δ₀ / 2).trans_le (le_csSup hbdd hAR_pt))
      have hstep_pos : 0 < (sSup ARight - lam₀) / ((n : ℝ) + 2) := div_pos hpos (by positivity)
      have hstep_lt : (sSup ARight - lam₀) / ((n : ℝ) + 2) < sSup ARight - lam₀ :=
        div_lt_self hpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨t, htR, ht_gt⟩ := exists_lt_of_lt_csSup ⟨_, hAR_pt⟩
        (sub_lt_self (sSup ARight) hstep_pos)
      exact ⟨hseg_right htR ⟨by linarith, ht_gt.le⟩, by linarith⟩
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨t, htR, ht_ge⟩ := hbdd (lam₀ + ((n : ℝ) + 1))
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact ⟨hseg_right htR ⟨by linarith, ht_ge.le⟩, by linarith⟩
  refine ⟨lam₀, a, b, hlam₀, fun n ↦ ⟨(ha_mem n).2, (hb_mem n).2, fun z hz ↦ ?_⟩,
    fun m n hmn ↦ ?_, fun m n hmn ↦ ?_, fun y hy ↦ ?_⟩
  · rcases le_total z lam₀ with hle | hge
    · exact hseg_left ⟨(ha_mem n).2.le, (ha_mem n).1⟩ ⟨hz.1, hle⟩
    · exact hseg_right ⟨(hb_mem n).2.le, (hb_mem n).1⟩ ⟨hge, hz.2⟩
  · dsimp only [a]; split_ifs with hbdd
    · have hcast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
      exact add_le_add_right (div_le_div_of_nonneg_left
        (by linarith [csInf_le hbdd hAL_pt]) (by positivity) hcast) _
    · have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
      linarith
  · dsimp only [b]; split_ifs with hbdd
    · have hcast : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
      exact sub_le_sub_left (div_le_div_of_nonneg_left
        (by linarith [le_csSup hbdd hAR_pt]) (by positivity) hcast) _
    · have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
      linarith
  · rcases le_total y lam₀ with hle | hge
    · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hy_half : y - r / 2 ∈ ALeft := ⟨by linarith, hr_ball (by
        rw [mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hr_pos), half_lt_self hr_pos])⟩
      dsimp only [a]; split_ifs with hbdd
      · have hs_lt : sInf ALeft < y := (csInf_le hbdd hy_half).trans_lt (by linarith)
        obtain ⟨n, hn⟩ := exists_nat_gt ((lam₀ - sInf ALeft) / (y - sInf ALeft))
        have h1 := (div_lt_iff₀ (sub_pos.mpr hs_lt)).mp hn
        have hdiv : (lam₀ - sInf ALeft) / ((n : ℝ) + 2) < y - sInf ALeft := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hs_lt]
        exact ⟨n, by linarith, hle.trans (hb_mem n).2.le⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (lam₀ - y)
        exact ⟨n, by linarith, hle.trans (hb_mem n).2.le⟩
    · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hy_half : y + r / 2 ∈ ARight := ⟨by linarith, hr_ball (by
        rw [mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hr_pos), half_lt_self hr_pos])⟩
      dsimp only [b]; split_ifs with hbdd
      · have hs_gt : y < sSup ARight :=
          (by linarith : y < y + r / 2).trans_le (le_csSup hbdd hy_half)
        obtain ⟨n, hn⟩ := exists_nat_gt ((sSup ARight - lam₀) / (sSup ARight - y))
        have h1 := (div_lt_iff₀ (sub_pos.mpr hs_gt)).mp hn
        have hdiv : (sSup ARight - lam₀) / ((n : ℝ) + 2) < sSup ARight - y := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hs_gt]
        exact ⟨n, (ha_mem n).2.le.trans hge, by linarith⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (y - lam₀)
        exact ⟨n, (ha_mem n).2.le.trans hge, by linarith⟩

private lemma bddBelow_range_of_wlsc_coerc
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {f : E → ℝ}
    (hwlsc : TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ f ((toWeakSpace ℝ E).symm w)))
    (hcoerc : TauCeti.HasBoundedSublevelsOn f univ) :
    BddBelow (range f) := by
  have huniv : IsSeqClosed (toWeakSpace ℝ E '' (univ : Set E)) := by
    rw [image_univ, (toWeakSpace ℝ E).surjective.range_eq]; exact isClosed_univ.isSeqClosed
  obtain ⟨x₀, -, hmin⟩ := TauCeti.exists_isMinOn_of_isSeqClosed hE univ_nonempty huniv
    (hwlsc.seqLowerSemicontinuousOn _) hcoerc
  exact ⟨f x₀, by rintro _ ⟨x, rfl⟩; exact hmin (mem_univ x)⟩

private lemma exists_Icc_subset_interior_strict_minimax
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_ne : (interior I).Nonempty)
    {h : E → ℝ → ℝ} (hcont_lam : ∀ x : E, ContinuousOn (fun lam ↦ h x lam) I)
    (hwlsc : ∀ lam ∈ I,
      TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam))
    (hcoerc : ∀ lam ∈ I, TauCeti.HasBoundedSublevelsOn (fun x ↦ h x lam) univ)
    (hbdd_x_above : ∀ x : E, BddAbove (range fun lam : I ↦ h x lam))
    (hbdd_inf_above : BddAbove (range fun lam : I ↦ ⨅ x : E, h x lam))
    (hbdd_sup_below : BddBelow (range fun x : E ↦ ⨆ lam : I, h x lam))
    (h_strict : (⨆ lam : I, ⨅ x : E, h x lam) < ⨅ x : E, ⨆ lam : I, h x lam) :
    ∃ α β : ℝ, α < β ∧ Icc α β ⊆ interior I ∧
      (⨆ lam : Icc α β, ⨅ x : E, h x lam) < ⨅ x : E, ⨆ lam : Icc α β, h x lam := by
  obtain ⟨lam₀, a, b, hlam₀, hK_props, ha_anti, hb_mono, hinterior_cover⟩ :=
    exists_interior_Icc_exhaustion hI_conv hI_ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior lam₀ hlam₀
  have : Nonempty I := ⟨⟨lam₀, interior_subset hlam₀⟩⟩
  have hK_ne (n : ℕ) : Nonempty (Icc (a n) (b n)) :=
    ⟨⟨lam₀, (hK_props n).1.le, (hK_props n).2.1.le⟩⟩
  have hcombo_int {y : ℝ} (hy : y ∈ I) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
      (1 - t) * lam₀ + t * y ∈ interior I := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    refine mem_interior.mpr ⟨ball ((1 - t) * lam₀ + t * y) ((1 - t) * δ₀), fun w hw ↦ ?_,
      isOpen_ball, mem_ball_self (mul_pos h1t hδ₀_pos)⟩
    let u : ℝ := lam₀ + (1 - t)⁻¹ * (w - ((1 - t) * lam₀ + t * y))
    have hu_ball : u ∈ ball lam₀ δ₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h1t)]
      have hw_dist : ‖w - ((1 - t) * lam₀ + t * y)‖ < (1 - t) * δ₀ := by
        simpa only [mem_ball, dist_eq_norm] using hw
      calc (1 - t)⁻¹ * ‖w - ((1 - t) * lam₀ + t * y)‖
        _ < (1 - t)⁻¹ * ((1 - t) * δ₀) := mul_lt_mul_of_pos_left hw_dist (inv_pos.mpr h1t)
        _ = δ₀ := inv_mul_cancel_left₀ h1t.ne' δ₀
    have hw_eq : (1 - t) • u + t • y = w := by
      simp only [u, smul_eq_mul]; field_simp [h1t.ne']; ring
    exact hw_eq ▸ hI_conv (interior_subset (hδ₀_ball hu_ball)) hy h1t.le ht0 (sub_add_cancel 1 t)
  let g : ℕ → E → ℝ := fun n x ↦ ⨆ lam : Icc (a n) (b n), h x lam
  have hgn_bdd (n : ℕ) (x : E) : BddAbove (range fun lam : Icc (a n) (b n) ↦ h x lam) := by
    obtain ⟨M, hM⟩ := hbdd_x_above x
    exact ⟨M, by
      rintro _ ⟨⟨lam, hlam⟩, rfl⟩
      exact hM ⟨⟨lam, interior_subset ((hK_props n).2.2 hlam)⟩, rfl⟩⟩
  have hgn_mono (x : E) : Monotone (fun n ↦ g n x) := fun m n hmn ↦ by
    have := hK_ne m
    refine ciSup_le fun ⟨lam, hlam⟩ ↦ ?_
    exact le_ciSup (hgn_bdd n x) ⟨lam, (ha_anti hmn).trans hlam.1, hlam.2.trans (hb_mono hmn)⟩
  have hgn_le_sup (n : ℕ) (x : E) : g n x ≤ ⨆ lam : I, h x lam := by
    have := hK_ne n
    refine ciSup_le fun ⟨lam, hlam⟩ ↦ ?_
    exact le_ciSup (hbdd_x_above x) ⟨lam, interior_subset ((hK_props n).2.2 hlam)⟩
  have hsup_eq_iSup (x : E) : (⨆ lam : I, h x lam) = ⨆ n : ℕ, g n x := by
    have hbdd_gn : BddAbove (range fun n : ℕ ↦ g n x) :=
      ⟨⨆ lam : I, h x lam, by rintro _ ⟨n, rfl⟩; exact hgn_le_sup n x⟩
    refine le_antisymm (ciSup_le fun ⟨y, hy⟩ ↦ ?_) (ciSup_le fun n ↦ hgn_le_sup n x)
    let t_seq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    let z_seq : ℕ → ℝ := fun k ↦ (1 - t_seq k) * lam₀ + t_seq k * y
    have hz_int (k : ℕ) : z_seq k ∈ interior I :=
      hcombo_int hy
        (sub_nonneg.mpr
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)))
        (by dsimp [t_seq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
    have hz_lim : Tendsto z_seq atTop (𝓝 y) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have ht_lim : Tendsto t_seq atTop (𝓝 1) := by simpa [t_seq] using tendsto_const_nhds.sub h0
      have h1t_lim : Tendsto (fun k ↦ 1 - t_seq k) atTop (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim
      simpa [z_seq] using (h1t_lim.mul_const lam₀).add (ht_lim.mul_const y)
    have hcont_seq : Tendsto (fun k ↦ h x (z_seq k)) atTop (𝓝 (h x y)) :=
      (hcont_lam x y hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
          (Eventually.of_forall fun k ↦ interior_subset (hz_int k)))
    refine le_of_tendsto' hcont_seq fun k ↦ ?_
    obtain ⟨n, hn⟩ := hinterior_cover (z_seq k) (hz_int k)
    exact (le_ciSup (hgn_bdd n x) ⟨z_seq k, hn⟩).trans (le_ciSup hbdd_gn n)
  have hgn_ereal (n : ℕ) (x : E) :
      (g n x : EReal) = ⨆ lam : Icc (a n) (b n), (h x lam.val : EReal) := by
    have := hK_ne n
    refine le_antisymm ?_ (iSup_le fun lam ↦ EReal.coe_le_coe_iff.mpr (le_ciSup (hgn_bdd n x) lam))
    obtain ⟨lam_max, hlam_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨lam₀, (hK_props n).1.le, (hK_props n).2.1.le⟩
      ((hcont_lam x).mono ((hK_props n).2.2.trans interior_subset))
    exact (EReal.coe_le_coe_iff.mpr (ciSup_le fun ⟨lam, hlam⟩ ↦ hmax hlam)).trans
      (le_iSup (fun lam : Icc (a n) (b n) ↦ (h x lam.val : EReal)) ⟨lam_max, hlam_max⟩)
  have hgn_wlsc (n : ℕ) :
      TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ g n ((toWeakSpace ℝ E).symm w)) := by
    rw [TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal]
    intro w u hlim
    rw [hgn_ereal n]
    refine iSup_le fun lam ↦ ?_
    have hlam := TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal.mp
      (hwlsc lam.val (interior_subset ((hK_props n).2.2 lam.property))) w hlim
    exact hlam.trans (liminf_le_liminf (Eventually.of_forall fun k ↦
      EReal.coe_le_coe_iff.mpr (le_ciSup (hgn_bdd n ((toWeakSpace ℝ E).symm (u k))) lam)))
  have hgn_coerc (n : ℕ) : TauCeti.HasBoundedSublevelsOn (g n) univ :=
    (hcoerc lam₀ (interior_subset hlam₀)).of_le fun x _ ↦
      le_ciSup (hgn_bdd n x) ⟨lam₀, (hK_props n).1.le, (hK_props n).2.1.le⟩
  have hex_min (n : ℕ) : ∃ x_n : E, ∀ x : E, g n x_n ≤ g n x := by
    have huniv : IsSeqClosed (toWeakSpace ℝ E '' (univ : Set E)) := by
      rw [image_univ, (toWeakSpace ℝ E).surjective.range_eq]; exact isClosed_univ.isSeqClosed
    obtain ⟨x_n, -, hmin⟩ := TauCeti.exists_isMinOn_of_isSeqClosed hE univ_nonempty huniv
      ((hgn_wlsc n).seqLowerSemicontinuousOn _) (hgn_coerc n)
    exact ⟨x_n, fun x ↦ hmin (mem_univ x)⟩
  choose x_min hx_min using hex_min
  let m : ℕ → ℝ := fun n ↦ g n (x_min n)
  have hm_eq (n : ℕ) : (⨅ x : E, g n x) = m n :=
    le_antisymm (ciInf_le ⟨m n, by rintro _ ⟨x, rfl⟩; exact hx_min n x⟩ (x_min n))
      (le_ciInf fun x ↦ hx_min n x)
  have hm_le_sup (n : ℕ) : m n ≤ ⨅ x : E, ⨆ lam : I, h x lam :=
    le_ciInf fun x ↦ (hx_min n x).trans (hgn_le_sup n x)
  have hm_bdd : BddAbove (range m) :=
    ⟨⨅ x : E, ⨆ lam : I, h x lam, by rintro _ ⟨n, rfl⟩; exact hm_le_sup n⟩
  have hx_min_bdd : Bornology.IsBounded (range x_min) := by
    refine ((hcoerc lam₀ (interior_subset hlam₀)).isBounded_sublevel
      (⨅ x : E, ⨆ lam : I, h x lam)).subset ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨mem_univ _, (le_ciSup (hgn_bdd n (x_min n))
      ⟨lam₀, (hK_props n).1.le, (hK_props n).2.1.le⟩).trans (hm_le_sup n)⟩
  obtain ⟨x_star, σ, hσ, hx_weak⟩ := exists_tendsto_subseq_toWeakSpace_of_isBounded hE hx_min_bdd
  have hsup_le_iSup_m : (⨅ x : E, ⨆ lam : I, h x lam) ≤ ⨆ n : ℕ, m n := by
    have h1 : (⨅ x : E, ⨆ lam : I, h x lam) ≤ ⨆ lam : I, h x_star lam :=
      ciInf_le hbdd_sup_below x_star
    rw [hsup_eq_iSup x_star] at h1
    refine h1.trans (ciSup_le fun N ↦ ?_)
    have hwlsc_N : (g N x_star : EReal) ≤ liminf (fun k ↦ (g N (x_min (σ k)) : EReal)) atTop := by
      simpa only [LinearEquiv.symm_apply_apply] using
        TauCeti.seqLowerSemicontinuous_real_iff_le_liminf_ereal.mp (hgn_wlsc N)
          (toWeakSpace ℝ E x_star) hx_weak
    have hliminf_le : liminf (fun k ↦ (g N (x_min (σ k)) : EReal)) atTop ≤
        ((⨆ n : ℕ, m n : ℝ) : EReal) := by
      refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact EReal.coe_le_coe_iff.mpr
        ((hgn_mono (x_min (σ k)) (hk.trans (hσ.id_le k))).trans (le_ciSup hm_bdd (σ k)))
    exact EReal.coe_le_coe_iff.mp (hwlsc_N.trans hliminf_le)
  obtain ⟨N₀, hN₀⟩ := exists_lt_of_lt_ciSup (h_strict.trans_le hsup_le_iSup_m)
  refine ⟨a N₀, b N₀, (hK_props N₀).1.trans (hK_props N₀).2.1, (hK_props N₀).2.2, ?_⟩
  have hleft_le : (⨆ lam : Icc (a N₀) (b N₀), ⨅ x : E, h x lam) ≤ ⨆ lam : I, ⨅ x : E, h x lam := by
    have := hK_ne N₀
    exact ciSup_le fun ⟨lam, hlam⟩ ↦
      le_ciSup hbdd_inf_above ⟨lam, interior_subset ((hK_props N₀).2.2 hlam)⟩
  rw [hm_eq N₀]; exact hleft_le.trans_lt hN₀

private lemma exists_Ioo_not_isConnected_of_strict_minimax
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_ne : (interior I).Nonempty)
    {h : E → ℝ → ℝ} (hconc : ∀ x : E, ConcaveOn ℝ I (fun lam ↦ h x lam))
    (hcont_lam : ∀ x : E, ContinuousOn (fun lam ↦ h x lam) I)
    (hdiff : ∀ lam ∈ I, ContDiff ℝ 1 (fun x ↦ h x lam))
    (hwlsc : ∀ lam ∈ I,
      TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam))
    (hcoerc : ∀ lam ∈ I, TauCeti.HasBoundedSublevelsOn (fun x ↦ h x lam) univ)
    (hbdd_x_above : ∀ x : E, BddAbove (range fun lam : I ↦ h x lam))
    (hbdd_inf_above : BddAbove (range fun lam : I ↦ ⨅ x : E, h x lam))
    (hbdd_sup_below : BddBelow (range fun x : E ↦ ⨆ lam : I, h x lam))
    (h_strict : (⨆ lam : I, ⨅ x : E, h x lam) < ⨅ x : E, ⨆ lam : I, h x lam) :
    ∃ α β a b c : ℝ, α ≤ a ∧ a < b ∧ b ≤ β ∧ Icc α β ⊆ interior I ∧
      ∀ lam ∈ Ioo a b, {x : E | h x lam ≤ c}.Nonempty ∧ ¬ IsConnected {x : E | h x lam ≤ c} := by
  obtain ⟨α, β, hαβ, hK_int, hK_strict⟩ := exists_Icc_subset_interior_strict_minimax hE hI_conv
    hI_ne hcont_lam hwlsc hcoerc hbdd_x_above hbdd_inf_above hbdd_sup_below h_strict
  have hK_I : Icc α β ⊆ I := hK_int.trans interior_subset
  have : Nonempty (Icc α β) := ⟨⟨α, left_mem_Icc.mpr hαβ.le⟩⟩
  let c : ℝ := ((⨆ lam : Icc α β, ⨅ x : E, h x lam) + (⨅ x : E, ⨆ lam : Icc α β, h x lam)) / 2
  have hc_gt : (⨆ lam : Icc α β, ⨅ x : E, h x lam) < c := by dsimp [c]; linarith
  have hc_lt : c < ⨅ x : E, ⨆ lam : Icc α β, h x lam := by dsimp [c]; linarith
  have hbdd_K_inf : BddAbove (range fun lam : Icc α β ↦ ⨅ x : E, h x lam) := by
    obtain ⟨M, hM⟩ := hbdd_inf_above
    exact ⟨M, by rintro _ ⟨⟨lam, hlam⟩, rfl⟩; exact hM ⟨⟨lam, hK_I hlam⟩, rfl⟩⟩
  have hbdd_K_sup (x : E) : BddAbove (range fun lam : Icc α β ↦ h x lam) := by
    obtain ⟨M, hM⟩ := hbdd_x_above x
    exact ⟨M, by rintro _ ⟨⟨lam, hlam⟩, rfl⟩; exact hM ⟨⟨lam, hK_I hlam⟩, rfl⟩⟩
  have hbdd_K_inf_sup : BddBelow (range fun x : E ↦ ⨆ lam : Icc α β, h x lam) := by
    obtain ⟨m, hm⟩ := bddBelow_range_of_wlsc_coerc hE
      (hwlsc α (hK_I (left_mem_Icc.mpr hαβ.le))) (hcoerc α (hK_I (left_mem_Icc.mpr hαβ.le)))
    exact ⟨m, by
      rintro _ ⟨x, rfl⟩
      exact (hm ⟨x, rfl⟩).trans (le_ciSup (hbdd_K_sup x) ⟨α, left_mem_Icc.mpr hαβ.le⟩)⟩
  have hc_low : ∀ lam ∈ Icc α β, ∃ x : E, h x lam < c := fun lam hlam ↦
    exists_lt_of_ciInf_lt ((le_ciSup hbdd_K_inf ⟨lam, hlam⟩).trans_lt hc_gt)
  have hc_high : ∀ x : E, ∃ lam ∈ Icc α β, c < h x lam := by
    intro x
    obtain ⟨⟨lam, hlam⟩, hlam_gt⟩ :=
      exists_lt_of_lt_ciSup (hc_lt.trans_le (ciInf_le hbdd_K_inf_sup x))
    exact ⟨lam, hlam, hlam_gt⟩
  obtain ⟨a, b, haα, hab, hbβ, hdisconn⟩ := exists_open_interval_not_isConnected_sublevel
    hE hαβ (fun x ↦ concaveOn_subset_Icc (hconc x) hK_I)
    (fun x ↦ (hcont_lam x).mono hK_I)
    (fun lam hlam ↦ (hdiff lam (hK_I hlam)).continuous)
    (fun lam hlam ↦ hwlsc lam (hK_I hlam))
    (hcoerc α (hK_I (left_mem_Icc.mpr hαβ.le)))
    (hcoerc β (hK_I (right_mem_Icc.mpr hαβ.le))) hc_low hc_high
  exact ⟨α, β, a, b, c, haα, hab, hbβ, hK_int, hdisconn⟩

variable [CompleteSpace E]

/-- **Ricceri's Three Critical Points Theorem (open-interval existence without ball upper
bounds).** Under the concavity, continuity, `C^1`, weak lower semicontinuity, coercivity,
Palais--Smale, boundedness, and strict minimax assumptions on a convex interval `I ⊆ ℝ` with
nonempty interior, there exists a nonempty open subinterval `(a, b) ⊆ I` such that `x ↦ h x lam`
admits at least three distinct critical points for every `lam ∈ (a, b)`. -/
theorem exists_open_interval_three_critical_points_of_strict_minimax
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_ne : (interior I).Nonempty)
    {h : E → ℝ → ℝ} (hconc : ∀ x : E, ConcaveOn ℝ I (fun lam ↦ h x lam))
    (hcont_lam : ∀ x : E, ContinuousOn (fun lam ↦ h x lam) I)
    (hdiff : ∀ lam ∈ I, ContDiff ℝ 1 (fun x ↦ h x lam))
    (hwlsc : ∀ lam ∈ I,
      TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam))
    (hcoerc : ∀ lam ∈ I, TauCeti.HasBoundedSublevelsOn (fun x ↦ h x lam) univ)
    (hps : ∀ lam ∈ I, TauCeti.IsPalaisSmale (fun x ↦ h x lam))
    (hbdd_x_above : ∀ x : E, BddAbove (range fun lam : I ↦ h x lam))
    (hbdd_inf_above : BddAbove (range fun lam : I ↦ ⨅ x : E, h x lam))
    (hbdd_sup_below : BddBelow (range fun x : E ↦ ⨆ lam : I, h x lam))
    (h_strict : (⨆ lam : I, ⨅ x : E, h x lam) < ⨅ x : E, ⨆ lam : I, h x lam) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I ∧
      ∀ lam ∈ Ioo a b, ∃ x₁ x₂ x₃ : E, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        fderiv ℝ (fun x ↦ h x lam) x₁ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₂ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₃ = 0 := by
  obtain ⟨α, β, a, b, c, haα, hab, hbβ, hK_int, hdisconn⟩ :=
    exists_Ioo_not_isConnected_of_strict_minimax hE hI_conv hI_ne hconc hcont_lam hdiff hwlsc
      hcoerc hbdd_x_above hbdd_inf_above hbdd_sup_below h_strict
  have hK_I : Icc α β ⊆ I := hK_int.trans interior_subset
  refine ⟨a, b, hab, (Ioo_subset_Icc_self.trans (Icc_subset_Icc haα hbβ)).trans hK_I, ?_⟩
  intro lam hlam
  have hlam_I : lam ∈ I := hK_I ⟨haα.trans hlam.1.le, hlam.2.le.trans hbβ⟩
  obtain ⟨hSne, hSnconn⟩ := hdisconn lam hlam
  obtain ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, -, -, hdf₁, hdf₂, hdf₃⟩ :=
    exists_three_critical_points_of_not_isConnected_sublevel (hdiff lam hlam_I)
      (bddBelow_range_of_wlsc_coerc hE (hwlsc lam hlam_I) (hcoerc lam hlam_I))
      (hps lam hlam_I) hSne hSnconn
  exact ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hdf₁, hdf₂, hdf₃⟩

/-- **Ricceri's Three Critical Points Theorem (Theorem 3 of B. Ricceri, Arch. Math. (Basel) 75
(2000), 220--226).** Let `E` be a reflexive real Banach space, `I ⊆ ℝ` a convex interval with
nonempty interior, and `h : E → ℝ → ℝ` concave and continuous in `lam ∈ I`, `C^1`, sequentially
weakly lower semicontinuous, norm-coercive, Palais--Smale, and bounded above on closed balls in
`x ∈ E`. If `(⨆ lam : I, ⨅ x : E, h x lam) < (⨅ x : E, ⨆ lam : I, h x lam)`, then there exist a
nonempty open subinterval `(a, b) ⊆ I` and a uniform radius `ρ > 0` such that for every
`lam ∈ (a, b)`, `x ↦ h x lam` admits at least three distinct critical points of norm `< ρ`. -/
theorem exists_open_interval_three_critical_points
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_ne : (interior I).Nonempty)
    {h : E → ℝ → ℝ} (hconc : ∀ x : E, ConcaveOn ℝ I (fun lam ↦ h x lam))
    (hcont_lam : ∀ x : E, ContinuousOn (fun lam ↦ h x lam) I)
    (hdiff : ∀ lam ∈ I, ContDiff ℝ 1 (fun x ↦ h x lam))
    (hwlsc : ∀ lam ∈ I,
      TauCeti.SeqLowerSemicontinuous (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam))
    (hcoerc : ∀ lam ∈ I, TauCeti.HasBoundedSublevelsOn (fun x ↦ h x lam) univ)
    (hps : ∀ lam ∈ I, TauCeti.IsPalaisSmale (fun x ↦ h x lam))
    (hbdd_ball : ∀ lam ∈ I, ∀ r : ℝ, BddAbove ((fun x ↦ h x lam) '' closedBall 0 r))
    (hbdd_x_above : ∀ x : E, BddAbove (range fun lam : I ↦ h x lam))
    (hbdd_inf_above : BddAbove (range fun lam : I ↦ ⨅ x : E, h x lam))
    (hbdd_sup_below : BddBelow (range fun x : E ↦ ⨆ lam : I, h x lam))
    (h_strict : (⨆ lam : I, ⨅ x : E, h x lam) < ⨅ x : E, ⨆ lam : I, h x lam) :
    ∃ a b ρ : ℝ, a < b ∧ Ioo a b ⊆ I ∧ 0 < ρ ∧
      ∀ lam ∈ Ioo a b, ∃ x₁ x₂ x₃ : E, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        ‖x₁‖ < ρ ∧ ‖x₂‖ < ρ ∧ ‖x₃‖ < ρ ∧
        fderiv ℝ (fun x ↦ h x lam) x₁ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₂ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₃ = 0 := by
  obtain ⟨α, β, a₀, b₀, c, ha₀α, ha₀b₀, hb₀β, hK_int, hdisconn⟩ :=
    exists_Ioo_not_isConnected_of_strict_minimax hE hI_conv hI_ne hconc hcont_lam hdiff hwlsc
      hcoerc hbdd_x_above hbdd_inf_above hbdd_sup_below h_strict
  have hK_I : Icc α β ⊆ I := hK_int.trans interior_subset
  let a₁ : ℝ := a₀ + (b₀ - a₀) / 4
  let b₁ : ℝ := b₀ - (b₀ - a₀) / 4
  have ha₁_gt : a₀ < a₁ := by dsimp [a₁]; linarith
  have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
  have hb₁_lt : b₁ < b₀ := by dsimp [b₁]; linarith
  have hsub_K : Icc a₁ b₁ ⊆ Icc α β :=
    Icc_subset_Icc (ha₀α.trans ha₁_gt.le) (hb₁_lt.le.trans hb₀β)
  have hαβ : α < β := ha₀α.trans_lt (ha₀b₀.trans_le hb₀β)
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_norm_lt_of_Icc_sublevel (M := c)
    (fun x ↦ concaveOn_subset_Icc (hconc x) hK_I)
    (hcoerc α (hK_I (left_mem_Icc.mpr hαβ.le)))
    (hcoerc β (hK_I (right_mem_Icc.mpr hαβ.le)))
  obtain ⟨M₁, hM₁⟩ := hbdd_ball a₁ (hK_I (hsub_K (left_mem_Icc.mpr ha₁b₁.le))) R₀
  obtain ⟨m_α, hm_α⟩ :=
    bddBelow_range_of_wlsc_coerc hE (hwlsc α (hK_I (left_mem_Icc.mpr hαβ.le)))
      (hcoerc α (hK_I (left_mem_Icc.mpr hαβ.le)))
  let M_top : ℝ := max c (M₁ + ((b₁ - a₁) / (a₁ - α)) * max 0 (M₁ - m_α))
  have hM_top_bound : ∀ w ∈ closedBall (0 : E) R₀, ∀ lam ∈ Icc a₁ b₁, h w lam ≤ M_top := by
    intro w hw lam hlam
    have hw_a₁ : h w a₁ ≤ M₁ := hM₁ (mem_image_of_mem _ hw)
    have hslope := concaveOn_Icc_slope_upper (concaveOn_subset_Icc (hconc w) hK_I)
      (ha₀α.trans_lt ha₁_gt) hlam.1 hlam.2 (hb₁_lt.le.trans hb₀β)
    have hmul_le : ((b₁ - a₁) / (a₁ - α)) * max 0 (h w a₁ - h w α) ≤
        ((b₁ - a₁) / (a₁ - α)) * max 0 (M₁ - m_α) :=
      mul_le_mul_of_nonneg_left
        (max_le_max_left 0 (sub_le_sub hw_a₁ (hm_α (mem_range_self w))))
        (div_nonneg (sub_nonneg.mpr ha₁b₁.le) (sub_pos.mpr (ha₀α.trans_lt ha₁_gt)).le)
    exact (hslope.trans (by linarith)).trans (le_max_right _ _)
  obtain ⟨R₃, hR₃_pos, hR₃⟩ := exists_norm_lt_of_Icc_sublevel (M := M_top)
    (fun x ↦ concaveOn_subset_Icc (hconc x) (hsub_K.trans hK_I))
    (hcoerc a₁ (hK_I (hsub_K (left_mem_Icc.mpr ha₁b₁.le))))
    (hcoerc b₁ (hK_I (hsub_K (right_mem_Icc.mpr ha₁b₁.le))))
  refine ⟨a₁, b₁, max R₀ R₃, ha₁b₁, ((Ioo_subset_Ioo ha₁_gt.le hb₁_lt.le).trans
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha₀α hb₀β))).trans hK_I,
    lt_of_lt_of_le hR₀_pos (le_max_left _ _), ?_⟩
  intro lam hlam
  have hlam_Icc : lam ∈ Icc a₁ b₁ := Ioo_subset_Icc_self hlam
  have hlam_I : lam ∈ I := hK_I (hsub_K hlam_Icc)
  obtain ⟨hSne, hSnconn⟩ := hdisconn lam (Ioo_subset_Ioo ha₁_gt.le hb₁_lt.le hlam)
  obtain ⟨x₁, x₂, hx₁₂, hx₁c, hx₂c, hloc₁, hloc₂, hdf₁, hdf₂⟩ :=
    exists_two_localMin_of_not_isConnected_sublevel (hdiff lam hlam_I)
      (bddBelow_range_of_wlsc_coerc hE (hwlsc lam hlam_I) (hcoerc lam hlam_I))
      (hps lam hlam_I) hSne hSnconn
  have hx₁_R₀ : ‖x₁‖ < R₀ := hR₀ x₁ lam (hsub_K hlam_Icc) hx₁c
  have hx₂_R₀ : ‖x₂‖ < R₀ := hR₀ x₂ lam (hsub_K hlam_Icc) hx₂c
  obtain ⟨x₃, hx₁₃, hx₂₃, hdf₃, hx₃M⟩ :=
    exists_three_critical_points_of_two_localMin_le_segment (hdiff lam hlam_I) (hps lam hlam_I)
      hx₁₂ hloc₁ hloc₂ (M := M_top) fun t ht0 ht1 ↦ by
        refine hM_top_bound ((1 - t) • x₁ + t • x₂) ?_ lam hlam_Icc
        rw [mem_closedBall, dist_zero_right]
        have htri : ‖(1 - t) • x₁ + t • x₂‖ ≤ (1 - t) * ‖x₁‖ + t * ‖x₂‖ :=
          (norm_add_le _ _).trans (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
              Real.norm_of_nonneg ht0])
        nlinarith [mul_le_mul_of_nonneg_left hx₁_R₀.le (sub_nonneg.mpr ht1),
          mul_le_mul_of_nonneg_left hx₂_R₀.le ht0]
  have hx₃_R₃ : ‖x₃‖ < R₃ := hR₃ x₃ lam hlam_Icc hx₃M
  exact ⟨x₁, x₂, x₃, hx₁₂, hx₁₃.symm, hx₂₃.symm,
    hx₁_R₀.trans_le (le_max_left _ _), hx₂_R₀.trans_le (le_max_left _ _),
    hx₃_R₃.trans_le (le_max_right _ _), hdf₁, hdf₂, hdf₃⟩

end ReflexiveBanach

end RicceriTheorem

/-! ### Non-degenerate Euclidean witness and quadratic sharpness counterexample -/

section Witnesses

/-- **Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`.** For the coupled double-well
functional `h x lam = (1 / 4) * (x 0 ^ 2 - 1) ^ 2 + (1 / 2) * (x 1) ^ 2 - lam * x 0` on
`I = Set.Icc (-1) 1`, all hypotheses of `exists_open_interval_three_critical_points` hold and
yield an open subinterval `(a, b) ⊆ [-1, 1]` and radius `ρ > 0` on which `h · lam` has three
distinct critical points of norm `< ρ`. -/
theorem exists_ricceri_three_critical_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let I : Set ℝ := Icc (-1) 1
    let h : E → ℝ → ℝ := fun x lam ↦
      (1 / 4) * (x 0 ^ 2 - 1) ^ 2 + (1 / 2) * (x 1) ^ 2 - lam * x 0
    ∃ a b ρ : ℝ, a < b ∧ Ioo a b ⊆ I ∧ 0 < ρ ∧
      ∀ lam ∈ Ioo a b, ∃ x₁ x₂ x₃ : E, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        ‖x₁‖ < ρ ∧ ‖x₂‖ < ρ ∧ ‖x₃‖ < ρ ∧
        fderiv ℝ (fun x ↦ h x lam) x₁ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₂ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₃ = 0 := by
  intro E I h
  have : Nonempty I := ⟨⟨0, by norm_num [I]⟩⟩
  have hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  have hI_conv : Convex ℝ I := convex_Icc (-1) 1
  have hconc : ∀ x : E, ConcaveOn ℝ I (fun lam ↦ h x lam) := fun x ↦
    ⟨hI_conv, fun lam₁ _ lam₂ _ a b _ _ hab ↦ by
      let c : ℝ := (1 / 4) * (x 0 ^ 2 - 1) ^ 2 + (1 / 2) * (x 1) ^ 2
      change a * (c - lam₁ * x 0) + b * (c - lam₂ * x 0) ≤ c - (a * lam₁ + b * lam₂) * x 0
      linarith [show (a + b) * c = c by rw [hab, one_mul]]⟩
  have hcont_lam : ∀ x : E, ContinuousOn (fun lam ↦ h x lam) I := fun x ↦ by
    dsimp only [h]; fun_prop
  have hdiff : ∀ lam ∈ I, ContDiff ℝ 1 (fun x ↦ h x lam) := fun lam _ ↦ by
    have hc0 : ContDiff ℝ 1 (fun x : E ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hc1 : ContDiff ℝ 1 (fun x : E ↦ x 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    dsimp only [h]
    exact ((contDiff_const.mul (((hc0.pow 2).sub contDiff_const).pow 2)).add
      (contDiff_const.mul (hc1.pow 2))).sub (contDiff_const.mul hc0)
  have hwlsc : ∀ lam ∈ I, TauCeti.SeqLowerSemicontinuous
      (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam) := fun lam hlam ↦ by
    have : FiniteDimensional ℝ (WeakSpace ℝ E) :=
      LinearEquiv.finiteDimensional (toWeakSpace ℝ E)
    have hcont : Continuous (fun w : WeakSpace ℝ E ↦ h ((toWeakSpace ℝ E).symm w) lam) :=
      (hdiff lam hlam).continuous.comp
        (toWeakSpace ℝ E).symm.toLinearMap.continuous_of_finiteDimensional
    exact hcont.lowerSemicontinuous.seqLowerSemicontinuous
  have hcoerc : ∀ lam ∈ I, TauCeti.HasBoundedSublevelsOn (fun x ↦ h x lam) univ := fun lam _ ↦ by
    have hpow : TauCeti.HasBoundedSublevelsOn
        (fun x : E ↦ (1 / 8 : ℝ) * ‖x‖ ^ 2 - (2 * lam ^ 2 + 1)) univ :=
      (TauCeti.hasBoundedSublevelsOn_sub_const_iff (2 * lam ^ 2 + 1)).mpr
        ((TauCeti.hasBoundedSublevelsOn_norm_pow (V := E) (S := univ) (n := 2)
          (by decide)).const_mul (by norm_num))
    refine hpow.of_le fun x _ ↦ ?_
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    dsimp only [h]; rw [hnorm]
    nlinarith [sq_nonneg (x 0 ^ 2 - 3 / 2), sq_nonneg (x 0 - 4 * lam), sq_nonneg (x 1)]
  have hps : ∀ lam ∈ I, TauCeti.IsPalaisSmale (fun x ↦ h x lam) := by
    intro lam hlam c u hu
    rw [TauCeti.isPalaisSmaleSeqAt_iff] at hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.1.eventually (Iio_mem_nhds (lt_add_one c)))
    have hbdd_tail : Bornology.IsBounded (u '' Ici N) :=
      ((hcoerc lam hlam).isBounded_sublevel (c + 1)).subset
        (by rintro _ ⟨n, hn, rfl⟩; exact ⟨mem_univ _, (hN n hn).le⟩)
    have hbdd : Bornology.IsBounded (range u) :=
      (((finite_lt_nat N).image u).isBounded.union hbdd_tail).subset (by
        rintro _ ⟨n, rfl⟩
        exact (lt_or_ge n N).elim (fun hlt ↦ Or.inl ⟨n, hlt, rfl⟩) (fun hge ↦ Or.inr ⟨n, hge, rfl⟩))
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨x₀, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq
      fun n ↦ mem_closedBall_zero_iff.mpr (hR (u n) (mem_range_self n))
    exact ⟨x₀, σ, hσ, hlim⟩
  have hbdd_x_above : ∀ x : E, BddAbove (range fun lam : I ↦ h x lam) := fun x ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hcont_lam x)
    exact ⟨M, by rintro _ ⟨⟨lam, hlam⟩, rfl⟩; exact hM (mem_image_of_mem _ hlam)⟩
  have hinf_le_zero : ∀ lam : I, (⨅ x : E, h x lam) ≤ 0 := by
    intro ⟨lam, _⟩
    let x₀ : E := WithLp.toLp 2 ![if 0 ≤ lam then (1 : ℝ) else -1, 0]
    have hx₀_val : h x₀ lam ≤ 0 := by
      change (1 / 4) * ((if 0 ≤ lam then (1 : ℝ) else -1) ^ 2 - 1) ^ 2 +
        (1 / 2) * (0 : ℝ) ^ 2 - lam * (if 0 ≤ lam then (1 : ℝ) else -1) ≤ 0
      split_ifs <;> (norm_num; linarith)
    exact (ciInf_le (bddBelow_range_of_wlsc_coerc hE (hwlsc lam ‹_›) (hcoerc lam ‹_›)) x₀).trans
      hx₀_val
  have hsup_ge : ∀ x : E, (1 / 8 : ℝ) ≤ ⨆ lam : I, h x lam := by
    intro x
    let lam_x : I := if x 0 ≤ 0 then ⟨1, by norm_num [I]⟩ else ⟨-1, by norm_num [I]⟩
    have hval : (1 / 8 : ℝ) ≤ h x lam_x := by
      have h1 : (1 / 8 : ℝ) ≤ (1 / 4) * (x 0 ^ 2 - 1) ^ 2 + |x 0| := by
        rcases le_or_gt |x 0| (1 / 2) with hle | hgt
        · have h2 := abs_le.mp hle
          have hsq : x 0 ^ 2 ≤ 1 / 4 := by nlinarith [h2.1, h2.2]
          nlinarith [abs_nonneg (x 0), sq_nonneg (x 0 ^ 2 - 3 / 4)]
        · nlinarith [sq_nonneg (x 0 ^ 2 - 1)]
      dsimp only [h, lam_x]
      split_ifs with hx0
      · rw [abs_of_nonpos hx0] at h1; dsimp only; nlinarith [sq_nonneg (x 1)]
      · push Not at hx0; rw [abs_of_pos hx0] at h1; dsimp only; nlinarith [sq_nonneg (x 1)]
    exact hval.trans (le_ciSup (hbdd_x_above x) lam_x)
  exact exists_open_interval_three_critical_points hE hI_conv ⟨0, by rw [interior_Icc]; norm_num⟩
    hconc hcont_lam hdiff hwlsc hcoerc hps
    (fun lam hlam r ↦ (isCompact_closedBall (0 : E) r).bddAbove_image
      (hdiff lam hlam).continuous.continuousOn)
    hbdd_x_above ⟨0, by rintro _ ⟨lam, rfl⟩; exact hinf_le_zero lam⟩
    ⟨1 / 8, by rintro _ ⟨x, rfl⟩; exact hsup_ge x⟩
    (by linarith [ciSup_le hinf_le_zero, le_ciInf hsup_ge])

/-- **Quadratic sharpness counterexample on `ℝ`.** For `h x lam = (1 / 2) * x ^ 2 - lam * x`, the
strict minimax inequality fails on `I = Set.Icc (-1) 1` (both minimax values equal `0`), and for
every `lam : ℝ` the unique critical point of `x ↦ h x lam` is `x = lam`, so no parameter value
admits three distinct critical points. -/
theorem not_exists_open_interval_three_critical_points_quad :
    let I : Set ℝ := Icc (-1) 1
    let h : ℝ → ℝ → ℝ := fun x lam ↦ (1 / 2) * x ^ 2 - lam * x
    ¬ ((⨆ lam : I, ⨅ x : ℝ, h x lam) < ⨅ x : ℝ, ⨆ lam : I, h x lam) ∧
      ∀ lam : ℝ, ¬ ∃ x₁ x₂ x₃ : ℝ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
        fderiv ℝ (fun x ↦ h x lam) x₁ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₂ = 0 ∧
        fderiv ℝ (fun x ↦ h x lam) x₃ = 0 := by
  intro I h
  have : Nonempty I := ⟨⟨0, by norm_num [I]⟩⟩
  refine ⟨?_, ?_⟩
  · have hsup_ge : (0 : ℝ) ≤ ⨆ lam : I, ⨅ x : ℝ, h x lam := by
      let lam₀ : I := ⟨0, by norm_num [I]⟩
      have hbdd_inf : BddAbove (range fun lam : I ↦ ⨅ x : ℝ, h x lam) := ⟨0, by
        rintro _ ⟨⟨lam, _⟩, rfl⟩
        have hbdd_l : BddBelow (range fun x : ℝ ↦ h x lam) :=
          ⟨-(1 / 2) * lam ^ 2, by rintro _ ⟨x, rfl⟩; dsimp [h]; nlinarith [sq_nonneg (x - lam)]⟩
        exact (ciInf_le hbdd_l 0).trans (by dsimp [h]; norm_num)⟩
      exact (le_ciInf fun x ↦ by dsimp [h, lam₀]; nlinarith [sq_nonneg x]).trans
        (le_ciSup hbdd_inf lam₀)
    have hinf_le : (⨅ x : ℝ, ⨆ lam : I, h x lam) ≤ 0 := by
      have hbdd_sup : BddBelow (range fun x : ℝ ↦ ⨆ lam : I, h x lam) := ⟨0, by
        rintro _ ⟨x, rfl⟩
        let lam₀ : I := ⟨0, by norm_num [I]⟩
        have hbdd_x : BddAbove (range fun lam : I ↦ h x lam) := ⟨(1 / 2) * x ^ 2 + |x|, by
          rintro _ ⟨⟨lam, hlam⟩, rfl⟩
          have habs : |lam| ≤ 1 := abs_le.mpr hlam
          dsimp [h]; nlinarith [neg_abs_le (lam * x), abs_mul lam x,
            mul_le_mul_of_nonneg_right habs (abs_nonneg x)]⟩
        exact (show (0 : ℝ) ≤ h x lam₀ by dsimp [h, lam₀]; nlinarith [sq_nonneg x]).trans
          (le_csSup hbdd_x (mem_range_self lam₀))⟩
      exact (ciInf_le hbdd_sup 0).trans (ciSup_le fun ⟨lam, _⟩ ↦ by dsimp [h]; norm_num)
    linarith
  · rintro lam ⟨x₁, x₂, x₃, hx₁₂, -, -, hdf₁, hdf₂, -⟩
    have huniq (x : ℝ) (hdf : fderiv ℝ (fun z ↦ h z lam) x = 0) : x = lam := by
      have hhas : HasDerivAt (fun z : ℝ ↦ h z lam) (x - lam) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) x x := by
          convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (1 / 2 : ℝ) using 1
          · ext z; dsimp only [Pi.mul_apply]; ring
          · ring
        convert h1.sub ((hasDerivAt_id' x).const_mul lam) using 1; ring
      have hval : fderiv ℝ (fun z ↦ h z lam) x 1 = x - lam := by rw [hhas.hasFDerivAt.fderiv]; simp
      rw [hdf, zero_apply] at hval; linarith
    exact hx₁₂ ((huniq x₁ hdf₁).trans (huniq x₂ hdf₂).symm)

end Witnesses

end CalculusOfVariations
