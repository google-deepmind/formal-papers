/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.GordonMinMax

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gordon's Escape Through a Mesh and Low $M^*$-Estimate for $\ell_p^N \to \ell_2^N$

This module proves Gordon's escape-through-a-mesh theorem (1988) from `gordon_gaussian_minmax`
and derives the Low $M^*$-estimate upper bound for finite-dimensional Gelfand numbers
$c_m(\mathrm{id}: \ell_p^N(\mathbb{R}) \to \ell_2^N(\mathbb{R}))$ ($1 < p \le 2$), under
standard Lean axioms.

## Main results

* `PaperLib.NormedSpace.gordon_escape_through_mesh`: Gordon's escape-through-a-mesh theorem.
* `PaperLib.NormedSpace.gelfandNumber_lpFin_two_real_le`: Low $M^*$-estimate yielding a real
  `m × N` matrix whose kernel obeys `‖x‖₂ ≤ C_p min(1, N^(1 - 1/p) m^(-1/2)) ‖x‖_p`.

*:
  * `gordon_escape_through_mesh`,
    `gelfandNumber_lpFin_two_real_le`.

## References

* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in
  $\mathbb{R}^n$* (1988), Geometric Aspects of Functional Analysis, Lecture Notes in Math. 1317,
  Springer, 84–106, doi:10.1007/BFb0081737.
* R. Vershynin, *High-Dimensional Probability* (2018), Cambridge University Press, Chapter 9,
  Corollary 9.2.6, ISBN 9781108415194, doi:10.1017/9781108231596.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators

namespace PaperLib.NormedSpace

section EscapeThroughMesh

private lemma exists_sphere_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Fin d → ℝ),
      (∀ u ∈ U, ∑ i : Fin d, (u i) ^ 2 = 1) ∧
      (∀ v : Fin d → ℝ, ∑ i : Fin d, (v i) ^ 2 = 1 →
        ∃ u ∈ U, √(∑ i : Fin d, (v i - u i) ^ 2) ≤ δ) := by
  let S : Set (Fin d → ℝ) := {v | ∑ i : Fin d, (v i) ^ 2 = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : (v i) ^ 2 ≤ 1 := by
      calc (v i) ^ 2 ≤ ∑ j : Fin d, (v j) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hv
    exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have hS_comp : IsCompact S := (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hS_closed, hS_bdd⟩
  let B : (Fin d → ℝ) → Set (Fin d → ℝ) := fun u ↦ {v | √(∑ i : Fin d, (v i - u i) ^ 2) < δ}
  have hB_open : ∀ u, IsOpen (B u) := fun u ↦
    isOpen_lt (Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).sub continuous_const).pow 2)) continuous_const
  have hcov : S ⊆ ⋃ u ∈ S, B u := fun v hv ↦
    Set.mem_biUnion hv (by simp [B, hδ])
  obtain ⟨U, hUS, hUfin, hUcov⟩ := hS_comp.elim_finite_subcover_image (fun u _ ↦ hB_open u) hcov
  refine ⟨hUfin.toFinset, fun u hu ↦ hUS (hUfin.mem_toFinset.mp hu), fun v hv ↦ ?_⟩
  obtain ⟨u, huU, hvu⟩ := Set.mem_iUnion₂.mp (hUcov hv)
  exact ⟨u, hUfin.mem_toFinset.mpr huU, hvu.le⟩

/-- **Gordon's escape-through-a-mesh theorem (1988)**: let `m, N ≥ 1` and let `S ⊆ S^{N-1}` be a
closed subset of the Euclidean unit sphere in `Fin N → ℝ`. If `f : (Fin N → ℝ) → ℝ` is integrable
under `stdGaussianPi (Fin N)`, dominates `∑ r, g r * x r` for all `x ∈ S`, and satisfies
`∫ g, f g ∂γ_N < (1 / 2) * ∫ h, √(∑ s, (h s) ^ 2) ∂γ_m`, then there exists a real `m × N` matrix
`G` such that `G x ≠ 0` for every `x ∈ S`. -/
theorem gordon_escape_through_mesh {m N : ℕ} (hm : 1 ≤ m)
    {S : Set (Fin N → ℝ)} (hS_closed : IsClosed S)
    (hS_sphere : ∀ x ∈ S, ∑ r : Fin N, (x r) ^ 2 = 1)
    {f : (Fin N → ℝ) → ℝ} (hf_int : Integrable f (stdGaussianPi (Fin N)))
    (hf_dom : ∀ x ∈ S, ∀ g : Fin N → ℝ, ∑ r : Fin N, g r * x r ≤ f g)
    (hgap : ∫ g, f g ∂(stdGaussianPi (Fin N)) <
      (1 / 2 : ℝ) * ∫ h, √(∑ s : Fin m, (h s) ^ 2) ∂(stdGaussianPi (Fin m))) :
    ∃ G : Fin m × Fin N → ℝ,
      ∀ x ∈ S, ∃ s : Fin m, ∑ r : Fin N, G (s, r) * x r ≠ 0 := by
  by_cases hSne : S.Nonempty
  · -- Construct a finite 1/2-net U of S^{m-1}
    obtain ⟨U, hUsph, hUnet⟩ := exists_sphere_net m (δ := 1 / 2) (by norm_num)
    have hUne : U.Nonempty := by
      let e0 : Fin m → ℝ := fun s ↦ if s = ⟨0, hm⟩ then 1 else 0
      have he0 : ∑ s : Fin m, (e0 s) ^ 2 = 1 := by simp [e0]
      obtain ⟨u, hu, _⟩ := hUnet e0 he0
      exact ⟨u, hu⟩
    have hU_lb : ∀ h : Fin m → ℝ,
        (1 / 2 : ℝ) * √(∑ s : Fin m, (h s) ^ 2) ≤
          U.sup' hUne fun u ↦ ∑ s : Fin m, h s * u s := by
      intro h
      by_cases h0 : ∑ s : Fin m, (h s) ^ 2 = 0
      · rw [h0, Real.sqrt_zero, mul_zero]
        have hh : ∀ s, h s = 0 := fun s ↦ by
          have := Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (h j))
            |>.mp h0 s (Finset.mem_univ s)
          exact sq_eq_zero_iff.mp this
        obtain ⟨u₀, hu₀⟩ := hUne
        have hle := Finset.le_sup' (f := fun u ↦ ∑ s : Fin m, h s * u s) hu₀
        simpa [hh] using hle
      · have hpos : 0 < ∑ s : Fin m, (h s) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm h0)
        set nh := √(∑ s : Fin m, (h s) ^ 2)
        have hnh_pos : 0 < nh := Real.sqrt_pos.mpr hpos
        let v : Fin m → ℝ := fun s ↦ h s / nh
        have hv : ∑ s : Fin m, (v s) ^ 2 = 1 := by
          have hsq : nh ^ 2 = ∑ s : Fin m, (h s) ^ 2 := Real.sq_sqrt hpos.le
          simp only [v, div_pow, ← Finset.sum_div, hsq, div_self hpos.ne']
        obtain ⟨u, huU, hdist⟩ := hUnet v hv
        have hdist_sq : ∑ s : Fin m, (v s - u s) ^ 2 ≤ 1 / 4 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
          linarith
        have hinner : 1 / 2 ≤ ∑ s : Fin m, v s * u s := by
          have hexp : ∑ s : Fin m, (v s - u s) ^ 2 =
              (∑ s : Fin m, (v s) ^ 2) + (∑ s : Fin m, (u s) ^ 2) -
                2 * ∑ s : Fin m, v s * u s := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hexp, hv, hUsph u huU] at hdist_sq
          linarith
        have hmul : (1 / 2 : ℝ) * nh ≤ ∑ s : Fin m, h s * u s := by
          have heq : nh * ∑ s : Fin m, v s * u s = ∑ s : Fin m, h s * u s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ by dsimp [v]; field_simp [hnh_pos.ne']
          nlinarith
        exact hmul.trans (Finset.le_sup' (f := fun u' ↦ ∑ s : Fin m, h s * u' s) huU)
    -- Bound 𝔼[‖G‖_F] to choose mesh radius δ > 0
    have hnormF_int : Integrable (fun G : Fin m × Fin N → ℝ ↦
        √(∑ sr : Fin m × Fin N, (G sr) ^ 2)) (stdGaussianPi (Fin m × Fin N)) := by
      refine (integrable_sum_abs_stdGaussianPi (Fin m × Fin N)).mono'
        (Real.continuous_sqrt.comp (continuous_finsetSum _ fun sr _ ↦
          (continuous_apply sr).pow 2)).aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      have hsq_le : ∀ s : Finset (Fin m × Fin N),
          ∑ sr ∈ s, (G sr) ^ 2 ≤ (∑ sr ∈ s, |G sr|) ^ 2 := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a t hat ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_sq]
          have hnn : 0 ≤ 2 * |G a| * ∑ sr ∈ t, |G sr| :=
            mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          rw [sq_abs]
          linarith
      exact hsq_le Finset.univ
    set EF : ℝ := ∫ G, √(∑ sr : Fin m × Fin N, (G sr) ^ 2) ∂(stdGaussianPi (Fin m × Fin N))
    have hEF_nn : 0 ≤ EF := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
    set gap : ℝ := (1 / 2 : ℝ) * ∫ h, √(∑ s : Fin m, (h s) ^ 2) ∂(stdGaussianPi (Fin m)) -
      ∫ g, f g ∂(stdGaussianPi (Fin N))
    have hgap_pos : 0 < gap := sub_pos.mpr hgap
    set δ : ℝ := gap / (2 * (EF + 1))
    have hδ_pos : 0 < δ := div_pos hgap_pos (by linarith)
    -- Construct a finite δ-net T ⊆ S by compactness of S
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro r; rw [Real.norm_eq_abs]
      have hsq : (v r) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)).trans_eq (hS_sphere v hv)
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
    have hS_comp : IsCompact S := (Metric.isCompact_iff_isClosed_bounded).mpr ⟨hS_closed, hS_bdd⟩
    let B : (Fin N → ℝ) → Set (Fin N → ℝ) := fun y ↦ {x | √(∑ r : Fin N, (x r - y r) ^ 2) < δ}
    have hB_open : ∀ y, IsOpen (B y) := fun y ↦
      isOpen_lt (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ ↦
        ((continuous_apply r).sub continuous_const).pow 2)) continuous_const
    obtain ⟨Tset, hTsetS, hTfin, hTcov⟩ := hS_comp.elim_finite_subcover_image (fun y _ ↦ hB_open y)
      (fun x hx ↦ Set.mem_biUnion hx (by simp [B, hδ_pos]))
    let T : Finset (Fin N → ℝ) := hTfin.toFinset
    have hTS : ∀ y ∈ T, y ∈ S := fun y hy ↦ hTsetS (hTfin.mem_toFinset.mp hy)
    have hTne : T.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hSne
      obtain ⟨y, hyT, _⟩ := Set.mem_iUnion₂.mp (hTcov hx₀)
      exact ⟨y, hTfin.mem_toFinset.mpr hyT⟩
    -- Apply Gordon's finite min-max inequality to T and U
    have : Nonempty T := hTne.to_subtype
    have : Nonempty U := hUne.to_subtype
    have hgordon := gordon_gaussian_minmax (ι := T) (κ := U)
      (fun y ↦ y.val) (fun u ↦ u.val) (fun y ↦ hS_sphere y.val (hTS y.val y.property))
          (fun u ↦ hUsph u.val u.property)
    -- Bound the left-hand side of Gordon from below by gap
    have hint_hnorm : Integrable (fun h : Fin m → ℝ ↦ √(∑ s : Fin m, (h s) ^ 2))
        (stdGaussianPi (Fin m)) := by
      refine (integrable_sum_abs_stdGaussianPi (Fin m)).mono'
        (Real.continuous_sqrt.comp (continuous_finsetSum _ fun s _ ↦
          (continuous_apply s).pow 2)).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      have hsq_le : ∀ s : Finset (Fin m), ∑ i ∈ s, (h i) ^ 2 ≤ (∑ i ∈ s, |h i|) ^ 2 := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a t hat ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_sq, sq_abs]
          have hnn : 0 ≤ 2 * |h a| * ∑ i ∈ t, |h i| :=
            mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          linarith
      exact hsq_le Finset.univ
    have hcont_sup_T : Continuous (fun g : Fin N → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : T ↦ ∑ r : Fin N, g r * y.val r) := by
      have hsup : ∀ {γ : Type} (s : Finset γ) (hs : s.Nonempty) (F : γ → (Fin N → ℝ) → ℝ),
          (∀ c ∈ s, Continuous (F c)) → Continuous (fun g ↦ s.sup' hs fun c ↦ F c g) := by
        intro γ s hs F hF
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a => simpa using hF a (Finset.mem_singleton_self a)
        | cons a t hat ht ih =>
          simpa [Finset.sup'_cons ht _] using (hF a (Finset.mem_cons_self a t)).max
            (ih fun c hc ↦ hF c (Finset.mem_cons_of_mem hc))
      exact hsup Finset.univ Finset.univ_nonempty
        (fun (y : T) (g : Fin N → ℝ) ↦ ∑ r : Fin N, g r * y.val r) fun y _ ↦ by fun_prop
    have hint_supT : Integrable (fun g : Fin N → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun y : T ↦ ∑ r : Fin N, g r * y.val r)
        (stdGaussianPi (Fin N)) := by
      let C : ℝ := ∑ y : T, ∑ r : Fin N, |y.val r|
      refine ((integrable_sum_abs_stdGaussianPi (Fin N)).const_mul C).mono'
        hcont_sup_T.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun y : T ↦ ∑ r : Fin N, g r * y.val r)
      rw [hy₀]
      calc |∑ r : Fin N, g r * y₀.val r|
          ≤ ∑ r : Fin N, |y₀.val r| * |g r| := by
            simpa [abs_mul, mul_comm] using Finset.abs_sum_le_sum_abs (fun r ↦ g r * y₀.val r) _
        _ ≤ ∑ r : Fin N, |y₀.val r| * (∑ r' : Fin N, |g r'|) :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun r' : Fin N ↦ |g r'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)) (abs_nonneg _)
        _ ≤ C * ∑ r' : Fin N, |g r'| := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun y : T ↦ ∑ r : Fin N, |y.val r|)
                (fun y _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ y₀))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hint_supU : Integrable (fun h : Fin m → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ s : Fin m, h s * u.val s)
        (stdGaussianPi (Fin m)) := by
      let C : ℝ := ∑ u : U, ∑ s : Fin m, |u.val s|
      have hcont : Continuous (fun h : Fin m → ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty fun u : U ↦ ∑ s : Fin m, h s * u.val s) := by
        have hsup : ∀ {γ : Type} (s : Finset γ) (hs : s.Nonempty) (F : γ → (Fin m → ℝ) → ℝ),
            (∀ c ∈ s, Continuous (F c)) → Continuous (fun h ↦ s.sup' hs fun c ↦ F c h) := by
          intro γ s hs F hF
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hF a (Finset.mem_singleton_self a)
          | cons a t hat ht ih =>
            simpa [Finset.sup'_cons ht _] using (hF a (Finset.mem_cons_self a t)).max
              (ih fun c hc ↦ hF c (Finset.mem_cons_of_mem hc))
        exact hsup Finset.univ Finset.univ_nonempty
          (fun (u : U) (h : Fin m → ℝ) ↦ ∑ s : Fin m, h s * u.val s) fun u _ ↦ by fun_prop
      refine ((integrable_sum_abs_stdGaussianPi (Fin m)).const_mul C).mono'
        hcont.aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
      rw [Real.norm_eq_abs]
      obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun u : U ↦ ∑ s : Fin m, h s * u.val s)
      rw [hu₀]
      calc |∑ s : Fin m, h s * u₀.val s|
          ≤ ∑ s : Fin m, |u₀.val s| * |h s| := by
            simpa [abs_mul, mul_comm] using Finset.abs_sum_le_sum_abs (fun s ↦ h s * u₀.val s) _
        _ ≤ ∑ s : Fin m, |u₀.val s| * (∑ s' : Fin m, |h s'|) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun s' : Fin m ↦ |h s'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)) (abs_nonneg _)
        _ ≤ C * ∑ s' : Fin m, |h s'| := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun u : U ↦ ∑ s : Fin m, |u.val s|)
                (fun u _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u₀))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hsupT_le : ∫ g, Finset.univ.sup' Finset.univ_nonempty (fun y : T ↦
        ∑ r : Fin N, g r * y.val r) ∂(stdGaussianPi (Fin N)) ≤
        ∫ g, f g ∂(stdGaussianPi (Fin N)) :=
      integral_mono hint_supT hf_int fun g ↦
        Finset.sup'_le _ _ fun y _ ↦ hf_dom y.val (hTS y.val y.property) g
    have hsupU_ge : (1 / 2 : ℝ) * ∫ h, √(∑ s : Fin m, (h s) ^ 2) ∂(stdGaussianPi (Fin m)) ≤
        ∫ h, Finset.univ.sup' Finset.univ_nonempty (fun u : U ↦ ∑ s : Fin m, h s * u.val s)
          ∂(stdGaussianPi (Fin m)) := by
      rw [← integral_const_mul]
      refine integral_mono (hint_hnorm.const_mul _) hint_supU fun h ↦ ?_
      refine (hU_lb h).trans ?_
      exact Finset.sup'_le _ _ fun u hu ↦
        Finset.le_sup' (f := fun u' : U ↦ ∑ s : Fin m, h s * u'.val s) (Finset.mem_univ ⟨u, hu⟩)
    -- Bound the RHS of Gordon above by 𝔼[min_{y ∈ T} ‖G y‖₂]
    let minG : (Fin m × Fin N → ℝ) → ℝ := fun G ↦
      Finset.univ.inf' Finset.univ_nonempty fun y : T ↦
        √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y.val r) ^ 2)
    have hpt_le : ∀ G : Fin m × Fin N → ℝ,
        (Finset.univ.inf' Finset.univ_nonempty fun y : T ↦
          Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y.val r) ≤ minG G := by
      intro G
      refine Finset.le_inf' _ _ fun y _ ↦ ?_
      refine (Finset.inf'_le (fun y' : T ↦
        Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
          ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y'.val r) (Finset.mem_univ y)).trans ?_
      refine Finset.sup'_le _ _ fun u _ ↦ ?_
      have heq : ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y.val r =
          ∑ s : Fin m, (∑ r : Fin N, G (s, r) * y.val r) * u.val s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [heq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun s : Fin m ↦ ∑ r : Fin N, G (s, r) * y.val r) (fun s : Fin m ↦ u.val s)
      rw [hUsph u.val u.property, mul_one] at hcs
      exact (le_abs_self _).trans (Real.abs_le_sqrt hcs)
    have hminG_int : Integrable minG (stdGaussianPi (Fin m × Fin N)) := by
      have hcont : Continuous minG := by
        have hinf : ∀ {γ : Type} (s : Finset γ) (hs : s.Nonempty)
            (F : γ → (Fin m × Fin N → ℝ) → ℝ),
            (∀ c ∈ s, Continuous (F c)) → Continuous (fun G ↦ s.inf' hs fun c ↦ F c G) := by
          intro γ s hs F hF
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hF a (Finset.mem_singleton_self a)
          | cons a t hat ht ih =>
            simpa [Finset.inf'_cons ht _] using (hF a (Finset.mem_cons_self a t)).min
              (ih fun c hc ↦ hF c (Finset.mem_cons_of_mem hc))
        exact hinf Finset.univ Finset.univ_nonempty
          (fun (y : T) (G : Fin m × Fin N → ℝ) ↦
            √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y.val r) ^ 2)) fun y _ ↦ by fun_prop
      refine hnormF_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun y : T ↦ √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y.val r) ^ 2))
      rw [Real.norm_eq_abs,
        abs_of_nonneg (by dsimp only [minG]; rw [hy₀]; exact Real.sqrt_nonneg _)]
      dsimp only [minG]; rw [hy₀]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r : Fin N ↦ G (s, r)) (fun r : Fin N ↦ y₀.val r)
      rwa [hS_sphere y₀.val (hTS y₀.val y₀.property), mul_one] at hcs
    have hRHS_int : Integrable (fun G : Fin m × Fin N → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun y : T ↦
          Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y.val r)
        (stdGaussianPi (Fin m × Fin N)) := by
      refine hnormF_int.mono' ?_ (ae_of_all _ fun G ↦ ?_)
      · have hsup : ∀ {γ : Type} (s : Finset γ) (hs : s.Nonempty)
            (F : γ → (Fin m × Fin N → ℝ) → ℝ),
            (∀ c ∈ s, Continuous (F c)) → Continuous (fun G ↦ s.sup' hs fun c ↦ F c G) := by
          intro γ s hs F hF
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hF a (Finset.mem_singleton_self a)
          | cons a t hat ht ih =>
            simpa [Finset.sup'_cons ht _] using (hF a (Finset.mem_cons_self a t)).max
              (ih fun c hc ↦ hF c (Finset.mem_cons_of_mem hc))
        have hinf : ∀ {γ : Type} (s : Finset γ) (hs : s.Nonempty)
            (F : γ → (Fin m × Fin N → ℝ) → ℝ),
            (∀ c ∈ s, Continuous (F c)) → Continuous (fun G ↦ s.inf' hs fun c ↦ F c G) := by
          intro γ s hs F hF
          induction hs using Finset.Nonempty.cons_induction with
          | singleton a => simpa using hF a (Finset.mem_singleton_self a)
          | cons a t hat ht ih =>
            simpa [Finset.inf'_cons ht _] using (hF a (Finset.mem_cons_self a t)).min
              (ih fun c hc ↦ hF c (Finset.mem_cons_of_mem hc))
        exact (hinf Finset.univ Finset.univ_nonempty
          (fun (y : T) (G : Fin m × Fin N → ℝ) ↦
            Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
              ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y.val r) fun y _ ↦
          hsup Finset.univ Finset.univ_nonempty
            (fun (u : U) (G : Fin m × Fin N → ℝ) ↦
              ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y.val r)
            fun u _ ↦ by fun_prop).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_le]
        obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun y : T ↦ Finset.univ.sup' Finset.univ_nonempty fun u : U ↦
            ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y.val r)
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun u : U ↦ ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u.val s * y₀.val r)
        rw [hy₀, hu₀]
        have hbd : |∑ s : Fin m, ∑ r : Fin N, G (s, r) * u₀.val s * y₀.val r| ≤
            √(∑ sr : Fin m × Fin N, (G sr) ^ 2) := by
          have heq : ∑ s : Fin m, ∑ r : Fin N, G (s, r) * u₀.val s * y₀.val r =
              ∑ sr : Fin m × Fin N, G sr * (u₀.val sr.1 * y₀.val sr.2) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
          rw [heq]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun sr : Fin m × Fin N ↦ G sr) (fun sr : Fin m × Fin N ↦ u₀.val sr.1 * y₀.val sr.2)
          have hunit : ∑ sr : Fin m × Fin N, (u₀.val sr.1 * y₀.val sr.2) ^ 2 = 1 := by
            rw [Fintype.sum_prod_type]
            simp only [mul_pow, ← Finset.mul_sum, hS_sphere y₀.val
                (hTS y₀.val y₀.property), mul_one,
              hUsph u₀.val u₀.property]
          rw [hunit, mul_one] at hcs
          exact Real.abs_le_sqrt hcs
        exact abs_le.mp hbd
    have hEminG : gap ≤ ∫ G, minG G ∂(stdGaussianPi (Fin m × Fin N)) := by
      have h1 := integral_mono hRHS_int hminG_int hpt_le
      dsimp only [gap]
      linarith [hgordon, hsupU_ge, hsupT_le, h1]
    have hpos_diff : 0 < ∫ G, (minG G - δ * √(∑ sr : Fin m × Fin N, (G sr) ^ 2))
        ∂(stdGaussianPi (Fin m × Fin N)) := by
      rw [integral_sub hminG_int (hnormF_int.const_mul δ), integral_const_mul]
      have hδEF : δ * EF < gap := by
        dsimp [δ]
        have h1 : EF / (EF + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have h2 : gap / (2 * (EF + 1)) * EF = (gap / 2) * (EF / (EF + 1)) := by
          field_simp [(by linarith : EF + 1 ≠ 0)]
        rw [h2]; nlinarith
      linarith
    -- Extract a single matrix G with minG G > δ * ‖G‖_F
    have hexists : ∃ G : Fin m × Fin N → ℝ,
        δ * √(∑ sr : Fin m × Fin N, (G sr) ^ 2) < minG G := by
      by_contra hall
      push Not at hall
      have hle0 : ∫ G, (minG G - δ * √(∑ sr : Fin m × Fin N, (G sr) ^ 2))
          ∂(stdGaussianPi (Fin m × Fin N)) ≤ 0 :=
        integral_nonpos fun G ↦ sub_nonpos.mpr (hall G)
      linarith
    obtain ⟨G, hG⟩ := hexists
    refine ⟨G, fun x hx ↦ ?_⟩
    obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp (hTcov hx)
    have hle_y : minG G ≤ √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y r) ^ 2) := by
      let ySub : T := ⟨y, hTfin.mem_toFinset.mpr hyT⟩
      exact Finset.inf'_le
        (f := fun y' : T ↦ √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y'.val r) ^ 2))
        (Finset.mem_univ ySub)
    have hy_gt : δ * √(∑ sr : Fin m × Fin N, (G sr) ^ 2) <
        √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y r) ^ 2) :=
      hG.trans_le hle_y
    by_contra hall0
    push Not at hall0
    have hsub : ∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r =
        ∑ r : Fin N, G (s, r) * (y r - x r) := fun s ↦ by
      have : ∑ r : Fin N, G (s, r) * (y r - x r) =
          (∑ r : Fin N, G (s, r) * y r) - (∑ r : Fin N, G (s, r) * x r) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [this, hall0 s, sub_zero]
    have hle_diff : √(∑ s : Fin m, (∑ r : Fin N, G (s, r) * y r) ^ 2) ≤
        √(∑ sr : Fin m × Fin N, (G sr) ^ 2) * √(∑ r : Fin N, (x r - y r) ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [hsub s]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun r : Fin N ↦ G (s, r)) (fun r : Fin N ↦ y r - x r)
      have heq : ∑ r : Fin N, (y r - x r) ^ 2 = ∑ r : Fin N, (x r - y r) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by ring
      rwa [heq] at hcs
    have hle_δ : √(∑ sr : Fin m × Fin N, (G sr) ^ 2) * √(∑ r : Fin N, (x r - y r) ^ 2) ≤
        δ * √(∑ sr : Fin m × Fin N, (G sr) ^ 2) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hxy.le (Real.sqrt_nonneg _)
    linarith
  · exact ⟨0, fun x hx ↦ (hSne ⟨x, hx⟩).elim⟩

private lemma integral_euclid_norm_stdGaussianPi_ge (m : ℕ) :
    (∫ t : ℝ, |t| ∂(gaussianReal 0 1)) * √(m : ℝ) ≤
      ∫ h, √(∑ s : Fin m, (h s) ^ 2) ∂(stdGaussianPi (Fin m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_h : Integrable (fun h : Fin m → ℝ ↦ √(∑ s : Fin m, (h s) ^ 2))
      (stdGaussianPi (Fin m)) := by
    refine (integrable_sum_abs_stdGaussianPi (Fin m)).mono'
      (Real.continuous_sqrt.comp (continuous_finsetSum _ fun s _ ↦
        (continuous_apply s).pow 2)).aestronglyMeasurable (ae_of_all _ fun h ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
    have hsq_le : ∀ s : Finset (Fin m), ∑ i ∈ s, (h i) ^ 2 ≤ (∑ i ∈ s, |h i|) ^ 2 := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp
      | cons a t hat ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq, sq_abs]
        have hnn : 0 ≤ 2 * |h a| * ∑ i ∈ t, |h i| :=
          mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        linarith
    exact hsq_le Finset.univ
  have hpt : ∀ h : Fin m → ℝ,
      (∑ s : Fin m, |h s|) / √(m : ℝ) ≤ √(∑ s : Fin m, (h s) ^ 2) := by
    intro h
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s : Fin m ↦ |h s|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    have hnn : 0 ≤ ∑ s : Fin m, |h s| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (Real.le_sqrt hnn (by positivity)).mpr hcs
  have h1 := integral_mono
    ((integrable_sum_abs_stdGaussianPi (Fin m)).div_const √(m : ℝ)) hint_h hpt
  rw [integral_div, integral_finsetSum _ fun s _ ↦ integrable_coord_stdGaussianPi s] at h1
  have hcoord : ∀ s : Fin m, ∫ h : Fin m → ℝ, |h s| ∂(stdGaussianPi (Fin m)) =
      ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    intro s
    have hmp : MeasurePreserving (Function.eval s) (stdGaussianPi (Fin m)) (gaussianReal 0 1) := by
      rw [stdGaussianPi_def]
      exact measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) s
    have h : ∫ x, |x| ∂(Measure.map (Function.eval s) (stdGaussianPi (Fin m))) =
        ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by rw [hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ continuous_abs.aestronglyMeasurable)] at h
    exact h
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have hdiv : (m : ℝ) * (∫ t : ℝ, |t| ∂(gaussianReal 0 1)) / √(m : ℝ) =
      (∫ t : ℝ, |t| ∂(gaussianReal 0 1)) * √(m : ℝ) := by
    have hsq : √(m : ℝ) * √(m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    rw [div_eq_iff (Real.sqrt_pos.mpr hm_pos).ne', mul_assoc, hsq, mul_comm]
  linarith

private lemma integrable_rpow_abs_gaussianReal {q : ℝ} (hq : 1 ≤ q) :
    Integrable (fun t : ℝ ↦ |t| ^ q) (gaussianReal 0 1) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let qnn : ℝ≥0 := ⟨q, hq0.le⟩
  have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) qnn
  have hq_ne : (qnn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hq_pos : (qnn : ℝ≥0∞) ≠ 0 := by
    intro h0
    have h1 : (qnn : ℝ) = 0 := by
      have : qnn = 0 := ENNReal.coe_eq_zero.mp h0
      rw [this]; rfl
    exact hq0.ne' h1
  have h := hmem.integrable_norm_rpow hq_pos hq_ne
  have htoReal : (qnn : ℝ≥0∞).toReal = q := by
    rw [ENNReal.coe_toReal]
    rfl
  simpa only [id_eq, Real.norm_eq_abs, htoReal] using h

private lemma integral_lp_norm_stdGaussianPi_le {q : ℝ} (hq : 1 ≤ q) (N : ℕ) :
    Integrable (fun g : Fin N → ℝ ↦ (∑ r : Fin N, |g r| ^ q) ^ (1 / q))
      (stdGaussianPi (Fin N)) ∧
    ∫ g, (∑ r : Fin N, |g r| ^ q) ^ (1 / q) ∂(stdGaussianPi (Fin N)) ≤
      (∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1)) ^ (1 / q) * (N : ℝ) ^ (1 / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h1q_pos : 0 < 1 / q := div_pos zero_lt_one hq0
  have h1q_le : 1 / q ≤ 1 := (div_le_one hq0).mpr hq
  have hint_q : ∀ r : Fin N, Integrable (fun g : Fin N → ℝ ↦ |g r| ^ q)
      (stdGaussianPi (Fin N)) := by
    intro r
    have hmp : MeasurePreserving (Function.eval r) (stdGaussianPi (Fin N)) (gaussianReal 0 1) := by
      rw [stdGaussianPi_def]
      exact measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) r
    exact hmp.integrable_comp_of_integrable (integrable_rpow_abs_gaussianReal hq)
  have hint_sum : Integrable (fun g : Fin N → ℝ ↦ ∑ r : Fin N, |g r| ^ q)
      (stdGaussianPi (Fin N)) := integrable_finsetSum _ fun r _ ↦ hint_q r
  have hint_rpow : Integrable (fun g : Fin N → ℝ ↦ (∑ r : Fin N, |g r| ^ q) ^ (1 / q))
      (stdGaussianPi (Fin N)) := by
    have hcont : Continuous (fun g : Fin N → ℝ ↦ (∑ r : Fin N, |g r| ^ q) ^ (1 / q)) :=
      (continuous_finsetSum _ fun r _ ↦ (continuous_apply r).abs.rpow_const
        fun _ ↦ Or.inr hq0.le).rpow_const fun _ ↦ Or.inr h1q_pos.le
    refine ((integrable_const (1 : ℝ)).add hint_sum).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)
    set S := ∑ r : Fin N, |g r| ^ q
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hS_nn _)]
    simp only [Pi.add_apply]
    by_cases hS1 : S ≤ 1
    · exact (Real.rpow_le_one hS_nn hS1 h1q_pos.le).trans (by linarith)
    · push Not at hS1
      exact (Real.rpow_le_rpow_of_exponent_le hS1.le h1q_le).trans (by rw [Real.rpow_one]; linarith)
  refine ⟨hint_rpow, ?_⟩
  -- Jensen's inequality for t ↦ t ^ q on [0, ∞) (convex since q ≥ 1)
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_rpow hq
  have hcont_on : ContinuousOn (fun t : ℝ ↦ t ^ q) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le
  have hmem_Ici : ∀ᵐ g ∂(stdGaussianPi (Fin N)),
      (∑ r : Fin N, |g r| ^ q) ^ (1 / q) ∈ Set.Ici (0 : ℝ) :=
    ae_of_all _ fun g ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) _
  have hcomp_eq : (fun g : Fin N → ℝ ↦ ((∑ r : Fin N, |g r| ^ q) ^ (1 / q)) ^ q) =
      fun g ↦ ∑ r : Fin N, |g r| ^ q := by
    funext g
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hint_comp : Integrable ((fun t : ℝ ↦ t ^ q) ∘
      fun x : Fin N → ℝ ↦ (∑ r : Fin N, |x r| ^ q) ^ (1 / q)) (stdGaussianPi (Fin N)) := by
    change Integrable (fun g : Fin N → ℝ ↦ ((∑ r : Fin N, |g r| ^ q) ^ (1 / q)) ^ q) _
    rw [hcomp_eq]
    exact hint_sum
  have hjensen := hconv.map_integral_le hcont_on isClosed_Ici hmem_Ici hint_rpow hint_comp
  change (∫ g, (∑ r : Fin N, |g r| ^ q) ^ (1 / q) ∂(stdGaussianPi (Fin N))) ^ q ≤
    ∫ g, ((∑ r : Fin N, |g r| ^ q) ^ (1 / q)) ^ q ∂(stdGaussianPi (Fin N)) at hjensen
  rw [hcomp_eq, integral_finsetSum _ fun r _ ↦ hint_q r] at hjensen
  have hcoord : ∀ r : Fin N, ∫ g : Fin N → ℝ, |g r| ^ q ∂(stdGaussianPi (Fin N)) =
      ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) := by
    intro r
    have hmp : MeasurePreserving (Function.eval r) (stdGaussianPi (Fin N)) (gaussianReal 0 1) := by
      rw [stdGaussianPi_def]
      exact measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) r
    have h : ∫ x, |x| ^ q ∂(Measure.map (Function.eval r) (stdGaussianPi (Fin N))) =
        ∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1) := by rw [hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ (continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable)]
      at h
    exact h
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hjensen
  have hI_nn : 0 ≤ ∫ g, (∑ r : Fin N, |g r| ^ q) ^ (1 / q) ∂(stdGaussianPi (Fin N)) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hjensen h1q_pos.le
  rw [← Real.rpow_mul hI_nn, mul_one_div_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Nat.cast_nonneg N) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    mul_comm] at hpow
  exact hpow

/-- **Low $M^*$-estimate for $\ell_p^N(\mathbb{R}) \to \ell_2^N(\mathbb{R})$**: for every
`1 < p ≤ 2`, there exists `C > 0` depending only on `p` such that for all `1 ≤ m < N`, there
exists a real `m × N` matrix `G` such that every `x ∈ ker G` satisfies
`√(∑ r, (x r) ^ 2) ≤ C * min 1 (N ^ (1 - 1 / p) * m ^ (-(1 / 2))) * (∑ r, |x r| ^ p) ^ (1 / p)`.
-/
theorem gelfandNumber_lpFin_two_real_le {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N m : ℕ), 1 ≤ m → m < N →
        ∃ G : Fin m × Fin N → ℝ,
          ∀ x : Fin N → ℝ, (∀ s : Fin m, ∑ r : Fin N, G (s, r) * x r = 0) →
            √(∑ r : Fin N, (x r) ^ 2) ≤
              C * min 1 ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
                (∑ r : Fin N, |x r| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set q : ℝ := p / (p - 1)
  have hq_gt : 1 < q := by
    dsimp [q]; rw [one_lt_div (sub_pos.mpr hp1)]; linarith
  have hconj : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    dsimp [q]; field_simp [(sub_pos.mpr hp1).ne']; ring
  have h1q_eq : 1 / q = 1 - 1 / p := by
    have := hconj.inv_add_inv_eq_one
    simp only [one_div]; linarith
  set c_abs : ℝ := ∫ t : ℝ, |t| ∂(gaussianReal 0 1)
  have hc_abs_pos : 0 < c_abs := by
    have hnn : 0 ≤ c_abs := integral_nonneg fun _ ↦ abs_nonneg _
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hint_abs : Integrable (fun t : ℝ ↦ |t|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    have hae : ∀ᵐ t ∂(gaussianReal 0 1), |t| = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_abs).mp h0.symm
    have hsq0 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 0 := by
      have hae2 : (fun t : ℝ ↦ t ^ 2) =ᵐ[gaussianReal 0 1] fun _ ↦ (0 : ℝ) :=
        hae.mono fun t ht ↦ by simp [abs_eq_zero.mp ht]
      rw [integral_congr_ae hae2, integral_zero]
    have hvar : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at hv
      simp only [id_eq, NNReal.coe_one] at hv
      rw [integral_id_gaussianReal] at hv
      simpa using hv
    linarith
  set Mq : ℝ := (∫ t : ℝ, |t| ^ q ∂(gaussianReal 0 1)) ^ (1 / q)
  have hMq_nn : 0 ≤ Mq := Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  set C : ℝ := max 1 (4 * (Mq + 1) / c_abs)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun N m hm hmn ↦ ?_⟩
  by_cases hmin : (N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ)) ≥ 1
  · -- Trivial regime: G = 0 suffices since ‖x‖₂ ≤ ‖x‖_p for p ≤ 2
    refine ⟨0, fun x _ ↦ ?_⟩
    rw [min_eq_left hmin, mul_one]
    have h2_le_p : √(∑ r : Fin N, (x r) ^ 2) ≤ (∑ r : Fin N, |x r| ^ p) ^ (1 / p) := by
      have h1 : ∑ r : Fin N, |x r| ^ (2 : ℝ) ≤ (∑ r : Fin N, |x r| ^ p) ^ (2 / p) := by
        by_cases hS : ∑ r : Fin N, |x r| ^ p = 0
        · have hx0 : ∀ r, x r = 0 := fun r ↦ by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) ↦
              Real.rpow_nonneg (abs_nonneg (x j)) p).mp hS r (Finset.mem_univ r)
            exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp this)
          simp only [hx0, abs_zero, Real.zero_rpow two_ne_zero, Real.zero_rpow hp0.ne',
            Finset.sum_const_zero, Real.zero_rpow (by positivity : (2 : ℝ) / p ≠ 0), le_rfl]
        · have hS_pos : 0 < ∑ r : Fin N, |x r| ^ p :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              (Ne.symm hS)
          set S := (∑ r : Fin N, |x r| ^ p) ^ (1 / p)
          have hS_pos' : 0 < S := Real.rpow_pos_of_pos hS_pos _
          have hSp : S ^ p = ∑ r : Fin N, |x r| ^ p := by
            dsimp [S]; rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
          have hS2 : S ^ (2 : ℝ) = (∑ r : Fin N, |x r| ^ p) ^ (2 / p) := by
            dsimp [S]; rw [← Real.rpow_mul hS_pos.le]; ring_nf
          rw [← hS2]
          have hterm : ∀ r : Fin N, |x r| ^ (2 : ℝ) / S ^ (2 : ℝ) ≤ |x r| ^ p / S ^ p := by
            intro r
            rw [← Real.div_rpow (abs_nonneg _) hS_pos'.le,
              ← Real.div_rpow (abs_nonneg _) hS_pos'.le]
            have hle1 : |x r| / S ≤ 1 := by
              rw [div_le_one hS_pos']
              have hle : |x r| ^ p ≤ S ^ p := by
                rw [hSp]
                exact Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                  (Finset.mem_univ r)
              exact (Real.rpow_le_rpow_iff (abs_nonneg _) hS_pos'.le hp0).mp hle
            exact Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hS_pos'.le) hle1
              hp0.le hp2
          have hsum_div : (∑ r : Fin N, |x r| ^ (2 : ℝ)) / S ^ (2 : ℝ) ≤
              (∑ r : Fin N, |x r| ^ p) / S ^ p := by
            rw [Finset.sum_div, Finset.sum_div]
            exact Finset.sum_le_sum fun r _ ↦ hterm r
          rw [hSp, div_self hS_pos.ne'] at hsum_div
          exact (div_le_one (Real.rpow_pos_of_pos hS_pos' _)).mp hsum_div
      have h2 : ∑ r : Fin N, (x r) ^ 2 = ∑ r : Fin N, |x r| ^ (2 : ℝ) :=
        Finset.sum_congr rfl fun r _ ↦ by
          rw [Real.rpow_two, sq_abs]
      rw [h2]
      have hsqrt := Real.sqrt_le_sqrt h1
      have hrhs : √((∑ r : Fin N, |x r| ^ p) ^ (2 / p)) = (∑ r : Fin N, |x r| ^ p) ^ (1 / p) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; ring
      exact hsqrt.trans_eq hrhs
    have hC1 : 1 ≤ C := le_max_left _ _
    exact h2_le_p.trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hC1)
  · -- Non-trivial regime: apply Gordon's escape-through-a-mesh to S = {x ∈ S^{N-1} : ‖x‖_p ≤ r}
    push Not at hmin
    rw [min_eq_right hmin.le]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
    set r0 : ℝ := (C * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))))⁻¹
    have hr0_pos : 0 < r0 := by positivity
    let S : Set (Fin N → ℝ) :=
      {x | (∑ r : Fin N, (x r) ^ 2 = 1) ∧ (∑ r : Fin N, |x r| ^ p) ^ (1 / p) ≤ r0}
    have hS_closed : IsClosed S :=
      (isClosed_eq (continuous_finsetSum _ fun r _ ↦ (continuous_apply r).pow 2)
        continuous_const).inter
        (isClosed_le ((continuous_finsetSum _ fun r _ ↦
          (continuous_apply r).abs.rpow_const fun _ ↦ Or.inr hp0.le).rpow_const
            fun _ ↦ Or.inr (by positivity)) continuous_const)
    let f : (Fin N → ℝ) → ℝ := fun g ↦ r0 * (∑ r : Fin N, |g r| ^ q) ^ (1 / q)
    obtain ⟨hint_q, hIq_le⟩ := integral_lp_norm_stdGaussianPi_le hq_gt.le N
    have hf_dom : ∀ x ∈ S, ∀ g : Fin N → ℝ, ∑ r : Fin N, g r * x r ≤ f g := by
      intro x hx g
      calc ∑ r : Fin N, g r * x r
          ≤ ∑ r : Fin N, |g r| * |x r| :=
            Finset.sum_le_sum fun r _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ (∑ r : Fin N, |g r| ^ q) ^ (1 / q) * (∑ r : Fin N, |x r| ^ p) ^ (1 / p) := by
            have h := Real.inner_le_Lp_mul_Lq Finset.univ (fun r ↦ |x r|) (fun r ↦ |g r|) hconj
            have heq : ∑ r : Fin N, |x r| * |g r| = ∑ r : Fin N, |g r| * |x r| :=
              Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
            simpa [heq, mul_comm, abs_of_nonneg (abs_nonneg _)] using h
        _ ≤ (∑ r : Fin N, |g r| ^ q) ^ (1 / q) * r0 :=
            mul_le_mul_of_nonneg_left hx.2 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _) _)
        _ = f g := mul_comm _ _
    have hgap : ∫ g, f g ∂(stdGaussianPi (Fin N)) <
        (1 / 2 : ℝ) * ∫ h, √(∑ s : Fin m, (h s) ^ 2) ∂(stdGaussianPi (Fin m)) := by
      have h1 : ∫ g, f g ∂(stdGaussianPi (Fin N)) ≤ r0 * (Mq * (N : ℝ) ^ (1 - 1 / p)) := by
        dsimp [f]
        rw [integral_const_mul, ← h1q_eq]
        exact mul_le_mul_of_nonneg_left hIq_le hr0_pos.le
      have h2 := integral_euclid_norm_stdGaussianPi_ge m
      have hsqrt_m : (m : ℝ) ^ (-(1 / 2 : ℝ)) = (√(m : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]
      have hC_ge : 4 * (Mq + 1) / c_abs ≤ C := le_max_right _ _
      have hlt : r0 * (Mq * (N : ℝ) ^ (1 - 1 / p)) < (1 / 2 : ℝ) * (c_abs * √(m : ℝ)) := by
        have hr0_eq : r0 * (N : ℝ) ^ (1 - 1 / p) = √(m : ℝ) / C := by
          dsimp [r0]; rw [hsqrt_m]
          have hNp : (N : ℝ) ^ (1 - 1 / p) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
          have hsm : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          field_simp [hC_pos.ne', hNp, hsm]
        have hrew : r0 * (Mq * (N : ℝ) ^ (1 - 1 / p)) = (Mq / C) * √(m : ℝ) := by
          calc r0 * (Mq * (N : ℝ) ^ (1 - 1 / p))
              = Mq * (r0 * (N : ℝ) ^ (1 - 1 / p)) := by ring
            _ = Mq * (√(m : ℝ) / C) := by rw [hr0_eq]
            _ = (Mq / C) * √(m : ℝ) := by ring
        rw [hrew]
        have hMq_lt : Mq / C < (1 / 2 : ℝ) * c_abs := by
          rw [div_lt_iff₀ hC_pos]
          have h4 := (div_le_iff₀ hc_abs_pos).mp hC_ge
          nlinarith
        have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
        nlinarith
      linarith
    obtain ⟨G, hG⟩ := gordon_escape_through_mesh hm hS_closed (fun x hx ↦ hx.1)
      (hint_q.const_mul r0) hf_dom hgap
    refine ⟨G, fun x hxker ↦ ?_⟩
    by_cases hx0 : ∑ r : Fin N, (x r) ^ 2 = 0
    · rw [hx0, Real.sqrt_zero]
      exact mul_nonneg (mul_nonneg hC_pos.le (by positivity))
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    · have hx_pos : 0 < ∑ r : Fin N, (x r) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hx0)
      set nx2 := √(∑ r : Fin N, (x r) ^ 2)
      have hnx2_pos : 0 < nx2 := Real.sqrt_pos.mpr hx_pos
      let y : Fin N → ℝ := fun r ↦ x r / nx2
      have hy_sph : ∑ r : Fin N, (y r) ^ 2 = 1 := by
        have hsq : nx2 ^ 2 = ∑ r : Fin N, (x r) ^ 2 := Real.sq_sqrt hx_pos.le
        simp only [y, div_pow, ← Finset.sum_div, hsq, div_self hx_pos.ne']
      have hy_ker : ∀ s : Fin m, ∑ r : Fin N, G (s, r) * y r = 0 := fun s ↦ by
        have : ∑ r : Fin N, G (s, r) * y r = (∑ r : Fin N, G (s, r) * x r) / nx2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ by dsimp [y]; ring
        rw [this, hxker s, zero_div]
      have hy_not_S : y ∉ S := fun hyS ↦ by
        obtain ⟨s, hs⟩ := hG y hyS
        exact hs (hy_ker s)
      have hy_gt : r0 < (∑ r : Fin N, |y r| ^ p) ^ (1 / p) := by
        by_contra hle; push Not at hle
        exact hy_not_S ⟨hy_sph, hle⟩
      have hyp_eq : (∑ r : Fin N, |y r| ^ p) ^ (1 / p) =
          (∑ r : Fin N, |x r| ^ p) ^ (1 / p) / nx2 := by
        have h1 : ∑ r : Fin N, |y r| ^ p = (∑ r : Fin N, |x r| ^ p) / nx2 ^ p := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ by
            dsimp [y]
            rw [abs_div, abs_of_pos hnx2_pos, Real.div_rpow (abs_nonneg _) hnx2_pos.le]
        rw [h1, Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg hnx2_pos.le _), ← Real.rpow_mul hnx2_pos.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [hyp_eq, lt_div_iff₀ hnx2_pos] at hy_gt
      have hr0_inv : r0⁻¹ = C * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) :=
        inv_inv _
      calc nx2 = r0⁻¹ * (r0 * nx2) := by field_simp [hr0_pos.ne']
        _ ≤ r0⁻¹ * (∑ r : Fin N, |x r| ^ p) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left hy_gt.le (inv_nonneg.mpr hr0_pos.le)
        _ = C * ((N : ℝ) ^ (1 - 1 / p) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
              (∑ r : Fin N, |x r| ^ p) ^ (1 / p) := by rw [hr0_inv]

end EscapeThroughMesh

end PaperLib.NormedSpace
