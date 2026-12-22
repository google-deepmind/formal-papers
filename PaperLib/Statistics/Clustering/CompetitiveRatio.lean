/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Clustering.LloydSeeding
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Competitive Expectation Analysis for Directed Quasi-Metric $k$-Means++

This module extends the Arthur–Vassilvitskii $k$-means++ competitive expectation analysis to
directed quasi-metric spaces of skewness `σ ≥ 1`, establishing the `2 * (1 + σ) * (2 + Real.log k)`
competitive expectation guarantee for $k$-means++ seeding (`ProbabilityTheory.kmeansPPCentersPMF`)
and fixed-point Lloyd termination (`ProbabilityTheory.lloydRun`), together with concrete finite
examples of asymmetry, triangle-inequality failure, strict Lloyd descent and tie preservation, and
Markov recovery.

## Main results

- `ProbabilityTheory.one_add_harmonic_le_two_add_log`: harmonic envelope bound
  `1 + harmonic m ≤ 2 + Real.log (m + 1)`.
- `ProbabilityTheory.pmfFinsetExpectation_kmeansPPCentersPMF_le_succ`,
  `ProbabilityTheory.pmfFinsetExpectation_kmeansPPCentersPMF_le`,
  `ProbabilityTheory.pmfExpectation_kmeansPPCentersPMF_le_succ`,
  `ProbabilityTheory.pmfExpectation_kmeansPPCentersPMF_le`: $O(\log k)$ competitive expectation
  bounds for `kmeansPPCentersPMF` under `IsDirectedQuasiMetric d σ`.
- `ProbabilityTheory.expected_lloydRun_kmeansPPCentersPMF_le`: end-to-end competitive expectation
  bound after running `lloydRun` to a fixed point from $k$-means++ initialization.
- `ProbabilityTheory.exists_nontrivial_directedQuasiMetric_skew_two`,
  `ProbabilityTheory.exists_sq_dist_not_directedQuasiMetric`,
  `ProbabilityTheory.exists_nontrivial_lloydRun_strict_and_tie`,
  `ProbabilityTheory.exists_nontrivial_kmeansPP_and_markov_witness`: finite sharpness and
  non-vacuity witnesses for directed quasi-metrics, Lloyd iteration, $k$-means++, and Markov
  recovery.

## References

- D. Arthur and S. Vassilvitskii, *k-means++: the advantages of careful seeding*, Proceedings of the
  18th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA 2007), 1027–1035, Zbl 1302.68273.
- F. Nielsen and R. Nock, *Generalizing Skew Jensen Divergences and Bregman Divergences With
  Comparative Convexity*, IEEE Signal Processing Letters **24** (2017), no. 8, 1123–1127,
  doi:10.1109/lsp.2017.2712195.
* Fabian Lenzen, Lena Weis, *Tropical $k$-means clustering for phylogenetic trees*,
  arXiv:2602.24095 (2026) (source licensed under CC BY 4.0).

## Tags

k-means++, competitive ratio, directed quasi-metric, Lloyd iteration, D-sampling, clustering
-/

public section

namespace ProbabilityTheory

/-! ### Private Set-Level Potential Analysis -/

section CompetitiveAnalysis

open scoped BigOperators

variable {V : Type*}

section CompetitiveProofHelpers

/-- Total clustering loss of points `T` to their nearest center in the finite center set `C`. -/
private noncomputable def setClusterLoss (T : Finset V) (d : V → V → ℝ) (C : Finset V) : ℝ := by
  classical exact if hC : C.Nonempty then ∑ s ∈ T, C.inf' hC (fun c ↦ d s c) else 0

private lemma setClusterLoss_of_nonempty (T : Finset V) (d : V → V → ℝ) {C : Finset V}
    (hC : C.Nonempty) : setClusterLoss T d C = ∑ s ∈ T, C.inf' hC (fun c ↦ d s c) := by
  classical simp [setClusterLoss, hC]

private lemma setClusterLoss_nonneg {T : Finset V} {d : V → V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (C : Finset V) : 0 ≤ setClusterLoss T d C := by
  by_cases hC : C.Nonempty
  · rw [setClusterLoss_of_nonempty T d hC]
    exact Finset.sum_nonneg fun s _ ↦ Finset.le_inf' hC _ fun c _ ↦ hd s c
  · classical simp [setClusterLoss, hC]

private lemma setClusterLoss_mono_center {T : Finset V} {d : V → V → ℝ}
    {C₁ C₂ : Finset V} (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) :
    setClusterLoss T d C₂ ≤ setClusterLoss T d C₁ := by
  rw [setClusterLoss_of_nonempty T d (hC₁.mono hsub), setClusterLoss_of_nonempty T d hC₁]
  exact Finset.sum_le_sum fun s _ ↦ Finset.inf'_mono (fun c ↦ d s c) hsub hC₁

/-- One set-valued adaptive $D$-sampling transition adding a sampled center to `C`. -/
private noncomputable def kmeansPPSetStep [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) (C : Finset V) : PMF (Finset V) :=
  if hC : C.Nonempty then
    (dSamplePMF S hS (fun s ↦ max 0 (C.inf' hC (fun c ↦ d s c)))
      (fun _ _ ↦ le_max_left 0 _)).map fun v ↦ insert v C
  else
    (uniformFinsetPMF S hS).map fun v ↦ {v}

private lemma kmeansPPSetStep_of_nonempty [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) {C : Finset V} (hC : C.Nonempty) :
    kmeansPPSetStep S hS d C =
      (dSamplePMF S hS (fun s ↦ max 0 (C.inf' hC (fun c ↦ d s c)))
        (fun _ _ ↦ le_max_left 0 _)).map fun v ↦ insert v C := by
  simp [kmeansPPSetStep, hC]

private lemma kmeansPPSetStep_of_empty [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) :
    kmeansPPSetStep S hS d ∅ = (uniformFinsetPMF S hS).map fun v ↦ {v} := by
  simp [kmeansPPSetStep]

/-- `t`-step iterated set-valued adaptive $D$-sampling distribution starting from `C`. -/
private noncomputable def kmeansPPSetExtend [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) : ℕ → Finset V → PMF (Finset V)
  | 0, C => pure C
  | t + 1, C => (kmeansPPSetStep S hS d C).bind (kmeansPPSetExtend S hS d t)

private lemma subset_of_mem_support_kmeansPPSetExtend [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) (d : V → V → ℝ) (t : ℕ) {C C' : Finset V}
    (hC' : C' ∈ (kmeansPPSetExtend S hS d t C).support) : C ⊆ C' := by
  induction t generalizing C with
  | zero =>
    change C' ∈ (PMF.pure C).support at hC'
    rw [PMF.mem_support_pure_iff] at hC'
    exact hC'.symm.subset
  | succ t ih =>
    rw [kmeansPPSetExtend, PMF.mem_support_bind_iff] at hC'
    obtain ⟨C₁, hC₁, hC'₁⟩ := hC'
    refine (?_ : C ⊆ C₁).trans (ih hC'₁)
    by_cases hC : C.Nonempty
    · rw [kmeansPPSetStep_of_nonempty S hS d hC] at hC₁
      obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hC₁
      exact Finset.subset_insert v C
    · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
      exact Finset.empty_subset _

private lemma kmeansPPSetExtend_bind_step [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) (t : ℕ) (C : Finset V) :
    (kmeansPPSetExtend S hS d t C).bind (kmeansPPSetStep S hS d) =
      kmeansPPSetExtend S hS d (t + 1) C := by
  induction t generalizing C with
  | zero =>
    change (PMF.pure C).bind (kmeansPPSetStep S hS d) = (kmeansPPSetStep S hS d C).bind PMF.pure
    rw [PMF.pure_bind, PMF.bind_pure]
  | succ t ih =>
    change ((kmeansPPSetStep S hS d C).bind (kmeansPPSetExtend S hS d t)).bind
        (kmeansPPSetStep S hS d) =
      (kmeansPPSetStep S hS d C).bind (kmeansPPSetExtend S hS d (t + 1))
    rw [PMF.bind_bind]
    exact congrArg (PMF.bind (kmeansPPSetStep S hS d C)) (funext ih)

private lemma map_image_kmeansPPCentersPMF [DecidableEq V] (S : Finset V) (hS : S.Nonempty)
    (d : V → V → ℝ) (m : ℕ) :
    (kmeansPPCentersPMF S hS d m).map (fun c : Fin (m + 1) → V ↦ Finset.univ.image c) =
      kmeansPPSetExtend S hS d (m + 1) ∅ := by
  induction m with
  | zero =>
    rw [kmeansPPCentersPMF_zero, PMF.map_bind]
    simp only [kmeansPPSetExtend]
    change _ = (kmeansPPSetStep S hS d ∅).bind PMF.pure
    rw [PMF.bind_pure, kmeansPPSetStep_of_empty, PMF.map]
    refine congrArg (PMF.bind (uniformFinsetPMF S hS)) (funext fun v ↦ ?_)
    change (PMF.pure (fun _ : Fin 1 ↦ v)).map (fun c ↦ Finset.univ.image c) = PMF.pure {v}
    rw [PMF.pure_map]
    congr 1
  | succ m ih =>
    rw [kmeansPPCentersPMF_succ, PMF.map_bind]
    have hstep : (kmeansPPCentersPMF S hS d m).bind (fun prev ↦ ((dSamplePMF S hS
          (fun s ↦ max 0 (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ d s (prev i))))
          (fun _ _ ↦ le_max_left 0 _)).bind fun v ↦ pure (Fin.snoc prev v)).map
          (fun c : Fin (m + 2) → V ↦ Finset.univ.image c)) =
        ((kmeansPPCentersPMF S hS d m).map
          (fun c : Fin (m + 1) → V ↦ Finset.univ.image c)).bind (kmeansPPSetStep S hS d) := by
      rw [PMF.bind_map]
      refine congrArg (PMF.bind (kmeansPPCentersPMF S hS d m)) (funext fun prev ↦ ?_)
      let C := Finset.univ.image prev
      have hC : C.Nonempty := Finset.univ_nonempty.image prev
      have hcongr := dSamplePMF_congr hS (hw₁ := fun _ _ ↦ le_max_left 0 _)
        (hw₂ := fun _ _ ↦ le_max_left 0 _) fun s _ ↦
          congrArg (max 0) (Finset.inf'_image hC (fun c ↦ d s c)).symm
      have hbody : ∀ v : V, (pure (Fin.snoc prev v) : PMF (Fin (m + 2) → V)).map
          (fun c ↦ Finset.univ.image c) = PMF.pure (insert v C) := fun v ↦ by
        change (PMF.pure (Fin.snoc prev v)).map (fun c ↦ Finset.univ.image c) = PMF.pure _
        rw [PMF.pure_map]
        congr 1
        ext x
        simp only [C, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨i, hi⟩ ↦
            hi ▸ Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i,
          fun h ↦ h.elim (fun h1 ↦ ⟨Fin.last (m + 1), by simp [h1]⟩)
            fun ⟨j, hj⟩ ↦ ⟨j.castSucc, by simp [hj]⟩⟩
      rw [PMF.map_bind]
      simp_rw [Function.comp_apply, hbody]
      rw [kmeansPPSetStep_of_nonempty S hS d hC, PMF.map]
      exact congrArg (fun μ ↦ PMF.bind μ (PMF.pure ∘ fun v ↦ insert v C)) hcongr
    rw [hstep, ih, kmeansPPSetExtend_bind_step]

private lemma uniform_cluster_sum_le {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ)
    (A : Finset V) (a : V) :
    ∑ v ∈ A, ∑ s ∈ A, d s v ≤ (1 + σ) * (A.card : ℝ) * ∑ s ∈ A, d s a := calc
  ∑ v ∈ A, ∑ s ∈ A, d s v ≤ ∑ v ∈ A, ∑ s ∈ A, (d s a + σ * d v a) :=
      Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun s _ ↦ hd.dist_le_add_skew s v a
  _ = (A.card : ℝ) * (∑ s ∈ A, d s a) + (A.card : ℝ) * (σ * ∑ v ∈ A, d v a) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  _ = (1 + σ) * (A.card : ℝ) * ∑ s ∈ A, d s a := by ring

private lemma dSample_cluster_sum_le [DecidableEq V] {d : V → V → ℝ} {σ : ℝ}
    (hd : IsDirectedQuasiMetric d σ) {C A : Finset V} (hC : C.Nonempty) (hA : A.Nonempty)
    (a : V) :
    ∑ v ∈ A, C.inf' hC (fun c ↦ d v c) * setClusterLoss A d (insert v C) ≤
      2 * (1 + σ) * (∑ t ∈ A, C.inf' hC (fun c ↦ d t c)) * ∑ s ∈ A, d s a := by
  let w : V → ℝ := fun s ↦ C.inf' hC (fun c ↦ d s c)
  let W := ∑ t ∈ A, w t
  let O := ∑ s ∈ A, d s a
  let nA := (A.card : ℝ)
  have hnA : 0 < nA := Nat.cast_pos.mpr hA.card_pos
  -- Step 1: Bound `w x` by averaging `w x ≤ w y + d x a + σ * d y a` over `y ∈ A`.
  have hw_le : ∀ x ∈ A, w x ≤ W / nA + d x a + σ * O / nA := fun x _ ↦ by
    have hpt : ∀ y ∈ A, w x ≤ w y + d x a + σ * d y a := fun y _ ↦ by
      obtain ⟨c, hc, hwc⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ d y c)
      exact (Finset.inf'_le (fun c ↦ d x c) hc).trans (((hd.triangle x y c).trans
        (add_le_add (hd.dist_le_add_skew x y a) hwc.symm.le)).trans_eq (by ring))
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hsum' : nA * w x ≤ W + nA * d x a + σ * O := by
      simpa only [W, O, nA, mul_comm (d x a)] using hsum
    exact ((le_div_iff₀' hnA).mpr hsum').trans_eq (by field_simp [hnA.ne'])
  have hWnn : 0 ≤ W / nA := div_nonneg (Finset.sum_nonneg fun s _ ↦
    Finset.le_inf' hC _ fun c _ ↦ hd.nonneg s c) hnA.le
  -- Step 2: Combine `setClusterLoss A d (insert x C) ≤ min (∑ s ∈ A, d s x) W` termwise.
  have hterm : ∀ x ∈ A, w x * setClusterLoss A d (insert x C) ≤
      (W / nA) * (∑ s ∈ A, d s x) + (d x a + σ * O / nA) * W := fun x hx ↦ by
    have hloss_d : setClusterLoss A d (insert x C) ≤ ∑ s ∈ A, d s x := by
      rw [setClusterLoss_of_nonempty A d (Finset.insert_nonempty x C)]
      exact Finset.sum_le_sum fun s _ ↦ Finset.inf'_le (fun c ↦ d s c) (Finset.mem_insert_self x C)
    have hloss_w : setClusterLoss A d (insert x C) ≤ W := by
      rw [setClusterLoss_of_nonempty A d (Finset.insert_nonempty x C)]
      exact Finset.sum_le_sum fun s _ ↦
        Finset.inf'_mono (fun c ↦ d s c) (Finset.subset_insert x C) hC
    have hOnn : 0 ≤ d x a + σ * O / nA := add_nonneg (hd.nonneg x a)
      (div_nonneg (mul_nonneg hd.pos.le (Finset.sum_nonneg fun s _ ↦ hd.nonneg s a)) hnA.le)
    have h1 := mul_le_mul_of_nonneg_right (hw_le x hx)
      (setClusterLoss_nonneg (T := A) hd.nonneg (insert x C))
    rw [add_assoc, add_mul] at h1
    linarith [mul_le_mul_of_nonneg_left hloss_d hWnn, mul_le_mul_of_nonneg_left hloss_w hOnn]
  -- Step 3: Sum over `v ∈ A` and apply the uniform-sampling estimate.
  calc ∑ v ∈ A, w v * setClusterLoss A d (insert v C)
      ≤ (W / nA) * (∑ v ∈ A, ∑ s ∈ A, d s v) + (∑ v ∈ A, (d v a + σ * O / nA)) * W :=
        (Finset.sum_le_sum hterm).trans_eq (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul])
    _ ≤ (W / nA) * ((1 + σ) * nA * O) + ((1 + σ) * O) * W :=
        add_le_add (mul_le_mul_of_nonneg_left (uniform_cluster_sum_le hd A a) hWnn) (by
          have hda : ∑ v ∈ A, (d v a + σ * O / nA) = (1 + σ) * O := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            change O + nA * (σ * O / nA) = (1 + σ) * O
            field_simp [hnA.ne']
          rw [hda])
    _ = 2 * (1 + σ) * W * O := by
        field_simp [hnA.ne']
        ring

private lemma potential_alg_step (W WH WU Ssq u : ℝ) (t : ℕ) (hu : (t : ℝ) + 1 ≤ u)
    (hW : W = WH + WU) (hWH : 0 ≤ WH) (hWpos : 0 < W) (hcs : WU ^ 2 ≤ u * Ssq) :
    (WH / W) * ((u - t : ℝ) / u) * WU +
        (if (u - 1 : ℝ) = 0 then 0 else ((u - 1 - t : ℝ) / (u - 1)) * (WU ^ 2 - Ssq) / W) ≤
      ((u - ((t + 1 : ℕ) : ℝ)) / u) * WU + (1 / ((t + 1 : ℕ) : ℝ)) * WH := by
  have hu_pos : 0 < u := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := by exact_mod_cast Nat.succ_pos t
  have ht1_le_u : ((t + 1 : ℕ) : ℝ) ≤ u := by
    push_cast
    exact hu
  have hWU_le_W : WU ≤ W := by linarith [hW, hWH]
  by_cases hu1 : u = 1
  · -- Case 1: `u = 1` forces `t = 0`.
    have ht0 : t = 0 := Nat.cast_eq_zero.mp (le_antisymm
      (by rw [hu1] at hu; linarith) (Nat.cast_nonneg (α := ℝ) t))
    subst ht0
    rw [hu1]
    simp only [sub_self, ↓reduceIte, add_zero, Nat.cast_zero, div_one,
      Nat.cast_one, zero_mul, zero_add]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hWpos).mpr hWU_le_W) hWH).trans_eq' (by ring)
  · -- Case 2: `u > 1`; absorb the Cauchy–Schwarz surplus into `(1 / (t + 1)) * WH`.
    have hu1_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    have hu1_pos : 0 < u - 1 := lt_of_le_of_ne (by linarith [Nat.cast_nonneg (α := ℝ) t])
      (Ne.symm hu1_ne)
    have hSsq_bound : WU ^ 2 - Ssq ≤ ((u - 1) / u) * WU ^ 2 := by
      have hdiv : WU ^ 2 / u ≤ Ssq := (div_le_iff₀' hu_pos).mpr hcs
      have heq : WU ^ 2 - WU ^ 2 / u = ((u - 1) / u) * WU ^ 2 := by field_simp [hu_pos.ne']
      linarith
    have htail_le : (if (u - 1 : ℝ) = 0 then 0
          else ((u - 1 - t : ℝ) / (u - 1)) * (WU ^ 2 - Ssq) / W) ≤
        ((u - 1 - t : ℝ) / u) * (WU ^ 2 / W) := by
      simp only [hu1_ne, ↓reduceIte, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hSsq_bound hWpos.le)
        (div_nonneg (by linarith) hu1_pos.le)).trans_eq
        (by field_simp [hu1_ne, hu_pos.ne', hWpos.ne'])
    have hcombine : (WH / W) * ((u - t : ℝ) / u) * WU + ((u - 1 - t : ℝ) / u) * (WU ^ 2 / W) =
        ((u - ((t + 1 : ℕ) : ℝ)) / u) * WU + (WU / W) * (1 / u) * WH := by
      have hWH_W : WH / W + WU / W = 1 := by rw [← add_div, ← hW, div_self hWpos.ne']
      push_cast
      calc (WH / W) * ((u - t : ℝ) / u) * WU + ((u - 1 - t : ℝ) / u) * (WU ^ 2 / W)
          = (WH / W + WU / W) * ((u - (t + 1 : ℝ)) / u) * WU + (WU / W) * (1 / u) * WH := by ring
        _ = ((u - (t + 1 : ℝ)) / u) * WU + (WU / W) * (1 / u) * WH := by rw [hWH_W, one_mul]
    have hlast : (WU / W) * (1 / u) * WH ≤ (1 / ((t + 1 : ℕ) : ℝ)) * WH := by
      have h1 := mul_le_mul ((div_le_one hWpos).mpr hWU_le_W)
        (one_div_le_one_div_of_le ht1_pos ht1_le_u) (div_nonneg zero_le_one hu_pos.le) zero_le_one
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 hWH
    linarith [htail_le, hcombine, hlast]

private lemma harmonic_cast_nonneg (t : ℕ) : (0 : ℝ) ≤ (harmonic t : ℝ) := by
  exact_mod_cast (show (0 : ℚ) ≤ harmonic t by
    rw [harmonic]
    exact Finset.sum_nonneg fun i _ ↦ by positivity)

/-- Inductive Arthur–Vassilvitskii potential envelope after `t` remaining steps. -/
private noncomputable def ppRHS {k : ℕ} [NeZero k] (S : Finset V) (d : V → V → ℝ)
    (σ : ℝ) (opt : Fin k → V) (t : ℕ) (U : Finset (Fin k)) (C : Finset V) : ℝ :=
  let A := voronoiCluster S (genVoronoiAssign d opt)
  2 * (1 + σ) * (1 + (harmonic t : ℝ)) * (∑ i ∈ U, ∑ s ∈ A i, d s (opt i)) +
    (1 + (harmonic t : ℝ)) * (∑ i ∈ Finset.univ \ U, setClusterLoss (A i) d C) +
    if U.card = 0 then 0 else ((U.card - t : ℝ) / (U.card : ℝ)) * ∑ i ∈ U, setClusterLoss (A i) d C

private lemma kmeansPPSetExtend_U_term [DecidableEq V] {S : Finset V} (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) {k : ℕ} [NeZero k]
    (opt : Fin k → V) (t : ℕ)
    (ih : ∀ (U' : Finset (Fin k)) (C' : Finset V), t ≤ U'.card → C'.Nonempty → C' ⊆ S →
      pmfFinsetExpectation (kmeansPPSetExtend S hS d t C') S.powerset (setClusterLoss S d) ≤
        ppRHS S d σ opt t U' C')
    {U : Finset (Fin k)} {C : Finset V} (htu : t + 1 ≤ U.card) (hC : C.Nonempty) (hsub : C ⊆ S)
    {W : ℝ} (hWpos : 0 < W) (i₀ : Fin k) (hi₀ : i₀ ∈ U) :
    let A := voronoiCluster S (genVoronoiAssign d opt)
    let w := fun s ↦ C.inf' hC (fun c ↦ d s c)
    let lossU := ∑ i ∈ U, setClusterLoss (A i) d C
    ∑ v ∈ A i₀, (w v / W) * pmfFinsetExpectation (kmeansPPSetExtend S hS d t (insert v C))
        S.powerset (setClusterLoss S d) ≤
      (setClusterLoss (A i₀) d C / W) *
        (2 * (1 + σ) * (1 + (harmonic t : ℝ)) * (∑ i ∈ U, ∑ s ∈ A i, d s (opt i)) +
          (1 + (harmonic t : ℝ)) * (∑ i ∈ Finset.univ \ U, setClusterLoss (A i) d C)) +
        (if (U.card - 1 : ℝ) = 0 then 0 else ((U.card - 1 - t : ℝ) / (U.card - 1)) *
          (setClusterLoss (A i₀) d C * (lossU - setClusterLoss (A i₀) d C) / W)) := by
  intro A w lossU
  have hpart := isClusterPartition_voronoiCluster (S := S) (C := (Finset.univ : Finset (Fin k)))
    (assign := genVoronoiAssign d opt) fun _ _ ↦ Finset.mem_univ _
  have hUpos : 0 < U.card := Nat.lt_of_lt_of_le (Nat.succ_pos t) htu
  let H := Finset.univ \ U
  let Wi := setClusterLoss (A i₀) d C
  let lossH := ∑ i ∈ H, setClusterLoss (A i) d C
  let optU := ∑ i ∈ U, ∑ s ∈ A i, d s (opt i)
  have hWi_eq : Wi = ∑ v ∈ A i₀, w v := setClusterLoss_of_nonempty (A i₀) d hC
  have hw_nn : ∀ s ∈ S, 0 ≤ w s := fun s _ ↦ Finset.le_inf' hC _ fun c _ ↦ hd.nonneg s c
  have hHt_nn : 0 ≤ 1 + (harmonic t : ℝ) := by linarith [harmonic_cast_nonneg t]
  by_cases hWi0 : Wi = 0
  · -- Case 1: Cluster `A i₀` already has zero loss; every `w v` vanishes on `A i₀`.
    have hsum0 : ∑ v ∈ A i₀, (w v / W) * pmfFinsetExpectation
        (kmeansPPSetExtend S hS d t (insert v C)) S.powerset (setClusterLoss S d) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hle0 : w v ≤ 0 := by
          have := Finset.single_le_sum
            (fun x hx ↦ hw_nn x (hpart.subset (Finset.mem_univ i₀) hx)) hv
          linarith [hWi_eq]
        simp [le_antisymm hle0 (hw_nn v (hpart.subset (Finset.mem_univ i₀) hv))]
    rw [hsum0, show setClusterLoss (A i₀) d C = 0 from hWi0]
    simp
  · -- Case 2: `Wi > 0`, so `A i₀` is nonempty; apply `ih` to `U' = U.erase i₀`.
    have hAne : (A i₀).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hWi_eq
      exact hWi0 hWi_eq
    let U' := U.erase i₀
    have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hi₀
    have htU' : t ≤ U'.card := by omega
    have hH' : Finset.univ \ U' = insert i₀ H := by
      ext j
      simp only [H, U', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, ne_eq, true_and,
        not_and, Finset.mem_insert]
      tauto
    have hoptU' : ∑ i ∈ U', ∑ s ∈ A i, d s (opt i) = optU - ∑ s ∈ A i₀, d s (opt i₀) := by
      linarith [Finset.add_sum_erase U (fun i ↦ ∑ s ∈ A i, d s (opt i)) hi₀]
    have hlossU' : ∀ v, ∑ i ∈ U', setClusterLoss (A i) d (insert v C) ≤ lossU - Wi := fun v ↦ by
      have h1 : ∑ i ∈ U', setClusterLoss (A i) d (insert v C) ≤
          ∑ i ∈ U', setClusterLoss (A i) d C :=
        Finset.sum_le_sum fun j _ ↦ setClusterLoss_mono_center hC (Finset.subset_insert v C)
      linarith [Finset.add_sum_erase U (fun i ↦ setClusterLoss (A i) d C) hi₀]
    -- Step 1: Apply the inductive hypothesis pointwise for each `v ∈ A i₀`.
    have hptU' : ∀ v ∈ A i₀, pmfFinsetExpectation (kmeansPPSetExtend S hS d t (insert v C))
          S.powerset (setClusterLoss S d) ≤
        2 * (1 + σ) * (1 + (harmonic t : ℝ)) * (optU - ∑ s ∈ A i₀, d s (opt i₀)) +
          (1 + (harmonic t : ℝ)) * (lossH + setClusterLoss (A i₀) d (insert v C)) +
          (if (U.card - 1 : ℝ) = 0 then 0 else ((U.card - 1 - t : ℝ) / (U.card - 1)) *
            (lossU - Wi)) := fun v hv ↦ by
      have h1 := ih U' (insert v C) htU' (Finset.insert_nonempty v C)
        (Finset.insert_subset_iff.mpr ⟨hpart.subset (Finset.mem_univ i₀) hv, hsub⟩)
      dsimp only [ppRHS] at h1
      have hlossH' : ∑ i ∈ Finset.univ \ U', setClusterLoss (A i) d (insert v C) ≤
          lossH + setClusterLoss (A i₀) d (insert v C) := by
        rw [hH', Finset.sum_insert (by simp [H, hi₀]), add_comm]
        exact add_le_add (Finset.sum_le_sum fun j _ ↦
          setClusterLoss_mono_center hC (Finset.subset_insert v C)) le_rfl
      have htail : (if U'.card = 0 then (0 : ℝ) else ((U'.card - t : ℝ) / (U'.card : ℝ)) *
            ∑ i ∈ U', setClusterLoss (A i) d (insert v C)) ≤
          (if (U.card - 1 : ℝ) = 0 then 0
            else ((U.card - 1 - t : ℝ) / (U.card - 1)) * (lossU - Wi)) := by
        by_cases hU'0 : U'.card = 0
        · simp [hU'0, show (U.card - 1 : ℝ) = 0 from by
            have : U.card = 1 := by omega
            rw [this]
            norm_num]
        · have hU1 : 1 < U.card := by omega
          have hcast : ((U.card - 1 : ℕ) : ℝ) = (U.card : ℝ) - 1 := by
            rw [Nat.cast_sub (Nat.succ_le_of_lt hUpos), Nat.cast_one]
          have hden : 0 ≤ (U.card : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hU1.le)
          have hnum : 0 ≤ (U.card : ℝ) - 1 - t := by
            have : (t : ℝ) ≤ ((U.card - 1 : ℕ) : ℝ) := by exact_mod_cast (hU'card ▸ htU')
            linarith
          simp only [hU'card, show U.card - 1 ≠ 0 by omega, ↓reduceIte,
            sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hU1 : (1 : ℝ) < U.card)), hcast]
          exact mul_le_mul_of_nonneg_left (hlossU' v) (div_nonneg hnum hden)
      rw [hoptU'] at h1
      have h2 := mul_le_mul_of_nonneg_left hlossH' hHt_nn
      linarith
    -- Step 2: Apply the single-cluster `D`-sampling bound on `A i₀` and combine.
    have hdS := dSample_cluster_sum_le hd hC hAne (opt i₀)
    have hWi_def : Wi = ∑ t ∈ A i₀, C.inf' hC fun c ↦ d t c := hWi_eq
    have hdS' : ∑ v ∈ A i₀, w v * setClusterLoss (A i₀) d (insert v C) ≤
        2 * (1 + σ) * Wi * ∑ s ∈ A i₀, d s (opt i₀) := by
      simpa only [← hWi_def] using hdS
    have hsum_main := Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hptU' v hv)
      (div_nonneg (hw_nn v (hpart.subset (Finset.mem_univ i₀) hv)) hWpos.le)
    have hconst : ∀ c : ℝ, ∑ v ∈ A i₀, (w v / W) * c = (Wi / W) * c := fun c ↦ by
      rw [← Finset.sum_mul, ← Finset.sum_div, ← hWi_eq]
    have hsum_loss : ∑ v ∈ A i₀, (w v / W) * setClusterLoss (A i₀) d (insert v C) ≤
        (Wi / W) * (2 * (1 + σ) * ∑ s ∈ A i₀, d s (opt i₀)) := calc
      ∑ v ∈ A i₀, (w v / W) * setClusterLoss (A i₀) d (insert v C)
          = (∑ v ∈ A i₀, w v * setClusterLoss (A i₀) d (insert v C)) / W := by
            simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      _ ≤ (2 * (1 + σ) * Wi * ∑ s ∈ A i₀, d s (opt i₀)) / W :=
          div_le_div_of_nonneg_right hdS' hWpos.le
      _ = (Wi / W) * (2 * (1 + σ) * ∑ s ∈ A i₀, d s (opt i₀)) := by ring
    simp_rw [mul_add, Finset.sum_add_distrib, hconst] at hsum_main
    rw [show ∑ v ∈ A i₀, (w v / W) * ((1 + (harmonic t : ℝ)) * setClusterLoss (A i₀) d
        (insert v C)) = (1 + (harmonic t : ℝ)) * ∑ v ∈ A i₀, (w v / W) *
        setClusterLoss (A i₀) d (insert v C) from by
      simp_rw [mul_left_comm (w _ / W)]
      rw [← Finset.mul_sum]] at hsum_main
    have hsum_last := mul_le_mul_of_nonneg_left hsum_loss hHt_nn
    have h_if : (Wi / W) * (if (U.card - 1 : ℝ) = 0 then (0 : ℝ) else
        ((U.card - 1 - t : ℝ) / (U.card - 1)) * (lossU - Wi)) = (if (U.card - 1 : ℝ) = 0 then 0
        else ((U.card - 1 - t : ℝ) / (U.card - 1)) * (Wi * (lossU - Wi) / W)) := by
      split_ifs <;> ring
    change _ ≤ (Wi / W) * _ + _
    linarith [hsum_main, hsum_last, h_if]

private lemma kmeansPPSetExtend_expectation_le [DecidableEq V] {S : Finset V} (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) {k : ℕ} [NeZero k]
    (opt : Fin k → V) (t : ℕ) :
    ∀ (U : Finset (Fin k)) (C : Finset V),
      t ≤ U.card → C.Nonempty → C ⊆ S →
      pmfFinsetExpectation (kmeansPPSetExtend S hS d t C) S.powerset (setClusterLoss S d) ≤
        ppRHS S d σ opt t U C := by
  let A := voronoiCluster S (genVoronoiAssign d opt)
  have hpart := isClusterPartition_voronoiCluster (S := S) (C := (Finset.univ : Finset (Fin k)))
    (assign := genVoronoiAssign d opt) fun _ _ ↦ Finset.mem_univ _
  have hdecomp : ∀ (U : Finset (Fin k)) (X : Finset V), setClusterLoss S d X =
      (∑ i ∈ Finset.univ \ U, setClusterLoss (A i) d X) + ∑ i ∈ U, setClusterLoss (A i) d X :=
    fun U X ↦ by
      by_cases hX : X.Nonempty
      · simp only [setClusterLoss_of_nonempty _ d hX]
        rw [hpart.sum_biUnion (fun s ↦ X.inf' hX (fun c ↦ d s c)),
          ← Finset.sum_union Finset.sdiff_disjoint]
        congr 1
        ext i
        simp
      · classical simp [setClusterLoss, hX]
  induction t with
  | zero =>
    -- Base case `t = 0`: evaluate the point-mass expectation at `C`.
    intro U C _ _hC hsub
    dsimp only [ppRHS]
    simp only [kmeansPPSetExtend, harmonic_zero, Rat.cast_zero, add_zero, one_mul, Nat.cast_zero,
      sub_zero]
    have hE : pmfFinsetExpectation (pure C) S.powerset (setClusterLoss S d) =
        setClusterLoss S d C := by
      rw [pmfFinsetExpectation_apply, Finset.sum_eq_single C (fun X _ hne ↦ by
        simp [show (pure C : PMF _) X = PMF.pure C X from rfl, PMF.pure_apply_of_ne C X hne])
        (fun hnot ↦ absurd (Finset.mem_powerset.mpr hsub) hnot)]
      simp [show (pure C : PMF _) C = PMF.pure C C from rfl]
    rw [hE, hdecomp U C]
    have hopt_nn : 0 ≤ 2 * (1 + σ) * ∑ i ∈ U, ∑ s ∈ A i, d s (opt i) :=
      mul_nonneg (mul_nonneg zero_le_two (by linarith [hd.one_le]))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ hd.nonneg s (opt i))
    by_cases hU0 : U.card = 0
    · simp only [Finset.card_eq_zero.mp hU0, Finset.card_empty, ↓reduceIte, Finset.sum_empty,
        mul_zero, zero_add, add_zero]
      exact le_rfl
    · have hU0' : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU0
      simp only [hU0, ↓reduceIte, div_self hU0', one_mul, mul_one]
      dsimp only [A] at *
      linarith [hopt_nn]
  | succ t ih =>
    -- Inductive step `t + 1`: split on whether the total residual weight `W` vanishes.
    intro U C htu hC hsub
    have hUpos : 0 < U.card := Nat.lt_of_lt_of_le (Nat.succ_pos t) htu
    have hU0 := hUpos.ne'
    let H := Finset.univ \ U
    let lossH := ∑ i ∈ H, setClusterLoss (A i) d C
    let lossU := ∑ i ∈ U, setClusterLoss (A i) d C
    let optU := ∑ i ∈ U, ∑ s ∈ A i, d s (opt i)
    let w : V → ℝ := fun s ↦ C.inf' hC (fun c ↦ d s c)
    let W := ∑ s ∈ S, w s
    have hw_nn : ∀ s ∈ S, 0 ≤ w s := fun s _ ↦ Finset.le_inf' hC _ fun c _ ↦ hd.nonneg s c
    have hW_eq : W = setClusterLoss S d C := (setClusterLoss_of_nonempty S d hC).symm
    have hW_split : W = lossH + lossU := hW_eq.trans (hdecomp U C)
    have hWH_nn : 0 ≤ lossH := Finset.sum_nonneg fun i _ ↦ setClusterLoss_nonneg hd.nonneg C
    have hWU_nn : 0 ≤ lossU := Finset.sum_nonneg fun i _ ↦ setClusterLoss_nonneg hd.nonneg C
    have hopt_nn : 0 ≤ optU :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hd.nonneg _ _
    have hα_nn : 0 ≤ 2 * (1 + σ) := mul_nonneg zero_le_two (by linarith [hd.one_le])
    have hHt_nn : 0 ≤ 1 + (harmonic t : ℝ) := by linarith [harmonic_cast_nonneg t]
    by_cases hW0 : W = 0
    · -- Zero total weight: every reachable superset `X ⊇ C` also has zero loss.
      have hzero : pmfFinsetExpectation (kmeansPPSetExtend S hS d (t + 1) C) S.powerset
          (setClusterLoss S d) = 0 := by
        rw [pmfFinsetExpectation_apply]
        refine Finset.sum_eq_zero fun X _ ↦ ?_
        by_cases hX : X ∈ (kmeansPPSetExtend S hS d (t + 1) C).support
        · rw [le_antisymm ((setClusterLoss_mono_center hC
            (subset_of_mem_support_kmeansPPSetExtend hS d (t + 1) hX)).trans_eq
            (hW_eq.symm.trans hW0)) (setClusterLoss_nonneg hd.nonneg X), mul_zero]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hX]
      dsimp only [ppRHS]
      simp only [hzero, hU0, ↓reduceIte]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hα_nn (by
        linarith [harmonic_cast_nonneg (t + 1)])) hopt_nn) (mul_nonneg (by
        linarith [harmonic_cast_nonneg (t + 1)]) hWH_nn)) (mul_nonneg (div_nonneg (by
        linarith [show ((t + 1 : ℕ) : ℝ) ≤ U.card from by exact_mod_cast htu])
        (Nat.cast_nonneg _)) hWU_nn)
    · have hWpos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg hw_nn) (Ne.symm hW0)
      -- Step 1: Expand the one-step conditional expectation and split `S` into `H ∪ U`.
      have hstep_eq : kmeansPPSetStep S hS d C = (dSamplePMF S hS w hw_nn).map fun v ↦ insert v C :=
        (kmeansPPSetStep_of_nonempty S hS d hC).trans (congrArg (PMF.map fun v ↦ insert v C)
          (dSamplePMF_congr hS (hw₁ := fun _ _ ↦ le_max_left 0 _) (hw₂ := hw_nn) fun s _ ↦
            max_eq_right (Finset.le_inf' hC _ fun c _ ↦ hd.nonneg s c)))
      have hbind_eq : pmfFinsetExpectation (kmeansPPSetExtend S hS d (t + 1) C) S.powerset
            (setClusterLoss S d) = ∑ v ∈ S, (w v / W) * pmfFinsetExpectation
            (kmeansPPSetExtend S hS d t (insert v C)) S.powerset (setClusterLoss S d) := by
        rw [kmeansPPSetExtend, hstep_eq, PMF.map, PMF.bind_bind]
        simp only [Function.comp_apply, PMF.pure_bind]
        rw [pmfFinsetExpectation_bind (support_dSamplePMF_subset S hS w hw_nn)]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [dSamplePMF_toReal_of_pos hS hw_nn hWpos hv]
      let E := fun X ↦ pmfFinsetExpectation (kmeansPPSetExtend S hS d t X) S.powerset
        (setClusterLoss S d)
      let B := 2 * (1 + σ) * (1 + (harmonic t : ℝ)) * optU + (1 + (harmonic t : ℝ)) * lossH
      have hsplit_S : ∑ v ∈ S, (w v / W) * E (insert v C) = (∑ i ∈ H, ∑ v ∈ A i, (w v / W) *
          E (insert v C)) + ∑ i ∈ U, ∑ v ∈ A i, (w v / W) * E (insert v C) := by
        rw [hpart.sum_biUnion (fun v ↦ (w v / W) * E (insert v C)),
          ← Finset.sum_union Finset.sdiff_disjoint]
        congr 1
        ext i
        simp
      -- Step 2: Bound the covered-cluster contribution `H`.
      have hH_bound : ∀ i ∈ H, ∀ v ∈ A i, E (insert v C) ≤ B + ((U.card - t : ℝ) / U.card) *
          lossU := fun i _ v hv ↦ by
        have h1 := ih U (insert v C) (Nat.le_of_succ_le htu) (Finset.insert_nonempty v C)
          (Finset.insert_subset_iff.mpr ⟨hpart.subset (Finset.mem_univ i) hv, hsub⟩)
        dsimp only [ppRHS] at h1
        simp only [hU0, ↓reduceIte] at h1
        exact h1.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ setClusterLoss_mono_center hC (Finset.subset_insert v C))
          hHt_nn)) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
          setClusterLoss_mono_center hC (Finset.subset_insert v C)) (div_nonneg (by
            linarith [show (t : ℝ) ≤ U.card from by exact_mod_cast (Nat.le_of_succ_le htu)])
            (Nat.cast_nonneg _))))
      have hH_total : ∑ i ∈ H, ∑ v ∈ A i, (w v / W) * E (insert v C) ≤
          (lossH / W) * B + (lossH / W) * ((U.card - t : ℝ) / (U.card : ℝ)) * lossU := calc
        ∑ i ∈ H, ∑ v ∈ A i, (w v / W) * E (insert v C)
            ≤ ∑ i ∈ H, ∑ v ∈ A i, (w v / W) * (B + ((U.card - t : ℝ) / (U.card : ℝ)) * lossU) :=
              Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun v hv ↦
                mul_le_mul_of_nonneg_left (hH_bound i hi v hv)
                  (div_nonneg (hw_nn v (hpart.subset (Finset.mem_univ i) hv)) hWpos.le)
        _ = (lossH / W) * (B + ((U.card - t : ℝ) / (U.card : ℝ)) * lossU) := by
            simp_rw [← Finset.sum_mul, ← Finset.sum_div]
            rw [show ∑ i ∈ H, ∑ v ∈ A i, w v = lossH from
              Finset.sum_congr rfl fun i _ ↦ (setClusterLoss_of_nonempty (A i) d hC).symm]
        _ = (lossH / W) * B + (lossH / W) * ((U.card - t : ℝ) / (U.card : ℝ)) * lossU := by ring
      -- Step 3: Bound the uncovered-cluster contribution `U` via `kmeansPPSetExtend_U_term`.
      have hU_total : ∑ i ∈ U, ∑ v ∈ A i, (w v / W) * E (insert v C) ≤ (lossU / W) * B +
          (if (U.card - 1 : ℝ) = 0 then 0 else ((U.card - 1 - t : ℝ) / (U.card - 1)) *
            (lossU ^ 2 - ∑ i ∈ U, setClusterLoss (A i) d C ^ 2) / W) := by
        refine (Finset.sum_le_sum fun i₀ hi₀ ↦
          kmeansPPSetExtend_U_term hS hd opt t ih htu hC hsub hWpos i₀ hi₀).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
        congr 1
        split_ifs
        · simp
        · calc ∑ x ∈ U, ((U.card - 1 - t : ℝ) / (U.card - 1)) *
                (setClusterLoss (A x) d C * (lossU - setClusterLoss (A x) d C) / W)
              = (∑ x ∈ U, ((U.card - 1 - t : ℝ) / (U.card - 1)) *
                  (setClusterLoss (A x) d C * (lossU - setClusterLoss (A x) d C))) / W := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun x _ ↦ by ring
            _ = ((U.card - 1 - t : ℝ) / (U.card - 1)) * (∑ x ∈ U, (setClusterLoss (A x) d C *
                  lossU - setClusterLoss (A x) d C ^ 2)) / W := by
                rw [← Finset.mul_sum]
                congr 2
                exact Finset.sum_congr rfl fun x _ ↦ by ring
            _ = ((U.card - 1 - t : ℝ) / (U.card - 1)) *
                  (lossU ^ 2 - ∑ i ∈ U, setClusterLoss (A i) d C ^ 2) / W := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]
      -- Step 4: Combine via Cauchy–Schwarz and advance `harmonic t` to `harmonic (t + 1)`.
      have hB_eq : (lossH / W) * B + (lossU / W) * B = B := by
        rw [← add_mul, ← add_div, ← hW_split, div_self hWpos.ne', one_mul]
      have hcs : lossU ^ 2 ≤ (U.card : ℝ) * ∑ i ∈ U, setClusterLoss (A i) d C ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := U) (f := fun i ↦ setClusterLoss (A i) d C)
        simpa only [nsmul_eq_mul] using this
      have hpot := potential_alg_step W lossH lossU (∑ i ∈ U, setClusterLoss (A i) d C ^ 2)
        (U.card : ℝ) t (by exact_mod_cast htu) hW_split hWH_nn hWpos hcs
      have hharm : (1 + (harmonic (t + 1) : ℝ)) =
          (1 + (harmonic t : ℝ)) + 1 / ((t + 1 : ℕ) : ℝ) := by
        rw [harmonic_succ]
        push_cast
        ring
      have hlossH_step : (1 + (harmonic (t + 1) : ℝ)) * lossH =
          (1 + (harmonic t : ℝ)) * lossH + (1 / ((t + 1 : ℕ) : ℝ)) * lossH := by
        rw [hharm, add_mul]
      have hopt_mono : 2 * (1 + σ) * (1 + (harmonic t : ℝ)) * optU ≤
          2 * (1 + σ) * (1 + (harmonic (t + 1) : ℝ)) * optU :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          rw [hharm]; linarith [show (0 : ℝ) ≤ 1 / ((t + 1 : ℕ) : ℝ) by positivity]) hα_nn) hopt_nn
      rw [hbind_eq, hsplit_S]
      dsimp only [ppRHS]
      simp only [hU0, ↓reduceIte]
      dsimp only [A, H, lossH, lossU, optU, B]
        at hH_total hU_total hB_eq hpot hlossH_step hopt_mono ⊢
      linarith [hH_total, hU_total, hB_eq, hpot, hlossH_step, hopt_mono]

end CompetitiveProofHelpers

/-! ### Harmonic Bound and $k$-Means++ Competitive Theorems -/

section CompetitiveTheorems

/-- Harmonic envelope bound `1 + harmonic m ≤ 2 + Real.log (m + 1)` valid for all `m : ℕ`. -/
theorem one_add_harmonic_le_two_add_log (m : ℕ) :
    (1 : ℝ) + (harmonic m : ℝ) ≤ 2 + Real.log ((m : ℝ) + 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    linarith [harmonic_le_one_add_log m,
      Real.log_le_log hm_pos (show (m : ℝ) ≤ (m : ℝ) + 1 by linarith)]

/-- **Directed quasi-metric $k$-means++ competitive bound (`m + 1` clusters)**:
under `IsDirectedQuasiMetric d σ`, `kmeansPPCentersPMF S hS d m` achieves expected multi-center
loss at most `2 * (1 + σ) * (2 + Real.log (m + 1)) * multiCenterLoss S d opt`. -/
theorem pmfFinsetExpectation_kmeansPPCentersPMF_le_succ (S : Finset V) (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) (m : ℕ) (opt : Fin (m + 1) → V) :
    pmfFinsetExpectation (kmeansPPCentersPMF S hS d m)
        (Fintype.piFinset fun _ : Fin (m + 1) ↦ S) (fun c ↦ multiCenterLoss S d c) ≤
      2 * (1 + σ) * (2 + Real.log ((m : ℝ) + 1)) * multiCenterLoss S d opt := by
  classical
  let A := voronoiCluster S (genVoronoiAssign d opt)
  have hpart := isClusterPartition_voronoiCluster (S := S)
    (C := (Finset.univ : Finset (Fin (m + 1)))) (assign := genVoronoiAssign d opt)
    fun _ _ ↦ Finset.mem_univ _
  -- Step 1: Identify tuple-valued seeding expectation with set-valued extension from `∅`.
  have hmap_exp : pmfFinsetExpectation (kmeansPPCentersPMF S hS d m)
        (Fintype.piFinset fun _ : Fin (m + 1) ↦ S) (fun c ↦ multiCenterLoss S d c) =
      pmfFinsetExpectation (kmeansPPSetExtend S hS d (m + 1) ∅) S.powerset
        (setClusterLoss S d) := by
    rw [← map_image_kmeansPPCentersPMF S hS d m, pmfFinsetExpectation_map
      (support_kmeansPPCentersPMF_subset_piFinset S hS d m) (fun c hc ↦ Finset.mem_powerset.mpr
        (Finset.image_subset_iff.mpr fun i _ ↦ (Fintype.mem_piFinset.mp hc) i))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    have himg : (Finset.univ.image c).Nonempty := Finset.univ_nonempty.image c
    change multiCenterLoss S d c = setClusterLoss S d (Finset.univ.image c)
    rw [setClusterLoss_of_nonempty S d himg, multiCenterLoss_apply]
    exact (Finset.sum_congr rfl fun s _ ↦ Finset.inf'_image himg (fun g ↦ d s g)).symm
  -- Step 2: Condition on the uniform first center `v ∈ S`.
  have hstep0 : pmfFinsetExpectation (kmeansPPSetExtend S hS d (m + 1) ∅) S.powerset
        (setClusterLoss S d) = (∑ v ∈ S, pmfFinsetExpectation
        (kmeansPPSetExtend S hS d m {v}) S.powerset (setClusterLoss S d)) / (S.card : ℝ) := by
    rw [kmeansPPSetExtend, kmeansPPSetStep_of_empty S hS d, PMF.map, PMF.bind_bind]
    simp only [Function.comp_apply, PMF.pure_bind]
    rw [pmfFinsetExpectation_bind (by rw [support_uniformFinsetPMF])]
    exact sum_uniformFinsetPMF_mul S hS _
  have hopt_sum : ∑ i : Fin (m + 1), ∑ s ∈ A i, d s (opt i) = multiCenterLoss S d opt := calc
    ∑ i : Fin (m + 1), ∑ s ∈ A i, d s (opt i)
        = ∑ i : Fin (m + 1), ∑ s ∈ A i, d s (opt (genVoronoiAssign d opt s)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s hs ↦ by
            rw [((mem_voronoiCluster_iff S (genVoronoiAssign d opt) i s).mp hs).2]
    _ = ∑ s ∈ S, d s (opt (genVoronoiAssign d opt s)) := (hpart.sum_biUnion _).symm
    _ = multiCenterLoss S d opt :=
        Finset.sum_congr rfl fun s _ ↦ loss_genVoronoiAssign_eq_inf' d opt s
  -- Step 3: Bound each Voronoi cluster sum `∑ v ∈ A i₀, E {v}` via induction.
  let E : Finset V → ℝ := fun X ↦
    pmfFinsetExpectation (kmeansPPSetExtend S hS d m X) S.powerset (setClusterLoss S d)
  have hcluster_bound : ∀ i₀ : Fin (m + 1), ∑ v ∈ A i₀, E {v} ≤
      2 * (1 + σ) * (1 + (harmonic m : ℝ)) * (A i₀).card * multiCenterLoss S d opt := by
    intro i₀
    by_cases hAne : (A i₀).Nonempty
    · let U := Finset.univ.erase i₀
      have hUcard : U.card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hH : Finset.univ \ U = ({i₀} : Finset (Fin (m + 1))) := by
        ext j
        simp [U]
      have hpt : ∀ v ∈ A i₀, E {v} ≤ 2 * (1 + σ) * (1 + (harmonic m : ℝ)) *
          (∑ i ∈ U, ∑ s ∈ A i, d s (opt i)) + (1 + (harmonic m : ℝ)) * (∑ s ∈ A i₀, d s v) :=
        fun v hv ↦ by
          have h1 := kmeansPPSetExtend_expectation_le hS hd opt m U {v} hUcard.ge
            (Finset.singleton_nonempty v)
            (Finset.singleton_subset_iff.mpr (hpart.subset (Finset.mem_univ i₀) hv))
          dsimp only [ppRHS] at h1
          have htail : (if U.card = 0 then (0 : ℝ) else ((U.card - m : ℝ) / (U.card : ℝ)) *
              (∑ i ∈ U, setClusterLoss (A i) d {v})) = 0 := by
            split_ifs
            · exact rfl
            · rw [hUcard, sub_self, zero_div, zero_mul]
          rw [htail, add_zero, hH, Finset.sum_singleton,
            setClusterLoss_of_nonempty (A i₀) d (Finset.singleton_nonempty v)] at h1
          rwa [show ∑ s ∈ A i₀, ({v} : Finset V).inf' (Finset.singleton_nonempty v)
            (fun c ↦ d s c) = ∑ s ∈ A i₀, d s v from Finset.sum_congr rfl fun _ _ ↦ by simp] at h1
      have hsum_v := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_v
      have hHm_nn : 0 ≤ (1 : ℝ) + (harmonic m : ℝ) := by linarith [harmonic_cast_nonneg m]
      have hsum_A : (∑ i ∈ U, ∑ s ∈ A i, d s (opt i)) + (∑ s ∈ A i₀, d s (opt i₀)) =
          multiCenterLoss S d opt := by
        rw [← hopt_sum, ← Finset.add_sum_erase Finset.univ
          (fun i ↦ ∑ s ∈ A i, d s (opt i)) (Finset.mem_univ i₀)]
        ring
      have hmul_unif : (1 + (harmonic m : ℝ)) * ∑ v ∈ A i₀, ∑ s ∈ A i₀, d s v ≤
          2 * (1 + σ) * (1 + (harmonic m : ℝ)) * (A i₀).card * ∑ s ∈ A i₀, d s (opt i₀) :=
        (mul_le_mul_of_nonneg_left (uniform_cluster_sum_le hd (A i₀) (opt i₀)) hHm_nn).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by linarith [hd.one_le] : 1 + σ ≤ 2 * (1 + σ)) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun s _ ↦ hd.nonneg s (opt i₀))) hHm_nn).trans_eq (by ring))
      calc ∑ v ∈ A i₀, E {v} ≤ (A i₀).card * (2 * (1 + σ) * (1 + (harmonic m : ℝ)) *
            ∑ i ∈ U, ∑ s ∈ A i, d s (opt i)) + 2 * (1 + σ) * (1 + (harmonic m : ℝ)) *
            (A i₀).card * ∑ s ∈ A i₀, d s (opt i₀) := by linarith [hsum_v, hmul_unif]
        _ = 2 * (1 + σ) * (1 + (harmonic m : ℝ)) * (A i₀).card * multiCenterLoss S d opt := by
          rw [← hsum_A]
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
      simp
  -- Step 4: Average over `v ∈ S` and replace `1 + harmonic m` by `2 + Real.log (m + 1)`.
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have htotal : ∑ v ∈ S, E {v} ≤
      2 * (1 + σ) * (1 + (harmonic m : ℝ)) * (S.card : ℝ) * multiCenterLoss S d opt := by
    rw [hpart.sum_biUnion (fun v ↦ E {v})]
    refine (Finset.sum_le_sum fun i₀ _ ↦ hcluster_bound i₀).trans_eq ?_
    calc ∑ i₀ : Fin (m + 1), 2 * (1 + σ) * (1 + (harmonic m : ℝ)) * (A i₀).card *
            multiCenterLoss S d opt
        = 2 * (1 + σ) * (1 + (harmonic m : ℝ)) * ((∑ i₀ : Fin (m + 1), (A i₀).card : ℕ) : ℝ) *
            multiCenterLoss S d opt := by
          rw [Nat.cast_sum]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = 2 * (1 + σ) * (1 + (harmonic m : ℝ)) * (S.card : ℝ) * multiCenterLoss S d opt := by
          rw [hpart.card_sum]
  rw [hmap_exp, hstep0]
  exact ((div_le_div_of_nonneg_right htotal hSpos.le).trans_eq (by field_simp [hSpos.ne'])).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (one_add_harmonic_le_two_add_log m)
      (mul_nonneg zero_le_two (by linarith [hd.one_le])))
      (multiCenterLoss_nonneg fun _ _ _ ↦ hd.nonneg _ _))

/-- **Directed quasi-metric $k$-means++ competitive bound (`k ≥ 1` clusters)**. -/
theorem pmfFinsetExpectation_kmeansPPCentersPMF_le (S : Finset V) (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) {k : ℕ} [NeZero k]
    (opt : Fin k → V) :
    pmfFinsetExpectation (kmeansPPCentersPMF S hS d (k - 1))
        (Fintype.piFinset fun _ : Fin ((k - 1) + 1) ↦ S) (fun c ↦ multiCenterLoss S d c) ≤
      2 * (1 + σ) * (2 + Real.log k) * multiCenterLoss S d opt := by
  have hk : (k - 1) + 1 = k := Nat.succ_pred_eq_of_pos (NeZero.pos k)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk
  have hloss : multiCenterLoss S d (opt ∘ Fin.cast hk) = multiCenterLoss S d opt :=
    multiCenterLoss_comp_equiv S d opt (finCongr hk)
  simpa only [hcast, hloss] using
    pmfFinsetExpectation_kmeansPPCentersPMF_le_succ S hS hd (k - 1) (opt ∘ Fin.cast hk)

/-- Total-expectation (`pmfExpectation`) competitive bound for `m + 1` centers. -/
theorem pmfExpectation_kmeansPPCentersPMF_le_succ (S : Finset V) (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) (m : ℕ) (opt : Fin (m + 1) → V) :
    pmfExpectation (kmeansPPCentersPMF S hS d m) (fun c ↦ multiCenterLoss S d c) ≤
      2 * (1 + σ) * (2 + Real.log ((m : ℝ) + 1)) * multiCenterLoss S d opt := by
  rw [pmfExpectation_eq_pmfFinsetExpectation (support_kmeansPPCentersPMF_subset_piFinset S hS d m)]
  exact pmfFinsetExpectation_kmeansPPCentersPMF_le_succ S hS hd m opt

/-- Total-expectation (`pmfExpectation`) competitive bound for `k` (`[NeZero k]`) centers. -/
theorem pmfExpectation_kmeansPPCentersPMF_le (S : Finset V) (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) {k : ℕ} [NeZero k]
    (opt : Fin k → V) :
    pmfExpectation (kmeansPPCentersPMF S hS d (k - 1)) (fun c ↦ multiCenterLoss S d c) ≤
      2 * (1 + σ) * (2 + Real.log k) * multiCenterLoss S d opt := by
  rw [pmfExpectation_eq_pmfFinsetExpectation (support_kmeansPPCentersPMF_subset_piFinset S hS d _)]
  exact pmfFinsetExpectation_kmeansPPCentersPMF_le S hS hd opt

/-- **End-to-end $k$-means++ and Lloyd guarantee**: seeding via `kmeansPPCentersPMF` and running
`lloydRun` to fixed-point termination produces expected final loss at most
`2 * (1 + σ) * (2 + Real.log k) * multiCenterLoss S d opt`. -/
theorem expected_lloydRun_kmeansPPCentersPMF_le (S : Finset V) (hS : S.Nonempty)
    {d : V → V → ℝ} {σ : ℝ} (hd : IsDirectedQuasiMetric d σ) (φ : Finset V → V)
    (hφ : ∀ C : Finset V, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C))
    {k : ℕ} [NeZero k] (opt : Fin k → V) :
    pmfFinsetExpectation (kmeansPPCentersPMF S hS d (k - 1))
        (Fintype.piFinset fun _ : Fin ((k - 1) + 1) ↦ S)
        (fun c₀ ↦ lloydClusterLoss S d φ (lloydRun d S φ (((k - 1) + 1) ^ S.card)
          (fun s : {s // s ∈ S} ↦ genVoronoiAssign d c₀ s.val))) ≤
      2 * (1 + σ) * (2 + Real.log k) * multiCenterLoss S d opt :=
  (pmfFinsetExpectation_mono fun c₀ _ ↦ lloydClusterLoss_lloydRun_init_le S d φ hφ c₀).trans
    (pmfFinsetExpectation_kmeansPPCentersPMF_le S hS hd opt)

end CompetitiveTheorems

end CompetitiveAnalysis

/-! ### Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

open scoped BigOperators

private def asymFin3Dist (i j : Fin 3) : ℝ :=
  max ((j : ℝ) - (i : ℝ)) 0 + 2 * max ((i : ℝ) - (j : ℝ)) 0

private lemma isDirectedQuasiMetric_asymFin3Dist : IsDirectedQuasiMetric asymFin3Dist 2 := by
  rw [isDirectedQuasiMetric_iff]
  refine ⟨by norm_num, fun x ↦ by simp [asymFin3Dist], fun _ _ ↦ by
    dsimp [asymFin3Dist]; positivity, fun x y z ↦ ?_, fun x y ↦ by
    dsimp [asymFin3Dist]; linarith [le_max_right ((y : ℝ) - x) 0, le_max_right ((x : ℝ) - y) 0]⟩
  have h1 : max ((z : ℝ) - x) 0 ≤ max ((y : ℝ) - x) 0 + max ((z : ℝ) - y) 0 :=
    max_le (by linarith [le_max_left ((y : ℝ) - x) 0, le_max_left ((z : ℝ) - y) 0]) (by positivity)
  have h2 : max ((x : ℝ) - z) 0 ≤ max ((x : ℝ) - y) 0 + max ((y : ℝ) - z) 0 :=
    max_le (by linarith [le_max_left ((x : ℝ) - y) 0, le_max_left ((y : ℝ) - z) 0]) (by positivity)
  dsimp [asymFin3Dist]
  linarith

/-- Positive asymmetric witness on `Fin 3`: `asymFin3Dist` is a directed quasi-metric of
skewness `2` that is strictly asymmetric (`d 0 1 ≠ d 1 0`) and fails skewness `1`. -/
theorem exists_nontrivial_directedQuasiMetric_skew_two : ∃ d : Fin 3 → Fin 3 → ℝ,
    IsDirectedQuasiMetric d 2 ∧ ¬ IsDirectedQuasiMetric d 1 ∧ d 0 1 ≠ d 1 0 :=
  ⟨asymFin3Dist, isDirectedQuasiMetric_asymFin3Dist, fun h1 ↦ by
    have hsk := h1.skew 1 0
    norm_num [asymFin3Dist] at hsk, by norm_num [asymFin3Dist]⟩

/-- Negative witness on `ℝ`: squared Euclidean distance `(x - y) ^ 2` fails the triangle
inequality for every skewness `σ : ℝ`. -/
theorem exists_sq_dist_not_directedQuasiMetric :
    ∀ σ : ℝ, ¬ IsDirectedQuasiMetric (fun x y : ℝ ↦ (x - y) ^ 2) σ := fun σ h ↦ by
  have htri := h.triangle 0 1 2
  norm_num at htri

/-- Nontrivial Lloyd witness on `ℝ` (`S = {0, 1, 2, 3}`): exhibits a strict descent step
`lloydClusterStep` followed by fixed-point termination via `lloydRun`, and a tie-preserving fixed
point (`1` equidistant from centroids `0` and `2`). -/
theorem exists_nontrivial_lloydRun_strict_and_tie :
    ∃ (S : Finset ℝ) (φ : Finset ℝ → ℝ) (a₀ aTie : {s // s ∈ S} → Fin 2),
      (∀ C : Finset ℝ, C.Nonempty → C ⊆ S →
        IsGenCentroid (fun x y : ℝ ↦ (x - y) ^ 2) Set.univ C (φ C)) ∧
      lloydClusterStep (fun x y : ℝ ↦ (x - y) ^ 2) S φ a₀ ≠ a₀ ∧
      lloydClusterLoss S (fun x y : ℝ ↦ (x - y) ^ 2) φ
          (lloydClusterStep (fun x y : ℝ ↦ (x - y) ^ 2) S φ a₀) <
        lloydClusterLoss S (fun x y : ℝ ↦ (x - y) ^ 2) φ a₀ ∧
      lloydClusterStep (fun x y : ℝ ↦ (x - y) ^ 2) S φ
          (lloydRun (fun x y : ℝ ↦ (x - y) ^ 2) S φ (2 ^ S.card) a₀) =
        lloydRun (fun x y : ℝ ↦ (x - y) ^ 2) S φ (2 ^ S.card) a₀ ∧
      lloydClusterStep (fun x y : ℝ ↦ (x - y) ^ 2) S φ aTie = aTie := by
  let S : Finset ℝ := {0, 1, 2, 3}
  let d : ℝ → ℝ → ℝ := fun x y ↦ (x - y) ^ 2
  let φ : Finset ℝ → ℝ := fun C ↦ C.centroid ℝ id
  have hφ : ∀ C : Finset ℝ, C.Nonempty → C ⊆ S → IsGenCentroid d Set.univ C (φ C) := fun C _ _ ↦
    ⟨Set.mem_univ _, fun g' _ ↦ by
      simpa [genClusterLoss_apply, clusterWCSS_apply, d, φ] using
        clusterWCSS_centroid_le C (id : ℝ → ℝ) g'⟩
  have hcent : ∀ T : Finset ℝ, T.Nonempty → φ T = (T.card : ℝ)⁻¹ * ∑ x ∈ T, x := fun T hT ↦ by
    simpa [φ] using T.centroid_vsub_eq_smul_sum_vsub ℝ (p := id) hT (0 : ℝ)
  let a₀ : {s // s ∈ S} → Fin 2 := fun s ↦ if s.val = 2 then 0 else 1
  let aTie : {s // s ∈ S} → Fin 2 := fun s ↦ if s.val = 0 then 0 else 1
  have hmem : ∀ x ∈ S, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x hx ↦ by
    simpa [S, or_assoc] using hx
  -- Step 1: Compute clusters and centroids for the non-stationary assignment `a₀`.
  have hcl₀0 : lloydCluster S a₀ 0 = {2} := by
    ext x
    simp only [mem_lloydCluster_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hx, ha⟩ ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all [a₀],
      fun h ↦ h ▸ ⟨by simp [S], by simp [a₀]⟩⟩
  have hcl₀1 : lloydCluster S a₀ 1 = {0, 1, 3} := by
    ext x
    simp only [mem_lloydCluster_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, ha⟩ ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all [a₀],
      fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨by simp [S], by simp [a₀]⟩⟩
  have hc₀0 : lloydCentroids S φ a₀ 0 = 2 := by
    rw [lloydCentroids_apply, hcl₀0, hcent _ (by simp)]
    norm_num
  have hc₀1 : lloydCentroids S φ a₀ 1 = 4 / 3 := by
    rw [lloydCentroids_apply, hcl₀1, hcent _ (by simp)]
    norm_num [Finset.card_insert_of_notMem, Finset.sum_insert]
  have hstep_ne : lloydClusterStep d S φ a₀ ≠ a₀ := fun hfix ↦ by
    have h3S : (3 : ℝ) ∈ S := by simp [S]
    have h2 := congrFun hfix ⟨3, h3S⟩
    rw [lloydClusterStep_apply] at h2
    dsimp only at h2
    by_cases hvor : ∀ j, d 3 (lloydCentroids S φ a₀ (a₀ ⟨3, h3S⟩)) ≤ d 3 (lloydCentroids S φ a₀ j)
    · have hle := hvor 0
      rw [show a₀ ⟨3, h3S⟩ = 1 from by simp [a₀], hc₀0, hc₀1] at hle
      norm_num [d] at hle
    · simp only [hvor, ↓reduceIte] at h2
      have hmin := loss_genVoronoiAssign_eq_inf' d (lloydCentroids S φ a₀) 3
      rw [h2, show a₀ ⟨3, h3S⟩ = 1 from by simp [a₀], hc₀1] at hmin
      have hle0 := hmin.trans_le
        (Finset.inf'_le (fun j ↦ d 3 (lloydCentroids S φ a₀ j)) (Finset.mem_univ 0))
      rw [hc₀0] at hle0
      norm_num [d] at hle0
  -- Step 2: Compute clusters and centroids for the tie-preserving fixed point `aTie`.
  have hclT0 : lloydCluster S aTie 0 = {0} := by
    ext x
    simp only [mem_lloydCluster_iff, Finset.mem_singleton]
    exact ⟨fun ⟨hx, ha⟩ ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all [aTie],
      fun h ↦ h ▸ ⟨by simp [S], by simp [aTie]⟩⟩
  have hclT1 : lloydCluster S aTie 1 = {1, 2, 3} := by
    ext x
    simp only [mem_lloydCluster_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, ha⟩ ↦ by rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all [aTie],
      fun h ↦ by rcases h with rfl | rfl | rfl <;> exact ⟨by simp [S], by simp [aTie]⟩⟩
  have hcT0 : lloydCentroids S φ aTie 0 = 0 := by
    rw [lloydCentroids_apply, hclT0, hcent _ (by simp)]
    norm_num
  have hcT1 : lloydCentroids S φ aTie 1 = 2 := by
    rw [lloydCentroids_apply, hclT1, hcent _ (by simp)]
    norm_num [Finset.card_insert_of_notMem, Finset.sum_insert]
  have htie_fix : lloydClusterStep d S φ aTie = aTie := by
    funext ⟨x, hx⟩
    rw [lloydClusterStep_apply]
    split_ifs with hvor
    · rfl
    · exfalso
      apply hvor
      intro j
      have hc_val : lloydCentroids S φ aTie (aTie ⟨x, hx⟩) = if x = 0 then 0 else 2 := by
        dsimp only [aTie]
        split_ifs
        · exact hcT0
        · exact hcT1
      rw [hc_val]
      rcases (by fin_cases j <;> simp : j = (0 : Fin 2) ∨ j = 1) with rfl | rfl
      · rw [hcT0]
        rcases hmem x hx with rfl | rfl | rfl | rfl <;> norm_num [d]
      · rw [hcT1]
        rcases hmem x hx with rfl | rfl | rfl | rfl <;> norm_num [d]
  exact ⟨S, φ, a₀, aTie, hφ, hstep_ne,
    lloydClusterLoss_lloydClusterStep_lt S d φ hφ hstep_ne,
    lloydClusterStep_lloydRun_eq d S φ hφ a₀, htie_fix⟩

/-- Concrete $k$-means++ competitive bound and Markov recovery witness on `Fin 3`. -/
theorem exists_nontrivial_kmeansPP_and_markov_witness :
    ∃ (d : Fin 3 → Fin 3 → ℝ) (μ : PMF (Fin 3)) (loss : Fin 3 → ℝ) (opt : Fin 2 → Fin 3),
      IsDirectedQuasiMetric d 2 ∧
      pmfFinsetExpectation (kmeansPPCentersPMF Finset.univ Finset.univ_nonempty d 1)
          (Fintype.piFinset fun _ : Fin 2 ↦ Finset.univ)
          (fun c ↦ multiCenterLoss Finset.univ d c) ≤
        2 * (1 + 2) * (2 + Real.log 2) * multiCenterLoss Finset.univ d opt ∧
      pmfFinsetExpectation μ Finset.univ loss < 2 ∧
      1 - pmfFinsetExpectation μ Finset.univ loss / 2 ≤ (μ 0).toReal ∧ 0 < μ 0 := by
  let opt : Fin 2 → Fin 3 := ![0, 2]
  have hcomp := pmfFinsetExpectation_kmeansPPCentersPMF_le_succ
    (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty isDirectedQuasiMetric_asymFin3Dist 1 opt
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 from by norm_num] at hcomp
  let w : Fin 3 → ℝ := ![3, 1, 0]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  let μ : PMF (Fin 3) := dSamplePMF Finset.univ Finset.univ_nonempty w hw
  let loss : Fin 3 → ℝ := ![0, 2, 4]
  have hE : pmfFinsetExpectation μ Finset.univ loss = 1 / 2 := by
    rw [pmfFinsetExpectation_apply, sum_dSamplePMF_mul_of_pos Finset.univ_nonempty hw
      (by rw [Fin.sum_univ_three]; norm_num [w]) loss, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [w, loss]
  have hmarkov := markov_recovery_of_pmfFinsetExpectation_lt (μ := μ) (F := Finset.univ)
    (loss := loss) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ by fin_cases i <;> dsimp <;> norm_num [loss]) (aStar := 0) (Lmin := 2) (by norm_num)
    (fun i _ hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      · dsimp; norm_num [loss]
      · dsimp; norm_num [loss]) (by rw [hE]; norm_num)
  exact ⟨asymFin3Dist, μ, loss, opt, isDirectedQuasiMetric_asymFin3Dist, hcomp,
    by rw [hE]; norm_num, hmarkov.1, hmarkov.2⟩

end Witnesses

end ProbabilityTheory
