module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.GlobalProduct.Basic
public import PaperLib.Dynamics.TopologicalAnosovRigidity.HyperbolicTorus.Hyperbolic

import PaperLib.Dynamics.TopologicalAnosovRigidity.LocalProduct.IndexConstancy
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Model Scaling Homeomorphism, Identity Non-Witness, and Euclidean Hyperbolic Linear Lifts

This module establishes the identity non-witness `not_hasGlobalProductSplit_refl`, explicit global
stable/unstable leaves, global bracket, and global product structure for the model linear
hyperbolic homeomorphism `Dynamics.linearHyperbolicModel r u` on `E_r × E_u`, explicit leaves,
projection bracket, centered local product charts, and global product structure for Euclidean
hyperbolic linear lifts `widetilde{F}_A` on `E_d`, and nontrivial positive and negative witnesses
via Arnold's cat map (`TauCeti.catMap`).

## Main declarations

- `Dynamics.not_hasGlobalProductSplit_refl`: the identity homeomorphism on any nontrivial metric
  space fails global product structure of any split `(r, u)`.
- `Dynamics.stableSet_linearHyperbolicModel`, `Dynamics.unstableSet_linearHyperbolicModel`,
  `Dynamics.globalBracket_linearHyperbolicModel`,
  `Dynamics.hasGlobalProductSplit_linearHyperbolicModel`: global leaves, bracket, and global
  product structure for `Dynamics.linearHyperbolicModel r u`.
- `IsEuclideanHyperbolicMatrixWith.localStableSet_euclideanLinearHomeomorph_subset`,
  `IsEuclideanHyperbolicMatrixWith.localUnstableSet_euclideanLinearHomeomorph_subset`,
  `IsEuclideanHyperbolicMatrixWith.stableSet_euclideanLinearHomeomorph`,
  `IsEuclideanHyperbolicMatrixWith.unstableSet_euclideanLinearHomeomorph`,
  `IsEuclideanHyperbolicMatrixWith.globalBracket_euclideanLinearHomeomorph`,
  `IsEuclideanHyperbolicMatrixWith.exists_centered_isLocalProductChart_euclideanLinearHomeomorph`,
  `IsEuclideanHyperbolicMatrixWith.hasGlobalProductSplit_euclideanLinearHomeomorph`:
  local plaques, global leaves, projection bracket, centered charts, and global product structure
  for Euclidean hyperbolic linear lifts `widetilde{F}_A`.
- `Dynamics.exists_nontrivial_hasGlobalProductSplit`,
  `Dynamics.exists_nontrivial_not_hasGlobalProductSplit`: nontrivial positive and negative
  witnesses via `TauCeti.catMap` and `Homeomorph.refl`.
-/

@[expose] public section

namespace Dynamics

open Filter Function Metric Set Topology

/-! ### 1. Model scaling homeomorphism and identity non-witness -/

section WitnessesAndLinearLifts

/-- On any nontrivial metric space `X`, `Homeomorph.refl X` fails to have global product structure
of any split `(r, u)`. -/
theorem not_hasGlobalProductSplit_refl {X : Type*} [MetricSpace X] [Nontrivial X] (r u : ℕ) :
    ¬ HasGlobalProductSplit r u (Homeomorph.refl X) := by
  intro hf
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨z, ⟨hzs, hzu⟩, -⟩ := hf.1 x y
  have h1 : Homeomorph.refl X = 1 := rfl
  have hconst_s : (fun n : ℕ ↦ dist (((Homeomorph.refl X) ^ (n : ℤ)) x)
      (((Homeomorph.refl X) ^ (n : ℤ)) z)) = fun _ : ℕ ↦ dist x z :=
    funext fun _ ↦ by rw [h1, one_zpow, Homeomorph.one_apply, Homeomorph.one_apply]
  have hconst_u : (fun n : ℕ ↦ dist (((Homeomorph.refl X) ^ (-(n : ℤ))) y)
      (((Homeomorph.refl X) ^ (-(n : ℤ))) z)) = fun _ : ℕ ↦ dist y z :=
    funext fun _ ↦ by rw [h1, one_zpow, Homeomorph.one_apply, Homeomorph.one_apply]
  have hs := mem_stableSet_iff.mp hzs; rw [hconst_s] at hs
  have hu := mem_unstableSet_iff.mp hzu; rw [hconst_u] at hu
  exact hxy ((dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hs)).trans
    (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu)).symm)

private noncomputable def scaledBallChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (c : E) (v : E) : E :=
  c + ρ • (Homeomorph.unitBall v : E)

private lemma isOpenEmbedding_scaledBallChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (c : E) : Topology.IsOpenEmbedding (scaledBallChart ρ c) :=
  (((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft c)).isOpenEmbedding).comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)

private lemma scaledBallChart_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) (c : E) : scaledBallChart ρ c 0 = c := by simp [scaledBallChart]

private lemma range_scaledBallChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (c : E) : Set.range (scaledBallChart ρ c) = Metric.ball c ρ := by
  ext y; simp only [scaledBallChart, Set.mem_range, Metric.mem_ball, dist_eq_norm]
  refine ⟨fun ⟨v, hv_eq⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hv_eq
    have hv : ‖(Homeomorph.unitBall v : E)‖ < 1 :=
        mem_ball_zero_iff.mp (Homeomorph.unitBall v).property
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]; nlinarith
  · have hnorm : ‖ρ⁻¹ • (y - c)‖ < 1 := by
      rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_lt_iff₀ hρ, mul_one]
    refine ⟨Homeomorph.unitBall.symm ⟨ρ⁻¹ • (y - c), mem_ball_zero_iff.mpr hnorm⟩, ?_⟩
    rw [Homeomorph.apply_symm_apply]
    change c + ρ • (ρ⁻¹ • (y - c)) = y; rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]

private lemma range_prodMap_ball_eq {E₁ E₂ : Type*} [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {f : E₁ → E₁} {g : E₂ → E₂} {c₁ : E₁} {c₂ : E₂} {ρ : ℝ}
    (hf : Set.range f = Metric.ball c₁ ρ) (hg : Set.range g = Metric.ball c₂ ρ) :
    Set.range (Prod.map f g) = Metric.ball (c₁, c₂) ρ := by
  ext ⟨y₁, y₂⟩
  simp only [Set.mem_range, Prod.exists, Prod.map_apply, Prod.mk.injEq, Metric.mem_ball,
    Prod.dist_eq, max_lt_iff]
  rw [← Metric.mem_ball, ← Metric.mem_ball, ← hf, ← hg]; simp

private lemma norm_sub_scaledBallChart_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (c v₁ v₂ : E) :
    ‖scaledBallChart ρ c v₁ - scaledBallChart ρ c v₂‖ < 2 * ρ := by
  have h1 : scaledBallChart ρ c v₁ ∈ Metric.ball c ρ := range_scaledBallChart hρ c ▸ ⟨v₁, rfl⟩
  have h2 : scaledBallChart ρ c v₂ ∈ Metric.ball c ρ := range_scaledBallChart hρ c ▸ ⟨v₂, rfl⟩
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (scaledBallChart ρ c v₁) (scaledBallChart ρ c v₂) c,
    Metric.mem_ball.mp h1, Metric.mem_ball.mp h2]

private lemma eq_of_eventually_two_pow_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} {N : ℕ} {B : ℝ}
    (h : ∀ n ≥ N, ‖((2 : ℝ) ^ n) • (x - y)‖ ≤ B) : x = y := by
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hpos hM_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℕ := max k N
  have hm_lt : (1 / 2 : ℝ) ^ m < ‖x - y‖ / M :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k N)) hk
  have hprod : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hmul := mul_lt_mul_of_pos_left hm_lt (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
  rw [hprod, mul_div_assoc'] at hmul
  have hM_lt : M < (2 : ℝ) ^ m * ‖x - y‖ := by linarith [(lt_div_iff₀ hM_pos).mp hmul]
  have hle := h m (le_max_right k N)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hle
  dsimp only [M] at hM_lt; linarith [le_max_left B 0]

/-- Global stable leaves of `Dynamics.linearHyperbolicModel r u`:
`W^s(L_{r, u}, p) = {q | q.2 = p.2}`. -/
theorem stableSet_linearHyperbolicModel (r u : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    stableSet (linearHyperbolicModel r u) p = {q | q.2 = p.2} := by
  ext q; rw [mem_stableSet_iff, Set.mem_ofPred]; refine ⟨fun htend ↦ ?_, fun hq ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    refine (eq_of_eventually_two_pow_norm_sub_le (N := N) (B := 1) fun n hn ↦ ?_).symm
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, linearHyperbolicModel_zpow_natCast,
      linearHyperbolicModel_zpow_natCast, Prod.dist_eq] at hlt
    simpa only [dist_eq_norm, ← smul_sub] using (le_max_right _ _).trans hlt.le
  · have heq : (fun n : ℕ ↦ dist (((linearHyperbolicModel r u) ^ (n : ℤ)) p)
        (((linearHyperbolicModel r u) ^ (n : ℤ)) q)) =
        fun n : ℕ ↦ ‖p.1 - q.1‖ * (1 / 2 : ℝ) ^ n := by
      funext n
      rw [linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast, hq,
        Prod.dist_eq, dist_self, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity), max_eq_left (by positivity), mul_comm]
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul ‖p.1 - q.1‖

/-- Global unstable leaves of `Dynamics.linearHyperbolicModel r u`:
`W^u(L_{r, u}, p) = {q | q.1 = p.1}`. -/
theorem unstableSet_linearHyperbolicModel (r u : ℕ)
    (p : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    unstableSet (linearHyperbolicModel r u) p = {q | q.1 = p.1} := by
  have hdist (n : ℕ) (x y : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
      dist (((linearHyperbolicModel r u) ^ (-(n : ℤ))) x)
        (((linearHyperbolicModel r u) ^ (-(n : ℤ))) y) =
        dist (((linearHyperbolicModel u r) ^ (n : ℤ)) x.swap)
          (((linearHyperbolicModel u r) ^ (n : ℤ)) y.swap) := by
    rw [linearHyperbolicModel_zpow_neg_natCast, linearHyperbolicModel_zpow_neg_natCast,
      linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast, Prod.dist_eq,
      Prod.dist_eq, max_comm]; rfl
  ext q; simp_rw [mem_unstableSet_iff, hdist, ← mem_stableSet_iff,
    stableSet_linearHyperbolicModel u r p.swap]; rfl

/-- Explicit global bracket `[p, q]_{L_{r, u}} = (q.1, p.2)` of
`Dynamics.linearHyperbolicModel r u`. -/
@[simp, grind =]
theorem globalBracket_linearHyperbolicModel (r u : ℕ)
    (p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) :
    globalBracket (linearHyperbolicModel r u) p q = (q.1, p.2) := by
  refine (eq_globalBracket_of_inter_eq_singleton ?_).symm
  rw [stableSet_linearHyperbolicModel, unstableSet_linearHyperbolicModel]
  ext ⟨a, b⟩; simp [and_comm]

private lemma localStableSet_linearHyperbolicModel_subset (r u : ℕ) {ε : ℝ}
    {p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)}
    (hq : q ∈ localStableSet (linearHyperbolicModel r u) ε p) : q.2 = p.2 :=
  (eq_of_eventually_two_pow_norm_sub_le (N := 0) (B := ε) fun n _ ↦ by
    have hn := hq n
    rw [linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast,
      Prod.dist_eq] at hn
    simpa only [dist_eq_norm, ← smul_sub] using (le_max_right _ _).trans hn).symm

private lemma localUnstableSet_linearHyperbolicModel_subset (r u : ℕ) {ε : ℝ}
    {p q : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)}
    (hq : q ∈ localUnstableSet (linearHyperbolicModel r u) ε p) : q.1 = p.1 :=
  (eq_of_eventually_two_pow_norm_sub_le (N := 0) (B := ε) fun n _ ↦ by
    have hn := hq n
    rw [linearHyperbolicModel_zpow_neg_natCast, linearHyperbolicModel_zpow_neg_natCast,
      Prod.dist_eq] at hn
    simpa only [dist_eq_norm, ← smul_sub] using (le_max_left _ _).trans hn).symm

/-- For all `r, u ∈ ℕ`, the linear hyperbolic model `Dynamics.linearHyperbolicModel r u` has global
product structure of split `(r, u)`. -/
theorem hasGlobalProductSplit_linearHyperbolicModel (r u : ℕ) :
    HasGlobalProductSplit r u (linearHyperbolicModel r u) := by
  refine hasGlobalProductSplit_iff.mpr ⟨fun p q ↦ ?_, ?_, 2, by norm_num, 1, zero_lt_one,
    exists_isLocalProductChart_linearHyperbolicModel r u, fun η hη ↦ ?_⟩
  · refine ⟨(q.1, p.2), ?_, fun z hz ↦ ?_⟩
    · rw [stableSet_linearHyperbolicModel, unstableSet_linearHyperbolicModel]; exact ⟨rfl, rfl⟩
    · rw [stableSet_linearHyperbolicModel, unstableSet_linearHyperbolicModel] at hz
      exact Prod.ext hz.2 hz.1
  · have heq : (fun x : (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) ×
        (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin u)) ↦
        globalBracket (linearHyperbolicModel r u) x.1 x.2) = fun x ↦ (x.2.1, x.1.2) :=
      funext fun x ↦ globalBracket_linearHyperbolicModel r u x.1 x.2
    rw [heq]; exact (continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm x ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
    · have hw2 := localStableSet_linearHyperbolicModel_subset r u hw
      have h0 := hw 0; simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at h0
      rw [Prod.dist_eq, hw2, dist_self, max_eq_left dist_nonneg, dist_eq_norm] at h0
      rw [linearHyperbolicModel_zpow_natCast, linearHyperbolicModel_zpow_natCast,
        Prod.dist_eq, hw2, dist_self, max_eq_left dist_nonneg, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_sub_rev]
      nlinarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm,
        norm_nonneg (x.1 - w.1)]
    · have hw1 := localUnstableSet_linearHyperbolicModel_subset r u hw
      have h0 := hw 0; simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] at h0
      rw [Prod.dist_eq, hw1, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h0
      rw [linearHyperbolicModel_zpow_neg_natCast, linearHyperbolicModel_zpow_neg_natCast,
        Prod.dist_eq, hw1, dist_self, max_eq_right dist_nonneg, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_sub_rev]
      nlinarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm,
        norm_nonneg (x.2 - w.2)]

/-! ### 2. Global product structure of Euclidean hyperbolic linear lifts -/

private lemma euclideanLinearHomeomorph_zpow_natCast {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (euclideanLinearHomeomorph hA ^ (n : ℤ)) v = euclideanMatrixCLM (A ^ n) v := by
  rw [homeomorph_zpow_natCast_eq_iterate, ← euclideanMatrixCLM_iterate_apply]; rfl

private lemma euclideanLinearHomeomorph_zpow_neg_natCast {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hA : |A.det| = 1) (n : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (euclideanLinearHomeomorph hA ^ (-(n : ℤ))) v =
      euclideanMatrixCLM (Dynamics.unimodularInvMatrix A ^ n) v := by
  rw [show euclideanLinearHomeomorph hA ^ (-(n : ℤ)) =
        (euclideanLinearHomeomorph hA).symm ^ (n : ℤ) by rw [zpow_neg, ← inv_zpow]; rfl,
    homeomorph_zpow_natCast_eq_iterate, ← euclideanMatrixCLM_iterate_apply]; rfl

private lemma mem_left_of_eventually_bounded_forward {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam B : ℝ} {N : ℕ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hfwd : ∀ n ≥ N, ‖euclideanMatrixCLM (A ^ n) v₀‖ ≤ B) : v₀ ∈ Fs := by
  obtain ⟨hdet, hC, hlam0, hlam1, hcompl, _, _, _, hmapFu, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp h
  have htop : v₀ ∈ Fs ⊔ Fu := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨vs, hvs, vu, hvu, hv_decomp⟩ := Submodule.mem_sup.mp htop
  have hstep_Fu (w : EuclideanSpace ℝ (Fin d)) (hw : w ∈ Fu) : euclideanMatrixCLM A w ∈ Fu := by
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp (hmapFu.symm ▸ hw)
    change euclideanMatrixCLM A (euclideanMatrixCLM (Dynamics.unimodularInvMatrix A) u) ∈ Fu
    rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul,
      mul_unimodularInvMatrix_of_abs_det_eq_one hdet, euclideanMatrixCLM_one]; exact hu
  have hpow_Fu (n : ℕ) : ∀ w ∈ Fu, euclideanMatrixCLM (A ^ n) w ∈ Fu := by
    induction n with
    | zero => intro w hw; simpa using hw
    | succ n ih => intro w hw; rw [pow_succ', euclideanMatrixCLM_mul]; exact hstep_Fu _ (ih w hw)
  have hmul_pow (n : ℕ) : Dynamics.unimodularInvMatrix A ^ n * A ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (Dynamics.unimodularInvMatrix A ^ n),
        unimodularInvMatrix_mul_of_abs_det_eq_one hdet, mul_one, ih]
  let B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
  have hbound : ∀ m : ℕ, ‖vu‖ ≤ (C * (B₀ + C * ‖vs‖) * lam ^ N) * lam ^ m := fun m ↦ by
    let n := N + m
    have hrec :
        euclideanMatrixCLM (Dynamics.unimodularInvMatrix A ^ n) (euclideanMatrixCLM (A ^ n) vu) =
          vu := by
      rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, hmul_pow n,
        euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
    have hvs_n : ‖euclideanMatrixCLM (A ^ n) vs‖ ≤ C * ‖vs‖ :=
      (hconFs n vs hvs).trans <| by
        calc C * lam ^ n * ‖vs‖ ≤ C * 1 * ‖vs‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0.le hlam1.le) (by linarith))
                (norm_nonneg vs)
          _ = C * ‖vs‖ := by ring
    have hAn_vu_norm : ‖euclideanMatrixCLM (A ^ n) vu‖ ≤ B₀ + C * ‖vs‖ := by
      have hv0_eq : euclideanMatrixCLM (A ^ n) vu =
          euclideanMatrixCLM (A ^ n) v₀ - euclideanMatrixCLM (A ^ n) vs := by
        rw [← hv_decomp, map_add, add_sub_cancel_left]
      exact hv0_eq ▸ (norm_sub_le _ _).trans
        (add_le_add ((hfwd n (Nat.le_add_right N m)).trans (le_max_left B 0)) hvs_n)
    calc ‖vu‖ = ‖euclideanMatrixCLM (Dynamics.unimodularInvMatrix A ^ n)
            (euclideanMatrixCLM (A ^ n) vu)‖ := by rw [hrec]
      _ ≤ C * lam ^ n * (B₀ + C * ‖vs‖) :=
          (hconFu n _ (hpow_Fu n vu hvu)).trans
            (mul_le_mul_of_nonneg_left hAn_vu_norm (by positivity))
      _ = (C * (B₀ + C * ‖vs‖) * lam ^ N) * lam ^ m := by dsimp only [n]; rw [pow_add]; ring
  have htend : Tendsto (fun m : ℕ ↦ (C * (B₀ + C * ‖vs‖) * lam ^ N) * lam ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul
        (C * (B₀ + C * ‖vs‖) * lam ^ N)
  have hvu0 : vu = 0 := norm_le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hbound))
  rw [← hv_decomp, hvu0, add_zero]; exact hvs

/-- Every `ε`-local stable plaque of `euclideanLinearHomeomorph h.abs_det_eq_one` is contained in
the affine subspace `x + F^s`. -/
theorem IsEuclideanHyperbolicMatrixWith.localStableSet_euclideanLinearHomeomorph_subset {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localStableSet (euclideanLinearHomeomorph h.abs_det_eq_one) ε x ⊆
      {y | y - x ∈ Fs} := fun y hy ↦
  mem_left_of_eventually_bounded_forward h (N := 0) (B := ε) fun n _ ↦ by
    have hn := hy n
    rwa [euclideanLinearHomeomorph_zpow_natCast, euclideanLinearHomeomorph_zpow_natCast,
      dist_comm, dist_eq_norm, ← map_sub] at hn

/-- Every `ε`-local unstable plaque of `euclideanLinearHomeomorph h.abs_det_eq_one` is contained in
the affine subspace `x + F^u`. -/
theorem IsEuclideanHyperbolicMatrixWith.localUnstableSet_euclideanLinearHomeomorph_subset {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localUnstableSet (euclideanLinearHomeomorph h.abs_det_eq_one) ε x ⊆
      {y | y - x ∈ Fu} := fun y hy ↦
  mem_left_of_eventually_bounded_forward h.unimodularInvMatrix (N := 0) (B := ε) fun n _ ↦ by
    have hn := hy n
    rwa [euclideanLinearHomeomorph_zpow_neg_natCast, euclideanLinearHomeomorph_zpow_neg_natCast,
      dist_comm, dist_eq_norm, ← map_sub] at hn

/-- Global stable leaves of the Euclidean linear lift `widetilde{F}_A`:
`W^s(widetilde{F}_A, x) = {y | y - x ∈ F^s}`. -/
theorem IsEuclideanHyperbolicMatrixWith.stableSet_euclideanLinearHomeomorph {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (x : EuclideanSpace ℝ (Fin d)) :
    stableSet (euclideanLinearHomeomorph h.abs_det_eq_one) x = {y | y - x ∈ Fs} := by
  obtain ⟨_, _, hlam0, hlam1, _, _, _, _, _, hconFs, _⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp h
  ext y; rw [mem_stableSet_iff, Set.mem_ofPred]; refine ⟨fun htend ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    refine mem_left_of_eventually_bounded_forward h (N := N) (B := 1) fun n hn ↦ ?_
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, euclideanLinearHomeomorph_zpow_natCast,
      euclideanLinearHomeomorph_zpow_natCast, dist_comm, dist_eq_norm, ← map_sub] at hlt
    exact hlt.le
  · refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul (C * ‖y - x‖))
    rw [euclideanLinearHomeomorph_zpow_natCast, euclideanLinearHomeomorph_zpow_natCast,
      dist_comm, dist_eq_norm, ← map_sub]
    exact (hconFs n (y - x) hy).trans_eq (by ring)

/-- Global unstable leaves of the Euclidean linear lift `widetilde{F}_A`:
`W^u(widetilde{F}_A, y) = {z | z - y ∈ F^u}`. -/
theorem IsEuclideanHyperbolicMatrixWith.unstableSet_euclideanLinearHomeomorph {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (y : EuclideanSpace ℝ (Fin d)) :
    unstableSet (euclideanLinearHomeomorph h.abs_det_eq_one) y = {z | z - y ∈ Fu} := by
  have hsymm : (euclideanLinearHomeomorph h.abs_det_eq_one).symm =
      euclideanLinearHomeomorph h.unimodularInvMatrix.abs_det_eq_one := Homeomorph.ext fun _ ↦ rfl
  rw [unstableSet_eq_stableSet_symm, hsymm]
  exact h.unimodularInvMatrix.stableSet_euclideanLinearHomeomorph y

/-- Explicit projection formula for the global bracket of `widetilde{F}_A`:
`[x, y] = x + π_{F^s}(y - x) = y + π_{F^u}(x - y)`. -/
theorem IsEuclideanHyperbolicMatrixWith.globalBracket_euclideanLinearHomeomorph {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) (x y : EuclideanSpace ℝ (Fin d)) :
    globalBracket (euclideanLinearHomeomorph h.abs_det_eq_one) x y =
      x + Fs.projection Fu (isEuclideanHyperbolicMatrixWith_iff.mp h).2.2.2.2.1 (y - x) ∧
    globalBracket (euclideanLinearHomeomorph h.abs_det_eq_one) x y =
      y + Fu.projection Fs (isEuclideanHyperbolicMatrixWith_iff.mp h).2.2.2.2.1.symm (x - y) := by
  have hcompl := (isEuclideanHyperbolicMatrixWith_iff.mp h).2.2.2.2.1
  let z : EuclideanSpace ℝ (Fin d) := x + Fs.projection Fu hcompl (y - x)
  have hz_alt : z = y + Fu.projection Fs hcompl.symm (x - y) := by
    have hsum := Submodule.projection_add_projection_eq_self hcompl (y - x)
    have hneg : Fu.projection Fs hcompl.symm (x - y) = -Fu.projection Fs hcompl.symm (y - x) := by
      rw [← neg_sub y x, map_neg]
    calc z = x + ((y - x) - Fu.projection Fs hcompl.symm (y - x)) := by
            dsimp only [z]; rw [eq_sub_iff_add_eq.mpr hsum]
      _ = y + -Fu.projection Fs hcompl.symm (y - x) := by abel
      _ = y + Fu.projection Fs hcompl.symm (x - y) := by rw [hneg]
  have hinter : stableSet (euclideanLinearHomeomorph h.abs_det_eq_one) x ∩
      unstableSet (euclideanLinearHomeomorph h.abs_det_eq_one) y = {z} := by
    rw [h.stableSet_euclideanLinearHomeomorph x, h.unstableSet_euclideanLinearHomeomorph y]
    ext w; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hws, hwu⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hsub : w - z ∈ Fs ⊓ Fu :=
        ⟨by rw [show w - z = (w - x) - Fs.projection Fu hcompl (y - x) by dsimp only [z]; abel]
            exact Fs.sub_mem hws (Submodule.projection_apply_mem hcompl (y - x)),
         by rw [show w - z = (w - y) - Fu.projection Fs hcompl.symm (x - y) by rw [hz_alt]; abel]
            exact Fu.sub_mem hwu (Submodule.projection_apply_mem hcompl.symm (x - y))⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hsub; exact sub_eq_zero.mp hsub
    · subst h; exact ⟨by change (x + Fs.projection Fu hcompl (y - x)) - x ∈ Fs
                         rw [add_sub_cancel_left]; exact Submodule.projection_apply_mem hcompl _,
                      by rw [hz_alt, add_sub_cancel_left]
                         exact Submodule.projection_apply_mem hcompl.symm _⟩
  have hgb := (eq_globalBracket_of_inter_eq_singleton hinter).symm
  exact ⟨hgb, hgb.trans hz_alt⟩

/-- Centered local product charts for `euclideanLinearHomeomorph h.abs_det_eq_one` at any
prescribed plaque scale `ε > 0`, with uniform ball radius `r₀ > 0` independent of `q ∈ E_d`. -/
theorem
    IsEuclideanHyperbolicMatrixWith.exists_centered_isLocalProductChart_euclideanLinearHomeomorph
    {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ q : EuclideanSpace ℝ (Fin d),
      ∃ chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu)) → EuclideanSpace ℝ (Fin d),
        IsLocalProductChart (Module.finrank ℝ Fs) (Module.finrank ℝ Fu)
          (euclideanLinearHomeomorph h.abs_det_eq_one) ε chart ∧
          chart (0, 0) = q ∧ Metric.ball q r₀ ⊆ Set.range chart := by
  obtain ⟨_, hC, hlam0, hlam1, hcompl, _, _, _, _, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp h
  let e_s : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)) ≃ₗ[ℝ] ↥Fs :=
    (stdOrthonormalBasis ℝ ↥Fs).repr.symm.toLinearEquiv
  let e_u : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu)) ≃ₗ[ℝ] ↥Fu :=
    (stdOrthonormalBasis ℝ ↥Fu).repr.symm.toLinearEquiv
  let Φ : (EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)) ×
      EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu))) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((e_s.prodCongr e_u).trans (Fs.prodEquivOfIsCompl Fu hcompl)).toContinuousLinearEquiv
  have hΦ_apply (a : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)))
      (b : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu))) :
      Φ (a, b) = (e_s a : EuclideanSpace ℝ (Fin d)) + (e_u b : EuclideanSpace ℝ (Fin d)) := rfl
  let M_norm : ℝ := max ‖Φ.toContinuousLinearMap‖ 1
  have hM_pos : 0 < M_norm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ρ : ℝ := ε / (2 * C * M_norm)
  have hρ_pos : 0 < ρ := by positivity
  have hCMρ : C * (M_norm * (2 * ρ)) = ε := by
    dsimp only [ρ]; field_simp [hM_pos.ne', (by linarith : C ≠ 0)]
  let M_inv : ℝ := max ‖Φ.symm.toContinuousLinearMap‖ 1
  have hMinv_pos : 0 < M_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r₀ : ℝ := ρ / M_inv
  refine ⟨r₀, div_pos hρ_pos hMinv_pos, fun q ↦ ?_⟩
  let g := Prod.map (scaledBallChart ρ (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs))))
    (scaledBallChart ρ (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu))))
  let chart := fun p ↦ q + Φ (g p)
  have hchart_open : Topology.IsOpenEmbedding chart :=
    ((Φ.toHomeomorph.trans (Homeomorph.addLeft q)).isOpenEmbedding).comp
      ((isOpenEmbedding_scaledBallChart hρ_pos 0).prodMap
        (isOpenEmbedding_scaledBallChart hρ_pos 0))
  have hdecomp (a₁ a₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)))
      (b₁ b₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu))) :
      chart (a₁, b₁) - chart (a₂, b₂) =
        (e_s (scaledBallChart ρ 0 a₁ - scaledBallChart ρ 0 a₂) : EuclideanSpace ℝ (Fin d)) +
          (e_u (scaledBallChart ρ 0 b₁ - scaledBallChart ρ 0 b₂) : EuclideanSpace ℝ (Fin d)) := by
    simp only [chart, g, Prod.map_apply, hΦ_apply, map_sub, Submodule.coe_sub]; abel
  have hΦ_bound (u₁ : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs)))
      (u₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu))) (hu₁ : ‖u₁‖ ≤ 2 * ρ)
      (hu₂ : ‖u₂‖ ≤ 2 * ρ) : ‖Φ (u₁, u₂)‖ ≤ M_norm * (2 * ρ) :=
    ((Φ.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (max_le hu₁ hu₂) hM_pos.le)
  refine ⟨chart, isLocalProductChart_iff.mpr ⟨hchart_open, fun a b ↦ ⟨?_, ?_⟩⟩,
    by simp [chart, g, scaledBallChart_zero], fun y hy ↦ ?_⟩
  · refine Subset.antisymm (fun z ⟨⟨a', b'⟩, hab', hz⟩ ↦ ?_) (fun z ⟨hzs, ⟨⟨a', b'⟩, hz⟩⟩ ↦ ?_)
    · subst hz; have hb_eq : b' = b := mem_singleton_iff.mp hab'.2; subst hb_eq
      refine ⟨fun k ↦ ?_, ⟨(a', b'), rfl⟩⟩
      have hmem_Fs : chart (a', b') - chart (a, b') ∈ Fs := by
        rw [hdecomp, sub_self, map_zero, Submodule.coe_zero, add_zero]; exact (e_s _).property
      have hnorm_diff : ‖chart (a', b') - chart (a, b')‖ ≤ M_norm * (2 * ρ) := by
        rw [show chart (a', b') - chart (a, b') =
            Φ (scaledBallChart ρ 0 a' - scaledBallChart ρ 0 a, 0) by
          rw [hdecomp, sub_self, hΦ_apply]]
        exact hΦ_bound _ _ (norm_sub_scaledBallChart_lt hρ_pos 0 a' a).le
          (by rw [norm_zero]; positivity)
      rw [euclideanLinearHomeomorph_zpow_natCast, euclideanLinearHomeomorph_zpow_natCast,
        dist_comm, dist_eq_norm, ← map_sub]
      exact (hconFs k _ hmem_Fs).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0.le hlam1.le) (by linarith))
        hnorm_diff (norm_nonneg _) (by linarith)).trans_eq (by rw [mul_one, hCMρ]))
    · subst hz
      have hmem_s := h.localStableSet_euclideanLinearHomeomorph_subset ε (chart (a, b)) hzs
      have hu_in :
          (e_u (scaledBallChart ρ 0 b' - scaledBallChart ρ 0 b) : EuclideanSpace ℝ (Fin d)) ∈
            Fs ⊓ Fu :=
        ⟨by
          rw [eq_sub_of_add_eq' (hdecomp a' a b' b).symm]
          exact Fs.sub_mem hmem_s (e_s _).property,
         (e_u _).property⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot, Submodule.coe_eq_zero,
        map_eq_zero_iff e_u e_u.injective, sub_eq_zero] at hu_in
      have hb'_eq : b' = b := (isOpenEmbedding_scaledBallChart hρ_pos 0).injective hu_in
      subst hb'_eq; exact ⟨(a', b'), ⟨mem_univ a', rfl⟩, rfl⟩
  · refine Subset.antisymm (fun z ⟨⟨a', b'⟩, hab', hz⟩ ↦ ?_) (fun z ⟨hzu, ⟨⟨a', b'⟩, hz⟩⟩ ↦ ?_)
    · subst hz; have ha_eq : a' = a := mem_singleton_iff.mp hab'.1; subst ha_eq
      refine ⟨fun k ↦ ?_, ⟨(a', b'), rfl⟩⟩
      have hmem_Fu : chart (a', b') - chart (a', b) ∈ Fu := by
        rw [hdecomp, sub_self, map_zero, Submodule.coe_zero, zero_add]; exact (e_u _).property
      have hnorm_diff : ‖chart (a', b') - chart (a', b)‖ ≤ M_norm * (2 * ρ) := by
        rw [show chart (a', b') - chart (a', b) =
            Φ (0, scaledBallChart ρ 0 b' - scaledBallChart ρ 0 b) by
          rw [hdecomp, sub_self, hΦ_apply]]
        exact hΦ_bound _ _ (by rw [norm_zero]; positivity)
          (norm_sub_scaledBallChart_lt hρ_pos 0 b' b).le
      rw [euclideanLinearHomeomorph_zpow_neg_natCast, euclideanLinearHomeomorph_zpow_neg_natCast,
        dist_comm, dist_eq_norm, ← map_sub]
      exact (hconFu k _ hmem_Fu).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hlam0.le hlam1.le) (by linarith))
        hnorm_diff (norm_nonneg _) (by linarith)).trans_eq (by rw [mul_one, hCMρ]))
    · subst hz
      have hmem_u := h.localUnstableSet_euclideanLinearHomeomorph_subset ε (chart (a, b)) hzu
      have hs_in :
          (e_s (scaledBallChart ρ 0 a' - scaledBallChart ρ 0 a) : EuclideanSpace ℝ (Fin d)) ∈
            Fs ⊓ Fu :=
        ⟨(e_s _).property,
         by rw [eq_sub_of_add_eq (hdecomp a' a b' b).symm]; exact Fu.sub_mem hmem_u
             (e_u _).property⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot, Submodule.coe_eq_zero,
        map_eq_zero_iff e_s e_s.injective, sub_eq_zero] at hs_in
      have ha'_eq : a' = a := (isOpenEmbedding_scaledBallChart hρ_pos 0).injective hs_in
      subst ha'_eq; exact ⟨(a', b'), ⟨rfl, mem_univ b'⟩, rfl⟩
  · have hy_norm : ‖y - q‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    let w := Φ.symm (y - q)
    have hw_norm : ‖w‖ < ρ := by
      have hle : ‖w‖ ≤ M_inv * ‖y - q‖ :=
        (Φ.symm.toContinuousLinearMap.le_opNorm (y - q)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have heq_ρ : M_inv * r₀ = ρ := mul_div_cancel₀ ρ hMinv_pos.ne'
      linarith [mul_lt_mul_of_pos_left hy_norm hMinv_pos]
    have hw_mem : w ∈ Set.range g := by
      rw [show g = Prod.map (scaledBallChart ρ 0) (scaledBallChart ρ 0) from rfl,
        range_prodMap_ball_eq (range_scaledBallChart hρ_pos 0) (range_scaledBallChart hρ_pos 0),
        show ((0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fs))),
          (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ Fu)))) = 0 from rfl,
        Metric.mem_ball, dist_zero_right]
      exact hw_norm
    obtain ⟨p₀, hp₀⟩ := hw_mem
    exact ⟨p₀, by dsimp only [chart]; rw [hp₀, Φ.apply_symm_apply, add_sub_cancel]⟩

/-- **Global product structure of Euclidean hyperbolic linear lifts**: for every Euclidean
hyperbolic integer matrix `A ∈ M_d(ℤ)` with splitting `E_d = F^s ⊕ F^u`, the linear lift
`widetilde{F}_A` has global product structure of split `(finrank ℝ F^s, finrank ℝ F^u)`. -/
theorem IsEuclideanHyperbolicMatrixWith.hasGlobalProductSplit_euclideanLinearHomeomorph {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℤ} {Fs Fu : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {C lam : ℝ}
    (h : IsEuclideanHyperbolicMatrixWith A Fs Fu C lam) :
    HasGlobalProductSplit (Module.finrank ℝ Fs) (Module.finrank ℝ Fu)
      (euclideanLinearHomeomorph h.abs_det_eq_one) := by
  obtain ⟨_, hC, hlam0, hlam1, hcompl, _, _, _, _, hconFs, hconFu⟩ :=
    isEuclideanHyperbolicMatrixWith_iff.mp h
  obtain ⟨r₀, hr₀, hcharts⟩ :=
    h.exists_centered_isLocalProductChart_euclideanLinearHomeomorph (ε := 1) zero_lt_one
  refine hasGlobalProductSplit_iff.mpr ⟨fun x y ↦ ?_, ?_, 1, zero_lt_one, r₀, hr₀, hcharts,
    fun η hη ↦ ?_⟩
  · obtain ⟨hgb1, hgb2⟩ := h.globalBracket_euclideanLinearHomeomorph x y
    let z := globalBracket (euclideanLinearHomeomorph h.abs_det_eq_one) x y
    refine ⟨z, ?_, fun w hw ↦ ?_⟩
    · rw [h.stableSet_euclideanLinearHomeomorph x, h.unstableSet_euclideanLinearHomeomorph y]
      exact ⟨by change z - x ∈ Fs; dsimp only [z]; rw [hgb1, add_sub_cancel_left]
                exact Submodule.projection_apply_mem hcompl _,
             by change z - y ∈ Fu; dsimp only [z]; rw [hgb2, add_sub_cancel_left]
                exact Submodule.projection_apply_mem hcompl.symm _⟩
    · rw [h.stableSet_euclideanLinearHomeomorph x, h.unstableSet_euclideanLinearHomeomorph y] at hw
      have hsub : w - z ∈ Fs ⊓ Fu :=
        ⟨by rw [show w - z = (w - x) - Fs.projection Fu hcompl (y - x) by
              dsimp only [z]; rw [hgb1]; abel]
            exact Fs.sub_mem hw.1 (Submodule.projection_apply_mem hcompl _),
         by rw [show w - z = (w - y) - Fu.projection Fs hcompl.symm (x - y) by
              dsimp only [z]; rw [hgb2]; abel]
            exact Fu.sub_mem hw.2 (Submodule.projection_apply_mem hcompl.symm _)⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hsub; exact sub_eq_zero.mp hsub
  · let πs : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap (Fs.projection Fu hcompl)
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        globalBracket (euclideanLinearHomeomorph h.abs_det_eq_one) p.1 p.2) =
        fun p ↦ p.1 + πs (p.2 - p.1) :=
      funext fun p ↦ (h.globalBracket_euclideanLinearHomeomorph p.1 p.2).1
    rw [heq]; exact continuous_fst.add (πs.continuous.comp (continuous_snd.sub continuous_fst))
  · have hC_pos : 0 < C := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη hC_pos) hlam1
    have hCN : C * lam ^ N < η := by linarith [(lt_div_iff₀ hC_pos).mp hN]
    refine ⟨N, fun m hm x ↦ ?_⟩
    have hpow : lam ^ m ≤ lam ^ N := pow_le_pow_of_le_one hlam0.le hlam1.le hm
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hw_mem := h.localStableSet_euclideanLinearHomeomorph_subset 1 x hw
      have h0 := hw 0; simp only [Nat.cast_zero, zpow_zero, Homeomorph.one_apply] at h0
      rw [dist_comm, dist_eq_norm] at h0
      rw [euclideanLinearHomeomorph_zpow_natCast, euclideanLinearHomeomorph_zpow_natCast,
        dist_eq_norm, ← map_sub]
      exact (hconFs m (w - x) hw_mem).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left hpow hC_pos.le) h0 (norm_nonneg _)
        (by positivity)).trans (by linarith))
    · have hw_mem := h.localUnstableSet_euclideanLinearHomeomorph_subset 1 x hw
      have h0 := hw 0; simp only [Nat.cast_zero, neg_zero, zpow_zero, Homeomorph.one_apply] at h0
      rw [dist_comm, dist_eq_norm] at h0
      rw [euclideanLinearHomeomorph_zpow_neg_natCast, euclideanLinearHomeomorph_zpow_neg_natCast,
        dist_eq_norm, ← map_sub]
      exact (hconFu m (w - x) hw_mem).trans ((mul_le_mul
        (mul_le_mul_of_nonneg_left hpow hC_pos.le) h0 (norm_nonneg _)
        (by positivity)).trans (by linarith))

/-- Non-vacuity witness: `EuclideanSpace ℝ (Fin 2)` carries a homeomorphism with global product
structure of split `(1, 1)` via `TauCeti.catMap`. -/
theorem exists_nontrivial_hasGlobalProductSplit :
    ∃ (X : Type) (_ : MetricSpace X), Nontrivial X ∧ ∃ f : X ≃ₜ X, HasGlobalProductSplit 1 1 f :=
  ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance,
    euclideanLinearHomeomorph isEuclideanHyperbolicMatrixWith_catMap.abs_det_eq_one, by
      simpa only [finrank_catStableSubmodule, finrank_catUnstableSubmodule] using
        isEuclideanHyperbolicMatrixWith_catMap.hasGlobalProductSplit_euclideanLinearHomeomorph⟩

/-- Non-tautology witness: `Homeomorph.refl (EuclideanSpace ℝ (Fin 2))` fails global product
structure of split `(1, 1)`. -/
theorem exists_nontrivial_not_hasGlobalProductSplit :
    ∃ (X : Type) (_ : MetricSpace X), Nontrivial X ∧ ∃ f : X ≃ₜ X, ¬ HasGlobalProductSplit 1 1 f :=
  ⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance,
    Homeomorph.refl (EuclideanSpace ℝ (Fin 2)), not_hasGlobalProductSplit_refl 1 1⟩

end WitnessesAndLinearLifts

end Dynamics
