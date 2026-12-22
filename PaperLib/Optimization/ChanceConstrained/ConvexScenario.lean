module

public import PaperLib.Optimization.ChanceConstrained.ScenarioApproach

import PaperLib.Optimization.ChanceConstrained.ConvexScenarioMeasurability
import Mathlib.Analysis.Convex.Approximation

/-!
# Perturbation Non-Degeneracy Elimination for Convex Scenario Programs

Reusable regularity infrastructure building on
`PaperLib.Optimization.ChanceConstrained.ConvexScenarioMeasurability` and
`PaperLib.Optimization.ChanceConstrained.ScenarioApproach`, establishing coercivity-based
existence/uniqueness of scenario minimizers and removing Campi–Garatti non-degeneracy and
measurability-callback hypotheses for continuous convex scenario programs on finite-dimensional real
normed spaces `X`:

1. **Coercivity and strictly convex existence/uniqueness**:
   `ChanceConstrained.bddSublevel_of_norm_sq_le`,
   `ChanceConstrained.exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel`, and
   `ChanceConstrained.ae_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel`.
2. **Perturbation elimination of Campi–Garatti non-degeneracy**:
   `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_convex`,
   `ChanceConstrained.expectedViolationProb_scenario_le_div_convex`,
   `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_rvd_convex`, and
   `ChanceConstrained.expectedViolationProb_scenario_le_rvd_convex`, plus strictly-convex
   coercive specializations (`prob_violationProb_gt_le_scenarioTailBound_rvd_of_strictConvexOn`,
   `expectedViolationProb_scenario_le_rvd_of_strictConvexOn`).

## Main declarations

- `ChanceConstrained.bddSublevel_of_norm_sq_le`,
  `ChanceConstrained.exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel`,
  `ChanceConstrained.ae_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel`.
- `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_convex`,
  `ChanceConstrained.expectedViolationProb_scenario_le_div_convex`,
  `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_rvd_convex`,
  `ChanceConstrained.expectedViolationProb_scenario_le_rvd_convex`,
  `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_rvd_of_strictConvexOn`,
  `ChanceConstrained.expectedViolationProb_scenario_le_rvd_of_strictConvexOn`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### 1. Coercivity and strictly convex existence/uniqueness -/

section BddSublevel

/-- **Quadratic coercivity bound**: any function bounded below on `Xset` by `c * ‖x‖^2 + l x + b`
with `0 < c` and continuous linear `l : X →L[ℝ] ℝ` has bounded sublevel sets `{x ∈ Xset | J x ≤ R}`.
-/
theorem bddSublevel_of_norm_sq_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Xset : Set X} {J : X → ℝ} {c : ℝ} (hc : 0 < c) (l : X →L[ℝ] ℝ) (b : ℝ)
    (hlb : ∀ x ∈ Xset, c * ‖x‖ ^ 2 + l x + b ≤ J x) (R : ℝ) :
    Bornology.IsBounded {x ∈ Xset | J x ≤ R} := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
  refine ⟨max 1 ((‖l‖ + |R - b| + 1) / c), fun x ⟨hxX, hxR⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have h1 : 1 < ‖x‖ := (le_max_left _ _).trans_lt hgt
  have h2 : (‖l‖ + |R - b| + 1) / c < ‖x‖ := (le_max_right _ _).trans_lt hgt
  have hlin : -l x ≤ ‖l‖ * ‖x‖ := (neg_le_abs (l x)).trans (l.le_opNorm x)
  have hquad : ‖l‖ * ‖x‖ + |R - b| + 1 < c * ‖x‖ ^ 2 := by
    have hmul : ‖l‖ + |R - b| + 1 < c * ‖x‖ := (div_lt_iff₀' hc).mp h2
    nlinarith [norm_nonneg l, abs_nonneg (R - b)]
  have hJx := hlb x hxX
  have habs : R - b ≤ |R - b| := le_abs_self _
  linarith

end BddSublevel

section PerturbedExistence

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- **Existence and uniqueness of minimizers under strict convexity and bounded sublevels**:
if `Xset` is closed and convex, `J` is continuous, strictly convex on `Xset`, and has bounded
sublevel sets, each `x ↦ g x δ` is convex and continuous on `Xset`, and `scenarioFeasibleSet` is
nonempty, then a unique minimizer exists. -/
theorem exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_strict : StrictConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset)
    (hbdd : ∀ R : ℝ, Bornology.IsBounded {x ∈ Xset | J x ≤ R}) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) {m : ℕ} {D : Fin m → Ξ}
    {I : Finset (Fin m)} (hne : (scenarioFeasibleSet Xset g D I).Nonempty) :
    ∃ x, IsScenarioUniqueMinimizer Xset J g D I x := by
  obtain ⟨x₀, hx₀⟩ := hne
  let F : Set X := scenarioFeasibleSet Xset g D I
  have hF_convex : Convex ℝ F := convex_scenarioFeasibleSet hX_convex hg_convex D I
  have hF_closed : IsClosed F := isClosed_scenarioFeasibleSet hX_closed hg_cont D I
  let S : Set X := F ∩ {x ∈ Xset | J x ≤ J x₀}
  have hS_ne : S.Nonempty := ⟨x₀, ⟨hx₀, hx₀.1, le_rfl⟩⟩
  have hS_closed : IsClosed S :=
    hF_closed.inter (hJ_cont.preimage_isClosed_of_isClosed hX_closed isClosed_Iic)
  have hS_bdd : Bornology.IsBounded S := (hbdd (J x₀)).subset Set.inter_subset_right
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  obtain ⟨xStar, hxStar_S, hxStar_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (hJ_cont.mono fun _ hx ↦ hx.2.1)
  have hxStar_F : xStar ∈ F := hxStar_S.1
  have hxStar_min_F : IsMinOn J F xStar := fun y hy ↦ by
    by_cases hy0 : J y ≤ J x₀
    · exact hxStar_min ⟨hy, hy.1, hy0⟩
    · push Not at hy0
      exact hxStar_S.2.2.trans hy0.le
  have hJ_F : StrictConvexOn ℝ F J := hJ_strict.subset (fun _ hz ↦ hz.1) hF_convex
  refine ⟨xStar, hxStar_F, fun y hy hne ↦ ?_⟩
  rcases lt_or_ge (J xStar) (J y) with hlt | hge
  · exact hlt
  · have hy_min : IsMinOn J F y := fun z hz ↦ hge.trans (hxStar_min_F hz)
    exact absurd (hJ_F.eq_of_isMinOn hy_min hxStar_min_F hy hxStar_F) hne

/-- **Almost-sure existence and uniqueness of minimizers** under strict convexity, bounded
sublevels, and existence of an a.e.-feasible point `x₀ ∈ Xset`. -/
theorem ae_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel [MeasurableSpace Ξ]
    {Xset : Set X} (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_strict : StrictConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset)
    (hbdd : ∀ R : ℝ, Bornology.IsBounded {x ∈ Xset | J x ≤ R}) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (Phat : Measure Ξ)
    [IsProbabilityMeasure Phat] (hx₀ : ∃ x₀ ∈ Xset, ∀ᵐ δ ∂Phat, g x₀ δ ≤ 0) (m : ℕ) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x := by
  obtain ⟨x₀, hx₀X, hx₀_ae⟩ := hx₀
  have hD_ae : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat), ∀ i : Fin m, g x₀ (D i) ≤ 0 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin m ↦ Phat) i).quasiMeasurePreserving.ae hx₀_ae
  filter_upwards [hD_ae] with D hD
  exact exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
    hJ_strict hJ_cont hbdd hg_convex hg_cont ⟨x₀, hx₀X, fun i _ ↦ hD i⟩

end PerturbedExistence

/-! ### 2. Perturbation elimination of Campi–Garatti non-degeneracy -/

section QuadNorm

private noncomputable def quadNormSq (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (x : X) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ X), ((Module.finBasis ℝ X).repr x i) ^ 2

end QuadNorm

section NonDegeneracyElimination

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace Ξ]

private lemma continuous_quadNormSq : Continuous (quadNormSq X) := by
  let L : X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
    (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
  have hfn : quadNormSq X = fun x ↦ ∑ i : Fin (Module.finrank ℝ X), (L x i) ^ 2 := by
    ext x; rfl
  rw [hfn]
  fun_prop

private lemma strictConvexOn_quadNormSq : StrictConvexOn ℝ Set.univ (quadNormSq X) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  let bX := Module.finBasis ℝ X
  have hid : ∀ i : Fin (Module.finrank ℝ X),
      ((Module.finBasis ℝ X).repr (a • x + b • y) i) ^ 2 =
        a * ((Module.finBasis ℝ X).repr x i) ^ 2 + b * ((Module.finBasis ℝ X).repr y i) ^ 2 -
          a * b * ((Module.finBasis ℝ X).repr x i - (Module.finBasis ℝ X).repr y i) ^ 2 :=
    fun i ↦ by
      simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have h1 : a * ((Module.finBasis ℝ X).repr x i) ^ 2 +
            b * ((Module.finBasis ℝ X).repr y i) ^ 2 -
            a * b * ((Module.finBasis ℝ X).repr x i - (Module.finBasis ℝ X).repr y i) ^ 2 =
          (a + b) * (a * ((Module.finBasis ℝ X).repr x i) ^ 2 +
            b * ((Module.finBasis ℝ X).repr y i) ^ 2) -
            a * b * ((Module.finBasis ℝ X).repr x i - (Module.finBasis ℝ X).repr y i) ^ 2 := by
        rw [hab, one_mul]
      rw [h1]
      ring
  have hsum_eq : quadNormSq X (a • x + b • y) =
      a * quadNormSq X x + b * quadNormSq X y -
        a * b * ∑ i : Fin (Module.finrank ℝ X), (bX.repr x i - bX.repr y i) ^ 2 := by
    dsimp only [quadNormSq]
    simp_rw [hid]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hdiff_ne : ∃ i : Fin (Module.finrank ℝ X), bX.repr x i ≠ bX.repr y i := by
    by_contra hall
    push Not at hall
    apply hxy
    exact bX.repr.injective (Finsupp.ext fun i ↦ hall i)
  obtain ⟨i₀, hi₀⟩ := hdiff_ne
  have hterm_pos : 0 < (bX.repr x i₀ - bX.repr y i₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)
  have hsum_pos : 0 < ∑ i : Fin (Module.finrank ℝ X), (bX.repr x i - bX.repr y i) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (bX.repr x i - bX.repr y i)) (Finset.mem_univ i₀))
  have hpos_prod : 0 < a * b * ∑ i : Fin (Module.finrank ℝ X), (bX.repr x i - bX.repr y i) ^ 2 :=
    mul_pos (mul_pos ha hb) hsum_pos
  simp only [smul_eq_mul]
  linarith

private lemma exists_pos_mul_norm_sq_le_quadNormSq :
    ∃ c > (0 : ℝ), ∀ x : X, c * ‖x‖ ^ 2 ≤ quadNormSq X x := by
  let L : X ≃L[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
    (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
  have hL_norm : ∀ x : X, ‖L x‖ ^ 2 ≤ quadNormSq X x := fun x ↦ by
    have hle : ‖L x‖ ≤ √(quadNormSq X x) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      refine (Real.le_sqrt_of_sq_le ?_).trans_eq rfl
      have hsq : ‖L x i‖ ^ 2 = ((Module.finBasis ℝ X).repr x i) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]; rfl
      rw [hsq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((Module.finBasis ℝ X).repr x j))
        (Finset.mem_univ i)
    have hq0 : 0 ≤ quadNormSq X x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rwa [Real.sq_sqrt hq0] at hsq
  let K : ℝ := ‖(L.symm : (Fin (Module.finrank ℝ X) → ℝ) →L[ℝ] X)‖ + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  refine ⟨(K ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hK_pos), fun x ↦ ?_⟩
  have hx_le : ‖x‖ ≤ K * ‖L x‖ := by
    have h1 : ‖L.symm (L x)‖ ≤
        ‖(L.symm : (Fin (Module.finrank ℝ X) → ℝ) →L[ℝ] X)‖ * ‖L x‖ :=
      L.symm.toContinuousLinearMap.le_opNorm (L x)
    have h2 : L.symm (L x) = x := L.symm_apply_apply x
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hx_sq : ‖x‖ ^ 2 ≤ K ^ 2 * quadNormSq X x := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    calc
      ‖x‖ ^ 2 ≤ (K * ‖L x‖) ^ 2 := hsq
      _ = K ^ 2 * ‖L x‖ ^ 2 := by ring
      _ ≤ K ^ 2 * quadNormSq X x := mul_le_mul_of_nonneg_left (hL_norm x) (sq_nonneg K)
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hK_pos)]
  exact hx_sq

private lemma strictConvexOn_pertCost {Xset : Set X} {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ Xset (fun x ↦ J x + η * quadNormSq X x) := by
  have hq : StrictConvexOn ℝ Xset (fun x ↦ η * quadNormSq X x) := by
    refine ⟨hJ_convex.1, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hsc := (strictConvexOn_quadNormSq (X := X)).2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    nlinarith
  exact hJ_convex.add_strictConvexOn hq

private lemma bddSublevel_pertCost {Xset : Set X} (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_convex : ConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset) (hX_ne : Xset.Nonempty)
    {η : ℝ} (hη : 0 < η) (R : ℝ) :
    Bornology.IsBounded {x ∈ Xset | J x + η * quadNormSq X x ≤ R} := by
  obtain ⟨x₀, hx₀⟩ := hX_ne
  obtain ⟨l, b, hlb, _⟩ := hJ_convex.exists_affine_le_of_lt (𝕜 := ℝ) hx₀
    (show J x₀ - 1 < J x₀ by linarith) hX_closed hJ_cont.lowerSemicontinuousOn
  obtain ⟨c_lb, hc_pos, hq_lb⟩ := exists_pos_mul_norm_sq_le_quadNormSq (X := X)
  refine bddSublevel_of_norm_sq_le (mul_pos hη hc_pos) l b (fun x hx ↦ ?_) R
  have hlx : l x + b ≤ J x := by simpa using hlb ⟨x, hx⟩
  have hqx := mul_le_mul_of_nonneg_left (hq_lb x) hη.le
  linarith

private lemma scenario_nonDegenerate_of_pert {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat]
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    {η : ℝ} (hη : 0 < η) :
    let Jη : X → ℝ := fun x ↦ J x + η * quadNormSq X x
    let gη : X → Ξ × ℝ → ℝ := fun x p ↦ g x p.1 - η * p.2
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Phat' : Measure (Ξ × ℝ) := Phat.prod ν
    IsScenarioNonDegenerate Xset Jη gη Phat' (Module.finrank ℝ X) := by
  intro Jη gη ν Phat'
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  have hν_null : NullSingletonClass ν := by dsimp only [ν]; infer_instance
  have hP'_prob : IsProbabilityMeasure Phat' := Measure.prod.instIsProbabilityMeasure Phat ν
  have hJη_strict : StrictConvexOn ℝ Xset Jη := strictConvexOn_pertCost hJ_convex hη
  have hJη_convex : ConvexOn ℝ Xset Jη := hJη_strict.convexOn
  have hJη_cont : ContinuousOn Jη Xset :=
    hJ_cont.add (continuous_const.mul continuous_quadNormSq).continuousOn
  have hgη_convex : ∀ p : Ξ × ℝ, ConvexOn ℝ Xset (fun x ↦ gη x p) := fun p ↦
    (hg_convex p.1).sub (concaveOn_const _ hX_convex)
  have hgη_cont : ∀ p : Ξ × ℝ, ContinuousOn (fun x ↦ gη x p) Xset := fun p ↦
    (hg_cont p.1).sub continuousOn_const
  have hgη_meas : ∀ x ∈ Xset, Measurable (gη x) := fun x hx ↦
    ((hg_meas x hx).comp measurable_fst).sub (measurable_const.mul measurable_snd)
  rw [isScenarioNonDegenerate_iff]
  intro m hm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · obtain ⟨D₀, hD₀⟩ := (huniq 0 hm).exists
    have hX_ne : Xset.Nonempty := ⟨hD₀.choose, hD₀.choose_spec.1.1⟩
    refine ae_of_all _ fun D' ↦ ?_
    have hsol0 : ∃ x, IsScenarioUniqueMinimizer Xset Jη gη D' Finset.univ x := by
      refine exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
        hJη_strict hJη_cont (bddSublevel_pertCost hX_closed hJ_convex hJ_cont hX_ne hη) hgη_convex
        hgη_cont ?_
      obtain ⟨x, hx⟩ := hX_ne
      exact ⟨x, hx, fun i ↦ Fin.elim0 i⟩
    have heq_supp : supportConstraints Xset Jη gη D' = Finset.univ := by
      ext i; exact Fin.elim0 i
    rw [heq_supp]
    exact scenarioSolution_spec hsol0
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    let e := MeasurableEquiv.arrowProdEquivProdArrow Ξ ℝ (Fin (m' + 1))
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m' + 1) ↦ Phat')
        ((Measure.pi fun _ : Fin (m' + 1) ↦ Phat).prod (Measure.pi fun _ : Fin (m' + 1) ↦ ν)) :=
      measurePreserving_arrowProdEquivProdArrow Ξ ℝ (Fin (m' + 1)) (fun _ ↦ Phat) (fun _ ↦ ν)
    let Good' : Set ((Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ)) :=
      {p | (∃ x, IsScenarioUniqueMinimizer Xset J g p.1 Finset.univ x) ∧
        (∀ j : Fin (m' + 1), p.2 j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : Fin (m' + 1),
          gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (p.1 k, p.2 k))
            (Finset.univ.erase j)) (p.1 j) - η * p.2 j ≠ 0)}
    have hGood'_meas : MeasurableSet Good' := by
      have h1 : MeasurableSet {p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) |
          ∃ x, IsScenarioUniqueMinimizer Xset J g p.1 Finset.univ x} := by
        have hm1 : MeasurableSet {D : Fin (m' + 1) → Ξ |
            ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x} := by
          simpa using measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed hX_convex hX_closed
            hJ_convex hJ_cont hg_convex hg_cont hg_meas isClosed_univ Finset.univ
        exact hm1.preimage measurable_fst
      have h2 : MeasurableSet {p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) |
          ∀ j : Fin (m' + 1), p.2 j ∈ Set.Icc (0 : ℝ) 1} := by
        have h2_eq : {p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) |
            ∀ j : Fin (m' + 1), p.2 j ∈ Set.Icc (0 : ℝ) 1} =
            ⋂ j : Fin (m' + 1), ((fun p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) ↦ p.2 j) ⁻¹'
              Set.Icc (0 : ℝ) 1) := by
          ext p
          simp
        rw [h2_eq]
        exact MeasurableSet.iInter fun j ↦
          measurableSet_Icc.preimage ((measurable_pi_apply j).comp measurable_snd)
      have h3 : MeasurableSet {p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) |
          ∀ j : Fin (m' + 1),
            gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (p.1 k, p.2 k))
              (Finset.univ.erase j)) (p.1 j) - η * p.2 j ≠ 0} := by
        have h3_eq : {p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) |
            ∀ j : Fin (m' + 1),
              gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (p.1 k, p.2 k))
                (Finset.univ.erase j)) (p.1 j) - η * p.2 j ≠ 0} =
            ⋂ j : Fin (m' + 1), {p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) |
              gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (p.1 k, p.2 k))
                (Finset.univ.erase j)) (p.1 j) - η * p.2 j ≠ 0} := by
          ext p
          simp
        rw [h3_eq]
        refine MeasurableSet.iInter fun j ↦ ?_
        have hpair_meas : Measurable
            fun p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) ↦ fun k ↦ (p.1 k, p.2 k) :=
          measurable_pi_iff.mpr fun k ↦
            ((measurable_pi_apply k).comp measurable_fst).prodMk
              ((measurable_pi_apply k).comp measurable_snd)
        have hsol_j : Measurable
            fun p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) ↦
              scenarioSolution Xset Jη gη (fun k ↦ (p.1 k, p.2 k)) (Finset.univ.erase j) :=
          (measurable_scenarioSolution_of_convex hX_convex hX_closed hJη_convex hJη_cont
            hgη_convex hgη_cont hgη_meas (Finset.univ.erase j)).comp hpair_meas
        have hg_j : Measurable fun p : (Fin (m' + 1) → Ξ) × (Fin (m' + 1) → ℝ) ↦
            gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (p.1 k, p.2 k))
              (Finset.univ.erase j)) (p.1 j) - η * p.2 j :=
          ((measurable_uncurry_on_closed hX_closed hg_cont hg_meas).comp
            (hsol_j.prodMk ((measurable_pi_apply j).comp measurable_fst))).sub
            (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
        exact (measurableSet_singleton (0 : ℝ)).compl.preimage hg_j
      exact h1.inter (h2.inter h3)
    have hGood'_ae : ∀ᵐ p ∂((Measure.pi fun _ : Fin (m' + 1) ↦ Phat).prod
        (Measure.pi fun _ : Fin (m' + 1) ↦ ν)), p ∈ Good' := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem hGood'_meas]
      filter_upwards [huniq (m' + 1) hm] with D hD
      have hIcc_ae : ∀ᵐ R ∂(Measure.pi fun _ : Fin (m' + 1) ↦ ν),
          ∀ j : Fin (m' + 1), R j ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_all_iff]
        intro j
        have h1 : ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by
          rw [ae_iff]
          change ν (Set.Icc (0 : ℝ) 1)ᶜ = 0
          dsimp only [ν]
          rw [Measure.restrict_apply measurableSet_Icc.compl]
          simp
        exact (measurePreserving_eval (fun _ : Fin (m' + 1) ↦ ν) j).quasiMeasurePreserving.ae h1
      have hne_ae : ∀ᵐ R ∂(Measure.pi fun _ : Fin (m' + 1) ↦ ν),
          ∀ j : Fin (m' + 1),
            gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (D k, R k))
              (Finset.univ.erase j)) (D j) - η * R j ≠ 0 := by
        rw [ae_all_iff]
        intro j
        let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) j
        have hmpj : MeasurePreserving ej (Measure.pi fun _ : Fin (m' + 1) ↦ ν)
            (ν.prod (Measure.pi fun _ : Fin m' ↦ ν)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ν) j
        let solSub : (Fin m' → ℝ) → X := fun R_sub ↦
          scenarioSolution Xset Jη gη (fun k : Fin m' ↦ (D (j.succAbove k), R_sub k)) Finset.univ
        have hsolSub_meas : Measurable solSub := by
          have hpair : Measurable fun R_sub : Fin m' → ℝ ↦
              fun k : Fin m' ↦ (D (j.succAbove k), R_sub k) :=
            measurable_pi_iff.mpr fun k ↦ measurable_const.prodMk (measurable_pi_apply k)
          exact (measurable_scenarioSolution_of_convex hX_convex hX_closed hJη_convex hJη_cont
            hgη_convex hgη_cont hgη_meas Finset.univ).comp hpair
        have himg_succ : Finset.univ.image j.succAbove = Finset.univ.erase j := by
          ext k; simp
        have hsol_eq : ∀ p : ℝ × (Fin m' → ℝ),
            scenarioSolution Xset Jη gη (fun k ↦ (D k, ej.symm p k)) (Finset.univ.erase j) =
              solSub p.2 := fun p ↦ by
          have hcomp : (fun k ↦ (D k, ej.symm p k)) ∘ j.succAbove =
              fun k : Fin m' ↦ (D (j.succAbove k), p.2 k) := by
            funext k
            have hk : (ej.symm p) (j.succAbove k) = p.2 k := by
              change ((ej.symm p) ∘ j.succAbove) k = p.2 k
              have hej2 : (ej (ej.symm p)).2 = (ej.symm p) ∘ j.succAbove := rfl
              rw [← hej2, ej.apply_symm_apply]
            dsimp only [Function.comp_apply]
            rw [hk]
          have hs := scenarioSolution_comp_eq Xset Jη gη (fun k ↦ (D k, ej.symm p k)) j.succAbove
            Finset.univ
          rw [hcomp, himg_succ] at hs
          exact hs.symm
        let ZeroSet : Set (ℝ × (Fin m' → ℝ)) :=
          {p | gRestr Xset g (solSub p.2) (D j) - η * p.1 = 0}
        have hZero_meas : MeasurableSet ZeroSet := by
          have hm : Measurable fun p : ℝ × (Fin m' → ℝ) ↦
              gRestr Xset g (solSub p.2) (D j) - η * p.1 :=
            ((measurable_uncurry_on_closed hX_closed hg_cont hg_meas).comp
              ((hsolSub_meas.comp measurable_snd).prodMk measurable_const)).sub
              (measurable_const.mul measurable_fst)
          exact (measurableSet_singleton (0 : ℝ)).preimage hm
        have hZero_null : (ν.prod (Measure.pi fun _ : Fin m' ↦ ν)) ZeroSet = 0 := by
          rw [Measure.prod_apply_symm hZero_meas]
          refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun R_sub ↦ ?_)
          rw [Pi.zero_apply]
          have hsec : (fun r ↦ (r, R_sub)) ⁻¹' ZeroSet =
              {gRestr Xset g (solSub R_sub) (D j) / η} := by
            ext r
            simp only [mem_preimage, mem_ofPred_eq, ZeroSet, mem_singleton_iff]
            constructor
            · intro h
              have hmul : η * r = gRestr Xset g (solSub R_sub) (D j) := by linarith
              exact (eq_div_iff hη.ne').mpr (by linarith)
            · intro h; rw [h, mul_div_cancel₀ _ hη.ne', sub_self]
          change ν ((fun r ↦ (r, R_sub)) ⁻¹' ZeroSet) = 0
          rw [hsec, measure_singleton]
        have hpre_null : (Measure.pi fun _ : Fin (m' + 1) ↦ ν) (ej ⁻¹' ZeroSet) = 0 := by
          rw [hmpj.measure_preimage hZero_meas.nullMeasurableSet, hZero_null]
        have hset_eq : {R : Fin (m' + 1) → ℝ |
            ¬ (gRestr Xset g (scenarioSolution Xset Jη gη (fun k ↦ (D k, R k))
              (Finset.univ.erase j)) (D j) - η * R j ≠ 0)} = ej ⁻¹' ZeroSet := by
          ext R
          simp only [mem_ofPred_eq, not_not, mem_preimage, ZeroSet]
          have hej_symm : ej.symm (ej R) = R := ej.symm_apply_apply R
          have h1 : (ej R).1 = R j := rfl
          have hsolR := hsol_eq (ej R)
          rw [hej_symm] at hsolR
          rw [hsolR, h1]
        rw [ae_iff, hset_eq]
        exact hpre_null
      filter_upwards [hIcc_ae, hne_ae] with R hR_Icc hR_ne
      exact ⟨hD, hR_Icc, hR_ne⟩
    have hGood'_D : ∀ᵐ D' ∂(Measure.pi fun _ : Fin (m' + 1) ↦ Phat'), e D' ∈ Good' :=
      hmp.quasiMeasurePreserving.ae hGood'_ae
    filter_upwards [hGood'_D] with D' ⟨hD_uniq, hR_Icc, hR_ne⟩
    have hD'_eq : ∀ k, ((e D').1 k, (e D').2 k) = D' k := fun k ↦ rfl
    simp only [hD'_eq] at hR_ne
    have hX_ne : Xset.Nonempty := ⟨hD_uniq.choose, hD_uniq.choose_spec.1.1⟩
    have hbddη : ∀ R : ℝ, Bornology.IsBounded {x ∈ Xset | Jη x ≤ R} :=
      bddSublevel_pertCost hX_closed hJ_convex hJ_cont hX_ne hη
    have hfeas_univ : (scenarioFeasibleSet Xset gη D' Finset.univ).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hD_uniq
      refine ⟨x₀, hx₀.1.1, fun k _ ↦ ?_⟩
      dsimp only [gη]
      have h1 : g x₀ (D' k).1 ≤ 0 := hx₀.1.2 k (Finset.mem_univ k)
      have h2 : 0 ≤ η * (D' k).2 := mul_nonneg hη.le (hR_Icc k).1
      linarith
    have hmin_sub : ∀ I : Finset (Fin (m' + 1)),
        ∃ x, IsScenarioUniqueMinimizer Xset Jη gη D' I x := fun I ↦
      exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
        hJη_strict hJη_cont hbddη hgη_convex hgη_cont
        (hfeas_univ.mono (scenarioFeasibleSet_antitone (Finset.subset_univ I)))
    let S : Finset (Fin (m' + 1)) := supportConstraints Xset Jη gη D'
    let xStar : X := scenarioSolution Xset Jη gη D' Finset.univ
    let xS : X := scenarioSolution Xset Jη gη D' S
    have hxStar : IsScenarioUniqueMinimizer Xset Jη gη D' Finset.univ xStar :=
      scenarioSolution_spec (hmin_sub Finset.univ)
    have hxS : IsScenarioUniqueMinimizer Xset Jη gη D' S xS :=
      scenarioSolution_spec (hmin_sub S)
    by_cases heq : xS = xStar
    · change IsScenarioUniqueMinimizer Xset Jη gη D' S xStar
      rwa [← heq]
    · exfalso
      have hJ_lt : Jη xS < Jη xStar :=
        hxS.2 xStar (scenarioFeasibleSet_antitone (Finset.subset_univ S) hxStar.1) (Ne.symm heq)
      have hj_lt : ∀ j : Fin (m' + 1), j ∉ S → gη xStar (D' j) < 0 := fun j hjS ↦ by
        rw [mem_supportConstraints_iff, not_not] at hjS
        have heq_j : scenarioSolution Xset Jη gη D' (Finset.univ.erase j) = xStar :=
          (scenarioSolution_spec (hmin_sub (Finset.univ.erase j))).eq_of_isScenarioUniqueMinimizer
            hjS
        have hne_j := hR_ne j
        rw [heq_j, gRestr_eq_of_mem hxStar.1.1] at hne_j
        exact lt_of_le_of_ne (hxStar.1.2 j (Finset.mem_univ j)) hne_j
      have hδ : ∀ j : Fin (m' + 1), ∃ δ : ℝ, 0 < δ ∧
          ∀ t ∈ Set.Icc (0 : ℝ) δ, gη ((1 - t) • xStar + t • xS) (D' j) ≤ 0 := fun j ↦ by
        by_cases hjS : j ∈ S
        · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
          have hcv := (hgη_convex (D' j)).2 hxStar.1.1 hxS.1.1
            (sub_nonneg.mpr ht.2) ht.1 (by ring)
          have h1 : gη xStar (D' j) ≤ 0 := hxStar.1.2 j (Finset.mem_univ j)
          have h2 : gη xS (D' j) ≤ 0 := hxS.1.2 j hjS
          simp only [smul_eq_mul] at hcv
          nlinarith [ht.1, ht.2]
        · have hlt0 : gη xStar (D' j) < 0 := hj_lt j hjS
          let path : ℝ → X := fun t ↦ (1 - t) • xStar + t • xS
          have hpath_cont : Continuous path :=
            ((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const)
          have hpath_within : Tendsto path (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝[Xset] xStar) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have hlim : Tendsto path (𝓝 0) (𝓝 (path 0)) := hpath_cont.tendsto 0
              have h0 : path 0 = xStar := by simp [path]
              rw [h0] at hlim
              exact hlim.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              exact hX_convex hxStar.1.1 hxS.1.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
          have hcomp : Tendsto (fun t ↦ gη (path t) (D' j)) (𝓝[Set.Icc (0 : ℝ) 1] 0)
              (𝓝 (gη xStar (D' j))) :=
            ((hgη_cont (D' j)) xStar hxStar.1.1).tendsto.comp hpath_within
          have hnhds : Set.Iic (0 : ℝ) ∈ 𝓝 (gη xStar (D' j)) := Iic_mem_nhds hlt0
          obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcomp hnhds)
          refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ_pos), fun t ht ↦ ?_⟩
          have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
          have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
            exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ_pos)
          exact hball ⟨ht_ball, ht1⟩
      choose δ hδ_pos hδ_le using hδ
      let t₀ : ℝ := min (1 / 2)
        ((Finset.univ : Finset (Fin (m' + 1))).inf' Finset.univ_nonempty δ)
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j)
      have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_left _ _
      have ht₀_le1 : t₀ ≤ 1 := ht₀_le_half.trans (by norm_num)
      let x_t : X := (1 - t₀) • xStar + t₀ • xS
      have hx_t_X : x_t ∈ Xset :=
        hX_convex hxStar.1.1 hxS.1.1 (sub_nonneg.mpr ht₀_le1) ht₀_pos.le (by ring)
      have hx_t_feas : x_t ∈ scenarioFeasibleSet Xset gη D' Finset.univ :=
        ⟨hx_t_X, fun j _ ↦ hδ_le j t₀
          ⟨ht₀_pos.le, (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ j))⟩⟩
      have hx_t_ne : x_t ≠ xStar := by
        intro h
        have hdiff : x_t - xStar = t₀ • (xS - xStar) := by
          dsimp only [x_t]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [h, sub_self] at hdiff
        rcases smul_eq_zero.mp hdiff.symm with ht₀_zero | hsub
        · exact ht₀_pos.ne' ht₀_zero
        · exact heq (sub_eq_zero.mp hsub)
      have hJ_xt_le : Jη x_t ≤ (1 - t₀) * Jη xStar + t₀ * Jη xS := by
        have hcv := hJη_convex.2 hxStar.1.1 hxS.1.1 (sub_nonneg.mpr ht₀_le1) ht₀_pos.le (by ring)
        simpa only [smul_eq_mul] using hcv
      have hJ_xt_lt : Jη x_t < Jη xStar := by nlinarith
      exact (hxStar.2 x_t hx_t_feas hx_t_ne).not_gt hJ_xt_lt

end NonDegeneracyElimination

section PerturbationLimit

private lemma tendsto_scenarioSolution_pert_zero {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset)
    {N : ℕ} {D : Fin N → Ξ} {R : Fin N → ℝ} (hR : ∀ j : Fin N, R j ∈ Set.Icc (0 : ℝ) 1)
    {xStar : X} (hxStar : IsScenarioUniqueMinimizer Xset J g D Finset.univ xStar) :
    let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let Jη : ℕ → X → ℝ := fun n x ↦ J x + η n * quadNormSq X x
    let gη : ℕ → X → Ξ × ℝ → ℝ := fun n x p ↦ g x p.1 - η n * p.2
    let x_n : ℕ → X := fun n ↦ scenarioSolution Xset (Jη n) (gη n) (fun k ↦ (D k, R k)) Finset.univ
    Tendsto x_n atTop (𝓝 xStar) := by
  intro η Jη gη x_n
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp only [η]; positivity
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hX_ne : Xset.Nonempty := ⟨xStar, hxStar.1.1⟩
  have hxStar_n : ∀ n : ℕ, xStar ∈ scenarioFeasibleSet Xset (gη n) (fun k ↦ (D k, R k))
      Finset.univ := fun n ↦ ⟨hxStar.1.1, fun k _ ↦ by
    dsimp only [gη]
    have h1 : g xStar (D k) ≤ 0 := hxStar.1.2 k (Finset.mem_univ k)
    have h2 : 0 ≤ η n * R k := mul_nonneg (hη_pos n).le (hR k).1
    linarith⟩
  have hmin_n : ∀ n : ℕ, IsScenarioUniqueMinimizer Xset (Jη n) (gη n) (fun k ↦ (D k, R k))
      Finset.univ (x_n n) := fun n ↦ by
    refine scenarioSolution_spec (exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel
      hX_convex hX_closed (strictConvexOn_pertCost hJ_convex (hη_pos n))
      (hJ_cont.add (continuous_const.mul continuous_quadNormSq).continuousOn)
      (bddSublevel_pertCost hX_closed hJ_convex hJ_cont hX_ne (hη_pos n))
      (fun p : Ξ × ℝ ↦ (hg_convex p.1).sub (concaveOn_const _ hX_convex))
      (fun p : Ξ × ℝ ↦ (hg_cont p.1).sub continuousOn_const) ⟨xStar, hxStar_n n⟩)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, δ ≤ dist (x_n (φ k)) xStar :=
    Filter.extraction_of_frequently_atTop (hnot.mono fun _ h ↦ not_lt.mp h)
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := hfreq
  let t : ℕ → ℝ := fun k ↦ δ / dist (x_n (φ k)) xStar
  have ht_pos : ∀ k, 0 < t k := fun k ↦ div_pos hδ (hδ.trans_le (hφ_dist k))
  have ht_le1 : ∀ k, t k ≤ 1 := fun k ↦ (div_le_one (hδ.trans_le (hφ_dist k))).mpr (hφ_dist k)
  let z : ℕ → X := fun k ↦ (1 - t k) • xStar + t k • x_n (φ k)
  let S : Set X := Xset ∩ Metric.sphere xStar δ
  have hS_compact : IsCompact S := (isCompact_sphere xStar δ).inter_left hX_closed
  have hz_S : ∀ k, z k ∈ S := fun k ↦ by
    refine ⟨hX_convex hxStar.1.1 (hmin_n (φ k)).1.1 (sub_nonneg.mpr (ht_le1 k))
      (ht_pos k).le (by ring), ?_⟩
    rw [Metric.mem_sphere]
    have hdiff : z k - xStar = t k • (x_n (φ k) - xStar) := by
      dsimp only [z]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    dsimp only [t]
    rw [← dist_eq_norm, div_mul_cancel₀ _ (hδ.trans_le (hφ_dist k)).ne']
  obtain ⟨zStar, hzStar_S, ψ, hψ_mono, hψ_lim⟩ := hS_compact.tendsto_subseq hz_S
  have hψ_within : Tendsto (fun k ↦ z (ψ k)) atTop (𝓝[Xset] zStar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hψ_lim, Eventually.of_forall fun k ↦ (hz_S (ψ k)).1⟩
  have hη_sub : Tendsto (fun k ↦ η (φ (ψ k))) atTop (𝓝 0) :=
    hη_lim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hzStar_feas : zStar ∈ scenarioFeasibleSet Xset g D Finset.univ := by
    refine ⟨hzStar_S.1, fun j _ ↦ ?_⟩
    have hcont_g := ((hg_cont (D j)) zStar hzStar_S.1).tendsto.comp hψ_within
    have hbound : ∀ k, g (z (ψ k)) (D j) ≤ η (φ (ψ k)) := fun k ↦ by
      have hcv := (hg_convex (D j)).2 hxStar.1.1 (hmin_n (φ (ψ k))).1.1
        (sub_nonneg.mpr (ht_le1 (ψ k))) (ht_pos (ψ k)).le (by ring)
      have h1 : g xStar (D j) ≤ 0 := hxStar.1.2 j (Finset.mem_univ j)
      have h2 : g (x_n (φ (ψ k))) (D j) ≤ η (φ (ψ k)) := by
        have hf := (hmin_n (φ (ψ k))).1.2 j (Finset.mem_univ j)
        dsimp only [gη] at hf
        have hle : η (φ (ψ k)) * R j ≤ η (φ (ψ k)) * 1 :=
          mul_le_mul_of_nonneg_left (hR j).2 (hη_pos _).le
        linarith
      simp only [smul_eq_mul] at hcv
      calc
        g (z (ψ k)) (D j) ≤ (1 - t (ψ k)) * g xStar (D j) + t (ψ k) * g (x_n (φ (ψ k))) (D j) :=
          hcv
        _ ≤ (1 - t (ψ k)) * 0 + t (ψ k) * η (φ (ψ k)) := by gcongr; exact sub_nonneg.mpr (ht_le1 _)
        _ ≤ 1 * η (φ (ψ k)) := by
          rw [mul_zero, zero_add]
          exact mul_le_mul_of_nonneg_right (ht_le1 _) (hη_pos _).le
        _ = η (φ (ψ k)) := one_mul _
    exact le_of_tendsto_of_tendsto' hcont_g hη_sub hbound
  have hzStar_ne : zStar ≠ xStar := by
    have hs : dist zStar xStar = δ := Metric.mem_sphere.mp hzStar_S.2
    exact fun h ↦ by rw [h, dist_self] at hs; linarith
  have hzStar_cost : J zStar ≤ J xStar := by
    have hcontJ := (hJ_cont zStar hzStar_S.1).tendsto.comp hψ_within
    have hrhs : Tendsto (fun k ↦ J xStar + η (φ (ψ k)) * quadNormSq X xStar) atTop
        (𝓝 (J xStar + 0 * quadNormSq X xStar)) :=
      tendsto_const_nhds.add (hη_sub.mul tendsto_const_nhds)
    rw [zero_mul, add_zero] at hrhs
    refine le_of_tendsto_of_tendsto' hcontJ hrhs fun k ↦ ?_
    have hopt_k : J (x_n (φ (ψ k))) ≤ J xStar + η (φ (ψ k)) * quadNormSq X xStar := by
      have hcost_n := (hmin_n (φ (ψ k))).cost_le (hxStar_n (φ (ψ k)))
      have hq_nonneg : 0 ≤ η (φ (ψ k)) * quadNormSq X (x_n (φ (ψ k))) :=
        mul_nonneg (hη_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      dsimp only [Jη] at hcost_n
      linarith
    have hcv := hJ_convex.2 hxStar.1.1 (hmin_n (φ (ψ k))).1.1
      (sub_nonneg.mpr (ht_le1 (ψ k))) (ht_pos (ψ k)).le (by ring)
    simp only [smul_eq_mul] at hcv
    have hq_xstar_nonneg : 0 ≤ η (φ (ψ k)) * quadNormSq X xStar :=
      mul_nonneg (hη_pos _).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc
      J (z (ψ k)) ≤ (1 - t (ψ k)) * J xStar + t (ψ k) * J (x_n (φ (ψ k))) := hcv
      _ ≤ (1 - t (ψ k)) * J xStar + t (ψ k) * (J xStar + η (φ (ψ k)) * quadNormSq X xStar) := by
          gcongr
      _ = J xStar + t (ψ k) * (η (φ (ψ k)) * quadNormSq X xStar) := by ring
      _ ≤ J xStar + 1 * (η (φ (ψ k)) * quadNormSq X xStar) := by gcongr; exact ht_le1 _
      _ = J xStar + η (φ (ψ k)) * quadNormSq X xStar := by rw [one_mul]
  exact (hxStar.2 zStar hzStar_feas hzStar_ne).not_ge hzStar_cost

end PerturbationLimit

section NonDegeneracyElimination

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace Ξ]

/-- **Convex Campi–Garatti finite-sample tail bound (no non-degeneracy or measurability
callbacks)**: if `Xset` is closed and convex in a finite-dimensional real normed space `X`, `J`
and each `g · δ` are convex and continuous on `Xset`, each `g x` (`x ∈ Xset`) is measurable, and
`Phat^m`-a.e. samples admit unique minimizers for `m ≥ Module.finrank ℝ X`, then for every `N : ℕ`
and `ε ∈ [0, 1]`,
`(Phat^N).real {D | ε < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)}`
is at most `scenarioTailBound N (Module.finrank ℝ X) ε`. -/
theorem prob_violationProb_gt_le_scenarioTailBound_convex {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_convex : ConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ)
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real
        {D : Fin N → Ξ | ε < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)} ≤
      scenarioTailBound N (Module.finrank ℝ X) ε := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  by_cases hdN : Module.finrank ℝ X ≤ N
  · let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
    let Phat' : Measure (Ξ × ℝ) := Phat.prod ν
    have hP'_prob : IsProbabilityMeasure Phat' := Measure.prod.instIsProbabilityMeasure Phat ν
    let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let Jη : ℕ → X → ℝ := fun n x ↦ J x + η n * quadNormSq X x
    let gη : ℕ → X → Ξ × ℝ → ℝ := fun n x p ↦ g x p.1 - η n * p.2
    let gηR : ℕ → X → Ξ × ℝ → ℝ := fun n ↦ gRestr Xset (gη n)
    have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ by dsimp only [η]; positivity
    have hbound_n : ∀ n : ℕ, (Measure.pi fun _ : Fin N ↦ Phat').real
        {D' : Fin N → Ξ × ℝ | ε < violationProb Phat' (gηR n)
          (scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ)} ≤
        scenarioTailBound N (Module.finrank ℝ X) ε := fun n ↦ by
      have hJη_strict : StrictConvexOn ℝ Xset (Jη n) := strictConvexOn_pertCost hJ_convex (hη_pos n)
      have hJη_convex : ConvexOn ℝ Xset (Jη n) := hJη_strict.convexOn
      have hJη_cont : ContinuousOn (Jη n) Xset :=
        hJ_cont.add (continuous_const.mul continuous_quadNormSq).continuousOn
      have hgη_convex : ∀ p : Ξ × ℝ, ConvexOn ℝ Xset (fun x ↦ gη n x p) := fun p ↦
        (hg_convex p.1).sub (concaveOn_const _ hX_convex)
      have hgηR_convex : ∀ p : Ξ × ℝ, ConvexOn ℝ Xset (fun x ↦ gηR n x p) := fun p ↦
        (hgη_convex p).congr fun x hx ↦ (gRestr_eq_of_mem hx p).symm
      have hgη_cont : ∀ p : Ξ × ℝ, ContinuousOn (fun x ↦ gη n x p) Xset := fun p ↦
        (hg_cont p.1).sub continuousOn_const
      have hgηR_cont : ∀ p : Ξ × ℝ, ContinuousOn (fun x ↦ gηR n x p) Xset := fun p ↦
        (hgη_cont p).congr fun x hx ↦ gRestr_eq_of_mem hx p
      have hgη_meas : ∀ x ∈ Xset, Measurable (gη n x) := fun x hx ↦
        ((hg_meas x hx).comp measurable_fst).sub (measurable_const.mul measurable_snd)
      have hgηR_meas : ∀ x ∈ Xset, Measurable (gηR n x) := fun x hx ↦ by
        have hfn : gηR n x = gη n x := funext fun p ↦ gRestr_eq_of_mem hx p
        rw [hfn]
        exact hgη_meas x hx
      have huniq_n : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D' ∂(Measure.pi fun _ : Fin m ↦ Phat'),
          ∃ x, IsScenarioUniqueMinimizer Xset (Jη n) (gηR n) D' Finset.univ x := fun m hm ↦ by
        let e_m := MeasurableEquiv.arrowProdEquivProdArrow Ξ ℝ (Fin m)
        have hmp_m : MeasurePreserving e_m (Measure.pi fun _ : Fin m ↦ Phat')
            ((Measure.pi fun _ : Fin m ↦ Phat).prod (Measure.pi fun _ : Fin m ↦ ν)) :=
          measurePreserving_arrowProdEquivProdArrow Ξ ℝ (Fin m) (fun _ ↦ Phat) (fun _ ↦ ν)
        have h1 : ∀ᵐ p ∂((Measure.pi fun _ : Fin m ↦ Phat).prod (Measure.pi fun _ : Fin m ↦ ν)),
            ∃ x, IsScenarioUniqueMinimizer Xset J g p.1 Finset.univ x :=
          (measurePreserving_fst (μ := Measure.pi fun _ : Fin m ↦ Phat)
            (ν := Measure.pi fun _ : Fin m ↦ ν)).quasiMeasurePreserving.ae (huniq m hm)
        have h2 : ∀ᵐ p ∂((Measure.pi fun _ : Fin m ↦ Phat).prod (Measure.pi fun _ : Fin m ↦ ν)),
            ∀ j : Fin m, p.2 j ∈ Set.Icc (0 : ℝ) 1 := by
          have hR_ae : ∀ᵐ R ∂(Measure.pi fun _ : Fin m ↦ ν), ∀ j : Fin m, R j ∈ Set.Icc 0 1 := by
            rw [ae_all_iff]
            intro j
            have h1D : ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by
              rw [ae_iff]
              change ν (Set.Icc (0 : ℝ) 1)ᶜ = 0
              dsimp only [ν]
              rw [Measure.restrict_apply measurableSet_Icc.compl]
              simp
            exact (measurePreserving_eval (fun _ : Fin m ↦ ν) j).quasiMeasurePreserving.ae h1D
          exact (measurePreserving_snd (μ := Measure.pi fun _ : Fin m ↦ Phat)
            (ν := Measure.pi fun _ : Fin m ↦ ν)).quasiMeasurePreserving.ae hR_ae
        filter_upwards [hmp_m.quasiMeasurePreserving.ae (h1.and h2)] with D' ⟨hD, hR⟩
        obtain ⟨x₀, hx₀⟩ := hD
        have hX_ne : Xset.Nonempty := ⟨x₀, hx₀.1.1⟩
        dsimp only [gηR]
        simp_rw [isScenarioUniqueMinimizer_gRestr]
        refine exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
          hJη_strict hJη_cont (bddSublevel_pertCost hX_closed hJ_convex hJ_cont hX_ne (hη_pos n))
          hgη_convex hgη_cont ⟨x₀, hx₀.1.1, fun k _ ↦ ?_⟩
        dsimp only [gη]
        have hg0 : g x₀ (D' k).1 ≤ 0 := hx₀.1.2 k (Finset.mem_univ k)
        have hr0 : 0 ≤ η n * (D' k).2 := mul_nonneg (hη_pos n).le (hR k).1
        linarith
      have hnd_n : IsScenarioNonDegenerate Xset (Jη n) (gηR n) Phat' (Module.finrank ℝ X) := by
        have hnd := scenario_nonDegenerate_of_pert hX_convex hX_closed hJ_convex hJ_cont hg_convex
          hg_cont hg_meas Phat huniq (hη_pos n)
        rw [isScenarioNonDegenerate_iff] at hnd ⊢
        intro m hm
        filter_upwards [hnd m hm] with D' hD'
        simpa only [Jη, gηR, gη, isScenarioUniqueMinimizer_gRestr, supportConstraints_gRestr,
          scenarioSolution_gRestr] using hD'
      have hm_joint_n : Measurable (Function.uncurry (gηR n)) :=
        measurable_uncurry_on_closed hX_closed hgη_cont hgη_meas
      have hsol_n : ∀ k, k ≤ Module.finrank ℝ X ∨ k = N →
          Measurable fun D' : Fin k → Ξ × ℝ ↦
            scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ := fun k _ ↦
        measurable_scenarioSolution_of_convex hX_convex hX_closed hJη_convex hJη_cont hgηR_convex
          hgηR_cont hgηR_meas Finset.univ
      have hSk_n : ∀ k : Fin (Module.finrank ℝ X + 1),
          MeasurableSet {D' : Fin k.val → Ξ × ℝ |
            (∃ x, IsScenarioUniqueMinimizer Xset (Jη n) (gηR n) D' Finset.univ x) ∧
              supportConstraints Xset (Jη n) (gηR n) D' = Finset.univ} := fun k ↦
        measurableSet_supportConstraints_eq_univ_of_convex hX_convex hX_closed hJη_convex hJη_cont
          hgηR_convex hgηR_cont hgηR_meas k.val
      exact prob_violationProb_gt_le_scenarioTailBound hX_convex hJη_convex hgηR_convex Phat' N
        huniq_n hnd_n hm_joint_n hsol_n hSk_n hε
    let gR : X → Ξ → ℝ := gRestr Xset g
    have hm_joint_g : Measurable (Function.uncurry gR) :=
      measurable_uncurry_on_closed hX_closed hg_cont hg_meas
    have hsol_g : Measurable fun D : Fin N → Ξ ↦ scenarioSolution Xset J gR D Finset.univ :=
      measurable_scenarioSolution_of_convex hX_convex hX_closed hJ_convex hJ_cont
        (fun δ ↦ (hg_convex δ).congr fun x hx ↦ (gRestr_eq_of_mem hx δ).symm)
        (fun δ ↦ (hg_cont δ).congr fun x hx ↦ gRestr_eq_of_mem hx δ)
        (fun x hx ↦ by
          have hfn : gRestr Xset g x = g x := funext fun δ ↦ gRestr_eq_of_mem hx δ
          change Measurable (gRestr Xset g x)
          rw [hfn]
          exact hg_meas x hx)
        Finset.univ
    have hcongr_gR : {D : Fin N → Ξ | ε < violationProb Phat g
          (scenarioSolution Xset J g D Finset.univ)} =ᵐ[Measure.pi fun _ : Fin N ↦ Phat]
        {D : Fin N → Ξ | ε < violationProb Phat gR
          (scenarioSolution Xset J gR D Finset.univ)} := by
      filter_upwards [huniq N hdN] with D hD
      have hsol_mem : scenarioSolution Xset J g D Finset.univ ∈ Xset :=
        (scenarioSolution_spec hD).1.1
      have hev_eq : violationEvent gR (scenarioSolution Xset J gR D Finset.univ) =
          violationEvent g (scenarioSolution Xset J g D Finset.univ) := by
        rw [scenarioSolution_gRestr]
        ext δ
        simp only [mem_violationEvent_iff, gR, gRestr_eq_of_mem hsol_mem]
      rw [violationProb_def, violationProb_def, hev_eq]
    rw [measureReal_congr hcongr_gR]
    let E : Set (Fin N → Ξ) :=
      {D | ε < violationProb Phat gR (scenarioSolution Xset J gR D Finset.univ)}
    have hEm : MeasurableSet E :=
      measurableSet_lt measurable_const
        (measurable_violationProb_scenarioSolution Xset J gR Phat hm_joint_g Finset.univ hsol_g)
    let eN := MeasurableEquiv.arrowProdEquivProdArrow Ξ ℝ (Fin N)
    have hmpN : MeasurePreserving eN (Measure.pi fun _ : Fin N ↦ Phat')
        ((Measure.pi fun _ : Fin N ↦ Phat).prod (Measure.pi fun _ : Fin N ↦ ν)) :=
      measurePreserving_arrowProdEquivProdArrow Ξ ℝ (Fin N) (fun _ ↦ Phat) (fun _ ↦ ν)
    have hmp_fst : MeasurePreserving (fun D' : Fin N → Ξ × ℝ ↦ fun k ↦ (D' k).1)
        (Measure.pi fun _ : Fin N ↦ Phat') (Measure.pi fun _ : Fin N ↦ Phat) :=
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin N ↦ Phat)
        (ν := Measure.pi fun _ : Fin N ↦ ν)).comp hmpN
    let E' : Set (Fin N → Ξ × ℝ) := (fun D' k ↦ (D' k).1) ⁻¹' E
    have hE_eq : (Measure.pi fun _ : Fin N ↦ Phat).real E =
        (Measure.pi fun _ : Fin N ↦ Phat').real E' := by
      rw [Measure.real, Measure.real, hmp_fst.measure_preimage hEm.nullMeasurableSet]
    rw [hE_eq]
    let A : ℕ → Set (Fin N → Ξ × ℝ) := fun n ↦
      {D' | ε < violationProb Phat' (gηR n)
        (scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ)}
    let B : ℕ → Set (Fin N → Ξ × ℝ) := fun m₀ ↦ ⋂ n ∈ Set.Ici m₀, A n
    have hB_mono : Monotone B := fun m₁ m₂ hm ↦ Set.biInter_mono (Set.Ici_subset_Ici.mpr hm)
      fun _ _ ↦ Subset.rfl
    have h_good_D' : ∀ᵐ D' ∂(Measure.pi fun _ : Fin N ↦ Phat'),
        (∃ x, IsScenarioUniqueMinimizer Xset J g (fun k ↦ (D' k).1) Finset.univ x) ∧
          (∀ j : Fin N, (D' j).2 ∈ Set.Icc (0 : ℝ) 1) := by
      have h1 := hmp_fst.quasiMeasurePreserving.ae (huniq N hdN)
      have h2 : ∀ᵐ D' ∂(Measure.pi fun _ : Fin N ↦ Phat'),
          ∀ j : Fin N, (D' j).2 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [ae_all_iff]
        intro j
        have h1D : ∀ᵐ p ∂Phat', p.2 ∈ Set.Icc (0 : ℝ) 1 := by
          have hν1 : ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by
            rw [ae_iff]
            change ν (Set.Icc (0 : ℝ) 1)ᶜ = 0
            dsimp only [ν]
            rw [Measure.restrict_apply measurableSet_Icc.compl]
            simp
          exact (measurePreserving_snd (μ := Phat) (ν := ν)).quasiMeasurePreserving.ae hν1
        exact (measurePreserving_eval (fun _ : Fin N ↦ Phat') j).quasiMeasurePreserving.ae h1D
      exact h1.and h2
    have hsub_ae : ∀ᵐ D' ∂(Measure.pi fun _ : Fin N ↦ Phat'), D' ∈ E' → D' ∈ ⋃ m₀ : ℕ, B m₀ := by
      filter_upwards [h_good_D'] with D' ⟨hD_uniq, hR_Icc⟩ hDE'
      let xStar := scenarioSolution Xset J g (fun k ↦ (D' k).1) Finset.univ
      have hxStar : IsScenarioUniqueMinimizer Xset J g (fun k ↦ (D' k).1) Finset.univ xStar :=
        scenarioSolution_spec hD_uniq
      let x_n : ℕ → X := fun n ↦ scenarioSolution Xset (Jη n) (gη n) D' Finset.univ
      have hx_lim : Tendsto x_n atTop (𝓝 xStar) :=
        tendsto_scenarioSolution_pert_zero hX_convex hX_closed hJ_convex hJ_cont hg_convex hg_cont
          hR_Icc hxStar
      have hx_n_mem : ∀ n : ℕ, x_n n ∈ Xset := fun n ↦ by
        have hx₀ : xStar ∈ scenarioFeasibleSet Xset (gη n) D' Finset.univ :=
          ⟨hxStar.1.1, fun k _ ↦ by
            dsimp only [gη]
            have h1 : g xStar (D' k).1 ≤ 0 := hxStar.1.2 k (Finset.mem_univ k)
            have h2 : 0 ≤ η n * (D' k).2 := mul_nonneg (hη_pos n).le (hR_Icc k).1
            linarith⟩
        have hmin := scenarioSolution_spec
          (exists_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
            (strictConvexOn_pertCost hJ_convex (hη_pos n))
            (hJ_cont.add (continuous_const.mul continuous_quadNormSq).continuousOn)
            (bddSublevel_pertCost hX_closed hJ_convex hJ_cont ⟨xStar, hxStar.1.1⟩ (hη_pos n))
            (fun p : Ξ × ℝ ↦ (hg_convex p.1).sub (concaveOn_const _ hX_convex))
            (fun p : Ξ × ℝ ↦ (hg_cont p.1).sub continuousOn_const) ⟨xStar, hx₀⟩)
        exact hmin.1.1
      have hsub_ev : violationEvent g xStar ×ˢ Set.Icc (0 : ℝ) 1 ⊆
          ⋃ m₀ : ℕ, ⋂ n ∈ Set.Ici m₀,
            violationEvent (gηR n) (scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ) := by
        rintro ⟨δ, r⟩ ⟨hδ, _⟩
        rw [mem_violationEvent_iff] at hδ
        have hwithin : Tendsto x_n atTop (𝓝[Xset] xStar) :=
          tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall hx_n_mem⟩
        have hcont_g : Tendsto (fun n ↦ g (x_n n) δ) atTop (𝓝 (g xStar δ)) :=
          ((hg_cont δ) xStar hxStar.1.1).tendsto.comp hwithin
        have hη_lim : Tendsto η atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim_gη : Tendsto (fun n ↦ g (x_n n) δ - η n * r) atTop (𝓝 (g xStar δ - 0 * r)) :=
          hcont_g.sub (hη_lim.mul tendsto_const_nhds)
        rw [zero_mul, sub_zero] at hlim_gη
        obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hlim_gη.eventually (Ioi_mem_nhds hδ))
        refine mem_iUnion.mpr ⟨m₀, mem_iInter₂.mpr fun n hn ↦ ?_⟩
        have hx_eq : scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ = x_n n :=
          scenarioSolution_gRestr Xset (Jη n) (gη n) D' Finset.univ
        dsimp only [gηR]
        rw [mem_violationEvent_iff, hx_eq, gRestr_eq_of_mem (hx_n_mem n)]
        exact hm₀ n hn
      let U_m : ℕ → Set (Ξ × ℝ) := fun m₀ ↦
        ⋂ n ∈ Set.Ici m₀,
          violationEvent (gηR n) (scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ)
      have hU_mono : Monotone U_m := fun m₁ m₂ hm ↦ Set.biInter_mono (Set.Ici_subset_Ici.mpr hm)
        fun _ _ ↦ Subset.rfl
      have hε_lt : ENNReal.ofReal ε < Phat' (violationEvent g xStar ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hev_gR : violationEvent g xStar = violationEvent gR xStar := by
          ext δ; simp only [mem_violationEvent_iff, gR, gRestr_eq_of_mem hxStar.1.1]
        have hm_ev : MeasurableSet (violationEvent g xStar) := by
          rw [hev_gR]
          exact measurableSet_violationEvent gR xStar
            (hm_joint_g.comp (measurable_const.prodMk measurable_id))
        rw [Measure.prod_prod, show ν (Set.Icc (0 : ℝ) 1) = 1 from by simp [ν, Real.volume_Icc],
          mul_one]
        rw [ENNReal.ofReal_lt_iff_lt_toReal hε.1 (measure_ne_top Phat _)]
        have hDE : (fun k ↦ (D' k).1) ∈ E := hDE'
        dsimp only [E, gR] at hDE
        rw [mem_ofPred_eq, scenarioSolution_gRestr Xset J g (fun k ↦ (D' k).1) Finset.univ] at hDE
        change ε < violationProb Phat (gRestr Xset g) xStar at hDE
        rw [violationProb_def, Measure.real, ← hev_gR] at hDE
        exact hDE
      have hlt_sup : ENNReal.ofReal ε < ⨆ m₀ : ℕ, Phat' (U_m m₀) :=
        hε_lt.trans_le ((measure_mono hsub_ev).trans_eq hU_mono.measure_iUnion)
      obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.mp hlt_sup
      refine mem_iUnion.mpr ⟨m₀, mem_iInter₂.mpr fun n hn ↦ ?_⟩
      change ε < violationProb Phat' (gηR n)
        (scenarioSolution Xset (Jη n) (gηR n) D' Finset.univ)
      rw [violationProb_def, Measure.real,
        ← ENNReal.ofReal_lt_iff_lt_toReal hε.1 (measure_ne_top Phat' _)]
      exact hm₀.trans_le (measure_mono (Set.biInter_subset_of_mem hn))
    have hE'_le : (Measure.pi fun _ : Fin N ↦ Phat') E' ≤
        ENNReal.ofReal (scenarioTailBound N (Module.finrank ℝ X) ε) := by
      calc
        (Measure.pi fun _ : Fin N ↦ Phat') E' ≤
            (Measure.pi fun _ : Fin N ↦ Phat') (⋃ m₀ : ℕ, B m₀) := measure_mono_ae hsub_ae
        _ = ⨆ m₀ : ℕ, (Measure.pi fun _ : Fin N ↦ Phat') (B m₀) := hB_mono.measure_iUnion
        _ ≤ ENNReal.ofReal (scenarioTailBound N (Module.finrank ℝ X) ε) := by
            refine iSup_le fun m₀ ↦ ?_
            have hle_Am : (Measure.pi fun _ : Fin N ↦ Phat') (B m₀) ≤
                (Measure.pi fun _ : Fin N ↦ Phat') (A m₀) :=
              measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr le_rfl))
            refine hle_Am.trans ?_
            have hreal_eq : ENNReal.ofReal ((Measure.pi fun _ : Fin N ↦ Phat').real (A m₀)) =
                (Measure.pi fun _ : Fin N ↦ Phat') (A m₀) := ofReal_measureReal
            rw [← hreal_eq]
            exact ENNReal.ofReal_le_ofReal (hbound_n m₀)
    have htail_nonneg : 0 ≤ scenarioTailBound N (Module.finrank ℝ X) ε :=
      scenarioTailBound_nonneg hε.1 hε.2
    rw [Measure.real, ← ENNReal.toReal_ofReal htail_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hE'_le
  · push Not at hdN
    rw [scenarioTailBound_eq_one_of_lt hdN]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

end NonDegeneracyElimination

section RestrLemmas

private lemma convexOn_gRestr {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Xset : Set X} {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ)) (δ : Ξ) :
    ConvexOn ℝ Xset (fun x ↦ gRestr Xset g x δ) :=
  (hg_convex δ).congr fun _ hx ↦ (gRestr_eq_of_mem hx δ).symm

private lemma continuousOn_gRestr {X Ξ : Type*} [TopologicalSpace X]
    {Xset : Set X} {g : X → Ξ → ℝ}
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (δ : Ξ) :
    ContinuousOn (fun x ↦ gRestr Xset g x δ) Xset :=
  (hg_cont δ).congr fun _ hx ↦ gRestr_eq_of_mem hx δ

private lemma measurable_gRestr {X Ξ : Type*} [MeasurableSpace Ξ]
    {Xset : Set X} {g : X → Ξ → ℝ}
    (hg_meas : ∀ x ∈ Xset, Measurable (g x)) {x : X} (hx : x ∈ Xset) :
    Measurable (gRestr Xset g x) := by
  have hfn : gRestr Xset g x = g x := funext fun δ ↦ gRestr_eq_of_mem hx δ
  rw [hfn]
  exact hg_meas x hx

private lemma ae_unique_gRestr {X Ξ : Type*} [MeasurableSpace Ξ]
    {Xset : Set X} {J : X → ℝ} {g : X → Ξ → ℝ} {Phat : Measure Ξ}
    {m : ℕ}
    (huniq : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J (gRestr Xset g) D Finset.univ x := by
  filter_upwards [huniq] with D hD
  simpa only [isScenarioUniqueMinimizer_gRestr] using hD

end RestrLemmas

section NonDegeneracyElimination

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace Ξ]


/-- **Convex leave-one-out expected violation bound (no measurability callbacks)**: under
convexity, continuity on closed `Xset`, `g x` measurability for `x ∈ Xset`, and a.e. unique
minimizers at `N` and `N + 1`, `expectedViolationProb` is at most
`Module.finrank ℝ X / (N + 1)`. -/
theorem expectedViolationProb_scenario_le_div_convex {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ)
    (huniq_N : ∀ᵐ D ∂(Measure.pi fun _ : Fin N ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (huniq_N1 : ∀ᵐ D ∂(Measure.pi fun _ : Fin (N + 1) ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x) :
    ∫ D, violationProb Phat g (scenarioSolution Xset J g D Finset.univ)
        ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      (Module.finrank ℝ X : ℝ) / ((N : ℝ) + 1) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let gR : X → Ξ → ℝ := gRestr Xset g
  have hm_joint : Measurable (Function.uncurry gR) :=
    measurable_uncurry_on_closed hX_closed hg_cont hg_meas
  have hsol_N : Measurable fun D : Fin N → Ξ ↦ scenarioSolution Xset J gR D Finset.univ :=
    measurable_scenarioSolution_of_convex hX_convex hX_closed hJ_convex hJ_cont
      (convexOn_gRestr hg_convex) (continuousOn_gRestr hg_cont)
      (fun _ hx ↦ measurable_gRestr hg_meas hx) Finset.univ
  have hcongr : (fun D : Fin N → Ξ ↦
      violationProb Phat g (scenarioSolution Xset J g D Finset.univ))
        =ᵐ[Measure.pi fun _ : Fin N ↦ Phat]
      (fun D : Fin N → Ξ ↦
        violationProb Phat gR (scenarioSolution Xset J gR D Finset.univ)) := by
    filter_upwards [huniq_N] with D hD
    have hsol_mem : scenarioSolution Xset J g D Finset.univ ∈ Xset :=
      (scenarioSolution_spec hD).1.1
    dsimp only [gR]
    rw [scenarioSolution_gRestr, violationProb_def, violationProb_def]
    congr 1
    ext δ
    simp only [mem_violationEvent_iff, gRestr_eq_of_mem hsol_mem]
  rw [integral_congr_ae hcongr]
  exact expectedViolationProb_scenario_le_div hX_convex hJ_convex (convexOn_gRestr hg_convex) Phat
    N (ae_unique_gRestr huniq_N) (ae_unique_gRestr huniq_N1) hm_joint hsol_N

/-- **Convex two-level distributionally robust scenario RVD guarantee (no non-degeneracy or
measurability callbacks)**: for every `P ∈ rvdAmbiguityBall Phat M` (`1 ≤ M`), `N : ℕ`, and
`ε ∈ [0, 1]`, `(Phat^N).real {D | ε < violationProb P g (scenarioSolution Xset J g D Finset.univ)}`
is bounded by `scenarioTailBound N (Module.finrank ℝ X) (ε / M)`. -/
theorem prob_violationProb_gt_le_scenarioTailBound_rvd_convex {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_convex : ConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    {P : Measure Ξ} (hP : P ∈ rvdAmbiguityBall Phat M) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real
        {D : Fin N → Ξ | ε < violationProb P g (scenarioSolution Xset J g D Finset.univ)} ≤
      scenarioTailBound N (Module.finrank ℝ X) (ε / M) := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  by_cases hdN : Module.finrank ℝ X ≤ N
  · let gR : X → Ξ → ℝ := gRestr Xset g
    have hm_joint : Measurable (Function.uncurry gR) :=
      measurable_uncurry_on_closed hX_closed hg_cont hg_meas
    have hcongr : {D : Fin N → Ξ | ε < violationProb P g
          (scenarioSolution Xset J g D Finset.univ)} =ᵐ[Measure.pi fun _ : Fin N ↦ Phat]
        {D : Fin N → Ξ | ε < violationProb P gR
          (scenarioSolution Xset J gR D Finset.univ)} := by
      filter_upwards [huniq N hdN] with D hD
      have hsol_mem : scenarioSolution Xset J g D Finset.univ ∈ Xset :=
        (scenarioSolution_spec hD).1.1
      have hev_eq : violationEvent gR (scenarioSolution Xset J gR D Finset.univ) =
          violationEvent g (scenarioSolution Xset J g D Finset.univ) := by
        dsimp only [gR]
        rw [scenarioSolution_gRestr]
        ext δ
        change (0 < gRestr Xset g _ δ) ↔ (0 < g _ δ)
        rw [gRestr_eq_of_mem hsol_mem]
      rw [violationProb_def, violationProb_def, hev_eq]
    rw [measureReal_congr hcongr]
    refine prob_violationProb_gt_le_of_isPerturbedRiskLevel (isPerturbedRiskLevel_rvd Phat hM)
      (fun D ↦ scenarioSolution Xset J gR D Finset.univ) ?_
      (fun D ↦ measurableSet_violationEvent_scenarioSolution Xset J gR hm_joint D Finset.univ)
      hP hε
    intro ε' hε'
    exact prob_violationProb_gt_le_scenarioTailBound_convex hX_convex hX_closed hJ_convex hJ_cont
      (convexOn_gRestr hg_convex) (continuousOn_gRestr hg_cont)
      (fun _ hx ↦ measurable_gRestr hg_meas hx) Phat N (fun m hm ↦ ae_unique_gRestr (huniq m hm))
      hε'
  · push Not at hdN
    rw [scenarioTailBound_eq_one_of_lt hdN]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

/-- **Convex one-level distributionally robust scenario expected-violation bound (no
non-degeneracy, measurability callbacks, or `finrank ≤ N` side-condition)**: for every `N : ℕ`,
`1 ≤ M`, and `P ∈ rvdAmbiguityBall Phat M`,
`∫ D, violationProb P g (scenarioSolution Xset J g D Finset.univ) ∂(Phat^N)` is bounded by the
closed-form Beta-weighted binomial expected violation upper bound. -/
theorem expectedViolationProb_scenario_le_rvd_convex {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    {P : Measure Ξ} (hP : P ∈ rvdAmbiguityBall Phat M) :
    ∫ D, violationProb P g (scenarioSolution Xset J g D Finset.univ)
        ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      (∑ i ∈ Finset.Icc (Module.finrank ℝ X) N,
        binomPMF N i M⁻¹ * ((Module.finrank ℝ X : ℝ) / ((i : ℝ) + 1))) +
        scenarioTailBound N (Module.finrank ℝ X) M⁻¹ := by
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have _ : IsProbabilityMeasure P := (mem_rvdAmbiguityBall_iff.mp hP).1
  by_cases hdN : Module.finrank ℝ X ≤ N
  · let gR : X → Ξ → ℝ := gRestr Xset g
    have hm_joint : Measurable (Function.uncurry gR) :=
      measurable_uncurry_on_closed hX_closed hg_cont hg_meas
    have hsol_N : Measurable fun D : Fin N → Ξ ↦ scenarioSolution Xset J gR D Finset.univ :=
      measurable_scenarioSolution_of_convex hX_convex hX_closed hJ_convex hJ_cont
        (convexOn_gRestr hg_convex) (continuousOn_gRestr hg_cont)
        (fun _ hx ↦ measurable_gRestr hg_meas hx) Finset.univ
    have hcongr : (fun D : Fin N → Ξ ↦
        violationProb P g (scenarioSolution Xset J g D Finset.univ))
          =ᵐ[Measure.pi fun _ : Fin N ↦ Phat]
        (fun D : Fin N → Ξ ↦
          violationProb P gR (scenarioSolution Xset J gR D Finset.univ)) := by
      filter_upwards [huniq N hdN] with D hD
      have hsol_mem : scenarioSolution Xset J g D Finset.univ ∈ Xset :=
        (scenarioSolution_spec hD).1.1
      dsimp only [gR]
      rw [scenarioSolution_gRestr, violationProb_def, violationProb_def]
      congr 1
      ext δ
      simp only [mem_violationEvent_iff, gRestr_eq_of_mem hsol_mem]
    have hcont : Continuous fun ε : ℝ ↦ scenarioTailBound N (Module.finrank ℝ X) (ε / M) :=
      (continuous_scenarioTailBound N (Module.finrank ℝ X)).comp (continuous_id.div_const M)
    have hint := expectedViolationProb_le_integral (isPerturbedRiskLevel_rvd Phat hM)
      (fun D : Fin N → Ξ ↦ scenarioSolution Xset J gR D Finset.univ)
      (fun ε hε ↦ prob_violationProb_gt_le_scenarioTailBound_convex hX_convex hX_closed hJ_convex
        hJ_cont (convexOn_gRestr hg_convex) (continuousOn_gRestr hg_cont)
        (fun _ hx ↦ measurable_gRestr hg_meas hx) Phat N (fun m hm ↦ ae_unique_gRestr (huniq m hm))
        hε)
      (fun D ↦ measurableSet_violationEvent_scenarioSolution Xset J gR hm_joint D Finset.univ)
      hP
      (measurable_violationProb_scenarioSolution Xset J gR P hm_joint Finset.univ hsol_N)
      (hcont.intervalIntegrable 0 1)
    have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
    rw [integral_congr_ae hcongr]
    exact hint.trans_eq (integral_scenarioTailBound_div hdN hM0)
  · push Not at hdN
    have hIcc_empty : Finset.Icc (Module.finrank ℝ X) N = ∅ := by
      ext i
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hi
      omega
    rw [hIcc_empty, Finset.sum_empty, zero_add, scenarioTailBound_eq_one_of_lt hdN]
    let μN : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ Phat
    by_cases hint : Integrable
        (fun D ↦ violationProb P g (scenarioSolution Xset J g D Finset.univ)) μN
    · calc
        ∫ D, violationProb P g (scenarioSolution Xset J g D Finset.univ) ∂μN ≤
            ∫ _, (1 : ℝ) ∂μN :=
          integral_mono hint (integrable_const 1) fun D ↦ violationProb_le_one P g _
        _ = 1 := by simp [μN]
    · rw [integral_undef hint]
      exact zero_le_one

/-- **Strictly convex coercive two-level RVD scenario bound**: specialization of
`prob_violationProb_gt_le_scenarioTailBound_rvd_convex` when `J` is strictly convex with bounded
sublevel sets and there exists an a.e.-feasible point `x₀ ∈ Xset`. -/
theorem prob_violationProb_gt_le_scenarioTailBound_rvd_of_strictConvexOn {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_strict : StrictConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset)
    (hbdd : ∀ R : ℝ, Bornology.IsBounded {x ∈ Xset | J x ≤ R}) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (hx₀ : ∃ x₀ ∈ Xset, ∀ᵐ δ ∂Phat, g x₀ δ ≤ 0)
    (N : ℕ) {M : ℝ} (hM : 1 ≤ M) {P : Measure Ξ} (hP : P ∈ rvdAmbiguityBall Phat M)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real
        {D : Fin N → Ξ | ε < violationProb P g (scenarioSolution Xset J g D Finset.univ)} ≤
      scenarioTailBound N (Module.finrank ℝ X) (ε / M) :=
  prob_violationProb_gt_le_scenarioTailBound_rvd_convex hX_convex hX_closed hJ_strict.convexOn
    hJ_cont hg_convex hg_cont hg_meas Phat N hM
    (fun m _ ↦ ae_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
      hJ_strict hJ_cont hbdd hg_convex hg_cont Phat hx₀ m)
    hP hε

/-- **Strictly convex coercive one-level RVD expected-violation bound**: specialization of
`expectedViolationProb_scenario_le_rvd_convex` when `J` is strictly convex with bounded sublevel
sets and there exists an a.e.-feasible point `x₀ ∈ Xset`. -/
theorem expectedViolationProb_scenario_le_rvd_of_strictConvexOn {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_strict : StrictConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset)
    (hbdd : ∀ R : ℝ, Bornology.IsBounded {x ∈ Xset | J x ≤ R}) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (hx₀ : ∃ x₀ ∈ Xset, ∀ᵐ δ ∂Phat, g x₀ δ ≤ 0)
    (N : ℕ) {M : ℝ} (hM : 1 ≤ M) {P : Measure Ξ} (hP : P ∈ rvdAmbiguityBall Phat M) :
    ∫ D, violationProb P g (scenarioSolution Xset J g D Finset.univ)
        ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      (∑ i ∈ Finset.Icc (Module.finrank ℝ X) N,
        binomPMF N i M⁻¹ * ((Module.finrank ℝ X : ℝ) / ((i : ℝ) + 1))) +
        scenarioTailBound N (Module.finrank ℝ X) M⁻¹ :=
  expectedViolationProb_scenario_le_rvd_convex hX_convex hX_closed hJ_strict.convexOn hJ_cont
    hg_convex hg_cont hg_meas Phat N hM
    (fun m _ ↦ ae_isScenarioUniqueMinimizer_of_strictConvexOn_of_bddSublevel hX_convex hX_closed
      hJ_strict hJ_cont hbdd hg_convex hg_cont Phat hx₀ m)
    hP

end NonDegeneracyElimination

end ChanceConstrained
