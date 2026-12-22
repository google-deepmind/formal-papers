module

public import PaperLib.Dynamics.Birkhoff.Center
public import PaperLib.Dynamics.Circle.HomeomorphLift
public import PaperLib.Topology.Homeomorph.Conjugacy

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Poincaré Semiconjugacy, Irrational Rotations, and Circle Homeomorphism Dichotomy

Minimality and topological transitivity of irrational rigid rotations on the additive unit circle
$\mathbb{S} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`), Poincaré's explicit $\limsup$ semiconjugacy
lift for monotone degree-one circle maps (`CircleDeg1Lift.poincareSemiconjLift`), perfectness and
nowhere-dense dichotomy of $\omega$-limit sets under continuous degree-one semiconjugacies to
irrational rotations, and Poincaré's topological conjugacy dichotomy and Baire nonwandering
corollary for periodic-point-free orientation-preserving circle homeomorphisms.

## Main declarations
- `Dynamics.circleRotation_eq_coe_addLeft`,
  `Dynamics.discreteOmegaLimit_circleRotation_eq_univ`,
  `Dynamics.isTopologicallyTransitive_circleRotation`,
  `Dynamics.isTopologicallyTransitive_circleRotation_sqrt_two`,
  `Dynamics.not_isTopologicallyTransitive_id_unitAddCircle`: homeomorphic left-translation bridge,
  universal $\omega$-limit sets, and topological transitivity of irrational rigid rotations, with
  concrete positive and negative witnesses.
- `CircleDeg1Lift.poincareSemiconjLift`, `CircleDeg1Lift.poincareSemiconjLift_apply_map`,
  `CircleDeg1Lift.toCircle_poincareSemiconjLift_toCircle`,
  `CircleDeg1Lift.denseRange_of_semiconj_irrational_add`,
  `CircleDeg1Lift.continuous_of_semiconj_irrational_add`,
  `CircleDeg1Lift.continuous_poincareSemiconjLift_of_periodicPts_eq_empty`,
  `CircleDeg1Lift.isTopologicalSemiconj_poincareSemiconjLift_of_periodicPts_eq_empty`,
  `CircleDeg1Lift.isTopologicalFactor_circleRotation_of_periodicPts_eq_empty`,
  `CircleDeg1Lift.image_discreteOmegaLimit_poincareSemiconjLift`: Poincaré's bounded $\limsup$
  semiconjugacy lift, continuity under irrational translation semiconjugacy, descended circle factor
  map, and $\omega$-limit surjectivity.
- `CircleDeg1Lift.mem_discreteOmegaLimit_iff_forall_pos_lt`,
  `CircleDeg1Lift.discreteOmegaLimit_eq_of_semiconj_irrational`,
  `CircleDeg1Lift.perfect_discreteOmegaLimit_of_semiconj_irrational`,
  `CircleDeg1Lift.discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty`,
  `CircleDeg1Lift.discreteOmegaLimit_toCircle_eq_univ_or_isNowhereDense`: interval-growth
  characterization, basepoint independence, perfectness, and nowhere-dense dichotomy for
  $\omega$-limit sets.
- `CircleDeg1Lift.strictMono_of_discreteOmegaLimit_eq_univ`,
  `CircleDeg1Lift.injective_toCircle_of_discreteOmegaLimit_eq_univ`,
  `CircleDeg1Lift.isTopologicallyConjugate_of_discreteOmegaLimit_eq_univ`,
  `CircleDeg1Lift.isTopologicallyTransitive_iff_discreteOmegaLimit_eq_univ`,
  `Dynamics.IsOrientationPreservingCircleHomeo.isTopologicallyConjugate_of_omegaLimit_eq_univ`,
  `Dynamics.IsOrientationPreservingCircleHomeo.isTopologicallyTransitive_iff_omegaLimit_eq_univ`,
  `Dynamics.IsOrientationPreservingCircleHomeo.not_isTopologicallyTransitive_iff_isNowhereDense`,
  `Dynamics.isTopologicallyConjugate_addLeft_of_nonwanderingSet_eq_univ`,
  `Dynamics.HasDegPosOneLift.isTopologicallyConjugate_addLeft_of_nonwanderingSet_eq_univ`:
  Poincaré's conjugacy dichotomy and nonwandering-set conjugacy theorem for periodic-point-free
  orientation-preserving circle homeomorphisms.

## References

* S. Bautista, W. Jung, C. A. Morales, *Characterizing expansivity through $C^*$-algebras*,
  arXiv:2510.17255 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology

section IrrationalRigidRotations

namespace Dynamics

/-- Rigid rotation `circleRotation θ` on `UnitAddCircle` coincides with the left-translation
homeomorphism `Homeomorph.addLeft (θ : UnitAddCircle)`. -/
theorem circleRotation_eq_coe_addLeft (θ : ℝ) :
    circleRotation θ = ⇑(Homeomorph.addLeft (θ : UnitAddCircle)) := by
  ext z; induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_coe, Homeomorph.coe_addLeft, AddCircle.coe_add]

private lemma exists_nat_pos_norm_nsmul_lt (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ‖d • (α : UnitAddCircle)‖ < ε := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : UnitAddCircle ↦ Metric.ball z (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hε)⟩)
  have hcov : ∀ m : ℕ, ∃ z ∈ s, m • (α : UnitAddCircle) ∈ Metric.ball z (ε / 2) := fun m ↦ by
    obtain ⟨z, hzs, hzb⟩ := mem_iUnion₂.mp (hs (mem_univ (m • (α : UnitAddCircle))))
    exact ⟨z, hzs, hzb⟩
  choose center hcenter_mem hcenter_ball using hcov
  obtain ⟨m₁, -, m₂, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := s) (s := Finset.range (s.card + 1)) (f := center)
    (by rw [Finset.card_range]; exact Nat.lt_succ_self s.card) (fun m _ ↦ hcenter_mem m)
  have hdist : dist (m₁ • (α : UnitAddCircle)) (m₂ • (α : UnitAddCircle)) < ε := by
    calc dist (m₁ • (α : UnitAddCircle)) (m₂ • (α : UnitAddCircle))
        ≤ dist (m₁ • (α : UnitAddCircle)) (center m₁) +
            dist (m₂ • (α : UnitAddCircle)) (center m₁) := dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp (hcenter_ball m₁))
          (Metric.mem_ball.mp (heq ▸ hcenter_ball m₂))
      _ = ε := add_halves ε
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨m₂ - m₁, Nat.sub_pos_of_lt hlt, ?_⟩
    have hadd : ((m₂ - m₁) + m₁) • (α : UnitAddCircle) = m₂ • (α : UnitAddCircle) := by
      rw [Nat.sub_add_cancel hlt.le]
    rw [add_nsmul] at hadd
    rwa [eq_sub_of_add_eq hadd, ← dist_eq_norm, dist_comm]
  · refine ⟨m₁ - m₂, Nat.sub_pos_of_lt hgt, ?_⟩
    have hadd : ((m₁ - m₂) + m₂) • (α : UnitAddCircle) = m₁ • (α : UnitAddCircle) := by
      rw [Nat.sub_add_cancel hgt.le]
    rw [add_nsmul] at hadd
    rwa [eq_sub_of_add_eq hadd, ← dist_eq_norm]

private lemma circleRotation_iterate_apply (α : ℝ) (n : ℕ) (z : UnitAddCircle) :
    (circleRotation α)^[n] z = n • (α : UnitAddCircle) + z := by
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotation_iterate_coe, AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- For an irrational angle $\alpha \in \mathbb{R}$, every point $z \in \mathbb{S}$ has full
discrete $\omega$-limit set $\omega(z, R_\alpha) = \mathbb{S}$ under `circleRotation α`. -/
theorem discreteOmegaLimit_circleRotation_eq_univ {α : ℝ} (hα : Irrational α)
    (z : UnitAddCircle) : discreteOmegaLimit (circleRotation α) z = Set.univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  rw [mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  rw [Filter.frequently_atTop]; intro M
  have hdense := UnitAddCircle.denseRange_zsmul_coe_iff.mpr hα
  obtain ⟨_, ⟨⟨k, rfl⟩, hk⟩⟩ := Metric.mem_closure_iff.mp
    (hdense.closure_eq ▸ mem_univ (y - z)) (ε / 2) (half_pos hε)
  let Q : ℕ := M + k.natAbs + 1
  obtain ⟨d, hd_pos, hd_norm⟩ := exists_nat_pos_norm_nsmul_lt α
    (div_pos (half_pos hε) (by dsimp [Q]; positivity : (0 : ℝ) < Q))
  have hQd_ge :
      M ≤ ((Q : ℤ) * (d : ℤ) + k).toNat ∧
        (((Q : ℤ) * (d : ℤ) + k).toNat : ℤ) = (Q : ℤ) * (d : ℤ) + k := by
    have hk_le : -((k.natAbs : ℕ) : ℤ) ≤ k := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
    have hQmul : (Q : ℤ) * 1 ≤ (Q : ℤ) * (d : ℤ) :=
      Int.mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hd_pos) (Nat.cast_nonneg Q)
    have hQ_eq : (Q : ℤ) = (M : ℤ) + (k.natAbs : ℤ) + 1 := by dsimp [Q]
    have hgeM : (M : ℤ) ≤ (Q : ℤ) * (d : ℤ) + k := by omega
    exact ⟨by omega, Int.toNat_of_nonneg (by omega)⟩
  let n : ℕ := ((Q : ℤ) * (d : ℤ) + k).toNat
  refine ⟨n, hQd_ge.1, hball ?_⟩
  rw [Metric.mem_ball, circleRotation_iterate_apply]
  have hn_smul : n • (α : UnitAddCircle) =
      (Q • (d • (α : UnitAddCircle))) + k • (α : UnitAddCircle) := by
    rw [← natCast_zsmul, hQd_ge.2, add_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
  have hQ_norm : ‖Q • (d • (α : UnitAddCircle))‖ < ε / 2 :=
    norm_nsmul_le.trans_lt ((lt_div_iff₀' (by dsimp [Q]; positivity : (0 : ℝ) < Q)).mp hd_norm)
  calc dist (n • (α : UnitAddCircle) + z) y
      = ‖Q • (d • (α : UnitAddCircle)) + (k • (α : UnitAddCircle) - (y - z))‖ := by
        rw [dist_eq_norm, hn_smul]; congr 1; abel
    _ ≤ ‖Q • (d • (α : UnitAddCircle))‖ + ‖k • (α : UnitAddCircle) - (y - z)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hQ_norm (by rwa [← dist_eq_norm, dist_comm])
    _ = ε := add_halves ε

/-- Every point $z \in \mathbb{S}$ has dense forward orbit under an irrational rotation
`circleRotation α`. -/
theorem isTransitivePoint_circleRotation {α : ℝ} (hα : Irrational α) (z : UnitAddCircle) :
    IsTransitivePoint (circleRotation α) z := by
  rw [isTransitivePoint_iff, dense_iff_closure_eq]
  refine eq_univ_of_univ_subset ?_
  rw [← discreteOmegaLimit_circleRotation_eq_univ hα z, discreteOmegaLimit_eq_iInter_closure]
  exact (iInter_subset _ 0).trans (closure_mono (image_subset_range _ _))

/-- Every irrational rotation `circleRotation α` on `UnitAddCircle` is point-transitive. -/
theorem isPointTransitive_circleRotation {α : ℝ} (hα : Irrational α) :
    IsPointTransitive (circleRotation α) :=
  ⟨0, isTransitivePoint_circleRotation hα 0⟩

/-- Every irrational rotation `circleRotation α` on `UnitAddCircle` is topologically transitive. -/
theorem isTopologicallyTransitive_circleRotation {α : ℝ} (hα : Irrational α) :
    IsTopologicallyTransitive (circleRotation α) := by
  rw [isTopologicallyTransitive_iff]
  intro U V _ ⟨z, hzU⟩ hV hVne
  have hdense := isTransitivePoint_circleRotation hα z
  rw [isTransitivePoint_iff] at hdense
  obtain ⟨_, ⟨hVmem, n, rfl⟩⟩ := hdense.inter_open_nonempty V hV hVne
  exact ⟨n, (circleRotation α)^[n] z, ⟨z, hzU, rfl⟩, hVmem⟩

/-- Positive witness: `circleRotation √2` is topologically transitive on `UnitAddCircle`. -/
theorem isTopologicallyTransitive_circleRotation_sqrt_two :
    IsTopologicallyTransitive (circleRotation √2) :=
  isTopologicallyTransitive_circleRotation irrational_sqrt_two

/-- Negative witness: the identity map on `UnitAddCircle` is not topologically transitive. -/
theorem not_isTopologicallyTransitive_id_unitAddCircle :
    ¬ IsTopologicallyTransitive (id : UnitAddCircle → UnitAddCircle) := by
  intro htrans; rw [isTopologicallyTransitive_iff] at htrans
  obtain ⟨n, w, ⟨u, huU, hwu⟩, hwV⟩ := htrans
    (Metric.ball (0 : UnitAddCircle) (1 / 4))
    (Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 4))
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by norm_num)⟩
    Metric.isOpen_ball ⟨((1 / 2 : ℝ) : UnitAddCircle), Metric.mem_ball_self (by norm_num)⟩
  rw [iterate_id, id_eq] at hwu; subst hwu
  have hd0_half : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [← AddCircle.coe_zero (1 : ℝ),
      UnitAddCircle.dist_coe_eq_min ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩]
    norm_num
  linarith [Metric.mem_ball.mp huU, Metric.mem_ball.mp hwV,
    dist_triangle_left (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) u]

end Dynamics

end IrrationalRigidRotations

section PoincareSemiconjugacyLift

namespace CircleDeg1Lift

/-- Uniform lower bound $\lfloor x \rfloor - 1 \le G^{[n]}(x) - n \tau(G)$ for every
`G : CircleDeg1Lift`, $x \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem le_iterate_sub_mul_translationNumber (G : CircleDeg1Lift) (x : ℝ) (n : ℕ) :
    (⌊x⌋ : ℝ) - 1 ≤ G^[n] x - (n : ℝ) * G.translationNumber := by
  have h0 : |(G ^ n) 0 - (n : ℝ) * G.translationNumber| ≤ 1 := by
    simpa only [Real.dist_eq] using G.dist_pow_map_zero_mul_translationNumber_le n
  have hlow0 : -1 ≤ G^[n] 0 - (n : ℝ) * G.translationNumber := by
    rw [← G.coe_pow]; exact (abs_le.mp h0).1
  linarith [show G^[n] 0 + ⌊x⌋ ≤ G^[n] x by
    simpa only [G.coe_pow] using (G ^ n).le_map_of_map_zero x]

/-- Uniform upper bound $G^{[n]}(x) - n \tau(G) \le \lceil x \rceil + 1$ for every
`G : CircleDeg1Lift`, $x \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem iterate_sub_mul_translationNumber_le (G : CircleDeg1Lift) (x : ℝ) (n : ℕ) :
    G^[n] x - (n : ℝ) * G.translationNumber ≤ (⌈x⌉ : ℝ) + 1 := by
  have h0 : |(G ^ n) 0 - (n : ℝ) * G.translationNumber| ≤ 1 := by
    simpa only [Real.dist_eq] using G.dist_pow_map_zero_mul_translationNumber_le n
  have hhigh0 : G^[n] 0 - (n : ℝ) * G.translationNumber ≤ 1 := by
    rw [← G.coe_pow]; exact (abs_le.mp h0).2
  linarith [show G^[n] x ≤ G^[n] 0 + ⌈x⌉ by
    simpa only [G.coe_pow] using (G ^ n).map_le_of_map_zero x]

/-- For every `G : CircleDeg1Lift` and $x \in \mathbb{R}$, the sequence
$n \mapsto G^{[n]}(x) - n \tau(G)$ is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_iterate_sub_mul_translationNumber (G : CircleDeg1Lift) (x : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ G^[n] x - (n : ℝ) * G.translationNumber) :=
  isBoundedUnder_of ⟨(⌈x⌉ : ℝ) + 1, G.iterate_sub_mul_translationNumber_le x⟩

/-- For every `G : CircleDeg1Lift` and $x \in \mathbb{R}$, the sequence
$n \mapsto G^{[n]}(x) - n \tau(G)$ is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_iterate_sub_mul_translationNumber (G : CircleDeg1Lift) (x : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ G^[n] x - (n : ℝ) * G.translationNumber) :=
  isBoundedUnder_of ⟨(⌊x⌋ : ℝ) - 1, G.le_iterate_sub_mul_translationNumber x⟩

/-- Poincaré's explicit semiconjugacy lift $H_G(x) = \limsup_{n \to \infty}(G^{[n]}(x) - n\tau(G))$
associated with any monotone degree-one lift `G : CircleDeg1Lift`. -/
noncomputable def poincareSemiconjLift (G : CircleDeg1Lift) : CircleDeg1Lift where
  toFun x := limsup (fun n : ℕ ↦ G^[n] x - (n : ℝ) * G.translationNumber) atTop
  monotone' x y hxy :=
    limsup_le_limsup
      (Eventually.of_forall fun n ↦ sub_le_sub_right (G.monotone.iterate n hxy) _)
      (G.isBoundedUnder_ge_iterate_sub_mul_translationNumber x).isCobounded_le
      (G.isBoundedUnder_le_iterate_sub_mul_translationNumber y)
  map_add_one' x := by
    have hstep : ∀ n : ℕ,
        G^[n] (x + 1) - (n : ℝ) * G.translationNumber =
          (G^[n] x - (n : ℝ) * G.translationNumber) + 1 := fun n ↦ by
      rw [← G.coe_pow, (G ^ n).map_add_one, G.coe_pow]; ring
    simp_rw [hstep]
    exact limsup_add_const atTop (fun n : ℕ ↦ G^[n] x - (n : ℝ) * G.translationNumber) 1
      (G.isBoundedUnder_le_iterate_sub_mul_translationNumber x)
      (G.isBoundedUnder_ge_iterate_sub_mul_translationNumber x).isCobounded_le

/-- Definitional unfolding of `CircleDeg1Lift.poincareSemiconjLift`. -/
lemma poincareSemiconjLift_def (G : CircleDeg1Lift) :
    ⇑G.poincareSemiconjLift =
      fun x : ℝ ↦ limsup (fun n : ℕ ↦ G^[n] x - (n : ℝ) * G.translationNumber) atTop := rfl

/-- Pointwise evaluation of `CircleDeg1Lift.poincareSemiconjLift`. -/
@[simp, grind =] lemma poincareSemiconjLift_apply (G : CircleDeg1Lift) (x : ℝ) :
    G.poincareSemiconjLift x =
      limsup (fun n : ℕ ↦ G^[n] x - (n : ℝ) * G.translationNumber) atTop := rfl

/-- Real semiconjugacy identity $H_G(G(x)) = \tau(G) + H_G(x)$ for every `G : CircleDeg1Lift` and
$x \in \mathbb{R}$. -/
theorem poincareSemiconjLift_apply_map (G : CircleDeg1Lift) (x : ℝ) :
    G.poincareSemiconjLift (G x) = G.translationNumber + G.poincareSemiconjLift x := by
  let u : ℕ → ℝ := fun n ↦ G^[n] x - (n : ℝ) * G.translationNumber
  have hshift : ∀ n : ℕ, G^[n] (G x) - (n : ℝ) * G.translationNumber =
      G.translationNumber + u (n + 1) := fun n ↦ by
    dsimp [u]; rw [← iterate_succ_apply G n x, Nat.cast_add, Nat.cast_one]; ring
  rw [poincareSemiconjLift_apply, poincareSemiconjLift_apply]; simp_rw [hshift]
  have hb_above : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ u (n + 1)) :=
    isBoundedUnder_of ⟨(⌈x⌉ : ℝ) + 1, fun n ↦ G.iterate_sub_mul_translationNumber_le x (n + 1)⟩
  have hb_below : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ u (n + 1)) :=
    isBoundedUnder_of ⟨(⌊x⌋ : ℝ) - 1, fun n ↦ G.le_iterate_sub_mul_translationNumber x (n + 1)⟩
  rw [limsup_const_add atTop (fun n : ℕ ↦ u (n + 1)) G.translationNumber
    hb_above hb_below.isCobounded_le, limsup_nat_add u 1]

/-- `G.poincareSemiconjLift` semiconjugates `G` on $\mathbb{R}$ to translation by
`G.translationNumber`. -/
theorem semiconj_poincareSemiconjLift_translate (G : CircleDeg1Lift) :
    Semiconj G.poincareSemiconjLift G
      (translate (Multiplicative.ofAdd G.translationNumber)) :=
  fun x ↦ G.poincareSemiconjLift_apply_map x

/-- Descended circle semiconjugacy equation
$\overline{H_G}(\bar{G}(z)) = R_{\tau(G)}(\overline{H_G}(z))$ on `UnitAddCircle`. -/
theorem toCircle_poincareSemiconjLift_toCircle (G : CircleDeg1Lift) (z : UnitAddCircle) :
    G.poincareSemiconjLift.toCircle (G.toCircle z) =
      Dynamics.circleRotation G.translationNumber (G.poincareSemiconjLift.toCircle z) := by
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [toCircle_coe, toCircle_coe, toCircle_coe, Dynamics.circleRotation_coe,
    G.poincareSemiconjLift_apply_map]

/-- `G.poincareSemiconjLift.toCircle` intertwines `G.toCircle` with
`Dynamics.circleRotation G.translationNumber`. -/
theorem semiconj_toCircle_poincareSemiconjLift (G : CircleDeg1Lift) :
    Semiconj G.poincareSemiconjLift.toCircle G.toCircle
      (Dynamics.circleRotation G.translationNumber) :=
  G.toCircle_poincareSemiconjLift_toCircle

/-- Whenever a monotone degree-one lift `H : CircleDeg1Lift` satisfies $H(F(x)) = \alpha + H(x)$
for all $x \in \mathbb{R}$ with $\alpha$ irrational, `H` has dense range in $\mathbb{R}$. -/
theorem denseRange_of_semiconj_irrational_add {H : CircleDeg1Lift} {F : ℝ → ℝ} {α : ℝ}
    (hsem : ∀ x : ℝ, H (F x) = α + H x) (hα : Irrational α) : DenseRange ⇑H := by
  have hiter : ∀ n : ℕ, H (F^[n] 0) = (n : ℝ) * α + H 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', hsem, ih, Nat.cast_add, Nat.cast_one]; ring
  rw [denseRange_iff_closure_range]
  refine eq_univ_of_forall fun y ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have htrans := Dynamics.isTransitivePoint_circleRotation hα ((H 0 : ℝ) : UnitAddCircle)
  rw [Dynamics.isTransitivePoint_iff] at htrans
  obtain ⟨_, ⟨hball, n, rfl⟩⟩ := htrans.inter_open_nonempty
    (Metric.ball (y : UnitAddCircle) ε) Metric.isOpen_ball ⟨_, Metric.mem_ball_self hε⟩
  dsimp only at hball
  rw [Metric.mem_ball, Dynamics.circleRotation_iterate_coe, UnitAddCircle.dist_coe_lt_iff] at hball
  obtain ⟨k, hk⟩ := hball
  refine ⟨H (F^[n] 0 + k), ⟨F^[n] 0 + k, rfl⟩, ?_⟩
  rw [H.map_add_int, hiter n, Real.dist_eq, abs_sub_comm]; exact hk

/-- Whenever a monotone degree-one lift `H : CircleDeg1Lift` semiconjugates a map $F : \mathbb{R}
\to \mathbb{R}$ to an irrational translation $x \mapsto \alpha + x$, `H` is continuous on
$\mathbb{R}$. -/
theorem continuous_of_semiconj_irrational_add {H : CircleDeg1Lift} {F : ℝ → ℝ} {α : ℝ}
    (hsem : ∀ x : ℝ, H (F x) = α + H x) (hα : Irrational α) : Continuous ⇑H :=
  H.monotone.continuous_of_denseRange (H.denseRange_of_semiconj_irrational_add hsem hα)

/-- If `G : CircleDeg1Lift` has irrational translation number, then `G.poincareSemiconjLift` is
continuous on $\mathbb{R}$. -/
theorem continuous_poincareSemiconjLift_of_irrational {G : CircleDeg1Lift}
    (hτ : Irrational G.translationNumber) : Continuous ⇑G.poincareSemiconjLift :=
  continuous_of_semiconj_irrational_add G.poincareSemiconjLift_apply_map hτ

/-- If `G : CircleDeg1Lift` is continuous and `G.toCircle` has no periodic points, then
`G.poincareSemiconjLift` is continuous on $\mathbb{R}$. -/
theorem continuous_poincareSemiconjLift_of_periodicPts_eq_empty {G : CircleDeg1Lift}
    (hG : Continuous ⇑G) (hper : periodicPts G.toCircle = ∅) :
    Continuous ⇑G.poincareSemiconjLift :=
  continuous_poincareSemiconjLift_of_irrational
    (G.irrational_translationNumber_of_periodicPts_eq_empty hG hper)

/-- If `G : CircleDeg1Lift` has irrational translation number, then
`G.poincareSemiconjLift.toCircle` is a topological semiconjugacy from `G.toCircle` onto
`Dynamics.circleRotation G.translationNumber`. -/
theorem isTopologicalSemiconj_poincareSemiconjLift_of_irrational {G : CircleDeg1Lift}
    (hτ : Irrational G.translationNumber) :
    Dynamics.IsTopologicalSemiconj G.poincareSemiconjLift.toCircle G.toCircle
      (Dynamics.circleRotation G.translationNumber) := by
  have hcont := continuous_poincareSemiconjLift_of_irrational hτ
  exact ⟨G.poincareSemiconjLift.continuous_toCircle hcont,
    G.poincareSemiconjLift.surjective_toCircle_of_continuous hcont,
    G.semiconj_toCircle_poincareSemiconjLift⟩

/-- If `G : CircleDeg1Lift` is continuous and `G.toCircle` has no periodic points, then
`G.poincareSemiconjLift.toCircle` is a topological semiconjugacy (factor map) from `G.toCircle` onto
`Dynamics.circleRotation G.translationNumber`. -/
theorem isTopologicalSemiconj_poincareSemiconjLift_of_periodicPts_eq_empty {G : CircleDeg1Lift}
    (hG : Continuous ⇑G) (hper : periodicPts G.toCircle = ∅) :
    Dynamics.IsTopologicalSemiconj G.poincareSemiconjLift.toCircle G.toCircle
      (Dynamics.circleRotation G.translationNumber) :=
  isTopologicalSemiconj_poincareSemiconjLift_of_irrational
    (G.irrational_translationNumber_of_periodicPts_eq_empty hG hper)

/-- If `G : CircleDeg1Lift` is continuous and `G.toCircle` has no periodic points, then
`Dynamics.circleRotation G.translationNumber` is a topological factor of `G.toCircle`. -/
theorem isTopologicalFactor_circleRotation_of_periodicPts_eq_empty {G : CircleDeg1Lift}
    (hG : Continuous ⇑G) (hper : periodicPts G.toCircle = ∅) :
    Dynamics.IsTopologicalFactor (Dynamics.circleRotation G.translationNumber) G.toCircle :=
  ⟨G.poincareSemiconjLift.toCircle,
    isTopologicalSemiconj_poincareSemiconjLift_of_periodicPts_eq_empty hG hper⟩

/-- If `G : CircleDeg1Lift` is continuous and `G.toCircle` has no periodic points, then for every
$x \in \mathbb{S}$, `G.poincareSemiconjLift.toCircle` maps $\omega(x, \bar{G})$ onto all of
`UnitAddCircle`. -/
theorem image_discreteOmegaLimit_poincareSemiconjLift {G : CircleDeg1Lift}
    (hG : Continuous ⇑G) (hper : periodicPts G.toCircle = ∅) (x : UnitAddCircle) :
    G.poincareSemiconjLift.toCircle '' Dynamics.discreteOmegaLimit G.toCircle x = Set.univ := by
  have hτ := G.irrational_translationNumber_of_periodicPts_eq_empty hG hper
  rw [(isTopologicalSemiconj_poincareSemiconjLift_of_irrational hτ).image_discreteOmegaLimit_eq x,
    Dynamics.discreteOmegaLimit_circleRotation_eq_univ hτ]

/-- When `G : CircleDeg1Lift` is continuous, `G.toCircle` has no periodic points, and
`G.poincareSemiconjLift.toCircle` is injective, `G.toCircle` is topologically conjugate to
`Dynamics.circleRotation G.translationNumber`. -/
theorem isTopologicallyConjugate_toCircle_of_injective_poincareSemiconjLift {G : CircleDeg1Lift}
    (hG : Continuous ⇑G) (hper : periodicPts G.toCircle = ∅)
    (hinj : Injective G.poincareSemiconjLift.toCircle) :
    Dynamics.IsTopologicallyConjugate G.toCircle
      (Dynamics.circleRotation G.translationNumber) :=
  (isTopologicalSemiconj_poincareSemiconjLift_of_periodicPts_eq_empty
    hG hper).isTopologicallyConjugate_of_injective hinj

end CircleDeg1Lift

end PoincareSemiconjugacyLift

section OmegaLimitAndPoincareDichotomy

namespace CircleDeg1Lift

private lemma not_periodic_circleRotation_of_irrational {α : ℝ} (hα : Irrational α)
    {n₁ n₂ : ℕ} (hlt : n₁ < n₂) (w : UnitAddCircle) :
    (Dynamics.circleRotation α)^[n₁] w ≠ (Dynamics.circleRotation α)^[n₂] w := by
  intro heq; induction w using QuotientAddGroup.induction_on with | H u =>
  rw [Dynamics.circleRotation_iterate_coe, Dynamics.circleRotation_iterate_coe] at heq
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp heq
  have hdiff : ((n₂ : ℝ) - (n₁ : ℝ)) * α = (-k : ℤ) := by push_cast; linarith
  have hne : ((n₂ - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
  rw [(Nat.cast_sub hlt.le).symm] at hdiff
  have hrat : α = ((-k : ℤ) : ℝ) / (((n₂ - n₁ : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast]; exact (eq_div_iff hne).mpr (by linarith)
  exact (irrational_iff_ne_rational α).mp hα (-k) (n₂ - n₁ : ℕ) (by omega) hrat

private lemma toCircle_eq_on_ball_of_apply_sub_eq_apply_add {H : CircleDeg1Lift} {t ε : ℝ}
    (hε : 0 < ε) (heq : H (t - ε) = H (t + ε)) {z : UnitAddCircle}
    (hz : z ∈ Metric.ball (t : UnitAddCircle) ε) :
    H.toCircle z = (H t : UnitAddCircle) := by
  induction z using QuotientAddGroup.induction_on with | H s =>
  rw [Metric.mem_ball, UnitAddCircle.dist_coe_lt_iff] at hz
  obtain ⟨j, hj⟩ := hz
  have hHsj : H (s + j) = H t := by
    have h1 : H (t - ε) ≤ H (s + j) := H.monotone (by linarith [(abs_lt.mp hj).1])
    have h2 : H (s + j) ≤ H (t + ε) := H.monotone (by linarith [(abs_lt.mp hj).2])
    linarith [H.monotone (by linarith : t - ε ≤ t), H.monotone (by linarith : t ≤ t + ε)]
  rw [H.toCircle_coe]; rw [H.map_add_int] at hHsj
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H s) (H t)).mpr ⟨-j, by push_cast; linarith⟩

private lemma exists_mem_omegaLimit_between {H : CircleDeg1Lift} {S : Set UnitAddCircle}
    (himg : H.toCircle '' S = Set.univ) {a b : ℝ} (hlt : H a < H b) :
    ∃ s ∈ Ioo a b, (s : UnitAddCircle) ∈ S := by
  let m : ℝ := (H a + H b) / 2
  obtain ⟨w, hw_mem, hwm⟩ := himg.symm.subset (mem_univ (m : UnitAddCircle))
  induction w using QuotientAddGroup.induction_on with | H u =>
  rw [H.toCircle_coe] at hwm
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H u) m).mp hwm
  let s : ℝ := u - k
  have hs_coe : (s : UnitAddCircle) = (u : UnitAddCircle) := by dsimp [s]; simp
  have hHs : H s = m := by dsimp [s]; rw [H.map_sub_int]; linarith
  have hsa : a < s := by by_contra! hle; have := H.monotone hle; dsimp [m] at hHs; linarith
  have hsb : s < b := by by_contra! hge; have := H.monotone hge; dsimp [m] at hHs; linarith
  exact ⟨s, ⟨hsa, hsb⟩, hs_coe.symm ▸ hw_mem⟩

/-- **Interval-growth characterization of $\omega$-limit points.** Whenever a continuous monotone
degree-one lift `H : CircleDeg1Lift` semiconjugates $f : \mathbb{S} \to \mathbb{S}$ via `H.toCircle`
to an irrational rotation `Dynamics.circleRotation α`, a point $e(t) \in \mathbb{S}$ belongs to
$\omega(x, f)$ iff $H(t - \varepsilon) < H(t + \varepsilon)$ for every $\varepsilon > 0$. -/
theorem mem_discreteOmegaLimit_iff_forall_pos_lt {H : CircleDeg1Lift} (hH : Continuous ⇑H)
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    (x : UnitAddCircle) (t : ℝ) :
    (t : UnitAddCircle) ∈ Dynamics.discreteOmegaLimit f x ↔
      ∀ ε > 0, H (t - ε) < H (t + ε) := by
  have htop : Dynamics.IsTopologicalSemiconj H.toCircle f (Dynamics.circleRotation α) :=
    ⟨H.continuous_toCircle hH, H.surjective_toCircle_of_continuous hH, hsem⟩
  constructor
  · intro ht ε hε
    refine lt_of_le_of_ne (H.monotone (by linarith)) fun heq ↦ ?_
    rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently] at ht
    have hfreq := ht (Metric.ball (t : UnitAddCircle) ε) (Metric.ball_mem_nhds _ hε)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨n₁, -, hn₁⟩ := hfreq 0
    obtain ⟨n₂, hn₂_ge, hn₂⟩ := hfreq (n₁ + 1)
    have h1 := toCircle_eq_on_ball_of_apply_sub_eq_apply_add hε heq hn₁
    have h2 := toCircle_eq_on_ball_of_apply_sub_eq_apply_add hε heq hn₂
    rw [(hsem.iterate_right n₁).eq x] at h1; rw [(hsem.iterate_right n₂).eq x] at h2
    exact not_periodic_circleRotation_of_irrational hα (Nat.lt_of_succ_le hn₂_ge) (H.toCircle x)
      (h1.trans h2.symm)
  · intro hlt
    have himg : H.toCircle '' Dynamics.discreteOmegaLimit f x = Set.univ := by
      rw [htop.image_discreteOmegaLimit_eq x, Dynamics.discreteOmegaLimit_circleRotation_eq_univ hα]
    suffices hcl : (t : UnitAddCircle) ∈ closure (Dynamics.discreteOmegaLimit f x) by
      rwa [(Dynamics.isClosed_discreteOmegaLimit f x).closure_eq] at hcl
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    obtain ⟨s, ⟨hs_gt, hs_lt⟩, hs_mem⟩ := exists_mem_omegaLimit_between himg (hlt δ hδ_pos)
    refine ⟨(s : UnitAddCircle), hs_mem, ?_⟩
    have hdist : dist (t : UnitAddCircle) (s : UnitAddCircle) ≤ |t - s| := by
      simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub t s 0
    calc dist (t : UnitAddCircle) (s : UnitAddCircle)
        < δ := hdist.trans_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε

/-- **Basepoint independence of $\omega$-limit sets.** Whenever a continuous `H : CircleDeg1Lift`
semiconjugates $f : \mathbb{S} \to \mathbb{S}$ via `H.toCircle` to an irrational rotation,
$\omega(x, f) = \omega(y, f)$ for all $x, y \in \mathbb{S}$. -/
theorem discreteOmegaLimit_eq_of_semiconj_irrational {H : CircleDeg1Lift} (hH : Continuous ⇑H)
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    (x y : UnitAddCircle) :
    Dynamics.discreteOmegaLimit f x = Dynamics.discreteOmegaLimit f y := by
  ext z; induction z using QuotientAddGroup.induction_on with | H t =>
  rw [H.mem_discreteOmegaLimit_iff_forall_pos_lt hH hsem hα x t,
    H.mem_discreteOmegaLimit_iff_forall_pos_lt hH hsem hα y t]

/-- **Perfectness of $\omega$-limit sets.** Whenever a continuous `H : CircleDeg1Lift`
semiconjugates $f : \mathbb{S} \to \mathbb{S}$ via `H.toCircle` to an irrational rotation,
$\omega(x, f)$ is a perfect subset of `UnitAddCircle`. -/
theorem perfect_discreteOmegaLimit_of_semiconj_irrational {H : CircleDeg1Lift} (hH : Continuous ⇑H)
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    (x : UnitAddCircle) :
    Perfect (Dynamics.discreteOmegaLimit f x) := by
  have htop : Dynamics.IsTopologicalSemiconj H.toCircle f (Dynamics.circleRotation α) :=
    ⟨H.continuous_toCircle hH, H.surjective_toCircle_of_continuous hH, hsem⟩
  have himg : H.toCircle '' Dynamics.discreteOmegaLimit f x = Set.univ := by
    rw [htop.image_discreteOmegaLimit_eq x, Dynamics.discreteOmegaLimit_circleRotation_eq_univ hα]
  refine ⟨Dynamics.isClosed_discreteOmegaLimit f x, preperfect_iff_nhds.mpr fun z hz U hU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  induction z using QuotientAddGroup.induction_on with | H t =>
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hlt := (H.mem_discreteOmegaLimit_iff_forall_pos_lt hH hsem hα x t).mp hz δ hδ_pos
  have hsplit : H (t - δ) < H t ∨ H t < H (t + δ) := by by_contra! hnot; linarith
  rcases hsplit with hleft | hright
  · obtain ⟨s, ⟨hs_gt, hs_lt⟩, hs_mem⟩ := exists_mem_omegaLimit_between himg hleft
    have hdist_lt : dist (s : UnitAddCircle) (t : UnitAddCircle) < ε := by
      calc dist (s : UnitAddCircle) (t : UnitAddCircle)
          ≤ |s - t| := by simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub s t 0
        _ < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
        _ ≤ ε / 2 := min_le_left _ _
        _ < ε := half_lt_self hε
    have hne : (s : UnitAddCircle) ≠ (t : UnitAddCircle) := fun heq ↦
      hs_lt.ne (UnitAddCircle.injOn_coe_of_abs_sub_lt_one (S := Icc (t - δ) t)
        (fun a ha b hb ↦ abs_lt.mpr ⟨by linarith [ha.1, hb.2, min_le_right (ε / 2) (1 / 4)],
          by linarith [ha.2, hb.1, min_le_right (ε / 2) (1 / 4)]⟩)
        ⟨hs_gt.le, hs_lt.le⟩ ⟨by linarith, le_rfl⟩ heq)
    exact ⟨(s : UnitAddCircle), ⟨hball (Metric.mem_ball.mpr hdist_lt), hs_mem⟩, hne⟩
  · obtain ⟨s, ⟨hs_gt, hs_lt⟩, hs_mem⟩ := exists_mem_omegaLimit_between himg hright
    have hdist_lt : dist (s : UnitAddCircle) (t : UnitAddCircle) < ε := by
      calc dist (s : UnitAddCircle) (t : UnitAddCircle)
          ≤ |s - t| := by simpa using UnitAddCircle.dist_coe_le_abs_add_int_sub s t 0
        _ < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
        _ ≤ ε / 2 := min_le_left _ _
        _ < ε := half_lt_self hε
    have hne : (s : UnitAddCircle) ≠ (t : UnitAddCircle) := fun heq ↦
      hs_gt.ne' (UnitAddCircle.injOn_coe_of_abs_sub_lt_one (S := Icc t (t + δ))
        (fun a ha b hb ↦ abs_lt.mpr ⟨by linarith [ha.1, hb.2, min_le_right (ε / 2) (1 / 4)],
          by linarith [ha.2, hb.1, min_le_right (ε / 2) (1 / 4)]⟩)
        ⟨hs_gt.le, hs_lt.le⟩ ⟨le_rfl, by linarith⟩ heq)
    exact ⟨(s : UnitAddCircle), ⟨hball (Metric.mem_ball.mpr hdist_lt), hs_mem⟩, hne⟩

/-- For a continuous `F : CircleDeg1Lift` without periodic points on `UnitAddCircle`,
$\omega(x, \bar{F}) = \omega(y, \bar{F})$ for all $x, y \in \mathbb{S}$. -/
theorem discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty {F : CircleDeg1Lift}
    (hF : Continuous ⇑F) (hper : periodicPts F.toCircle = ∅) (x y : UnitAddCircle) :
    Dynamics.discreteOmegaLimit F.toCircle x = Dynamics.discreteOmegaLimit F.toCircle y :=
  F.poincareSemiconjLift.discreteOmegaLimit_eq_of_semiconj_irrational
    (F.continuous_poincareSemiconjLift_of_periodicPts_eq_empty hF hper)
    F.semiconj_toCircle_poincareSemiconjLift
    (F.irrational_translationNumber_of_periodicPts_eq_empty hF hper) x y

/-- For a bijective `F : CircleDeg1Lift` without periodic points on `UnitAddCircle`, the common
$\omega$-limit set $\omega(x, \bar{F})$ is either `Set.univ` or nowhere dense. -/
theorem discreteOmegaLimit_toCircle_eq_univ_or_isNowhereDense {F : CircleDeg1Lift}
    (hbij : Bijective ⇑F) (hper : periodicPts F.toCircle = ∅) (x : UnitAddCircle) :
    Dynamics.discreteOmegaLimit F.toCircle x = Set.univ ∨
      IsNowhereDense (Dynamics.discreteOmegaLimit F.toCircle x) := by
  have hF : Continuous ⇑F := F.continuous_iff_surjective.mpr hbij.2
  rw [or_iff_not_imp_left]; intro hne
  rw [IsNowhereDense, (Dynamics.isClosed_discreteOmegaLimit F.toCircle x).closure_eq,
    eq_empty_iff_forall_notMem]
  intro w hw_int
  obtain ⟨z₀, hz₀⟩ : (Dynamics.discreteOmegaLimit F.toCircle x)ᶜ.Nonempty := nonempty_compl.mpr hne
  have hz₀_eq := discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty hF hper z₀ x
  have hw_lim : w ∈ Dynamics.discreteOmegaLimit F.toCircle z₀ := hz₀_eq ▸ interior_subset hw_int
  rw [Dynamics.mem_discreteOmegaLimit_iff_mapClusterPt, mapClusterPt_iff_frequently] at hw_lim
  have hfreq := hw_lim (Dynamics.discreteOmegaLimit F.toCircle x)
    (mem_interior_iff_mem_nhds.mp hw_int)
  rw [Filter.frequently_atTop] at hfreq
  obtain ⟨n, -, hn⟩ := hfreq 0
  let φ := F.toHomeomorphOfBijective hbij
  have hconj_symm : φ.symm.IsTopologicalConjugacy F.toCircle F.toCircle :=
    Homeomorph.IsTopologicalConjugacy.symm (h := φ) (fun _ ↦ rfl)
  have hback : ∀ m : ℕ, ∀ u : UnitAddCircle,
      F.toCircle^[m] u ∈ Dynamics.discreteOmegaLimit F.toCircle x →
        u ∈ Dynamics.discreteOmegaLimit F.toCircle x := by
    intro m
    induction m with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      rw [iterate_succ_apply] at hu
      have hfu : F.toCircle u ∈ Dynamics.discreteOmegaLimit F.toCircle x := ih (F.toCircle u) hu
      have hfu' : F.toCircle u ∈ Dynamics.discreteOmegaLimit F.toCircle u := by
        rwa [discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty hF hper u x]
      have hu_mem : u ∈ Dynamics.discreteOmegaLimit F.toCircle (φ.symm u) := by
        rw [← hconj_symm.image_discreteOmegaLimit u]
        exact ⟨F.toCircle u, hfu', φ.symm_apply_apply u⟩
      rwa [discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty hF hper (φ.symm u) x] at hu_mem
  exact hz₀ (hback n z₀ hn)

/-- If `H : CircleDeg1Lift` is continuous, semiconjugates $f : \mathbb{S} \to \mathbb{S}$ via
`H.toCircle` to an irrational rotation, and $\omega(x, f) = \mathbb{S}$, then `H` is strictly
monotone on $\mathbb{R}$. -/
theorem strictMono_of_discreteOmegaLimit_eq_univ {H : CircleDeg1Lift} (hH : Continuous ⇑H)
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    {x : UnitAddCircle} (huniv : Dynamics.discreteOmegaLimit f x = Set.univ) :
    StrictMono ⇑H := fun a b hab ↦ by
  let t : ℝ := (a + b) / 2
  let ε : ℝ := (b - a) / 2
  have ht : (t : UnitAddCircle) ∈ Dynamics.discreteOmegaLimit f x := huniv ▸ mem_univ _
  have hlt := (H.mem_discreteOmegaLimit_iff_forall_pos_lt hH hsem hα x t).mp ht ε
    (by dsimp [ε]; linarith)
  rwa [show t - ε = a by dsimp [t, ε]; ring, show t + ε = b by dsimp [t, ε]; ring] at hlt

/-- Under the same hypotheses, when $\omega(x, f) = \mathbb{S}$, the induced circle map
`H.toCircle` is injective on `UnitAddCircle`. -/
theorem injective_toCircle_of_discreteOmegaLimit_eq_univ {H : CircleDeg1Lift} (hH : Continuous ⇑H)
    {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    {x : UnitAddCircle} (huniv : Dynamics.discreteOmegaLimit f x = Set.univ) :
    Injective H.toCircle :=
  H.injective_toCircle_of_injective
    (H.strictMono_of_discreteOmegaLimit_eq_univ hH hsem hα huniv).injective

/-- When `H : CircleDeg1Lift` is continuous, semiconjugates $f$ via `H.toCircle` to an irrational
rotation, and $\omega(x, f) = \mathbb{S}$, `H.toHomeomorphOfBijective` is a topological conjugacy
from $f$ to `Dynamics.circleRotation α`. -/
theorem isTopologicalConjugacy_of_discreteOmegaLimit_eq_univ {H : CircleDeg1Lift}
    (hH : Continuous ⇑H) {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    {x : UnitAddCircle} (huniv : Dynamics.discreteOmegaLimit f x = Set.univ) :
    (H.toHomeomorphOfBijective
      ⟨(H.strictMono_of_discreteOmegaLimit_eq_univ hH hsem hα huniv).injective,
        H.continuous_iff_surjective.mp hH⟩).IsTopologicalConjugacy
      f (Dynamics.circleRotation α) :=
  hsem

/-- When `H : CircleDeg1Lift` is continuous, semiconjugates $f$ via `H.toCircle` to an irrational
rotation, and $\omega(x, f) = \mathbb{S}$, $f$ is topologically conjugate to
`Dynamics.circleRotation α`. -/
theorem isTopologicallyConjugate_of_discreteOmegaLimit_eq_univ {H : CircleDeg1Lift}
    (hH : Continuous ⇑H) {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    {x : UnitAddCircle} (huniv : Dynamics.discreteOmegaLimit f x = Set.univ) :
    Dynamics.IsTopologicallyConjugate f (Dynamics.circleRotation α) :=
  ⟨_, H.isTopologicalConjugacy_of_discreteOmegaLimit_eq_univ hH hsem hα huniv⟩

/-- **Poincaré transitivity equivalence under irrational-rotation semiconjugacy.** Whenever a
continuous `H : CircleDeg1Lift` semiconjugates a circle map $f : \mathbb{S} \to \mathbb{S}$ via
`H.toCircle` to an irrational rotation `Dynamics.circleRotation α`, $f$ is topologically transitive
iff $\omega(x, f) = \mathbb{S}$. -/
theorem isTopologicallyTransitive_iff_discreteOmegaLimit_eq_univ {H : CircleDeg1Lift}
    (hH : Continuous ⇑H) {f : UnitAddCircle → UnitAddCircle} {α : ℝ}
    (hsem : Semiconj H.toCircle f (Dynamics.circleRotation α)) (hα : Irrational α)
    (x : UnitAddCircle) :
    Dynamics.IsTopologicallyTransitive f ↔ Dynamics.discreteOmegaLimit f x = Set.univ := by
  constructor
  · intro htrans
    by_contra hne
    obtain ⟨z, hz⟩ : (Dynamics.discreteOmegaLimit f x)ᶜ.Nonempty := nonempty_compl.mpr hne
    induction z using QuotientAddGroup.induction_on with | H t =>
    rw [mem_compl_iff, H.mem_discreteOmegaLimit_iff_forall_pos_lt hH hsem hα x t] at hz
    push Not at hz
    obtain ⟨δ, hδ, hle⟩ := hz
    have heq : H (t - δ) = H (t + δ) := le_antisymm (H.monotone (by linarith)) hle
    let r : ℝ := min (δ / 3) (1 / 8)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    obtain ⟨n, _, ⟨y, hyU, rfl⟩, hyV⟩ := (Dynamics.isTopologicallyTransitive_iff.mp htrans)
      (Metric.ball ((t - r : ℝ) : UnitAddCircle) r)
      (Metric.ball ((t + r : ℝ) : UnitAddCircle) r)
      Metric.isOpen_ball ⟨_, Metric.mem_ball_self hr_pos⟩
      Metric.isOpen_ball ⟨_, Metric.mem_ball_self hr_pos⟩
    have hn_ne : n ≠ 0 := by
      rintro rfl; rw [iterate_zero, id_eq] at hyV
      have hle_half : dist (t - r) (t + r) ≤ 1 / 2 := by
        rw [Real.dist_eq, show t - r - (t + r) = -(2 * r) by ring, abs_neg,
          abs_of_pos (by positivity)]
        linarith [min_le_right (δ / 3) (1 / 8)]
      have hdr : dist ((t - r : ℝ) : UnitAddCircle) ((t + r : ℝ) : UnitAddCircle) = 2 * r := by
        rw [UnitAddCircle.dist_coe_eq_dist_of_le_half hle_half, Real.dist_eq,
          show t - r - (t + r) = -(2 * r) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith [Metric.mem_ball.mp hyU, Metric.mem_ball.mp hyV,
        dist_triangle_left ((t - r : ℝ) : UnitAddCircle) ((t + r : ℝ) : UnitAddCircle) y]
    have hy_ball : y ∈ Metric.ball (t : UnitAddCircle) δ := by
      rw [Metric.mem_ball]
      have hd2 : dist ((t - r : ℝ) : UnitAddCircle) (t : UnitAddCircle) ≤ r := by
        simpa [abs_of_pos hr_pos] using UnitAddCircle.dist_coe_le_abs_add_int_sub (t - r) t 0
      linarith [Metric.mem_ball.mp hyU,
        dist_triangle y ((t - r : ℝ) : UnitAddCircle) (t : UnitAddCircle),
        min_le_left (δ / 3) (1 / 8)]
    have hfny_ball : f^[n] y ∈ Metric.ball (t : UnitAddCircle) δ := by
      rw [Metric.mem_ball]
      have hd2 : dist ((t + r : ℝ) : UnitAddCircle) (t : UnitAddCircle) ≤ r := by
        simpa [abs_of_pos hr_pos] using UnitAddCircle.dist_coe_le_abs_add_int_sub (t + r) t 0
      linarith [Metric.mem_ball.mp hyV,
        dist_triangle (f^[n] y) ((t + r : ℝ) : UnitAddCircle) (t : UnitAddCircle),
        min_le_left (δ / 3) (1 / 8)]
    have hHy := toCircle_eq_on_ball_of_apply_sub_eq_apply_add hδ heq hy_ball
    have hHfny := toCircle_eq_on_ball_of_apply_sub_eq_apply_add hδ heq hfny_ball
    rw [(hsem.iterate_right n).eq y] at hHfny
    exact not_periodic_circleRotation_of_irrational hα (Nat.pos_of_ne_zero hn_ne) (H.toCircle y)
      (by simpa only [iterate_zero, id_eq] using hHy.trans hHfny.symm)
  · intro huniv
    exact (H.isTopologicallyConjugate_of_discreteOmegaLimit_eq_univ hH hsem hα
      huniv).isTopologicallyTransitive_iff.mpr
      (Dynamics.isTopologicallyTransitive_circleRotation hα)

end CircleDeg1Lift

namespace Dynamics

/-- For a periodic-point-free orientation-preserving circle homeomorphism $f : \mathbb{S} \to
\mathbb{S}$, the circle map induced by `hf.lift.poincareSemiconjLift` is a topological semiconjugacy
(factor map) from $f$ onto `circleRotation (circleRotationNumber f)`. -/
theorem IsOrientationPreservingCircleHomeo.isTopologicalSemiconj_poincareSemiconjLift
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) :
    IsTopologicalSemiconj hf.lift.poincareSemiconjLift.toCircle f
      (circleRotation (circleRotationNumber f)) := by
  have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
  have hcont : Continuous ⇑hf.lift := hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2
  have hrot : circleRotation (circleRotationNumber f) =
      circleRotation hf.lift.translationNumber := by
    nth_rw 1 [← hf.toCircle_lift]
    exact hf.lift.circleRotation_circleRotationNumber_toCircle hf.bijective_lift
  rw [hrot]
  simpa only [hf.toCircle_lift] using
    hf.lift.isTopologicalSemiconj_poincareSemiconjLift_of_periodicPts_eq_empty hcont hper'

/-- For a periodic-point-free orientation-preserving circle homeomorphism $f$,
`circleRotation (circleRotationNumber f)` is a topological factor of $f$. -/
theorem IsOrientationPreservingCircleHomeo.isTopologicalFactor_circleRotation
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) :
    IsTopologicalFactor (circleRotation (circleRotationNumber f)) f :=
  ⟨hf.lift.poincareSemiconjLift.toCircle, hf.isTopologicalSemiconj_poincareSemiconjLift hper⟩

/-- For a periodic-point-free orientation-preserving circle homeomorphism $f$,
`hf.lift.poincareSemiconjLift.toCircle` maps $\omega(x, f)$ onto `Set.univ` for every
$x \in \mathbb{S}$. -/
theorem IsOrientationPreservingCircleHomeo.image_discreteOmegaLimit_poincareSemiconjLift
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) (x : UnitAddCircle) :
    hf.lift.poincareSemiconjLift.toCircle '' discreteOmegaLimit f x = Set.univ := by
  have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
  have hcont : Continuous ⇑hf.lift := hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2
  simpa only [hf.toCircle_lift] using
    hf.lift.image_discreteOmegaLimit_poincareSemiconjLift hcont hper' x

/-- **Poincaré conjugacy theorem for orientation-preserving circle homeomorphisms.** If $f$ is an
orientation-preserving circle homeomorphism without periodic points and $\omega(x, f) = \mathbb{S}$
for some $x \in \mathbb{S}$, then $f$ is topologically conjugate to
`circleRotation (circleRotationNumber f)`. -/
theorem IsOrientationPreservingCircleHomeo.isTopologicallyConjugate_of_omegaLimit_eq_univ
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) {x : UnitAddCircle} (huniv : discreteOmegaLimit f x = Set.univ) :
    IsTopologicallyConjugate f (circleRotation (circleRotationNumber f)) := by
  have hsem := hf.isTopologicalSemiconj_poincareSemiconjLift hper
  have hirr := irrational_circleRotationNumber_of_periodicPts_eq_empty hf hper
  have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
  have hcont_lift : Continuous ⇑hf.lift :=
    hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2
  have hcontH := hf.lift.continuous_poincareSemiconjLift_of_periodicPts_eq_empty hcont_lift hper'
  exact hf.lift.poincareSemiconjLift.isTopologicallyConjugate_of_discreteOmegaLimit_eq_univ
    hcontH hsem.semiconj hirr huniv

/-- **Poincaré transitivity equivalence for orientation-preserving circle homeomorphisms.** For a
periodic-point-free orientation-preserving circle homeomorphism $f$, $f$ is topologically transitive
iff $\omega(x, f) = \mathbb{S}$. -/
theorem IsOrientationPreservingCircleHomeo.isTopologicallyTransitive_iff_omegaLimit_eq_univ
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) (x : UnitAddCircle) :
    IsTopologicallyTransitive f ↔ discreteOmegaLimit f x = Set.univ := by
  have hsem := hf.isTopologicalSemiconj_poincareSemiconjLift hper
  have hirr := irrational_circleRotationNumber_of_periodicPts_eq_empty hf hper
  have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
  have hcont_lift : Continuous ⇑hf.lift :=
    hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2
  have hcontH := hf.lift.continuous_poincareSemiconjLift_of_periodicPts_eq_empty hcont_lift hper'
  exact hf.lift.poincareSemiconjLift.isTopologicallyTransitive_iff_discreteOmegaLimit_eq_univ
    hcontH hsem.semiconj hirr x

/-- **Poincaré nowhere-dense dichotomy.** For a periodic-point-free orientation-preserving circle
homeomorphism $f$, $f$ is not topologically transitive iff $\omega(x, f)$ is nowhere dense. -/
theorem IsOrientationPreservingCircleHomeo.not_isTopologicallyTransitive_iff_isNowhereDense
    {f : UnitAddCircle → UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo f)
    (hper : periodicPts f = ∅) (x : UnitAddCircle) :
    ¬ IsTopologicallyTransitive f ↔ IsNowhereDense (discreteOmegaLimit f x) := by
  rw [hf.isTopologicallyTransitive_iff_omegaLimit_eq_univ hper x]
  have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
  have hdich : discreteOmegaLimit f x = Set.univ ∨ IsNowhereDense (discreteOmegaLimit f x) := by
    simpa only [hf.toCircle_lift] using
      hf.lift.discreteOmegaLimit_toCircle_eq_univ_or_isNowhereDense hf.bijective_lift hper' x
  refine ⟨fun hne ↦ hdich.resolve_left hne, fun hnd huniv ↦ ?_⟩
  rw [IsNowhereDense, huniv, closure_univ, interior_univ] at hnd
  exact univ_nonempty.ne_empty hnd

/-- `HasDegPosOneLift` specialization: if $f : \mathbb{S} \simeq_t \mathbb{S}$ admits a degree-$+1$
lift, has no periodic points, and satisfies $\omega(x, f) = \mathbb{S}$, then $f$ is topologically
conjugate to `circleRotation (circleRotationNumber f)`. -/
theorem HasDegPosOneLift.isTopologicallyConjugate_of_omegaLimit_eq_univ
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : HasDegPosOneLift f) (hper : periodicPts ⇑f = ∅)
    {x : UnitAddCircle} (huniv : discreteOmegaLimit ⇑f x = Set.univ) :
    IsTopologicallyConjugate ⇑f (circleRotation (circleRotationNumber ⇑f)) :=
  ((hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo
    f).mp hf).isTopologicallyConjugate_of_omegaLimit_eq_univ hper huniv

/-- **Poincaré–Birkhoff nonwandering conjugacy theorem.** If $f : \mathbb{S} \simeq_t \mathbb{S}$ is
an orientation-preserving circle homeomorphism without periodic points whose nonwandering set is all
of `UnitAddCircle` ($\Omega(f) = \mathbb{S}$), then $f$ is topologically conjugate to the irrational
rigid rotation `Homeomorph.addLeft (circleRotationNumber f : UnitAddCircle)`. -/
theorem isTopologicallyConjugate_addLeft_of_nonwanderingSet_eq_univ
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : IsOrientationPreservingCircleHomeo ⇑f)
    (hper : periodicPts ⇑f = ∅) (hΩ : nonwanderingSet ⇑f = Set.univ) :
    IsTopologicallyConjugate ⇑f
      ⇑(Homeomorph.addLeft (circleRotationNumber ⇑f : UnitAddCircle)) := by
  have hdense : Dense (recurrentSet ⇑f) :=
    dense_recurrentSet_of_nonwanderingSet_eq_univ f.continuous hΩ
  have hsub : recurrentSet ⇑f ⊆ discreteOmegaLimit ⇑f 0 := fun y hy ↦ by
    have hy_self : y ∈ discreteOmegaLimit ⇑f y := hy
    have hper' : periodicPts hf.lift.toCircle = ∅ := by rwa [hf.toCircle_lift]
    have hcont_lift : Continuous ⇑hf.lift :=
      hf.lift.continuous_iff_surjective.mpr hf.bijective_lift.2
    have heq : discreteOmegaLimit ⇑f y = discreteOmegaLimit ⇑f 0 := by
      simpa only [hf.toCircle_lift] using
        hf.lift.discreteOmegaLimit_toCircle_eq_of_periodicPts_eq_empty hcont_lift hper' y 0
    rwa [← heq]
  have huniv : discreteOmegaLimit ⇑f 0 = Set.univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← hdense.closure_eq]
    exact closure_minimal hsub (isClosed_discreteOmegaLimit ⇑f 0)
  rw [← circleRotation_eq_coe_addLeft]
  exact hf.isTopologicallyConjugate_of_omegaLimit_eq_univ hper huniv

/-- `HasDegPosOneLift` version of the nonwandering conjugacy theorem: if
$f : \mathbb{S} \simeq_t \mathbb{S}$ satisfies `HasDegPosOneLift f`, `periodicPts ⇑f = ∅`, and
`nonwanderingSet ⇑f = Set.univ`, then $f$ is topologically conjugate to
`Homeomorph.addLeft (circleRotationNumber f : UnitAddCircle)`. -/
theorem HasDegPosOneLift.isTopologicallyConjugate_addLeft_of_nonwanderingSet_eq_univ
    {f : UnitAddCircle ≃ₜ UnitAddCircle} (hf : HasDegPosOneLift f) (hper : periodicPts ⇑f = ∅)
    (hΩ : nonwanderingSet ⇑f = Set.univ) :
    IsTopologicallyConjugate ⇑f
      ⇑(Homeomorph.addLeft (circleRotationNumber ⇑f : UnitAddCircle)) :=
  Dynamics.isTopologicallyConjugate_addLeft_of_nonwanderingSet_eq_univ
    ((hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo f).mp hf) hper hΩ

end Dynamics

end OmegaLimitAndPoincareDichotomy
