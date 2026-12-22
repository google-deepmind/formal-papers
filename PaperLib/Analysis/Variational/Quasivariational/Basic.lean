module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Constrained Proximal Resolvents, Metric Projections, and Elliptic Variational Inequalities

This module develops the Hilbert-space foundation for constrained proximal resolvents, metric
projections onto closed convex sets, and well-posedness of elliptic variational inequalities of the
second kind and elliptic quasivariational inequalities:

1. **Constrained proximal resolvent and metric projection
   (`PaperLib.Variational.Quasivariational.constrainedProximal`,
   `PaperLib.Variational.Quasivariational.hilbertProj`)**: delegation to
   `VariationalAnalysis.proximalOp` (for `(ψ · : EReal) + VariationalAnalysis.charIndicator K`)
   and `GameTheory.hilbertProjection`, unique minimization of `v ↦ (1 / 2) * ‖v - z‖ ^ 2 + ψ v` on
   a nonempty closed convex subset `K` of a complete real inner product space `X`, first-order
   variational inequality characterization, firm nonexpansiveness, `1`-Lipschitz continuity, and
   firm nonexpansiveness of the projection complement `I - P_K`.
2. **Variational inequalities of the second kind and Sofonea–Matei well-posedness
   (`PaperLib.Variational.Quasivariational.IsSecondKindVISol`,
   `PaperLib.Variational.Quasivariational.IsQuasivariationalSol`,
   `PaperLib.Variational.Quasivariational.existsUnique_isSecondKindVISol`,
   `PaperLib.Variational.Quasivariational.existsUnique_isQuasivariationalSol`)**:
   bridge to `GameTheory.IsVariationalInequalitySol`, proximal-gradient contraction with step size
   `γ = m / (M + m) ^ 2` (avoiding nontriviality assumptions on `X`), and Banach fixed-point
   solvability of elliptic quasivariational inequalities under the sharp smallness condition
   `α < m`.

## Main definitions

* `PaperLib.Variational.Quasivariational.constrainedProximal`: constrained proximal resolvent on a
  nonempty closed convex subset `K` of a real Hilbert space, defined via
  `VariationalAnalysis.proximalOp` for `(ψ · : EReal) + VariationalAnalysis.charIndicator K`.
* `PaperLib.Variational.Quasivariational.hilbertProj`: metric projection onto `K`, defined via
  `GameTheory.hilbertProjection`.
* `PaperLib.Variational.Quasivariational.IsSecondKindVISol`: solution predicate for elliptic
  variational inequalities of the second kind.
* `PaperLib.Variational.Quasivariational.IsQuasivariationalSol`: solution predicate for elliptic
  quasivariational inequalities with state-dependent functional `j`.

## Main results

* `PaperLib.Variational.Quasivariational.existsUnique_constrainedProximal_minimizer`,
  `PaperLib.Variational.Quasivariational.constrainedProximal_eq_proximalOp`,
  `PaperLib.Variational.Quasivariational.eq_constrainedProximal_iff`,
  `PaperLib.Variational.Quasivariational.norm_constrainedProximal_sub_sq_le_inner`,
  `PaperLib.Variational.Quasivariational.lipschitzWith_one_constrainedProximal`: existence,
  uniqueness, delegation to `VariationalAnalysis.proximalOp`, variational characterization, firm
  nonexpansiveness, and `1`-Lipschitz continuity of the constrained proximal resolvent.
* `PaperLib.Variational.Quasivariational.hilbertProj_eq_hilbertProjection`,
  `PaperLib.Variational.Quasivariational.eq_hilbertProj_iff`,
  `PaperLib.Variational.Quasivariational.hilbertProj_eq_self`,
  `PaperLib.Variational.Quasivariational.norm_hilbertProj_sub_sq_le_inner`,
  `PaperLib.Variational.Quasivariational.lipschitzWith_one_hilbertProj`,
  `PaperLib.Variational.Quasivariational.norm_sub_hilbertProj_sub_sq_le_inner`: delegation to
  `GameTheory.hilbertProjection`, obtuse-angle characterization, fixed-point property, and firm
  nonexpansiveness of `P_K` and `I - P_K`.
* `PaperLib.Variational.Quasivariational.isSecondKindVISol_zero_iff_isVariationalInequalitySol`,
  `PaperLib.Variational.Quasivariational.isQuasivariationalSol_const_iff_isSecondKindVISol`,
  `PaperLib.Variational.Quasivariational.IsQuasivariationalSol.eq_of_isQuasivariationalSol`:
  bridge to `GameTheory.IsVariationalInequalitySol`, reduction of state-independent QVI to
  second-kind VI, and uniqueness under `α < m`.
* `PaperLib.Variational.Quasivariational.isSecondKindVISol_iff_eq_constrainedProximal`,
  `PaperLib.Variational.Quasivariational.existsUnique_isSecondKindVISol`,
  `PaperLib.Variational.Quasivariational.existsUnique_isQuasivariationalSol`: proximal-gradient
  characterization and Sofonea–Matei well-posedness under standard Lean axioms.

## References

* G. Duvaut and J.-L. Lions, *Inequalities in Mechanics and Physics*, Grundlehren der
  mathematischen Wissenschaften **219**, Springer, Berlin, 1976,
  DOI `10.1007/978-3-642-66165-5`.
* D. Kinderlehrer and G. Stampacchia, *An Introduction to Variational Inequalities and Their
  Applications*, Classics in Applied Mathematics **31**, SIAM, 2000,
  DOI `10.1137/1.9780898719451`.
* C. Zălinescu, *Convex Analysis in General Vector Spaces*, World Scientific, 2002,
  DOI `10.1142/5021`.
* N. X. Tan, *Quasi-Variational Inequalities in Topological Linear Locally Convex Hausdorff Spaces*,
  Math. Nachr. **122** (1985), no. 1, 231–245, DOI `10.1002/mana.19851220123`.
* A. H. Siddiqi and Q. H. Ansari, *Strongly nonlinear quasivariational inequalities*, J. Math. Anal.
  Appl. **149** (1990), no. 2, 444–450, DOI `10.1016/0022-247x(90)90054-j`.
* M. Sofonea and A. Matei, *History-dependent quasi-variational inequalities arising in contact
  mechanics*, Eur. J. Appl. Math. **22** (2011), no. 5, 471–491,
  DOI `10.1017/s0956792511000192`.
* A. A. Khan and D. Motreanu, *Existence Theorems for Elliptic and Evolutionary Variational and
  Quasi-Variational Inequalities*, J. Optim. Theory Appl. **167** (2015), no. 3, 1136–1161,
  DOI `10.1007/s10957-015-0825-6`.
* M. Sofonea and Y.-b. Xiao, *Fully history-dependent quasivariational inequalities in contact
  mechanics*, Appl. Anal. **95** (2016), no. 11, 2464–2484,
  DOI `10.1080/00036811.2015.1093623`.
* Y. Shehu, A. Gibali, and S. Sagratella, *Inertial Projection-Type Methods for Solving
  Quasi-Variational Inequalities in Real Hilbert Spaces*, J. Optim. Theory Appl. **184** (2019),
  no. 3, 877–894, DOI `10.1007/s10957-019-01616-6`.
* Anna Ochal, Wiktor Prządka, Mircea Sofonea, Domingo A. Tarzia, *Modelling, Analysis and
  Numerical Simulation of a Spring-Rods System with Unilateral Constraints*, arXiv:2309.04365
  (2023) (source licensed under CC BY 4.0).

## Tags

constrained proximal resolvent, metric projection, variational inequality of the second kind,
quasivariational inequality, Sofonea-Matei
-/

public section

open Filter Set Topology
open scoped NNReal

namespace PaperLib.Variational.Quasivariational

/-! ### 1. Affine minorants, semicontinuous limits, and midpoint convexity helpers -/

section Helpers

/-- Every convex lower-semicontinuous real-valued functional on a real normed space admits a
continuous affine minorant taking any prescribed strict sub-value at a given base point. -/
theorem exists_affine_minorant_of_convexOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ψ : X → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_lsc : LowerSemicontinuous ψ)
    (x : X) {a : ℝ} (ha : a < ψ x) :
    ∃ (ℓ : X →L[ℝ] ℝ) (c : ℝ), (∀ y : X, ℓ y + c ≤ ψ y) ∧ ℓ x + c = a := by
  obtain ⟨ℓ, c, hle, heq⟩ := ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ x) ha
    isClosed_univ (hψ_lsc.lowerSemicontinuousOn Set.univ) hψ_conv
  exact ⟨ℓ, c, fun y ↦ by simpa using hle ⟨y, mem_univ y⟩, by simpa using heq⟩

/-- Sequential lower-semicontinuous upper-bound passage for real-valued functions. -/
theorem le_of_tendsto_of_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : LowerSemicontinuous g) {w : ℕ → X} {wStar : X}
    (hw : Tendsto w atTop (𝓝 wStar)) {b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop (𝓝 L)) (hle : ∀ n : ℕ, g (w n) ≤ b n) : g wStar ≤ L := by
  by_contra hlt
  replace hlt : L < g wStar := lt_of_not_ge hlt
  set r := (L + g wStar) / 2
  have hr1 : L < r := by change L < (L + g wStar) / 2; linarith
  have hr2 : r < g wStar := by change (L + g wStar) / 2 < g wStar; linarith
  obtain ⟨n, hn1, hn2⟩ := ((hw.eventually (hg wStar r hr2)).and
    (hb.eventually (gt_mem_nhds hr1))).exists
  linarith [hle n]

/-- Nonnegative real cancellation: if `0 ≤ a`, `0 ≤ c`, and `a ^ 2 ≤ c * a`, then `a ≤ c`. -/
theorem le_of_sq_le_mul_of_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ^ 2 ≤ c * a) :
    a ≤ c := by
  by_cases ha0 : a = 0
  · exact ha0 ▸ hc
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

private lemma norm_sub_sq_le_four_energy_midpoint {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {ψ : X → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) (z a b : X) :
    ‖a - b‖ ^ 2 ≤
      4 * ((1 / 2 : ℝ) * ‖a - z‖ ^ 2 + ψ a) + 4 * ((1 / 2 : ℝ) * ‖b - z‖ ^ 2 + ψ b) -
      8 * ((1 / 2 : ℝ) * ‖((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) - z‖ ^ 2 +
        ψ ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)) := by
  have hmid_sub : ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) - z = (1 / 2 : ℝ) • ((a - z) + (b - z)) := by
    rw [smul_add, smul_sub, smul_sub]; module
  have hmid_norm : ‖((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) - z‖ ^ 2 =
      (1 / 4 : ℝ) * ‖(a - z) + (b - z)‖ ^ 2 := by
    rw [hmid_sub, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hpar : ‖(a - z) + (b - z)‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a - z‖ ^ 2 + 2 * ‖b - z‖ ^ 2 := by
    have h := parallelogram_law_with_norm ℝ (a - z) (b - z)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  have hψ_mid : ψ ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) ≤ (1 / 2 : ℝ) * ψ a + (1 / 2 : ℝ) * ψ b := by
    simpa [smul_eq_mul] using hψ_conv.2 (mem_univ a) (mem_univ b)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  linarith

private lemma energy_min_iff_inner_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} (hconv : Convex ℝ K) {ψ : X → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) (z w : X) :
    (w ∈ K ∧ ∀ v ∈ K, (1 / 2 : ℝ) * ‖w - z‖ ^ 2 + ψ w ≤ (1 / 2 : ℝ) * ‖v - z‖ ^ 2 + ψ v) ↔
      (w ∈ K ∧ ∀ v ∈ K, inner ℝ (z - w) (v - w) ≤ ψ v - ψ w) := by
  refine ⟨fun ⟨hw, hmin⟩ ↦ ⟨hw, fun v hv ↦ ?_⟩, fun ⟨hw, hvi⟩ ↦ ⟨hw, fun v hv ↦ ?_⟩⟩
  · have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
        inner ℝ (z - w) (v - w) ≤ ψ v - ψ w + (1 / 2 : ℝ) * t * ‖v - w‖ ^ 2 := by
      set vt := (1 - t) • w + t • v
      have hvt_norm : ‖vt - z‖ ^ 2 =
          ‖w - z‖ ^ 2 - 2 * t * inner ℝ (z - w) (v - w) + t ^ 2 * ‖v - w‖ ^ 2 := by
        rw [show vt - z = t • (v - w) - (z - w) by dsimp [vt]; module, norm_sub_sq_real,
          norm_smul, Real.norm_of_nonneg ht0.le, inner_smul_left, RCLike.conj_to_real,
          real_inner_comm (v - w) (z - w), norm_sub_rev z w]; ring
      have hψ_vt : ψ vt ≤ ψ w + t * (ψ v - ψ w) := by
        have h := hψ_conv.2 (mem_univ w) (mem_univ v) (sub_nonneg.mpr ht1) ht0.le
          (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at h; linarith
      have hle := hmin vt (hconv hw hv (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t))
      rw [hvt_norm] at hle
      exact le_of_mul_le_mul_left (by linarith :
        t * inner ℝ (z - w) (v - w) ≤ t * (ψ v - ψ w + (1 / 2 : ℝ) * t * ‖v - w‖ ^ 2)) ht0
    by_contra hlt
    set δ := inner ℝ (z - w) (v - w) - (ψ v - ψ w)
    have hδ : 0 < δ := sub_pos.mpr (lt_of_not_ge hlt)
    by_cases hvw : ‖v - w‖ = 0
    · have hveq : v = w := sub_eq_zero.mp (norm_eq_zero.mp hvw)
      subst hveq; simp [δ] at hδ
    · have hvw_sq : 0 < ‖v - w‖ ^ 2 := sq_pos_of_ne_zero hvw
      set t := min 1 (δ / ‖v - w‖ ^ 2)
      have ht2 : t * ‖v - w‖ ^ 2 ≤ δ := (mul_le_mul_of_nonneg_right (min_le_right _ _)
        hvw_sq.le).trans_eq (div_mul_cancel₀ δ hvw_sq.ne')
      linarith [hstep t (lt_min zero_lt_one (div_pos hδ hvw_sq)) (min_le_left _ _)]
  · have hnorm : ‖v - z‖ ^ 2 = ‖w - z‖ ^ 2 + ‖v - w‖ ^ 2 - 2 * inner ℝ (z - w) (v - w) := by
      rw [show v - z = (v - w) - (z - w) by abel, norm_sub_sq_real,
        real_inner_comm (v - w) (z - w), norm_sub_rev z w]; ring
    linarith [hvi v hv, sq_nonneg ‖v - w‖]

private lemma isProperPotential_coe_add_charIndicator {X : Type*} {K : Set X} (hne : K.Nonempty)
    (ψ : X → ℝ) :
    VariationalAnalysis.IsProperPotential
      (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) := by
  refine ⟨fun z ↦ EReal.add_ne_bot_iff.mpr
    ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot K z⟩, ?_⟩
  obtain ⟨z₀, hz₀⟩ := hne
  refine ⟨z₀, ?_⟩
  dsimp only
  rw [VariationalAnalysis.charIndicator_of_mem hz₀, add_zero]
  exact EReal.coe_ne_top _

private lemma convex_epigraph_coe_add_charIndicator {X : Type*} [AddCommMonoid X] [SMul ℝ X]
    {K : Set X} (hconv : Convex ℝ K) {ψ : X → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) :
    Convex ℝ {q : X × ℝ |
      (ψ q.1 : EReal) + VariationalAnalysis.charIndicator K q.1 ≤ (q.2 : EReal)} := by
  have heq : {q : X × ℝ |
      (ψ q.1 : EReal) + VariationalAnalysis.charIndicator K q.1 ≤ (q.2 : EReal)} =
      {q : X × ℝ | q.1 ∈ K ∧ ψ q.1 ≤ q.2} := by
    ext ⟨x, r⟩
    simp only [Set.mem_ofPred_eq]
    by_cases hx : x ∈ K
    · simp [hx, EReal.coe_le_coe_iff]
    · simp [hx, EReal.add_top_of_ne_bot, EReal.coe_ne_top]
  rw [heq]
  exact (hψ_conv.subset (Set.subset_univ K) hconv).convex_epigraph

private lemma lowerSemicontinuous_coe_add_charIndicator {X : Type*} [TopologicalSpace X]
    {K : Set X} (hcl : IsClosed K) {ψ : X → ℝ} (hψ_lsc : LowerSemicontinuous ψ) :
    LowerSemicontinuous (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    have hempty : (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) ⁻¹' Set.Iic ⊥ =
        ∅ := by
      ext x
      simp [EReal.add_ne_bot_iff.mpr
        ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot K x⟩]
    rw [hempty]
    exact isClosed_empty
  | coe r =>
    have heq : (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) ⁻¹'
        Set.Iic (r : EReal) = K ∩ (ψ ⁻¹' Set.Iic r) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
      by_cases hx : x ∈ K
      · simp [hx, EReal.coe_le_coe_iff]
      · simp [hx, EReal.add_top_of_ne_bot, EReal.coe_ne_top]
    rw [heq]
    exact hcl.inter (lowerSemicontinuous_iff_isClosed_preimage.mp hψ_lsc r)
  | top =>
    have huniv : (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) ⁻¹' Set.Iic ⊤ =
        Set.univ := by
      ext x
      simp
    rw [huniv]
    exact isClosed_univ

private lemma mem_subdifferential_coe_add_charIndicator_iff {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {K : Set X} {ψ : X → ℝ} {w y : X} :
    y ∈ TauCeti.subdifferential (innerₗ X)
        (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) w ↔
      w ∈ K ∧ ∀ v ∈ K, inner ℝ y (v - w) ≤ ψ v - ψ w := by
  rw [TauCeti.mem_subdifferential_iff]
  by_cases hw : w ∈ K
  · have hbot : (ψ w : EReal) + VariationalAnalysis.charIndicator K w ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot K w⟩
    have htop : (ψ w : EReal) + VariationalAnalysis.charIndicator K w ≠ ⊤ := by
      rw [VariationalAnalysis.charIndicator_of_mem hw, add_zero]
      exact EReal.coe_ne_top _
    refine ⟨fun ⟨_, _, hle⟩ ↦ ⟨hw, fun v hv ↦ ?_⟩, fun ⟨_, hle⟩ ↦ ⟨hbot, htop, fun v ↦ ?_⟩⟩
    · have h := hle v
      rw [VariationalAnalysis.charIndicator_of_mem hw, add_zero,
        VariationalAnalysis.charIndicator_of_mem hv, add_zero, innerₗ_apply_apply,
        ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm] at h
      linarith
    · by_cases hv : v ∈ K
      · rw [VariationalAnalysis.charIndicator_of_mem hw, add_zero,
          VariationalAnalysis.charIndicator_of_mem hv, add_zero, innerₗ_apply_apply,
          ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm]
        linarith [hle v hv]
      · rw [VariationalAnalysis.charIndicator_of_notMem hv,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  · simp [hw]

end Helpers

/-! ### 2. Constrained proximal resolvent and metric projection -/

section ConstrainedProximal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- On a nonempty closed convex subset `K` of a complete real inner product space `X`, the
quadratically regularized functional `v ↦ (1 / 2) * ‖v - z‖ ^ 2 + ψ v` associated with a convex
lower-semicontinuous functional `ψ : X → ℝ` admits a unique minimizer in `K`. -/
theorem existsUnique_constrainedProximal_minimizer (K : Set X) (hne : K.Nonempty)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) :
    ∃! w : X, w ∈ K ∧
      ∀ v ∈ K, (1 / 2 : ℝ) * ‖w - z‖ ^ 2 + ψ w ≤ (1 / 2 : ℝ) * ‖v - z‖ ^ 2 + ψ v := by
  let Φ : X → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v - z‖ ^ 2 + ψ v
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨ℓ, c, hℓ_le, -⟩ :=
    exists_affine_minorant_of_convexOn hψ_conv hψ_lsc v₀ (sub_one_lt (ψ v₀))
  have hΦ_bdd : BddBelow (Φ '' K) := by
    refine ⟨ℓ z + c - (1 / 2 : ℝ) * ‖ℓ‖ ^ 2, ?_⟩
    rintro _ ⟨v, -, rfl⟩
    have hle : ℓ z - ℓ v ≤ ‖ℓ‖ * ‖v - z‖ := by
      rw [← map_sub, ← norm_sub_rev]; exact (le_abs_self _).trans (ℓ.le_opNorm _)
    have hsq : 0 ≤ (1 / 2 : ℝ) * (‖v - z‖ - ‖ℓ‖) ^ 2 := by positivity
    dsimp [Φ]; linarith [hℓ_le v]
  set μ := sInf (Φ '' K)
  have hseq (n : ℕ) : ∃ w ∈ K, Φ w < μ + 1 / ((n : ℝ) + 1) := by
    have hne_im : (Φ '' K).Nonempty := ⟨Φ v₀, v₀, hv₀, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne_im
      (lt_add_of_pos_right μ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨w, hw, hy⟩
  choose w hw_mem hw_lt using hseq
  have hpair (p q : ℕ) : ‖w p - w q‖ ^ 2 ≤ 4 * (1 / ((p : ℝ) + 1) + 1 / ((q : ℝ) + 1)) := by
    have hmid_mem : (1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q ∈ K :=
      hconv (hw_mem p) (hw_mem q) (by positivity) (by positivity) (by norm_num)
    have hμ_le : μ ≤ Φ ((1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q) :=
      csInf_le hΦ_bdd ⟨_, hmid_mem, rfl⟩
    have hstrong := norm_sub_sq_le_four_energy_midpoint hψ_conv z (w p) (w q)
    change ‖w p - w q‖ ^ 2 ≤
      4 * Φ (w p) + 4 * Φ (w q) - 8 * Φ ((1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q) at hstrong
    linarith [hw_lt p, hw_lt q]
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hp' : 1 / ((p : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hp 1)
    have hq' : 1 / ((q : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hq 1)
    have hN_lt : 8 * (1 / ((N : ℝ) + 1)) < ε ^ 2 := by
      have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hposε : 0 < ε ^ 2 := sq_pos_of_pos hε
      rw [mul_one_div]
      exact (div_lt_iff₀ hposN).mpr
        (((div_lt_iff₀ hposε).mp (lt_trans hN (by linarith))).trans_eq (mul_comm _ _))
    have hsq_lt : ‖w p - w q‖ ^ 2 < ε ^ 2 := by linarith [hpair p q]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  obtain ⟨wStar, hwStar_mem, hw_lim⟩ :=
    cauchySeq_tendsto_of_isComplete hcl.isComplete hw_mem hcauchy
  have hΦ_lsc : LowerSemicontinuous Φ := (Continuous.lowerSemicontinuous (by fun_prop)).add hψ_lsc
  have hwStar_le_μ : Φ wStar ≤ μ := by
    have hb : Tendsto (fun n : ℕ ↦ μ + 1 / ((n : ℝ) + 1)) atTop (𝓝 μ) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := μ)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_lowerSemicontinuous hΦ_lsc hw_lim hb fun n ↦ (hw_lt n).le
  have hwStar_min : ∀ v ∈ K, Φ wStar ≤ Φ v := fun v hv ↦
    hwStar_le_μ.trans (csInf_le hΦ_bdd ⟨v, hv, rfl⟩)
  refine ⟨wStar, ⟨hwStar_mem, hwStar_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  have hmid_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • wStar ∈ K :=
    hconv hy_mem hwStar_mem (by positivity) (by positivity) (by norm_num)
  have hstrong := norm_sub_sq_le_four_energy_midpoint hψ_conv z y wStar
  change ‖y - wStar‖ ^ 2 ≤
    4 * Φ y + 4 * Φ wStar - 8 * Φ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • wStar) at hstrong
  have hy_le : Φ y ≤ Φ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • wStar) := hy_min _ hmid_mem
  have hw_le : Φ wStar ≤ Φ ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • wStar) := hwStar_min _ hmid_mem
  have hzero : ‖y - wStar‖ ^ 2 ≤ 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))))

/-- The **constrained proximal resolvent** on a nonempty closed convex subset `K` of a real Hilbert
space `X`: for a convex lower-semicontinuous functional `ψ : X → ℝ` and `z : X`,
`constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z` is the proximal operator
`VariationalAnalysis.proximalOp` applied to
`(fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v)` at `1` and `z`,
giving the unique point `w ∈ K` minimizing `v ↦ (1 / 2) * ‖v - z‖ ^ 2 + ψ v` over `K`. -/
noncomputable def constrainedProximal (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) : X :=
  have _ := VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    (isProperPotential_coe_add_charIndicator hne ψ)
    (convex_epigraph_coe_add_charIndicator hconv hψ_conv)
    (lowerSemicontinuous_coe_add_charIndicator hcl hψ_lsc) one_pos z
  VariationalAnalysis.proximalOp
    (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) 1 z

/-- Bridge theorem identifying `PaperLib.Variational.Quasivariational.constrainedProximal` with
`VariationalAnalysis.proximalOp` applied to `(ψ · : EReal) + VariationalAnalysis.charIndicator K`.
-/
theorem constrainedProximal_eq_proximalOp (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) :
    constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z =
      VariationalAnalysis.proximalOp
        (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) 1 z := by
  rfl

/-- Variational inequality characterization of
`PaperLib.Variational.Quasivariational.constrainedProximal`: `w` equals the constrained proximal
resolvent at `z` if and only if `w ∈ K` and `inner ℝ (z - w) (v - w) ≤ ψ v - ψ w` for all
`v ∈ K`. -/
theorem eq_constrainedProximal_iff (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) {z w : X} :
    w = constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z ↔
      w ∈ K ∧ ∀ v ∈ K, inner ℝ (z - w) (v - w) ≤ ψ v - ψ w := by
  rw [constrainedProximal_eq_proximalOp,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      (isProperPotential_coe_add_charIndicator hne ψ)
      (convex_epigraph_coe_add_charIndicator hconv hψ_conv)
      (lowerSemicontinuous_coe_add_charIndicator hcl hψ_lsc) one_pos]
  simp only [NNReal.coe_one, inv_one, one_smul]
  exact mem_subdifferential_coe_add_charIndicator_iff

/-- The constrained proximal resolvent always lies in `K`. -/
theorem constrainedProximal_mem (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) :
    constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z ∈ K :=
  ((eq_constrainedProximal_iff K hne hcl hconv ψ hψ_conv hψ_lsc).mp rfl).1

/-- Energy-minimization property of
`PaperLib.Variational.Quasivariational.constrainedProximal` over `K`. -/
theorem constrainedProximal_minimizes (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) {v : X} (hv : v ∈ K) :
    (1 / 2 : ℝ) * ‖constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z - z‖ ^ 2 +
        ψ (constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z) ≤
      (1 / 2 : ℝ) * ‖v - z‖ ^ 2 + ψ v :=
  ((energy_min_iff_inner_le hconv hψ_conv z _).mpr
    ((eq_constrainedProximal_iff K hne hcl hconv ψ hψ_conv hψ_lsc).mp rfl)).2 v hv

/-- Characterization of `PaperLib.Variational.Quasivariational.constrainedProximal` as the unique
minimizer chosen by `existsUnique_constrainedProximal_minimizer`. -/
theorem constrainedProximal_def (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) :
    constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z =
      (existsUnique_constrainedProximal_minimizer K hne hcl hconv ψ hψ_conv hψ_lsc z).choose :=
  (existsUnique_constrainedProximal_minimizer K hne hcl hconv ψ hψ_conv hψ_lsc z).choose_spec.2
    (constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z)
    ⟨constrainedProximal_mem K hne hcl hconv ψ hψ_conv hψ_lsc z,
      fun _ hv ↦ constrainedProximal_minimizes K hne hcl hconv ψ hψ_conv hψ_lsc z hv⟩

/-- First-order variational inequality satisfied by
`PaperLib.Variational.Quasivariational.constrainedProximal`. -/
theorem inner_sub_constrainedProximal_le (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z : X) {v : X} (hv : v ∈ K) :
    inner ℝ (z - constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z)
        (v - constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z) ≤
      ψ v - ψ (constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z) :=
  ((eq_constrainedProximal_iff K hne hcl hconv ψ hψ_conv hψ_lsc).mp rfl).2 v hv

/-- On a singleton `{x₀}`, `PaperLib.Variational.Quasivariational.constrainedProximal` evaluates
to `x₀`. -/
@[simp, grind =]
theorem constrainedProximal_singleton (x₀ : X) (hne : ({x₀} : Set X).Nonempty)
    (hcl : IsClosed ({x₀} : Set X)) (hconv : Convex ℝ ({x₀} : Set X)) (ψ : X → ℝ)
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_lsc : LowerSemicontinuous ψ) (z : X) :
    constrainedProximal {x₀} hne hcl hconv ψ hψ_conv hψ_lsc z = x₀ :=
  mem_singleton_iff.mp (constrainedProximal_mem {x₀} hne hcl hconv ψ hψ_conv hψ_lsc z)

/-- **Firm nonexpansiveness** of `PaperLib.Variational.Quasivariational.constrainedProximal` on a
real Hilbert space. -/
theorem norm_constrainedProximal_sub_sq_le_inner (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z₁ z₂ : X) :
    ‖constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z₁ -
        constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z₂‖ ^ 2 ≤
      inner ℝ (z₁ - z₂)
        (constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z₁ -
          constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z₂) := by
  have hfirm : IsFirmlyNonexpansive
      (VariationalAnalysis.proximalOp
        (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) 1) :=
    VariationalAnalysis.isFirmlyNonexpansive_proximalOp
      (isProperPotential_coe_add_charIndicator hne ψ)
      (convex_epigraph_coe_add_charIndicator hconv hψ_conv)
      (lowerSemicontinuous_coe_add_charIndicator hcl hψ_lsc) one_pos
  have hco := (isFirmlyNonexpansive_iff_isCocoercive_one.mp hfirm) z₁ z₂
  rw [one_mul, real_inner_comm] at hco
  simpa only [constrainedProximal_eq_proximalOp] using hco

/-- Nonexpansiveness (`1`-Lipschitz norm bound) of
`PaperLib.Variational.Quasivariational.constrainedProximal`. -/
theorem norm_constrainedProximal_sub_le (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) (z₁ z₂ : X) :
    ‖constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z₁ -
        constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc z₂‖ ≤ ‖z₁ - z₂‖ :=
  le_of_sq_le_mul_of_nonneg (norm_nonneg _) (norm_nonneg _)
    ((norm_constrainedProximal_sub_sq_le_inner K hne hcl hconv ψ hψ_conv hψ_lsc z₁ z₂).trans
      (real_inner_le_norm _ _))

/-- Global `1`-Lipschitz continuity of
`PaperLib.Variational.Quasivariational.constrainedProximal`. -/
theorem lipschitzWith_one_constrainedProximal (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (ψ : X → ℝ) (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hψ_lsc : LowerSemicontinuous ψ) :
    LipschitzWith 1 (constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc) := by
  have heq : constrainedProximal K hne hcl hconv ψ hψ_conv hψ_lsc =
      VariationalAnalysis.proximalOp
        (fun v ↦ (ψ v : EReal) + VariationalAnalysis.charIndicator K v) 1 :=
    funext (constrainedProximal_eq_proximalOp K hne hcl hconv ψ hψ_conv hψ_lsc)
  rw [heq]
  exact VariationalAnalysis.lipschitzWith_one_proximalOp
    (isProperPotential_coe_add_charIndicator hne ψ)
    (convex_epigraph_coe_add_charIndicator hconv hψ_conv)
    (lowerSemicontinuous_coe_add_charIndicator hcl hψ_lsc) one_pos

/-- The **metric projection** onto a nonempty closed convex subset `K` of a complete real inner
product space `X`, delegated to `GameTheory.hilbertProjection`. -/
noncomputable def hilbertProj (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : X) : X :=
  GameTheory.hilbertProjection K hne hcl.isComplete hconv z

/-- Bridge theorem identifying `PaperLib.Variational.Quasivariational.hilbertProj` with
`GameTheory.hilbertProjection`. -/
theorem hilbertProj_eq_hilbertProjection (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : X) :
    hilbertProj K hne hcl hconv z = GameTheory.hilbertProjection K hne hcl.isComplete hconv z := by
  rfl

/-- The metric projection `PaperLib.Variational.Quasivariational.hilbertProj` always lies in
`K`. -/
theorem hilbertProj_mem (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (z : X) : hilbertProj K hne hcl hconv z ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcl.isComplete hconv z

/-- Obtuse-angle variational inequality for `PaperLib.Variational.Quasivariational.hilbertProj`:
`inner ℝ (z - P_K z) (v - P_K z) ≤ 0` for all `v ∈ K`. -/
theorem inner_sub_hilbertProj_le_zero (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z : X) {v : X} (hv : v ∈ K) :
    inner ℝ (z - hilbertProj K hne hcl hconv z) (v - hilbertProj K hne hcl hconv z) ≤ 0 :=
  GameTheory.inner_hilbertProjection_le_zero hne hcl.isComplete hconv z hv

/-- Identification of `PaperLib.Variational.Quasivariational.hilbertProj` with
`PaperLib.Variational.Quasivariational.constrainedProximal` for the zero functional. -/
theorem hilbertProj_def (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (z : X) :
    hilbertProj K hne hcl hconv z =
      constrainedProximal K hne hcl hconv (fun _ ↦ 0) (convexOn_const 0 convex_univ)
        lowerSemicontinuous_const z := by
  refine (eq_constrainedProximal_iff K hne hcl hconv (fun _ ↦ 0) (convexOn_const 0 convex_univ)
    lowerSemicontinuous_const).mpr ⟨hilbertProj_mem K hne hcl hconv z, fun v hv ↦ ?_⟩
  simpa only [sub_zero] using inner_sub_hilbertProj_le_zero K hne hcl hconv z hv

/-- Variational characterization of the metric projection
`PaperLib.Variational.Quasivariational.hilbertProj`:
`w = P_K z` if and only if `w ∈ K` and `inner ℝ (z - w) (v - w) ≤ 0` for all `v ∈ K`. -/
theorem eq_hilbertProj_iff (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {z w : X} :
    w = hilbertProj K hne hcl hconv z ↔ w ∈ K ∧ ∀ v ∈ K, inner ℝ (z - w) (v - w) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hne hcl.isComplete hconv

/-- Every point of `K` is fixed by `PaperLib.Variational.Quasivariational.hilbertProj`. -/
@[simp, grind =]
theorem hilbertProj_eq_self (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {z : X} (hz : z ∈ K) :
    hilbertProj K hne hcl hconv z = z :=
  GameTheory.hilbertProjection_eq_self hne hcl.isComplete hconv hz

/-- Fixed-point characterization of membership in `K`: `hilbertProj K ... z = z ↔ z ∈ K`. -/
theorem hilbertProj_eq_self_iff (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {z : X} : hilbertProj K hne hcl hconv z = z ↔ z ∈ K :=
  ⟨fun h ↦ h ▸ hilbertProj_mem K hne hcl hconv z, hilbertProj_eq_self K hne hcl hconv⟩

/-- Firm nonexpansiveness of the metric projection
`PaperLib.Variational.Quasivariational.hilbertProj`. -/
theorem norm_hilbertProj_sub_sq_le_inner (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z₁ z₂ : X) :
    ‖hilbertProj K hne hcl hconv z₁ - hilbertProj K hne hcl hconv z₂‖ ^ 2 ≤
      inner ℝ (z₁ - z₂) (hilbertProj K hne hcl hconv z₁ - hilbertProj K hne hcl hconv z₂) :=
  GameTheory.norm_hilbertProjection_sub_sq_le_inner hne hcl.isComplete hconv z₁ z₂

/-- Nonexpansiveness (`1`-Lipschitz norm bound) of
`PaperLib.Variational.Quasivariational.hilbertProj`. -/
theorem norm_hilbertProj_sub_le (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) (z₁ z₂ : X) :
    ‖hilbertProj K hne hcl hconv z₁ - hilbertProj K hne hcl hconv z₂‖ ≤ ‖z₁ - z₂‖ := by
  simpa only [hilbertProj_eq_hilbertProjection, NNReal.coe_one, one_mul, dist_eq_norm] using
    (GameTheory.lipschitzWith_one_hilbertProjection K hne hcl.isComplete hconv).dist_le_mul z₁ z₂

/-- Global `1`-Lipschitz continuity of `PaperLib.Variational.Quasivariational.hilbertProj`. -/
theorem lipschitzWith_one_hilbertProj (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) : LipschitzWith 1 (hilbertProj K hne hcl hconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection K hne hcl.isComplete hconv

/-- Firm nonexpansiveness of the metric projection complement `x ↦ x - hilbertProj K ... x`. -/
theorem norm_sub_hilbertProj_sub_sq_le_inner (K : Set X) (hne : K.Nonempty)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (u v : X) :
    ‖(u - hilbertProj K hne hcl hconv u) - (v - hilbertProj K hne hcl hconv v)‖ ^ 2 ≤
      inner ℝ ((u - hilbertProj K hne hcl hconv u) - (v - hilbertProj K hne hcl hconv v))
        (u - v) := by
  set pu := hilbertProj K hne hcl hconv u
  set pv := hilbertProj K hne hcl hconv v
  have hfirm := norm_hilbertProj_sub_sq_le_inner K hne hcl hconv u v
  change ‖pu - pv‖ ^ 2 ≤ inner ℝ (u - v) (pu - pv) at hfirm
  have h1 : ‖(u - pu) - (v - pv)‖ ^ 2 =
      ‖u - v‖ ^ 2 - 2 * inner ℝ (u - v) (pu - pv) + ‖pu - pv‖ ^ 2 := by
    rw [show (u - pu) - (v - pv) = (u - v) - (pu - pv) by abel, norm_sub_sq_real]
  have h2 : inner ℝ ((u - pu) - (v - pv)) (u - v) =
      ‖u - v‖ ^ 2 - inner ℝ (u - v) (pu - pv) := by
    rw [show (u - pu) - (v - pv) = (u - v) - (pu - pv) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (pu - pv) (u - v)]
  linarith

end ConstrainedProximal

/-! ### 3. Variational inequalities of the second kind and Sofonea–Matei QVI theory -/

section VIDefs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- `IsSecondKindVISol K A ψ f u` states that `u ∈ K` solves the elliptic variational inequality of
the second kind `∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + ψ v - ψ u`. -/
@[expose] def IsSecondKindVISol (K : Set X) (A : X → X) (ψ : X → ℝ) (f u : X) : Prop :=
  u ∈ K ∧ ∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + ψ v - ψ u

/-- Definitional equality for `PaperLib.Variational.Quasivariational.IsSecondKindVISol`. -/
theorem isSecondKindVISol_def (K : Set X) (A : X → X) (ψ : X → ℝ) (f u : X) :
    IsSecondKindVISol K A ψ f u =
      (u ∈ K ∧ ∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + ψ v - ψ u) := rfl

/-- Equivalence characterization of `PaperLib.Variational.Quasivariational.IsSecondKindVISol`. -/
theorem isSecondKindVISol_iff {K : Set X} {A : X → X} {ψ : X → ℝ} {f u : X} :
    IsSecondKindVISol K A ψ f u ↔
      u ∈ K ∧ ∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + ψ v - ψ u := Iff.rfl

/-- Membership projection for `PaperLib.Variational.Quasivariational.IsSecondKindVISol`. -/
theorem IsSecondKindVISol.mem {K : Set X} {A : X → X} {ψ : X → ℝ} {f u : X}
    (hu : IsSecondKindVISol K A ψ f u) : u ∈ K := hu.1

/-- Variational inequality projection for
`PaperLib.Variational.Quasivariational.IsSecondKindVISol`. -/
theorem IsSecondKindVISol.inner_le {K : Set X} {A : X → X} {ψ : X → ℝ} {f u : X}
    (hu : IsSecondKindVISol K A ψ f u) {v : X} (hv : v ∈ K) :
    inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + ψ v - ψ u := hu.2 v hv

/-- Equivalence between a second-kind variational inequality with zero potential (`ψ = 0`)
and a Stampacchia variational inequality `GameTheory.IsVariationalInequalitySol` for
`x ↦ A x - f`. -/
theorem isSecondKindVISol_zero_iff_isVariationalInequalitySol {K : Set X} {A : X → X}
    {f u : X} :
    IsSecondKindVISol K A (fun _ ↦ 0) f u ↔
      GameTheory.IsVariationalInequalitySol K (fun x ↦ A x - f) u := by
  rw [isSecondKindVISol_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [inner_sub_left, add_zero, sub_zero, sub_nonneg]

/-- `IsQuasivariationalSol K A j f u` states that `u ∈ K` solves the elliptic quasivariational
inequality `∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + j u v - j u u`. -/
@[expose] def IsQuasivariationalSol (K : Set X) (A : X → X) (j : X → X → ℝ) (f u : X) : Prop :=
  u ∈ K ∧ ∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + j u v - j u u

/-- Definitional equality for `PaperLib.Variational.Quasivariational.IsQuasivariationalSol`. -/
theorem isQuasivariationalSol_def (K : Set X) (A : X → X) (j : X → X → ℝ) (f u : X) :
    IsQuasivariationalSol K A j f u =
      (u ∈ K ∧ ∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + j u v - j u u) := rfl

/-- Equivalence characterization of
`PaperLib.Variational.Quasivariational.IsQuasivariationalSol`. -/
theorem isQuasivariationalSol_iff {K : Set X} {A : X → X} {j : X → X → ℝ} {f u : X} :
    IsQuasivariationalSol K A j f u ↔
      u ∈ K ∧ ∀ v ∈ K, inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + j u v - j u u := Iff.rfl

/-- Membership projection for `PaperLib.Variational.Quasivariational.IsQuasivariationalSol`. -/
theorem IsQuasivariationalSol.mem {K : Set X} {A : X → X} {j : X → X → ℝ} {f u : X}
    (hu : IsQuasivariationalSol K A j f u) : u ∈ K := hu.1

/-- Quasivariational inequality projection for
`PaperLib.Variational.Quasivariational.IsQuasivariationalSol`. -/
theorem IsQuasivariationalSol.inner_le {K : Set X} {A : X → X} {j : X → X → ℝ} {f u : X}
    (hu : IsQuasivariationalSol K A j f u) {v : X} (hv : v ∈ K) :
    inner ℝ f (v - u) ≤ inner ℝ (A u) (v - u) + j u v - j u u := hu.2 v hv

/-- When `j` is independent of its first (state) argument (`j = fun _ ↦ ψ`),
`PaperLib.Variational.Quasivariational.IsQuasivariationalSol` coincides with
`PaperLib.Variational.Quasivariational.IsSecondKindVISol`. -/
theorem isQuasivariationalSol_const_iff_isSecondKindVISol {K : Set X} {A : X → X} {ψ : X → ℝ}
    {f u : X} :
    IsQuasivariationalSol K A (fun _ ↦ ψ) f u ↔ IsSecondKindVISol K A ψ f u := Iff.rfl

/-- Uniqueness of solutions to an elliptic quasivariational inequality on an arbitrary subset
`K ⊆ X` whenever `A` is `m`-strongly monotone, `j` satisfies the four-point cross-difference bound
with constant `α`, and `α < m`. -/
theorem IsQuasivariationalSol.eq_of_isQuasivariationalSol {K : Set X} {A : X → X} {m α : ℝ}
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    {j : X → X → ℝ}
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) {f u₁ u₂ : X} (hu₁ : IsQuasivariationalSol K A j f u₁)
    (hu₂ : IsQuasivariationalSol K A j f u₂) : u₁ = u₂ := by
  have h1 := hu₁.inner_le hu₂.mem
  have h2 := hu₂.inner_le hu₁.mem
  have hf_sum : inner ℝ f (u₂ - u₁) + inner ℝ f (u₁ - u₂) = 0 := by
    rw [← inner_add_right, sub_add_sub_cancel, sub_self, inner_zero_right]
  have hA_sum :
      inner ℝ (A u₁) (u₂ - u₁) + inner ℝ (A u₂) (u₁ - u₂) = -inner ℝ (A u₁ - A u₂) (u₁ - u₂) := by
    rw [show u₂ - u₁ = -(u₁ - u₂) from (neg_sub u₁ u₂).symm, inner_neg_right, inner_sub_left]; ring
  have hlip : j u₁ u₂ - j u₁ u₁ + j u₂ u₁ - j u₂ u₂ ≤ α * ‖u₁ - u₂‖ ^ 2 := by
    simpa only [sq, mul_assoc] using hj_lip u₁ u₂ u₁ u₂
  have hsq_le : (m - α) * ‖u₁ - u₂‖ ^ 2 ≤ 0 := by linarith [hA_mono u₁ u₂]
  have hnorm_sq : ‖u₁ - u₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le (sub_pos.mpr hsmall)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))

end VIDefs

section SofoneaMatei

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Proximal-gradient fixed-point characterization of
`PaperLib.Variational.Quasivariational.IsSecondKindVISol` for any step size `0 < γ`. -/
theorem isSecondKindVISol_iff_eq_constrainedProximal (K : Set X) (hne : K.Nonempty)
    (hcl : IsClosed K) (hconv : Convex ℝ K) (A : X → X) (ψ : X → ℝ)
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_lsc : LowerSemicontinuous ψ) (f : X) {γ : ℝ}
    (hγ : 0 < γ) (u : X) :
    IsSecondKindVISol K A ψ f u ↔
      u = constrainedProximal K hne hcl hconv (fun v ↦ γ * ψ v) (hψ_conv.smul hγ.le)
        ((continuous_const_mul γ).comp_lowerSemicontinuous hψ_lsc
          fun _ _ h ↦ mul_le_mul_of_nonneg_left h hγ.le) (u - γ • (A u - f)) := by
  rw [eq_constrainedProximal_iff, isSecondKindVISol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [sub_sub_cancel_left, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_left]
  refine ⟨fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hγ.le], fun h ↦ ?_⟩
  have hmul : γ * (inner ℝ f (v - u) - inner ℝ (A u) (v - u)) ≤ γ * (ψ v - ψ u) := by linarith
  linarith [le_of_mul_le_mul_left hmul hγ]

/-- **Existence and uniqueness for elliptic variational inequalities of the second kind** on a
real Hilbert space: if `K` is nonempty, closed, and convex, `A` is `m`-strongly monotone (`0 < m`)
and `M`-Lipschitz (`0 < M`), and `ψ` is convex and lower semicontinuous, then for every `f : X`
there exists a unique `u` solving `IsSecondKindVISol K A ψ f u`. -/
theorem existsUnique_isSecondKindVISol (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {A : X → X} {m M : ℝ} (hm : 0 < m)
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    (hM : 0 < M) (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {ψ : X → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_lsc : LowerSemicontinuous ψ) (f : X) :
    ∃! u : X, IsSecondKindVISol K A ψ f u := by
  set L := M + m
  have hL : 0 < L := add_pos hM hm
  have hM_le_L : M ≤ L := le_add_of_nonneg_right hm.le
  set γ := m / L ^ 2
  have hγ : 0 < γ := div_pos hm (sq_pos_of_pos hL)
  let T : X → X := fun u ↦
    constrainedProximal K hne hcl hconv (fun v ↦ γ * ψ v) (hψ_conv.smul hγ.le)
      ((continuous_const_mul γ).comp_lowerSemicontinuous hψ_lsc
        fun _ _ h ↦ mul_le_mul_of_nonneg_left h hγ.le) (u - γ • (A u - f))
  have hratio_lt : m ^ 2 / L ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hL)).mpr
    (sq_lt_sq.mpr (by rw [abs_of_pos hm, abs_of_pos hL]; exact lt_add_of_pos_left m hM))
  have hrad_nonneg : 0 ≤ 1 - m ^ 2 / L ^ 2 := by linarith
  set q := Real.sqrt (1 - m ^ 2 / L ^ 2)
  have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hT_lip_norm (u v : X) : ‖T u - T v‖ ≤ q * ‖u - v‖ := by
    have hprox := norm_constrainedProximal_sub_le K hne hcl hconv (fun w ↦ γ * ψ w)
      (hψ_conv.smul hγ.le)
      ((continuous_const_mul γ).comp_lowerSemicontinuous hψ_lsc
        fun _ _ h ↦ mul_le_mul_of_nonneg_left h hγ.le) (u - γ • (A u - f)) (v - γ • (A v - f))
    rw [show (u - γ • (A u - f)) - (v - γ • (A v - f)) = (u - v) - γ • (A u - A v) by
      rw [smul_sub, smul_sub, smul_sub]; abel] at hprox
    have hexp : ‖(u - v) - γ • (A u - A v)‖ ^ 2 =
        ‖u - v‖ ^ 2 - 2 * γ * inner ℝ (A u - A v) (u - v) + γ ^ 2 * ‖A u - A v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
        real_inner_comm (u - v) (A u - A v)]; ring
    have hAlip_sq : ‖A u - A v‖ ^ 2 ≤ L ^ 2 * ‖u - v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _)
        ((hA_lip u v).trans (mul_le_mul_of_nonneg_right hM_le_L (norm_nonneg _))) 2).trans_eq
        (by ring)
    have hcoef : 1 - 2 * γ * m + γ ^ 2 * L ^ 2 = q ^ 2 := by
      rw [Real.sq_sqrt hrad_nonneg]; dsimp [γ]
      have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
      field_simp [hL2]; ring
    have hsq2 : ‖T u - T v‖ ^ 2 ≤ (q * ‖u - v‖) ^ 2 :=
      calc ‖T u - T v‖ ^ 2
          ≤ ‖(u - v) - γ • (A u - A v)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hprox 2
        _ = ‖u - v‖ ^ 2 - 2 * γ * inner ℝ (A u - A v) (u - v) + γ ^ 2 * ‖A u - A v‖ ^ 2 := hexp
        _ ≤ ‖u - v‖ ^ 2 - 2 * γ * (m * ‖u - v‖ ^ 2) + γ ^ 2 * (L ^ 2 * ‖u - v‖ ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left (hA_mono u v) (by positivity : 0 ≤ 2 * γ),
            mul_le_mul_of_nonneg_left hAlip_sq (sq_nonneg γ)]
        _ = (1 - 2 * γ * m + γ ^ 2 * L ^ 2) * ‖u - v‖ ^ 2 := by ring
        _ = (q * ‖u - v‖) ^ 2 := by rw [hcoef]; ring
    have hnonneg_rhs : 0 ≤ q * ‖u - v‖ := mul_nonneg hq_nonneg (norm_nonneg _)
    exact (abs_of_nonneg (norm_nonneg _)).symm.trans_le
      ((sq_le_sq.mp hsq2).trans_eq (abs_of_nonneg hnonneg_rhs))
  have hq_lt_one : q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hrad_nonneg
      (sub_lt_self 1 (div_pos (sq_pos_of_pos hm) (sq_pos_of_pos hL)))
  have hcontract : ContractingWith ⟨q, hq_nonneg⟩ T :=
    ⟨NNReal.coe_lt_coe.mp hq_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hT_lip_norm u v⟩
  exact ⟨hcontract.fixedPoint T,
    (isSecondKindVISol_iff_eq_constrainedProximal K hne hcl hconv A ψ hψ_conv hψ_lsc f hγ
      (hcontract.fixedPoint T)).mpr hcontract.fixedPoint_isFixedPt.symm,
    fun u hu ↦ hcontract.fixedPoint_unique
      ((isSecondKindVISol_iff_eq_constrainedProximal K hne hcl hconv A ψ hψ_conv hψ_lsc f hγ u).mp
        hu).symm⟩

/-- **Sofonea–Matei existence and uniqueness theorem for elliptic quasivariational inequalities**:
if `K` is nonempty, closed, and convex in a real Hilbert space `X`, `A` is `m`-strongly monotone
(`0 < m`) and `M`-Lipschitz (`0 < M`), `j η` is convex and lower semicontinuous for every `η : X`,
`j` satisfies the four-point cross-difference condition with constant `0 ≤ α`, and `α < m`, then
for every `f : X` there exists a unique `u` solving `IsQuasivariationalSol K A j f u`. -/
theorem existsUnique_isQuasivariationalSol (K : Set X) (hne : K.Nonempty) (hcl : IsClosed K)
    (hconv : Convex ℝ K) {A : X → X} {m M : ℝ} (hm : 0 < m)
    (hA_mono : ∀ u v : X, m * ‖u - v‖ ^ 2 ≤ inner ℝ (A u - A v) (u - v))
    (hM : 0 < M) (hA_lip : ∀ u v : X, ‖A u - A v‖ ≤ M * ‖u - v‖)
    {j : X → X → ℝ} (hj_conv : ∀ η : X, ConvexOn ℝ Set.univ (j η))
    (hj_lsc : ∀ η : X, LowerSemicontinuous (j η)) {α : ℝ} (hα : 0 ≤ α)
    (hj_lip : ∀ η₁ η₂ v₁ v₂ : X,
      j η₁ v₂ - j η₁ v₁ + j η₂ v₁ - j η₂ v₂ ≤ α * ‖η₁ - η₂‖ * ‖v₁ - v₂‖)
    (hsmall : α < m) (f : X) :
    ∃! u : X, IsQuasivariationalSol K A j f u := by
  have hex (η : X) :=
    existsUnique_isSecondKindVISol K hne hcl hconv hm hA_mono hM hA_lip (hj_conv η) (hj_lsc η) f
  let Λ : X → X := fun η ↦ (hex η).choose
  have hΛ_sol (η : X) : IsSecondKindVISol K A (j η) f (Λ η) := (hex η).choose_spec.1
  have hqvi_iff (u : X) : IsQuasivariationalSol K A j f u ↔ Function.IsFixedPt Λ u :=
    ⟨fun hu ↦ ((hex u).choose_spec.2 u hu).symm, fun h ↦ by
      have hsol := hΛ_sol u; rw [h] at hsol; exact hsol⟩
  have hΛ_lip (η₁ η₂ : X) : ‖Λ η₁ - Λ η₂‖ ≤ (α / m) * ‖η₁ - η₂‖ := by
    set u₁ := Λ η₁
    set u₂ := Λ η₂
    have h1 := (hΛ_sol η₁).inner_le (hΛ_sol η₂).mem
    have h2 := (hΛ_sol η₂).inner_le (hΛ_sol η₁).mem
    change inner ℝ f (u₂ - u₁) ≤ inner ℝ (A u₁) (u₂ - u₁) + j η₁ u₂ - j η₁ u₁ at h1
    change inner ℝ f (u₁ - u₂) ≤ inner ℝ (A u₂) (u₁ - u₂) + j η₂ u₁ - j η₂ u₂ at h2
    have hf_sum : inner ℝ f (u₂ - u₁) + inner ℝ f (u₁ - u₂) = 0 := by
      rw [← inner_add_right, sub_add_sub_cancel, sub_self, inner_zero_right]
    have hA_sum :
        inner ℝ (A u₁) (u₂ - u₁) + inner ℝ (A u₂) (u₁ - u₂) =
          -inner ℝ (A u₁ - A u₂) (u₁ - u₂) := by
      rw [show u₂ - u₁ = -(u₁ - u₂) from (neg_sub u₁ u₂).symm, inner_neg_right, inner_sub_left]
      ring
    have hprod : m * ‖u₁ - u₂‖ ^ 2 ≤ α * ‖η₁ - η₂‖ * ‖u₁ - u₂‖ := by
      linarith [hA_mono u₁ u₂, hj_lip η₁ η₂ u₁ u₂]
    exact le_of_sq_le_mul_of_nonneg (norm_nonneg _)
      (mul_nonneg (div_nonneg hα hm.le) (norm_nonneg _))
      (((le_div_iff₀' hm).mpr hprod).trans_eq (by field_simp [hm.ne']))
  have hcontract : ContractingWith ⟨α / m, div_nonneg hα hm.le⟩ Λ :=
    ⟨NNReal.coe_lt_coe.mp ((div_lt_one hm).mpr hsmall),
      LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hΛ_lip η₁ η₂⟩
  exact ⟨hcontract.fixedPoint Λ, (hqvi_iff _).mpr hcontract.fixedPoint_isFixedPt,
    fun u hu ↦ hcontract.fixedPoint_unique ((hqvi_iff u).mp hu)⟩

end SofoneaMatei

end PaperLib.Variational.Quasivariational
