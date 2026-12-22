module

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.SaddleSystem
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Mesh Packing Bounds and Local Multivariate Polynomial Interpolation

Scattered-data mesh packing bounds and local polynomial interpolation stability and error
estimates on finite stencils in Euclidean space.

## Main declarations

* **Mesh packing (`Metric`)**: `Metric.separationRadius_le_fillDistance`,
  `Metric.fillDistance_le_sup_infDist_add`, `Metric.fillDistance_le_sup_infDist_add_of_nonempty`,
  `Metric.fillDistance_le_sup'_infDist_add`, `Metric.finset_card_filter_ball_le`,
  `Metric.card_subsets_ball_le`, `Metric.card_injOn_subsets_ball_le`.
* **Stencil interpolation (`Shepard`)**: `Shepard.stencilBarycenter`,
  `Shepard.norm_sub_stencilBarycenter_le`, `Shepard.norm_sub_stencilBarycenter_le_infDist_add_diam`,
  `Shepard.pointEvalLM`, `Shepard.IsStencilUnisolvent`,
  `Shepard.isStencilUnisolvent_iff_isPolyUnisolventOn`, `Shepard.polyInterp`.
* **Scaled Vandermonde & Lebesgue bound (`Shepard`)**: `Shepard.scaledVandermonde`,
  `Shepard.isStencilUnisolvent_of_minSingularValue_pos`, `Shepard.basisBallBound`,
  `Shepard.lebesgueBound`, `Shepard.abs_polyInterp_le_lebesgueBound`,
  `Shepard.one_le_lebesgueBound`.
* **Multivariate Taylor & $C^{d+1}$ error (`Shepard`)**: `Shepard.supNormOn`,
  `Shepard.derivSeminorm`, `Shepard.iteratedFDeriv_single_eq_coordinateDeriv`,
  `Shepard.taylorPoly`, `Shepard.taylorPoly_mem_euclideanPolySubspace`,
  `Shepard.abs_sub_taylorPoly_le_closedBall`, `Shepard.abs_sub_taylorPoly_le_ball`,
  `Shepard.localInterpConst`, `Shepard.abs_sub_polyInterp_le_closedBall`,
  `Shepard.abs_sub_polyInterp_le_ball`.
* **Witnesses (`Shepard`)**: `Shepard.isStencilUnisolvent_triangle_fin_two`,
  `Shepard.not_isStencilUnisolvent_collinear_fin_two`,
  `Shepard.separationRadius_le_fillDistance_witness`.

## References

* Hengjun Xu, Takashi Goda, *Constructive quasi-uniform sequences over triangles*,
  arXiv:2511.07909 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Function Matrix Filter
open scoped InnerProductSpace Topology ContDiff

/-! ### 1. Connected-domain separation vs fill distance and Euclidean ball packing -/

namespace Metric

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- On a preconnected bounded domain $\Omega$, the separation radius of any nontrivial subset
$X \subseteq \overline{\Omega}$ is at most the fill distance $h_{X,\Omega}$. -/
theorem separationRadius_le_fillDistance {X Ω : Set E} (hΩ : IsPreconnected Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hX_sub : X ⊆ closure Ω) (hX_nt : X.Nontrivial) :
    separationRadius X ≤ fillDistance X Ω := by
  rcases (separationRadius_nonneg X).eq_or_lt with hq0 | hq_pos
  · rw [← hq0]; exact fillDistance_nonneg X Ω
  obtain ⟨xa, hxa, xb, hxb, hne⟩ := hX_nt
  have hbdd : BddBelow ((fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2}) :=
    ⟨0, by rintro _ ⟨p, -, rfl⟩; exact dist_nonneg⟩
  have h2q : ∀ xc ∈ X, xc ≠ xa → 2 * separationRadius X ≤ dist xa xc := fun xc hxc hca ↦ by
    have hm : dist xa xc ∈ (fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2} :=
      ⟨(⟨xa, hxa⟩, ⟨xc, hxc⟩), fun h ↦ hca (congrArg Subtype.val h).symm, rfl⟩
    rw [separationRadius_def, ← mul_assoc]; norm_num; exact csInf_le hbdd hm
  set q := separationRadius X
  have hU_meet : (Ω ∩ Metric.ball xa q).Nonempty := by
    rw [Set.inter_comm]
    exact (mem_closure_iff_nhds.mp (hX_sub hxa)) (Metric.ball xa q) (Metric.ball_mem_nhds xa hq_pos)
  obtain ⟨y, hyB, hyΩ⟩ := (mem_closure_iff_nhds.mp (hX_sub hxb))
    (Metric.ball xb (dist xa xb - q))
    (Metric.ball_mem_nhds xb (by linarith [h2q xb hxb hne.symm]))
  have hyV : y ∈ (Metric.closedBall xa q)ᶜ := by
    rw [Metric.mem_ball] at hyB; rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
    have htri := dist_triangle xa y xb; rw [dist_comm xa y] at htri; linarith
  have hnot_sub : ¬ Ω ⊆ Metric.ball xa q ∪ (Metric.closedBall xa q)ᶜ := fun hsub ↦ by
    obtain ⟨w, -, hwU, hwV⟩ := hΩ (Metric.ball xa q) (Metric.closedBall xa q)ᶜ
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hsub hU_meet ⟨y, hyΩ, hyV⟩
    exact hwV (Metric.ball_subset_closedBall hwU)
  obtain ⟨p, hpΩ, hpUV⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_union, not_or] at hpUV
  have hpa : dist p xa = q := le_antisymm
    (by by_contra hlt; exact hpUV.2 (Set.mem_compl (by simpa [Metric.mem_closedBall] using hlt)))
    (by simpa [Metric.mem_ball] using hpUV.1)
  have hp_ge : ∀ xc ∈ X, q ≤ dist p xc := fun xc hxc ↦ by
    rcases eq_or_ne xc xa with rfl | hca
    · exact hpa.ge
    · have htri := dist_triangle xa p xc; rw [dist_comm xa p, hpa] at htri
      linarith [h2q xc hxc hca]
  exact ((Metric.le_infDist ⟨xa, hxa⟩).mpr hp_ge).trans (Metric.le_fillDistance_of_mem hΩ_bdd hpΩ)

/-- Certified grid fill-distance bound: if every point of $\Omega$ lies within distance $\delta_G$
of a nonempty covering set $G$ with bounded `infDist` to $X$, then
$h_{X,\Omega} \le \sup_{g \in G} \mathrm{dist}(g, X) + \delta_G$. -/
theorem fillDistance_le_sup_infDist_add {X G Ω : Set E} {δG : ℝ}
    (hG : G.Nonempty) (hδG : 0 ≤ δG) (hcov : ∀ z ∈ Ω, Metric.infDist z G ≤ δG)
    (hbdd : BddAbove ((fun g ↦ Metric.infDist g X) '' G)) :
    fillDistance X Ω ≤ sSup ((fun g ↦ Metric.infDist g X) '' G) + δG := by
  have hsup_nonneg : 0 ≤ sSup ((fun g ↦ Metric.infDist g X) '' G) := by
    obtain ⟨g₀, hg₀⟩ := hG; exact Metric.infDist_nonneg.trans (le_csSup hbdd ⟨g₀, hg₀, rfl⟩)
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ
  · simpa [fillDistance_empty_right] using add_nonneg hsup_nonneg hδG
  rw [fillDistance_def]; refine csSup_le (hΩ.image _) ?_; rintro _ ⟨z, hz, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hg, hzg⟩ := (Metric.infDist_lt_iff hG).mp (lt_add_of_le_of_pos (hcov z hz) hε)
  have htri : Metric.infDist z X ≤ Metric.infDist g X + dist z g :=
    Metric.infDist_le_infDist_add_dist
  linarith [le_csSup hbdd ⟨g, hg, rfl⟩]

/-- Nonempty-domain variant of `Metric.fillDistance_le_sup_infDist_add` deriving `0 ≤ δ_G`
automatically from `Ω.Nonempty`. -/
theorem fillDistance_le_sup_infDist_add_of_nonempty {X G Ω : Set E} {δG : ℝ}
    (hG : G.Nonempty) (hΩ : Ω.Nonempty) (hcov : ∀ z ∈ Ω, Metric.infDist z G ≤ δG)
    (hbdd : BddAbove ((fun g ↦ Metric.infDist g X) '' G)) :
    fillDistance X Ω ≤ sSup ((fun g ↦ Metric.infDist g X) '' G) + δG := by
  obtain ⟨z₀, hz₀⟩ := hΩ
  exact fillDistance_le_sup_infDist_add hG (Metric.infDist_nonneg.trans (hcov z₀ hz₀)) hcov hbdd

/-- Certified finite-grid fill-distance bound expressed using `Finset.sup'`. -/
theorem fillDistance_le_sup'_infDist_add {X Ω : Set E} {G : Finset E} {δG : ℝ}
    (hG : G.Nonempty) (hδG : 0 ≤ δG) (hcov : ∀ z ∈ Ω, Metric.infDist z (G : Set E) ≤ δG) :
    fillDistance X Ω ≤ G.sup' hG (fun g ↦ Metric.infDist g X) + δG := by
  have hG_coe : (G : Set E).Nonempty := Finset.coe_nonempty.mpr hG
  have h_eq : sSup ((fun g ↦ Metric.infDist g X) '' (G : Set E)) =
      G.sup' hG (fun g ↦ Metric.infDist g X) := by
    refine le_antisymm (csSup_le (hG_coe.image _) ?_) ?_
    · rintro _ ⟨g, hg, rfl⟩; exact Finset.le_sup' (fun g ↦ Metric.infDist g X) hg
    · obtain ⟨g₀, hg₀, hsup⟩ := Finset.exists_mem_eq_sup' hG (fun g ↦ Metric.infDist g X)
      rw [hsup]; exact le_csSup (G.finite_toSet.image _).bddAbove ⟨g₀, hg₀, rfl⟩
  rw [← h_eq]
  exact fillDistance_le_sup_infDist_add hG_coe hδG hcov (G.finite_toSet.image _).bddAbove

end PseudoMetricSpace

section EuclideanPacking

/-- Euclidean ball-packing cardinality bound: for a finite node set $X \subset \mathbb{R}^s$
with $q_X > 0$ and radius $R \ge 0$, at most $(1 + R / q_X)^s$ nodes lie in `Metric.ball x R`. -/
theorem finset_card_filter_ball_le {s : ℕ} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (hq : 0 < separationRadius (X : Set (EuclideanSpace ℝ (Fin s))))
    (x : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R)
    [DecidablePred fun y ↦ y ∈ Metric.ball x R] :
    ((X.filter fun y ↦ y ∈ Metric.ball x R).card : ℝ) ≤
      (1 + R / separationRadius (X : Set (EuclideanSpace ℝ (Fin s)))) ^ s := by
  cases s with
  | zero => simpa using Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
  | succ n =>
    set q := separationRadius (X : Set (EuclideanSpace ℝ (Fin (n + 1))))
    set S := X.filter fun y ↦ y ∈ Metric.ball x R
    have hdisj : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        (fun y ↦ Metric.ball y q) := fun y₁ hy₁ y₂ hy₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro z hz₁ hz₂
      rw [Metric.mem_ball, dist_comm] at hz₁ hz₂
      exact hne ((subsingleton_inter_ball_separationRadius (X : Set _) z)
        ⟨(Finset.mem_filter.mp hy₁).1, Metric.mem_ball.mpr hz₁⟩
        ⟨(Finset.mem_filter.mp hy₂).1, Metric.mem_ball.mpr hz₂⟩)
    have hsub : (⋃ y ∈ S, Metric.ball y q) ⊆ Metric.ball x (R + q) := fun z hz ↦ by
      simp only [Set.mem_iUnion, exists_prop] at hz; obtain ⟨y, hyS, hyz⟩ := hz
      have hyx : dist y x < R := Metric.mem_ball.mp (Finset.mem_filter.mp hyS).2
      have hzy : dist z y < q := Metric.mem_ball.mp hyz
      exact Metric.mem_ball.mpr
        ((dist_triangle z y x).trans_lt ((add_lt_add hzy hyx).trans_eq (add_comm q R)))
    have hvol_le : ∑ y ∈ S, volume (Metric.ball y q) ≤ volume (Metric.ball x (R + q)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]; exact measure_mono hsub
    have hC_pos : 0 < √Real.pi ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) / 2 + 1) := by
      have : 0 < Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    simp_rw [EuclideanSpace.volume_ball (Fin (n + 1)), Fintype.card_fin] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_le
    have hpow_le := (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hC_pos).ne'
      ENNReal.ofReal_ne_top).mp hvol_le
    have hpow_real : (S.card : ℝ) * q ^ (n + 1) ≤ (R + q) ^ (n + 1) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hq.le,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_pow (by linarith)] at hpow_le
      exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) _)).mp hpow_le
    calc (S.card : ℝ) ≤ (R + q) ^ (n + 1) / q ^ (n + 1) :=
          (le_div_iff₀ (pow_pos hq (n + 1))).mpr hpow_real
      _ = ((R + q) / q) ^ (n + 1) := (div_pow (R + q) q (n + 1)).symm
      _ = (1 + R / q) ^ (n + 1) := by congr 1; field_simp; ring

/-- Upper bound on the number of distinct $m$-element subsets of $X$ contained in
`Metric.ball x R` in terms of the Euclidean ball-packing bound. -/
theorem card_subsets_ball_le {s m : ℕ} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (hq : 0 < separationRadius (X : Set (EuclideanSpace ℝ (Fin s))))
    (x : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Finset (EuclideanSpace ℝ (Fin s))))
    (hF : ∀ τ ∈ F, τ ⊆ X ∧ τ.card = m ∧ ∀ y ∈ τ, y ∈ Metric.ball x R) :
    F.card ≤ (Nat.floor
      ((1 + R / separationRadius (X : Set (EuclideanSpace ℝ (Fin s)))) ^ s)).choose m := by
  classical
  let S := X.filter fun y ↦ y ∈ Metric.ball x R
  have hF_sub : F ⊆ S.powersetCard m := fun τ hτ ↦ by
    obtain ⟨hτX, hτcard, hτball⟩ := hF τ hτ
    exact Finset.mem_powersetCard.mpr
      ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨hτX hy, hτball y hy⟩, hτcard⟩
  have hS_le : S.card ≤
      Nat.floor ((1 + R / separationRadius (X : Set (EuclideanSpace ℝ (Fin s)))) ^ s) := by
    rw [Nat.le_floor_iff (pow_nonneg (by positivity) _)]; exact finset_card_filter_ball_le X hq x hR
  exact (Finset.card_le_card hF_sub).trans
    ((Finset.card_powersetCard m S).symm ▸ Nat.choose_le_choose m hS_le)

/-- Injective-family specialization of `Metric.card_subsets_ball_le` for a finite index set `J`. -/
theorem card_injOn_subsets_ball_le {s m : ℕ} {κ : Type*} (X : Finset (EuclideanSpace ℝ (Fin s)))
    (hq : 0 < separationRadius (X : Set (EuclideanSpace ℝ (Fin s))))
    (x : EuclideanSpace ℝ (Fin s)) {R : ℝ} (hR : 0 ≤ R)
    (J : Finset κ) (τ : κ → Finset (EuclideanSpace ℝ (Fin s)))
    (hinj : Set.InjOn τ (J : Set κ))
    (hτ : ∀ j ∈ J, τ j ⊆ X ∧ (τ j).card = m ∧ ∀ y ∈ τ j, y ∈ Metric.ball x R) :
    J.card ≤ (Nat.floor
      ((1 + R / separationRadius (X : Set (EuclideanSpace ℝ (Fin s)))) ^ s)).choose m := by
  classical
  rw [← Finset.card_image_of_injOn hinj]; refine card_subsets_ball_le X hq x hR (J.image τ) ?_
  rintro _ hmem; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem; exact hτ j hj

end EuclideanPacking

end Metric

/-! ### 2. Unisolvent polynomial interpolation on finite stencils -/

namespace Shepard

section StencilBarycenter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Barycenter $a_\tau = |\tau|^{-1} \sum_{y \in \tau} y$ of a finite stencil $\tau$. -/
noncomputable def stencilBarycenter (τ : Finset E) : E := (τ.card : ℝ)⁻¹ • ∑ y ∈ τ, y

/-- Definitional unfolding of `Shepard.stencilBarycenter`. -/
theorem stencilBarycenter_def (τ : Finset E) :
    stencilBarycenter τ = (τ.card : ℝ)⁻¹ • ∑ y ∈ τ, y := rfl

/-- The barycenter of an empty stencil is `0`. -/
@[simp, grind =]
theorem stencilBarycenter_empty : stencilBarycenter (∅ : Finset E) = 0 := by
  simp [stencilBarycenter_def]

/-- If every node of a nonempty stencil $\tau$ lies within distance $R$ of $z$, then so does
`stencilBarycenter τ`. -/
theorem norm_sub_stencilBarycenter_le {τ : Finset E} (hτ : τ.Nonempty) {z : E} {R : ℝ}
    (hR : ∀ y ∈ τ, ‖z - y‖ ≤ R) : ‖z - stencilBarycenter τ‖ ≤ R := by
  have hc : (0 : ℝ) < τ.card := Nat.cast_pos.mpr hτ.card_pos
  have hz_eq : z = (τ.card : ℝ)⁻¹ • ∑ _y ∈ τ, z := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [stencilBarycenter_def]; conv_lhs => rw [hz_eq, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  calc (τ.card : ℝ)⁻¹ * ‖∑ y ∈ τ, (z - y)‖
      ≤ (τ.card : ℝ)⁻¹ * ∑ y ∈ τ, ‖z - y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
    _ ≤ (τ.card : ℝ)⁻¹ * ∑ _y ∈ τ, R :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hR) (inv_nonneg.mpr hc.le)
    _ = R := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Distance from any point $z$ to the barycenter of a nonempty finite stencil $\tau$ is at most
`Metric.infDist z τ + Metric.diam τ`. -/
theorem norm_sub_stencilBarycenter_le_infDist_add_diam {τ : Finset E} (hτ : τ.Nonempty) (z : E) :
    ‖z - stencilBarycenter τ‖ ≤ Metric.infDist z (τ : Set E) + Metric.diam (τ : Set E) := by
  refine norm_sub_stencilBarycenter_le hτ fun y hy ↦ ?_; rw [← dist_eq_norm]
  have hinf : dist z y - Metric.diam (τ : Set E) ≤ Metric.infDist z (τ : Set E) := by
    refine (Metric.le_infDist hτ).mpr fun w hw ↦ ?_
    have hdiam := Metric.dist_le_diam_of_mem τ.finite_toSet.isBounded hw hy
    linarith [dist_triangle z w y]
  linarith

end StencilBarycenter

section PolynomialInterpolation

/-- Point-evaluation linear functional $f \mapsto f(y)$ on functions `E → ℝ`. -/
def pointEvalLM {E : Type*} (y : E) : (E → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj y

/-- Definitional unfolding of `Shepard.pointEvalLM`. -/
theorem pointEvalLM_def {E : Type*} (y : E) : pointEvalLM y = LinearMap.proj y := rfl

/-- Evaluation formula for `Shepard.pointEvalLM`. -/
@[simp, grind =]
theorem pointEvalLM_apply {E : Type*} (y : E) (f : E → ℝ) : pointEvalLM y f = f y := rfl

/-- A finite stencil $\tau \subset \mathbb{R}^s$ is unisolvent for polynomials of total degree at
most $d$ if point evaluation on $\tau$ is bijective on `RadialBasis.euclideanPolySubspace s d`. -/
def IsStencilUnisolvent (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s))) : Prop :=
  Submodule.IsUnisolvent (RadialBasis.euclideanPolySubspace s d) (fun y : τ ↦ pointEvalLM y.val)

/-- Definitional unfolding of `Shepard.IsStencilUnisolvent`. -/
theorem isStencilUnisolvent_def (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    IsStencilUnisolvent s d τ =
      Submodule.IsUnisolvent (RadialBasis.euclideanPolySubspace s d)
        (fun y : τ ↦ pointEvalLM y.val) := rfl

/-- Equivalence characterization of `Shepard.IsStencilUnisolvent`. -/
@[grind =]
theorem isStencilUnisolvent_iff {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))} :
    IsStencilUnisolvent s d τ ↔
      Submodule.IsUnisolvent (RadialBasis.euclideanPolySubspace s d)
        (fun y : τ ↦ pointEvalLM y.val) := Iff.rfl

/-- Any unisolvent stencil for degree-$d$ polynomials in $\mathbb{R}^s$ has cardinality
$\binom{s + d}{d}$. -/
theorem IsStencilUnisolvent.card_eq {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (h : IsStencilUnisolvent s d τ) : τ.card = (s + d).choose d := by
  have hfin := h.finrank_eq
  rw [RadialBasis.finrank_euclideanPolySubspace, Fintype.card_coe] at hfin; exact hfin.symm

/-- A unisolvent stencil is polynomially unisolvent in the sense of
`RadialBasis.IsPolyUnisolventOn`. -/
theorem IsStencilUnisolvent.isPolyUnisolventOn {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (h : IsStencilUnisolvent s d τ) : RadialBasis.IsPolyUnisolventOn s d (fun y : τ ↦ y.val) :=
  fun _ hp hvan ↦ h.eq_of_forall_apply_eq hp (zero_mem _) fun y ↦ hvan y

/-- Equivalence between `Shepard.IsStencilUnisolvent` and `RadialBasis.IsPolyUnisolventOn` paired
with the dimension-matching cardinality $\binom{s + d}{d}$. -/
theorem isStencilUnisolvent_iff_isPolyUnisolventOn {s d : ℕ}
    {τ : Finset (EuclideanSpace ℝ (Fin s))} :
    IsStencilUnisolvent s d τ ↔
      RadialBasis.IsPolyUnisolventOn s d (fun y : τ ↦ y.val) ∧ τ.card = (s + d).choose d := by
  refine ⟨fun h ↦ ⟨h.isPolyUnisolventOn, h.card_eq⟩, fun ⟨huni, hcard⟩ ↦ ?_⟩
  have hfin : Module.Finite ℝ (RadialBasis.euclideanPolySubspace s d) :=
    Module.Finite.of_basis (RadialBasis.euclideanPolyBasis s d)
  have hdim : Module.finrank ℝ (RadialBasis.euclideanPolySubspace s d) = Fintype.card τ := by
    rw [RadialBasis.finrank_euclideanPolySubspace, Fintype.card_coe, hcard]
  rw [isStencilUnisolvent_iff, Submodule.isUnisolvent_iff_forall_eq_zero _ hdim]
  exact fun p hp hvan ↦ huni p hp fun y ↦ hvan y

/-- Local degree-$d$ polynomial interpolant of $f$ on a stencil $\tau$, returning the unique Ciarlet
nodal interpolant when `IsStencilUnisolvent s d τ` holds and `0` otherwise. -/
noncomputable def polyInterp (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → ℝ) : EuclideanSpace ℝ (Fin s) → ℝ := by
  classical
  exact if h : IsStencilUnisolvent s d τ then h.nodalInterpolant f else 0

/-- Simplification of `Shepard.polyInterp` on a unisolvent stencil. -/
theorem polyInterp_of_isStencilUnisolvent {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (h : IsStencilUnisolvent s d τ) (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    polyInterp s d τ f = h.nodalInterpolant f := by
  classical
  simp [polyInterp, h]

/-- Outside unisolvent stencils, `Shepard.polyInterp` evaluates to `0`. -/
theorem polyInterp_of_not_isStencilUnisolvent {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (h : ¬ IsStencilUnisolvent s d τ) (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    polyInterp s d τ f = 0 := by
  classical
  simp [polyInterp, h]

/-- Every local interpolant `polyInterp s d τ f` belongs to
`RadialBasis.euclideanPolySubspace s d`. -/
theorem polyInterp_mem (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    polyInterp s d τ f ∈ RadialBasis.euclideanPolySubspace s d := by
  by_cases h : IsStencilUnisolvent s d τ
  · rw [polyInterp_of_isStencilUnisolvent h]; exact h.nodalInterpolant_mem f
  · rw [polyInterp_of_not_isStencilUnisolvent h]; exact zero_mem _

/-- Nodal interpolation property on a unisolvent stencil. -/
@[simp]
theorem polyInterp_apply_of_mem {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (h : IsStencilUnisolvent s d τ) (f : EuclideanSpace ℝ (Fin s) → ℝ)
    {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ τ) : polyInterp s d τ f y = f y := by
  rw [polyInterp_of_isStencilUnisolvent h]; exact h.apply_nodalInterpolant f ⟨y, hy⟩

/-- Exact reproduction of polynomials in `RadialBasis.euclideanPolySubspace s d`. -/
theorem polyInterp_eq_self_of_mem {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    (h : IsStencilUnisolvent s d τ) {p : EuclideanSpace ℝ (Fin s) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace s d) : polyInterp s d τ p = p := by
  rw [polyInterp_of_isStencilUnisolvent h]; exact h.nodalInterpolant_of_mem hp

/-- Congruence of `polyInterp` for functions agreeing on the stencil nodes. -/
theorem polyInterp_congr {s d : ℕ} {τ : Finset (EuclideanSpace ℝ (Fin s))}
    {f g : EuclideanSpace ℝ (Fin s) → ℝ} (hfg : ∀ y ∈ τ, f y = g y) :
    polyInterp s d τ f = polyInterp s d τ g := by
  by_cases h : IsStencilUnisolvent s d τ
  · rw [polyInterp_of_isStencilUnisolvent h, polyInterp_of_isStencilUnisolvent h]
    refine h.eq_of_forall_apply_eq (h.nodalInterpolant_mem f) (h.nodalInterpolant_mem g) fun y ↦ ?_
    change pointEvalLM y.val (h.nodalInterpolant f) = pointEvalLM y.val (h.nodalInterpolant g)
    rw [h.apply_nodalInterpolant f y, h.apply_nodalInterpolant g y]; exact hfg y.val y.property
  · rw [polyInterp_of_not_isStencilUnisolvent h, polyInterp_of_not_isStencilUnisolvent h]

/-- Additivity of `Shepard.polyInterp`. -/
@[simp, grind =]
theorem polyInterp_add (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (f g : EuclideanSpace ℝ (Fin s) → ℝ) :
    polyInterp s d τ (f + g) = polyInterp s d τ f + polyInterp s d τ g := by
  by_cases h : IsStencilUnisolvent s d τ <;>
    simp [polyInterp_of_isStencilUnisolvent, polyInterp_of_not_isStencilUnisolvent, h]

/-- Subtractivity of `Shepard.polyInterp`. -/
@[simp, grind =]
theorem polyInterp_sub (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (f g : EuclideanSpace ℝ (Fin s) → ℝ) :
    polyInterp s d τ (f - g) = polyInterp s d τ f - polyInterp s d τ g := by
  by_cases h : IsStencilUnisolvent s d τ <;>
    simp [polyInterp_of_isStencilUnisolvent, polyInterp_of_not_isStencilUnisolvent, h]

/-- Scalar homogeneity of `Shepard.polyInterp`. -/
@[simp, grind =]
theorem polyInterp_smul (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin s) → ℝ) :
    polyInterp s d τ (c • f) = c • polyInterp s d τ f := by
  by_cases h : IsStencilUnisolvent s d τ <;>
    simp [polyInterp_of_isStencilUnisolvent, polyInterp_of_not_isStencilUnisolvent, h]

/-- `Shepard.polyInterp` vanishes on the zero function. -/
@[simp, grind =]
theorem polyInterp_zero (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    polyInterp s d τ 0 = 0 := by
  by_cases h : IsStencilUnisolvent s d τ <;>
    simp [polyInterp_of_isStencilUnisolvent, polyInterp_of_not_isStencilUnisolvent, h]

/-- Every local polynomial interpolant is $C^\infty$ smooth on $\mathbb{R}^s$. -/
theorem contDiff_polyInterp (s d : ℕ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (f : EuclideanSpace ℝ (Fin s) → ℝ) : ContDiff ℝ ∞ (polyInterp s d τ f) :=
  RadialBasis.contDiff_of_mem_euclideanPolySubspace (polyInterp_mem s d τ f) ∞

end PolynomialInterpolation

/-! ### 3. Scaled Vandermonde matrix, singular values, and uniform Lebesgue bound -/

section ScaledVandermonde

/-- Scaled Vandermonde matrix $V_{y,k} = b_k(h^{-1}(y - a))$ of a basis `B` of
`RadialBasis.euclideanPolySubspace s d` at stencil nodes `y ∈ τ`. -/
noncomputable def scaledVandermonde {s d : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) (h : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    Matrix τ ιB ℝ :=
  Matrix.of fun y k ↦ (B k : EuclideanSpace ℝ (Fin s) → ℝ) (h⁻¹ • (y.val - a))

/-- Definitional unfolding of `Shepard.scaledVandermonde`. -/
theorem scaledVandermonde_def {s d : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) (h : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s))) :
    scaledVandermonde B a h τ =
      Matrix.of fun y k ↦ (B k : EuclideanSpace ℝ (Fin s) → ℝ) (h⁻¹ • (y.val - a)) := rfl

/-- Entry formula for `Shepard.scaledVandermonde`. -/
@[simp, grind =]
theorem scaledVandermonde_apply {s d : ℕ} {ιB : Type*}
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) (h : ℝ) (τ : Finset (EuclideanSpace ℝ (Fin s)))
    (y : τ) (k : ιB) :
    scaledVandermonde B a h τ y k = (B k : EuclideanSpace ℝ (Fin s) → ℝ) (h⁻¹ • (y.val - a)) := rfl

private lemma card_basis_eq_choose {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) :
    Fintype.card ιB = (s + d).choose d := by
  rw [← Module.finrank_eq_card_basis B, RadialBasis.finrank_euclideanPolySubspace]

private def euclideanSpaceCongr {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) :
    EuclideanSpace ℝ ι₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι₂ where
  toFun x := WithLp.toLp 2 (x ∘ e.symm); invFun y := WithLp.toLp 2 (y ∘ e)
  left_inv x := by ext i; simp
  right_inv y := by ext j; simp
  map_add' x₁ x₂ := by ext j; simp
  map_smul' c x := by ext j; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)

private lemma singularValues_submatrix_equiv {ι₁ ι₂ ι₁' ι₂' : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₁'] [Fintype ι₂'] [DecidableEq ι₂] [DecidableEq ι₂']
    (A : Matrix ι₁ ι₂ ℝ) (e₁ : ι₁ ≃ ι₁') (e₂ : ι₂ ≃ ι₂') :
    (A.submatrix e₁.symm e₂.symm).toEuclideanLin.singularValues =
      A.toEuclideanLin.singularValues := by
  let U₁ := euclideanSpaceCongr e₁; let U₂ := euclideanSpaceCongr e₂
  have hcomp : (A.submatrix e₁.symm e₂.symm).toEuclideanLin =
      U₁.toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ U₂.symm.toLinearMap := by
    ext x i'; simp only [toLpLin_apply, LinearMap.comp_apply, submatrix_apply, mulVec, dotProduct]
    exact (Fintype.sum_equiv e₂ _ _ fun j ↦ by rw [e₂.symm_apply_apply]; rfl).symm
  rw [hcomp]
  have h1 : (U₁.toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ U₂.symm.toLinearMap).singularValues =
      (A.toEuclideanLin ∘ₗ U₂.symm.toLinearMap).singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ by
      simp [U₁.norm_map (A.toEuclideanLin (U₂.symm x))]
  rw [h1, ← LinearMap.singularValues_adjoint, LinearMap.adjoint_comp]
  have hadj : LinearMap.adjoint U₂.symm.toLinearMap = U₂.toLinearMap := by
    apply LinearMap.ext; intro x; apply ext_inner_left ℝ; intro y
    rw [LinearMap.adjoint_inner_right]; simpa using (U₂.inner_map_map (U₂.symm y) x).symm
  have h2 : (LinearMap.adjoint U₂.symm.toLinearMap ∘ₗ
      LinearMap.adjoint A.toEuclideanLin).singularValues =
      (LinearMap.adjoint A.toEuclideanLin).singularValues :=
    LinearMap.singularValues_eq_of_norm_apply_eq fun y ↦ by
      rw [LinearMap.comp_apply, hadj]; exact U₂.norm_map _
  rw [h2, LinearMap.singularValues_adjoint]

private lemma isUnit_of_injective_toEuclideanLin {m : ℕ} (V' : Matrix (Fin m) (Fin m) ℝ)
    (hV'_inj : Function.Injective V'.toEuclideanLin) : IsUnit V' := by
  have hbij : Function.Bijective V'.toEuclideanLin :=
    ⟨hV'_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hV'_inj⟩
  have hmul_bij : Function.Bijective V'.mulVecLin := by
    have hV'eq : V'.toEuclideanLin = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
        V'.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap := rfl
    rw [hV'eq] at hbij
    exact (Function.Bijective.of_comp_iff _ (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).bijective).mp
      ((Function.Bijective.of_comp_iff'
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.bijective _).mp hbij)
  let e := LinearEquiv.ofBijective V'.mulVecLin hmul_bij
  let W : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ e.symm (Pi.single j 1) i
  have hVW : V' * W = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; change (e (e.symm (Pi.single j 1))) i = _
    rw [e.apply_symm_apply, Pi.single_apply, eq_comm]
  have hWV : W * V' = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ k, e.symm (Pi.single k 1) i * V' k j = _
    have hsum : (∑ k, e.symm (Pi.single k 1) i * V' k j) =
        (e.symm (∑ k, V' k j • Pi.single k 1)) i := by simp [map_sum, map_smul, mul_comm]
    have hvec : (∑ k, V' k j • Pi.single k (1 : ℝ)) = e (Pi.single j 1) := by
      ext k; simp [e, mulVec, dotProduct, Pi.single_apply]
    rw [hsum, hvec, e.symm_apply_apply, Pi.single_apply, eq_comm]
  exact ⟨⟨V', W, hVW, hWV⟩, rfl⟩

private lemma scaledPoly_coords_vandermonde {s d : ℕ} {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {h : ℝ} (hh : 0 < h)
    (τ : Finset (EuclideanSpace ℝ (Fin s)))
    {p : EuclideanSpace ℝ (Fin s) → ℝ} (hp : p ∈ RadialBasis.euclideanPolySubspace s d) :
    ∃ c : EuclideanSpace ℝ ιB,
      (∀ u, p (h • u + a) = ∑ k : ιB, c k * (B k : EuclideanSpace ℝ (Fin s) → ℝ) u) ∧
      (∀ y : τ, (scaledVandermonde B a h τ).toEuclideanLin c y = p y.val) := by
  let q : EuclideanSpace ℝ (Fin s) → ℝ := fun u ↦ p (h • u + a)
  have hq_mem : q ∈ RadialBasis.euclideanPolySubspace s d :=
    RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hp (h • LinearMap.id) a
  let c : EuclideanSpace ℝ ιB := WithLp.toLp 2 (fun k ↦ B.repr ⟨q, hq_mem⟩ k)
  have hq_repr : ∀ u, q u = ∑ k : ιB, c k * (B k : EuclideanSpace ℝ (Fin s) → ℝ) u := fun u ↦ by
    have hsum := congrArg (Submodule.subtype (RadialBasis.euclideanPolySubspace s d))
      (B.sum_repr ⟨q, hq_mem⟩)
    simp only [Submodule.subtype_apply, map_sum, map_smul] at hsum
    have hu := congrFun hsum u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hu
    simpa [c, mul_comm] using hu.symm
  refine ⟨c, hq_repr, fun y ↦ ?_⟩
  simp only [toLpLin_apply, mulVec, dotProduct, scaledVandermonde_apply]
  have hmul : ∑ k : ιB, (B k : EuclideanSpace ℝ (Fin s) → ℝ) (h⁻¹ • (y.val - a)) * c k =
      q (h⁻¹ • (y.val - a)) := by
    rw [hq_repr]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hmul]; change p (h • (h⁻¹ • (y.val - a)) + a) = p y.val
  rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_cancel]

/-- **Unisolvence from smallest singular value**: if `τ.card = (s + d).choose d`, `0 < h`, and
`0 < σ₀ ≤ (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1)`,
then `τ` is unisolvent for degree-$d$ polynomials in $\mathbb{R}^s$. -/
theorem isStencilUnisolvent_of_minSingularValue_pos {s d : ℕ} {ιB : Type*} [Fintype ιB]
    [DecidableEq ιB] (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {h σ₀ : ℝ} (hh : 0 < h) (hσ : 0 < σ₀)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hcard : τ.card = (s + d).choose d)
    (hmin : σ₀ ≤
      (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1)) :
    IsStencilUnisolvent s d τ := by
  have hinj_lin : Function.Injective (scaledVandermonde B a h τ).toEuclideanLin := by
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos]; intro i hi
    rw [finrank_euclideanSpace, card_basis_eq_choose B] at hi
    exact hσ.trans_le (hmin.trans
      ((scaledVandermonde B a h τ).toEuclideanLin.singularValues_antitone
        (Nat.le_sub_one_of_lt hi)))
  rw [isStencilUnisolvent_iff_isPolyUnisolventOn]; refine ⟨fun p hp hvan ↦ ?_, hcard⟩
  obtain ⟨c, hq_repr, hVc_apply⟩ := scaledPoly_coords_vandermonde B a hh τ hp
  have hVc : (scaledVandermonde B a h τ).toEuclideanLin c = 0 := by
    ext y; rw [hVc_apply y]; exact hvan y
  have hc0 : c = 0 := hinj_lin (by simpa using hVc)
  ext u; have hu := hq_repr (h⁻¹ • (u - a))
  rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_cancel] at hu; rw [hu]
  exact Finset.sum_eq_zero fun k _ ↦ by
    have hck : c k = 0 := congrFun (congrArg WithLp.ofLp hc0) k; simp [hck]

/-- Uniform Euclidean norm supremum of the basis vector $(b_k(z))_{k}$ on
`Metric.closedBall 0 c₂`. -/
noncomputable def basisBallBound {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ : ℝ) : ℝ :=
  sSup ((fun z : EuclideanSpace ℝ (Fin s) ↦
    Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) z) ^ 2)) '' Metric.closedBall 0 c₂)

/-- Definitional unfolding of `Shepard.basisBallBound`. -/
theorem basisBallBound_def {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ : ℝ) :
    basisBallBound B c₂ = sSup ((fun z : EuclideanSpace ℝ (Fin s) ↦
      Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) z) ^ 2)) ''
      Metric.closedBall 0 c₂) := rfl

/-- `Shepard.basisBallBound` is nonnegative. -/
theorem basisBallBound_nonneg {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ : ℝ) :
    0 ≤ basisBallBound B c₂ :=
  Real.sSup_nonneg <| by rintro _ ⟨z, -, rfl⟩; exact Real.sqrt_nonneg _

private lemma bddAbove_basisBallBound {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ : ℝ) :
    BddAbove ((fun z : EuclideanSpace ℝ (Fin s) ↦
      Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) z) ^ 2)) ''
      Metric.closedBall 0 c₂) := by
  have hB : ∀ k : ιB, Continuous (B k : EuclideanSpace ℝ (Fin s) → ℝ) := fun k ↦
    RadialBasis.continuous_of_mem_euclideanPolySubspace (B k).property
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin s) ↦
      Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) z) ^ 2)) := by fun_prop
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin s)) c₂).image hcont).bddAbove

/-- Explicit uniform Lebesgue bound $\Lambda = \sqrt{\binom{s+d}{d}} \cdot
\mathrm{basisBallBound}(B, c_2) / \sigma_0$. -/
noncomputable def lebesgueBound {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ σ₀ : ℝ) : ℝ :=
  Real.sqrt ((s + d).choose d : ℝ) * basisBallBound B c₂ / σ₀

/-- Definitional unfolding of `Shepard.lebesgueBound`. -/
theorem lebesgueBound_def {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ σ₀ : ℝ) :
    lebesgueBound B c₂ σ₀ = Real.sqrt ((s + d).choose d : ℝ) * basisBallBound B c₂ / σ₀ := rfl

/-- `Shepard.lebesgueBound` is nonnegative for `0 ≤ σ₀`. -/
theorem lebesgueBound_nonneg {s d : ℕ} {ιB : Type*} [Fintype ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d)) (c₂ : ℝ) {σ₀ : ℝ}
    (hσ : 0 ≤ σ₀) : 0 ≤ lebesgueBound B c₂ σ₀ :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisBallBound_nonneg B c₂)) hσ

private lemma norm_le_inv_minSingularValue_mul {m : ℕ} [NeZero m] {σ₀ : ℝ} (hσ : 0 < σ₀)
    (V' : Matrix (Fin m) (Fin m) ℝ) (hmin : σ₀ ≤ V'.toEuclideanLin.singularValues (m - 1))
    (c' : EuclideanSpace ℝ (Fin m)) : ‖c'‖ ≤ σ₀⁻¹ * ‖V'.toEuclideanLin c'‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hV'_inj : Function.Injective V'.toEuclideanLin := by
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos]; intro i hi
    rw [finrank_euclideanSpace_fin] at hi
    exact hσ.trans_le (hmin.trans (V'.toEuclideanLin.singularValues_antitone
      (Nat.le_sub_one_of_lt hi)))
  have hV'_unit := isUnit_of_injective_toEuclideanLin V' hV'_inj
  have hV'inv_le : ‖V'⁻¹‖ ≤ σ₀⁻¹ := by
    rw [Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hV'_unit]; exact inv_anti₀ hσ hmin
  have hc'_inv : c' = V'⁻¹.toEuclideanLin (V'.toEuclideanLin c') := by
    have hmul : V'⁻¹.toEuclideanLin (V'.toEuclideanLin c') = (V'⁻¹ * V').toEuclideanLin c' := by
      simp [toEuclideanLin, toLpLin_mul_same]
    rw [hmul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det V').mp hV'_unit),
      toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have hnorm_c' : ‖c'‖ ≤ ‖V'⁻¹‖ * ‖V'.toEuclideanLin c'‖ := by
    conv_lhs => rw [hc'_inv]
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin m) V'⁻¹) (V'.toEuclideanLin c')‖ ≤ _
    exact ContinuousLinearMap.le_opNorm _ _
  exact hnorm_c'.trans (mul_le_mul_of_nonneg_right hV'inv_le (norm_nonneg _))

/-- **Uniform Lebesgue constant bound**: on `Metric.closedBall a (c₂ * h)`, any local polynomial
interpolant on a conditioned stencil satisfies `|polyInterp s d τ f z| ≤ lebesgueBound B c₂ σ₀ * M`
whenever `|f y| ≤ M` on `τ`. -/
theorem abs_polyInterp_le_lebesgueBound {s d : ℕ} {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {c₂ h σ₀ M : ℝ} (hh : 0 < h) (hσ : 0 < σ₀) (hM : 0 ≤ M)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hcard : τ.card = (s + d).choose d)
    (hmin : σ₀ ≤
      (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1))
    {f : EuclideanSpace ℝ (Fin s) → ℝ} (hf : ∀ y ∈ τ, |f y| ≤ M)
    {z : EuclideanSpace ℝ (Fin s)} (hz : z ∈ Metric.closedBall a (c₂ * h)) :
    |polyInterp s d τ f z| ≤ lebesgueBound B c₂ σ₀ * M := by
  classical
  have huni := isStencilUnisolvent_of_minSingularValue_pos B a hh hσ hcard hmin
  let p := polyInterp s d τ f
  obtain ⟨c, hq_repr, hVc_apply⟩ :=
    scaledPoly_coords_vandermonde B a hh τ (polyInterp_mem s d τ f)
  have hVc_norm : ‖(scaledVandermonde B a h τ).toEuclideanLin c‖ ≤
      Real.sqrt ((s + d).choose d : ℝ) * M := by
    rw [EuclideanSpace.norm_eq]
    have hsum_le : ∑ y : τ, ‖(scaledVandermonde B a h τ).toEuclideanLin c y‖ ^ 2 ≤
        ((s + d).choose d : ℝ) * M ^ 2 := by
      calc ∑ y : τ, ‖(scaledVandermonde B a h τ).toEuclideanLin c y‖ ^ 2
          = ∑ y : τ, (f y.val) ^ 2 := Finset.sum_congr rfl fun y _ ↦ by
              rw [hVc_apply y, polyInterp_apply_of_mem huni f y.property, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _y : τ, M ^ 2 := Finset.sum_le_sum fun y _ ↦ by
              rw [← sq_abs (f y.val)]; exact pow_le_pow_left₀ (abs_nonneg _) (hf y.val y.property) 2
        _ = ((s + d).choose d : ℝ) * M ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul]
    calc Real.sqrt (∑ y : τ, ‖(scaledVandermonde B a h τ).toEuclideanLin c y‖ ^ 2)
        ≤ Real.sqrt (((s + d).choose d : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt ((s + d).choose d : ℝ) * M := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]
  let m := (s + d).choose d
  have hm_nz : NeZero m := ⟨(Nat.choose_pos (Nat.le_add_left d s)).ne'⟩
  let eτ : τ ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
  let eB : ιB ≃ Fin m := Fintype.equivFinOfCardEq (card_basis_eq_choose B)
  let V' : Matrix (Fin m) (Fin m) ℝ := (scaledVandermonde B a h τ).submatrix eτ.symm eB.symm
  have hV'_min : σ₀ ≤ V'.toEuclideanLin.singularValues (m - 1) := by
    rw [singularValues_submatrix_equiv (scaledVandermonde B a h τ) eτ eB]; exact hmin
  let Uτ := euclideanSpaceCongr eτ; let UB := euclideanSpaceCongr eB
  have hc'_eq : V'.toEuclideanLin (UB c) = Uτ ((scaledVandermonde B a h τ).toEuclideanLin c) := by
    ext i'; simp only [V', Uτ, UB, euclideanSpaceCongr, toLpLin_apply, mulVec, dotProduct,
      submatrix_apply]; exact Fintype.sum_equiv eB.symm _ _ fun _ ↦ rfl
  have hc_norm : ‖c‖ ≤ Real.sqrt ((s + d).choose d : ℝ) * M / σ₀ := by
    have hc' := norm_le_inv_minSingularValue_mul hσ V' hV'_min (UB c)
    rw [UB.norm_map, hc'_eq, Uτ.norm_map] at hc'
    exact hc'.trans ((mul_le_mul_of_nonneg_left hVc_norm (inv_nonneg.mpr hσ.le)).trans_eq (by ring))
  let w : EuclideanSpace ℝ (Fin s) := h⁻¹ • (z - a)
  have hw_mem : w ∈ Metric.closedBall 0 c₂ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)
  have hpz : p z = ∑ k : ιB, c k * (B k : EuclideanSpace ℝ (Fin s) → ℝ) w := by
    rw [← hq_repr w, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, sub_add_cancel]
  have hcs : |p z| ≤ ‖c‖ * Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) w) ^ 2) := by
    rw [hpz]
    have hsqrt := Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k ↦ c k) (fun k ↦ (B k : EuclideanSpace ℝ (Fin s) → ℝ) w))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
    have hcn : Real.sqrt (∑ k : ιB, c k ^ 2) = ‖c‖ := by
      rw [EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs])
    rwa [hcn] at hsqrt
  have hbasis_le : Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) w) ^ 2) ≤
      basisBallBound B c₂ :=
    le_csSup (bddAbove_basisBallBound B c₂) (Set.mem_image_of_mem _ hw_mem)
  calc |p z| ≤ ‖c‖ * Real.sqrt (∑ k : ιB, ((B k : EuclideanSpace ℝ (Fin s) → ℝ) w) ^ 2) := hcs
    _ ≤ (Real.sqrt ((s + d).choose d : ℝ) * M / σ₀) * basisBallBound B c₂ :=
        mul_le_mul hc_norm hbasis_le (Real.sqrt_nonneg _)
          (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hM) hσ.le)
    _ = lebesgueBound B c₂ σ₀ * M := by rw [lebesgueBound_def]; ring

/-- Under the singular-value lower bound and `0 ≤ c₂`, the uniform Lebesgue bound satisfies
`1 ≤ lebesgueBound B c₂ σ₀`. -/
theorem one_le_lebesgueBound {s d : ℕ} {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {c₂ h σ₀ : ℝ} (hc₂ : 0 ≤ c₂) (hh : 0 < h) (hσ : 0 < σ₀)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hcard : τ.card = (s + d).choose d)
    (hmin : σ₀ ≤
      (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1)) :
    1 ≤ lebesgueBound B c₂ σ₀ := by
  have huni := isStencilUnisolvent_of_minSingularValue_pos B a hh hσ hcard hmin
  have h1 := abs_polyInterp_le_lebesgueBound B a hh hσ zero_le_one hcard hmin
    (f := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by norm_num)
    (Metric.mem_closedBall_self (mul_nonneg hc₂ hh.le))
  rw [polyInterp_eq_self_of_mem huni (RadialBasis.const_mem_euclideanPolySubspace s d 1)] at h1
  simpa using h1

end ScaledVandermonde

/-! ### 4. Multivariate Taylor polynomial and $C^{d+1}$ local interpolation error -/

section TaylorAndError

/-- Pointwise supremum norm $\sup_{y \in A} |g(y)|$ on a subset $A \subseteq E$. -/
noncomputable def supNormOn {E : Type*} (A : Set E) (g : E → ℝ) : ℝ := sSup ((fun y ↦ |g y|) '' A)

/-- Definitional unfolding of `Shepard.supNormOn`. -/
theorem supNormOn_def {E : Type*} (A : Set E) (g : E → ℝ) :
    supNormOn A g = sSup ((fun y ↦ |g y|) '' A) := rfl

/-- `Shepard.supNormOn` is nonnegative. -/
theorem supNormOn_nonneg {E : Type*} (A : Set E) (g : E → ℝ) : 0 ≤ supNormOn A g :=
  Real.sSup_nonneg <| by rintro _ ⟨y, -, rfl⟩; exact abs_nonneg _

/-- Any point in $A$ has absolute value bounded by `supNormOn A g` when `|g| '' A` is
bounded above. -/
theorem abs_le_supNormOn {E : Type*} {A : Set E} {g : E → ℝ}
    (hbdd : BddAbove ((fun y ↦ |g y|) '' A)) {y : E} (hy : y ∈ A) :
    |g y| ≤ supNormOn A g := le_csSup hbdd (Set.mem_image_of_mem _ hy)

/-- Monotonicity of `Shepard.supNormOn` in the domain set. -/
theorem supNormOn_mono {E : Type*} {A B : Set E} (hAB : A ⊆ B) (g : E → ℝ)
    (hbdd : BddAbove ((fun y ↦ |g y|) '' B)) : supNormOn A g ≤ supNormOn B g := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa [supNormOn_def] using supNormOn_nonneg B g
  · refine csSup_le (hA.image _) ?_; rintro _ ⟨y, hy, rfl⟩; exact le_csSup hbdd ⟨y, hAB hy, rfl⟩

/-- Order-$k$ coordinate derivative seminorm
$|g|_{k,A} = \max_{w : \mathrm{Fin}\,k \to \mathrm{Fin}\,s} \sup_{y \in A}
|D^k g(y)(e_{w_0}, \dots, e_{w_{k-1}})|$. -/
noncomputable def derivSeminorm {s : ℕ} (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin s)))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) : ℝ :=
  sSup (Set.range fun w : Fin k → Fin s ↦
    supNormOn A (fun y ↦ iteratedFDeriv ℝ k g y (fun i ↦ EuclideanSpace.single (w i) 1)))

/-- Definitional unfolding of `Shepard.derivSeminorm`. -/
theorem derivSeminorm_def {s : ℕ} (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin s)))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) :
    derivSeminorm k A g = sSup (Set.range fun w : Fin k → Fin s ↦
      supNormOn A (fun y ↦ iteratedFDeriv ℝ k g y (fun i ↦ EuclideanSpace.single (w i) 1))) := rfl

/-- `Shepard.derivSeminorm` is nonnegative. -/
theorem derivSeminorm_nonneg {s : ℕ} (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin s)))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) : 0 ≤ derivSeminorm k A g :=
  Real.sSup_nonneg <| by rintro _ ⟨w, rfl⟩; exact supNormOn_nonneg A _

/-- Each coordinate-direction `supNormOn` is bounded by `derivSeminorm`. -/
theorem supNormOn_iteratedFDeriv_le_derivSeminorm {s : ℕ} (k : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin s))) (g : EuclideanSpace ℝ (Fin s) → ℝ) (w : Fin k → Fin s) :
    supNormOn A (fun y ↦ iteratedFDeriv ℝ k g y (fun i ↦ EuclideanSpace.single (w i) 1)) ≤
      derivSeminorm k A g := le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self w)

/-- Monotonicity of `Shepard.derivSeminorm` in the domain set under `BddAbove`. -/
theorem derivSeminorm_mono {s : ℕ} (k : ℕ) {A B : Set (EuclideanSpace ℝ (Fin s))}
    (hAB : A ⊆ B) (g : EuclideanSpace ℝ (Fin s) → ℝ)
    (hbdd : ∀ w : Fin k → Fin s, BddAbove
      ((fun y ↦ |iteratedFDeriv ℝ k g y (fun i ↦ EuclideanSpace.single (w i) 1)|) '' B)) :
    derivSeminorm k A g ≤ derivSeminorm k B g := by
  rcases isEmpty_or_nonempty (Fin k → Fin s) with hEmpty | hNe
  · simp [derivSeminorm_def, Set.range_eq_empty]
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨w, rfl⟩
    exact (supNormOn_mono hAB _ (hbdd w)).trans (supNormOn_iteratedFDeriv_le_derivSeminorm k B g w)

private lemma coordinateDeriv_eq_iteratedFDeriv_on {s : ℕ} (α : List (Fin s))
    {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin s) → ℝ} (hg : ContDiffOn ℝ α.length g U) :
    ∀ y ∈ U, TauCeti.coordinateDeriv α g y =
      iteratedFDeriv ℝ α.length g y (fun i ↦ EuclideanSpace.single (α.get i) 1) := by
  induction α with
  | nil => intro y _; simp
  | cons j js ih =>
    intro y hy
    have hg' : ContDiffOn ℝ js.length g U := hg.of_le (by exact_mod_cast Nat.le_succ _)
    have heq : TauCeti.coordinateDeriv js g =ᶠ[𝓝 y]
        (fun x ↦ iteratedFDeriv ℝ js.length g x (fun i ↦ EuclideanSpace.single (js.get i) 1)) := by
      filter_upwards [hU.mem_nhds hy] with x hx; exact ih hg' x hx
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ js.length g) y :=
      (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self _)
    rw [TauCeti.coordinateDeriv_cons, heq.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hd]
    exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := g) (x := y) (n := js.length)
      fun i ↦ EuclideanSpace.single ((j :: js).get i) 1).symm

/-- Bridge between iterated Fréchet derivatives on standard basis vectors and
`TauCeti.coordinateDeriv` on any open set `U` where `g` is $C^k$. -/
theorem iteratedFDeriv_single_eq_coordinateDeriv {s k : ℕ} (w : Fin k → Fin s)
    {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin s) → ℝ} (hg : ContDiffOn ℝ k g U)
    {y : EuclideanSpace ℝ (Fin s)} (hy : y ∈ U) :
    iteratedFDeriv ℝ k g y (fun i ↦ EuclideanSpace.single (w i) 1) =
      TauCeti.coordinateDeriv (List.ofFn w) g y := by
  have hg' : ContDiffOn ℝ (List.ofFn w).length g U := by simpa using hg
  rw [coordinateDeriv_eq_iteratedFDeriv_on (List.ofFn w) hU hg' y hy]
  suffices ∀ (l : List (Fin s)) (hl : l.length = k), (∀ i, l.get i = w (Fin.cast hl i)) →
      iteratedFDeriv ℝ k g y (fun i ↦ EuclideanSpace.single (w i) 1) =
        iteratedFDeriv ℝ l.length g y (fun i ↦ EuclideanSpace.single (l.get i) 1) from
    this _ List.length_ofFn fun i ↦ List.get_ofFn w i
  rintro l rfl hl; congr 1 with i; rw [hl, Fin.cast_eq_self]

/-- Multivariate Taylor polynomial of degree $d$ at base point $a$ for $g$:
$T_a^d g(y) = \sum_{k=0}^d \frac{1}{k!} D^k g(a)(y - a, \dots, y - a)$. -/
noncomputable def taylorPoly {s : ℕ} (d : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) (y : EuclideanSpace ℝ (Fin s)) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g a (fun _ ↦ y - a)

/-- Definitional unfolding of `Shepard.taylorPoly`. -/
theorem taylorPoly_def {s : ℕ} (d : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) (y : EuclideanSpace ℝ (Fin s)) :
    taylorPoly d a g y =
      ∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g a (fun _ ↦ y - a) :=
  rfl

/-- At the expansion center `a`, `taylorPoly d a g a = g a`. -/
@[simp, grind =]
theorem taylorPoly_self {s : ℕ} (d : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) : taylorPoly d a g a = g a := by
  rw [taylorPoly_def, Finset.sum_range_succ']
  have hzero : ∀ k ∈ Finset.range d,
      ((k + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) g a (fun _ ↦ a - a) = 0 := fun k _ ↦ by
    rw [sub_self, (iteratedFDeriv ℝ (k + 1) g a).map_coord_zero (0 : Fin (k + 1)) rfl, mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]; simp

private lemma prod_coord_eq_euclideanMonomial {s k : ℕ} (w : Fin k → Fin s) :
    (fun z : EuclideanSpace ℝ (Fin s) ↦ ∏ i : Fin k, z (w i)) =
      RadialBasis.euclideanMonomial s (∑ i : Fin k, Pi.single (w i) 1) := by
  ext z; induction k with
  | zero => simp
  | succ k' ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i ↦ w i.succ),
      RadialBasis.euclideanMonomial_add_index, RadialBasis.euclideanMonomial_single_one]

private lemma continuousMultilinearMap_diag_mem_euclideanPolySubspace {s k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin s)) ℝ) :
    (fun z : EuclideanSpace ℝ (Fin s) ↦ M (fun _ ↦ z)) ∈ RadialBasis.euclideanPolySubspace s k := by
  let b := EuclideanSpace.basisFun (Fin s) ℝ
  have hexp : (fun z : EuclideanSpace ℝ (Fin s) ↦ M (fun _ ↦ z)) =
      ∑ w : Fin k → Fin s, (M fun i ↦ EuclideanSpace.single (w i) 1) •
        (fun z ↦ ∏ i : Fin k, z (w i)) := by
    ext z
    have hz : (fun _ : Fin k ↦ z) = fun _ ↦ ∑ j : Fin s, z j • EuclideanSpace.single j (1 : ℝ) := by
      ext i j; simpa [b] using congrFun (congrArg WithLp.ofLp ((b.sum_repr z).symm)) j
    conv_lhs => rw [hz, M.map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M.map_smul_univ]
    exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
  rw [hexp]
  refine (RadialBasis.euclideanPolySubspace s k).sum_mem fun w _ ↦
    (RadialBasis.euclideanPolySubspace s k).smul_mem _ ?_
  rw [prod_coord_eq_euclideanMonomial w]
  refine RadialBasis.euclideanMonomial_mem_euclideanPolySubspace ?_
  calc ∑ j : Fin s, (∑ i : Fin k, Pi.single (w i) (1 : ℕ)) j
      = ∑ i : Fin k, ∑ j : Fin s, Pi.single (w i) (1 : ℕ) j := by
        simp_rw [Finset.sum_apply]; exact Finset.sum_comm
    _ = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ ↦ by classical simp
    _ = k := by simp
    _ ≤ k := le_rfl

/-- Every multivariate Taylor polynomial `taylorPoly d a g` lies in
`RadialBasis.euclideanPolySubspace s d`. -/
theorem taylorPoly_mem_euclideanPolySubspace {s : ℕ} (d : ℕ) (a : EuclideanSpace ℝ (Fin s))
    (g : EuclideanSpace ℝ (Fin s) → ℝ) :
    taylorPoly d a g ∈ RadialBasis.euclideanPolySubspace s d := by
  have hfun : taylorPoly d a g = ∑ k ∈ Finset.range (d + 1),
      (k.factorial : ℝ)⁻¹ • (fun y ↦ iteratedFDeriv ℝ k g a (fun _ ↦ y - a)) := by
    ext y; simp [taylorPoly_def]
  rw [hfun]
  refine (RadialBasis.euclideanPolySubspace s d).sum_mem fun k hk ↦
    (RadialBasis.euclideanPolySubspace s d).smul_mem _ ?_
  have hdiag : (fun z : EuclideanSpace ℝ (Fin s) ↦ iteratedFDeriv ℝ k g a (fun _ ↦ z)) ∈
      RadialBasis.euclideanPolySubspace s d :=
    RadialBasis.monotone_euclideanPolySubspace s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      (continuousMultilinearMap_diag_mem_euclideanPolySubspace (iteratedFDeriv ℝ k g a))
  simpa [sub_eq_add_neg] using
    RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace hdiag LinearMap.id (-a)

private lemma bddAbove_iteratedFDeriv_of_closedBall_subset {s k : ℕ}
    {a : EuclideanSpace ℝ (Fin s)} {R : ℝ} {U : Set (EuclideanSpace ℝ (Fin s))}
    (hU : IsOpen U) (hsub : Metric.closedBall a R ⊆ U) {g : EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiffOn ℝ k g U) (w : Fin k → Fin s) :
    BddAbove ((fun x ↦ |iteratedFDeriv ℝ k g x (fun i ↦ EuclideanSpace.single (w i) 1)|) ''
      Metric.ball a R) := by
  have hfd : ContinuousOn (iteratedFDeriv ℝ k g) (Metric.closedBall a R) := fun x hx ↦
    ((hg.contDiffAt (hU.mem_nhds (hsub hx))).iteratedFDeriv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  exact ((isCompact_closedBall a R).image_of_continuousOn
    (Continuous.comp_continuousOn continuous_abs (hfd.eval_const _))).bddAbove.mono
    (Set.image_mono Metric.ball_subset_closedBall)

private lemma integral_one_sub_pow (d : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ d = ((d + 1 : ℕ) : ℝ)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((d + 1 : ℕ) : ℝ)⁻¹ * (1 - t) ^ (d + 1)) ((1 - t) ^ d) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert (h1.pow (d + 1)).const_mul (-((d + 1 : ℕ) : ℝ)⁻¹) using 1
    simp
    have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ d).intervalIntegrable 0 1)]
  simp

private lemma norm_sub_taylorPoly_integral_le {s d : ℕ} {a y : EuclideanSpace ℝ (Fin s)}
    {R : ℝ} (hy : ‖y - a‖ ≤ R) {U : Set (EuclideanSpace ℝ (Fin s))}
    (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin s) → ℝ} (hg : ContDiffOn ℝ (d + 1) g U)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (y - a) ∈ U)
    (hbound : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ‖iteratedFDeriv ℝ (d + 1) g (a + t • (y - a))‖ ≤
        (s : ℝ) ^ (d + 1) * derivSeminorm (d + 1) (Metric.ball a R) g) :
    |g y - taylorPoly d a g y| ≤
      ((s : ℝ) ^ (d + 1) * R ^ (d + 1) / ((d + 1).factorial : ℝ)) *
        derivSeminorm (d + 1) (Metric.ball a R) g := by
  have hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (d + 1) g (a + t • (y - a)) :=
    fun t ht ↦ hg.contDiffAt (hU.mem_nhds (hseg t ht))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd
  rw [add_sub_cancel] at htay
  have hdiff_eq : g y - taylorPoly d a g y =
      (d.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a) := by
    simp only [htay, taylorPoly_def, smul_eq_mul, add_sub_cancel_left]
  rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Real.norm_eq_abs]
  let M : ℝ := (s : ℝ) ^ (d + 1) * derivSeminorm (d + 1) (Metric.ball a R) g * R ^ (d + 1)
  have hcont_int : ContinuousOn
      (fun t : ℝ ↦ (1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ d) (Set.Icc 0 1)).mul fun t ht ↦ ?_
    have hct : ContinuousAt (iteratedFDeriv ℝ (d + 1) g) (a + t • (y - a)) :=
      ((hcd t ht).iteratedFDeriv_right (i := d + 1) (m := 0) (by simp)).continuousAt
    have hline : ContinuousAt (fun r : ℝ ↦ a + r • (y - a)) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (hct.comp_of_eq hline rfl).continuousWithinAt.eval_const _
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ‖(1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a)‖ ≤
        (1 - t) ^ d * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hbound] with t ht hbd
    have h1mt : 0 ≤ (1 - t) ^ d := pow_nonneg (by linarith [ht.2]) d
    rw [norm_mul, Real.norm_of_nonneg h1mt]; refine mul_le_mul_of_nonneg_left ?_ h1mt
    have hop := (iteratedFDeriv ℝ (d + 1) g (a + t • (y - a))).le_opNorm (fun _ ↦ y - a)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    have := derivSeminorm_nonneg (d + 1) (Metric.ball a R) g
    exact hop.trans (mul_le_mul hbd (pow_le_pow_left₀ (norm_nonneg _) hy (d + 1))
      (pow_nonneg (norm_nonneg _) _) (by positivity))
  have hae_icc : (fun t : ℝ ↦
      ‖(1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a)‖)
      ≤ᵐ[volume.restrict (Set.Icc 0 1)] fun t ↦ (1 - t) ^ d * M := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hae
  have hnorm_le : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a)‖ ≤
      ((d + 1 : ℕ) : ℝ)⁻¹ * M := by
    calc ‖∫ t in (0 : ℝ)..1,
          (1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a)‖
        ≤ ∫ t in (0 : ℝ)..1,
            ‖(1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ d * M :=
          intervalIntegral.integral_mono_ae_restrict zero_le_one hcont_int.norm.intervalIntegrable
            ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ d * M).intervalIntegrable 0 1) hae_icc
      _ = (∫ t in (0 : ℝ)..1, (1 - t) ^ d) * M := intervalIntegral.integral_mul_const M _
      _ = ((d + 1 : ℕ) : ℝ)⁻¹ * M := by rw [integral_one_sub_pow]
  calc (d.factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ d * iteratedFDeriv ℝ (d + 1) g (a + t • (y - a)) (fun _ ↦ y - a)‖
      ≤ (d.factorial : ℝ)⁻¹ * (((d + 1 : ℕ) : ℝ)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((s : ℝ) ^ (d + 1) * R ^ (d + 1) / ((d + 1).factorial : ℝ)) *
          derivSeminorm (d + 1) (Metric.ball a R) g := by
        have hfac : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ d
        have hne1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (d.factorial : ℝ) ≠ 0 := by positivity
        rw [hfac]; simp only [M]; field_simp

private lemma opNorm_iteratedFDeriv_le_derivSeminorm {s k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin s))} {g : EuclideanSpace ℝ (Fin s) → ℝ}
    (hbdd : ∀ w : Fin k → Fin s, BddAbove
      ((fun x ↦ |iteratedFDeriv ℝ k g x (fun i ↦ EuclideanSpace.single (w i) 1)|) '' A))
    {x : EuclideanSpace ℝ (Fin s)} (hx : x ∈ A) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ (s : ℝ) ^ k * derivSeminorm k A g := by
  calc ‖iteratedFDeriv ℝ k g x‖
      ≤ ∑ w : Fin k → Fin s,
          |iteratedFDeriv ℝ k g x (fun i ↦ EuclideanSpace.single (w i) 1)| := by
        simpa [Real.norm_eq_abs] using (iteratedFDeriv ℝ k g x).norm_le_sum_single
    _ ≤ ∑ _w : Fin k → Fin s, derivSeminorm k A g :=
        Finset.sum_le_sum fun w _ ↦ (abs_le_supNormOn (hbdd w) hx).trans
          (supNormOn_iteratedFDeriv_le_derivSeminorm k A g w)
    _ = (s : ℝ) ^ k * derivSeminorm k A g := by simp [Fintype.card_fin]

/-- **Taylor remainder error bound on a closed ball**: for $g \in C^{d+1}(U)$ with
$\overline{B(a, R)} \subseteq U$ open, every $y \in \overline{B(a, R)}$ satisfies
$|g(y) - T_a^d g(y)| \le \frac{s^{d+1} R^{d+1}}{(d+1)!} |g|_{d+1, B(a, R)}$. -/
theorem abs_sub_taylorPoly_le_closedBall {s d : ℕ} {a y : EuclideanSpace ℝ (Fin s)} {R : ℝ}
    (hR : 0 ≤ R) {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U)
    (hsub : Metric.closedBall a R ⊆ U) {g : EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiffOn ℝ (d + 1) g U) (hy : y ∈ Metric.closedBall a R) :
    |g y - taylorPoly d a g y| ≤
      ((s : ℝ) ^ (d + 1) * R ^ (d + 1) / ((d + 1).factorial : ℝ)) *
        derivSeminorm (d + 1) (Metric.ball a R) g := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_le_zero_iff, sub_eq_zero] at hy; subst hy
    simp only [taylorPoly_self, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (derivSeminorm_nonneg _ _ _)
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (y - a) ∈ U := fun t ht ↦ hsub <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  have hbdd := fun w ↦ bddAbove_iteratedFDeriv_of_closedBall_subset hU hsub hg w
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ‖iteratedFDeriv ℝ (d + 1) g (a + t • (y - a))‖ ≤
        (s : ℝ) ^ (d + 1) * derivSeminorm (d + 1) (Metric.ball a R) g := by
    have hne1 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 1), t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with t ht ht1
    have hxt : a + t • (y - a) ∈ Metric.ball a R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]
      rcases eq_or_lt_of_le (norm_nonneg (y - a)) with h0 | hpos
      · simpa [← h0] using hR_pos
      · exact (mul_lt_of_lt_one_left hpos (lt_of_le_of_ne ht.2 ht1)).trans_le hy
    exact opNorm_iteratedFDeriv_le_derivSeminorm hbdd hxt
  exact norm_sub_taylorPoly_integral_le hy hU hg hseg hae

/-- **Taylor remainder error bound on an open ball**: for $g \in C^{d+1}(U)$ with
$B(a, R) \subseteq U$ open and bounded $(d+1)$-st coordinate derivatives on $B(a, R)$, every
$y \in B(a, R)$ satisfies
$|g(y) - T_a^d g(y)| \le \frac{s^{d+1} R^{d+1}}{(d+1)!} |g|_{d+1, B(a, R)}$. -/
theorem abs_sub_taylorPoly_le_ball {s d : ℕ} {a y : EuclideanSpace ℝ (Fin s)} {R : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U) (hsub : Metric.ball a R ⊆ U)
    {g : EuclideanSpace ℝ (Fin s) → ℝ} (hg : ContDiffOn ℝ (d + 1) g U)
    (hbdd : ∀ w : Fin (d + 1) → Fin s, BddAbove
      ((fun x ↦ |iteratedFDeriv ℝ (d + 1) g x (fun i ↦ EuclideanSpace.single (w i) 1)|) ''
        Metric.ball a R))
    (hy : y ∈ Metric.ball a R) :
    |g y - taylorPoly d a g y| ≤
      ((s : ℝ) ^ (d + 1) * R ^ (d + 1) / ((d + 1).factorial : ℝ)) *
        derivSeminorm (d + 1) (Metric.ball a R) g := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hball : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • (y - a) ∈ Metric.ball a R := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      ‖iteratedFDeriv ℝ (d + 1) g (a + t • (y - a))‖ ≤
        (s : ℝ) ^ (d + 1) * derivSeminorm (d + 1) (Metric.ball a R) g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact opNorm_iteratedFDeriv_le_derivSeminorm hbdd (hball t ⟨ht.1.le, ht.2⟩)
  exact norm_sub_taylorPoly_integral_le hy.le hU hg (fun t ht ↦ hsub (hball t ht)) hae

/-- Explicit geometric constant $2 s^{d+1} c_2^{d+1} / (d + 1)!$ in the local polynomial
interpolation error bound. -/
noncomputable def localInterpConst (s d : ℕ) (c₂ : ℝ) : ℝ :=
  2 * (s : ℝ) ^ (d + 1) * c₂ ^ (d + 1) / ((d + 1).factorial : ℝ)

/-- Definitional unfolding of `Shepard.localInterpConst`. -/
theorem localInterpConst_def (s d : ℕ) (c₂ : ℝ) :
    localInterpConst s d c₂ = 2 * (s : ℝ) ^ (d + 1) * c₂ ^ (d + 1) / ((d + 1).factorial : ℝ) :=
  rfl

private lemma abs_sub_polyInterp_le_of_taylor {s d : ℕ} {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {c₂ h σ₀ : ℝ} (hc₂ : 0 < c₂) (hh : 0 < h) (hσ : 0 < σ₀)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hcard : τ.card = (s + d).choose d)
    (hmin : σ₀ ≤
      (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1))
    {g : EuclideanSpace ℝ (Fin s) → ℝ} {z : EuclideanSpace ℝ (Fin s)}
    (hz : z ∈ Metric.closedBall a (c₂ * h))
    (hz_err : |g z - taylorPoly d a g z| ≤
      ((s : ℝ) ^ (d + 1) * (c₂ * h) ^ (d + 1) / ((d + 1).factorial : ℝ)) *
        derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g)
    (hτ_err : ∀ y ∈ τ, |g y - taylorPoly d a g y| ≤
      ((s : ℝ) ^ (d + 1) * (c₂ * h) ^ (d + 1) / ((d + 1).factorial : ℝ)) *
        derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g) :
    |g z - polyInterp s d τ g z| ≤
      localInterpConst s d c₂ * lebesgueBound B c₂ σ₀ * h ^ (d + 1) *
        derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g := by
  have huni := isStencilUnisolvent_of_minSingularValue_pos B a hh hσ hcard hmin
  let T := taylorPoly d a g
  have hsplit : g z - polyInterp s d τ g z = (g z - T z) - polyInterp s d τ (g - T) z := by
    rw [polyInterp_sub, Pi.sub_apply,
      polyInterp_eq_self_of_mem huni (taylorPoly_mem_euclideanPolySubspace d a g)]; ring
  let M : ℝ := ((s : ℝ) ^ (d + 1) * (c₂ * h) ^ (d + 1) / ((d + 1).factorial : ℝ)) *
    derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g
  have hM_nonneg : 0 ≤ M := by
    have := derivSeminorm_nonneg (d + 1) (Metric.ball a (c₂ * h)) g; positivity
  have hinterp_err := abs_polyInterp_le_lebesgueBound B a hh hσ hM_nonneg hcard hmin hτ_err hz
  have hlam := one_le_lebesgueBound B a hc₂.le hh hσ hcard hmin
  calc |g z - polyInterp s d τ g z|
      = |(g z - T z) - polyInterp s d τ (g - T) z| := by rw [hsplit]
    _ ≤ |g z - T z| + |polyInterp s d τ (g - T) z| := abs_sub _ _
    _ ≤ M + lebesgueBound B c₂ σ₀ * M := add_le_add hz_err hinterp_err
    _ ≤ lebesgueBound B c₂ σ₀ * M + lebesgueBound B c₂ σ₀ * M :=
        add_le_add (le_mul_of_one_le_left hM_nonneg hlam) le_rfl
    _ = localInterpConst s d c₂ * lebesgueBound B c₂ σ₀ * h ^ (d + 1) *
          derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g := by
        simp only [M, localInterpConst_def, mul_pow]; ring

/-- **Local polynomial interpolation error estimate on a closed ball**: under the scaled
Vandermonde singular-value bound on `τ ⊆ closedBall a (c₂ * h)` and $C^{d+1}$ regularity on an
open neighborhood $U \supseteq \overline{B(a, c_2 h)}$, for every $z \in \overline{B(a, c_2 h)}$,
$|g(z) - P_\tau[g](z)| \le \mathrm{localInterpConst}(s, d, c_2) \cdot
\mathrm{lebesgueBound}(B, c_2, \sigma_0) \cdot h^{d+1} |g|_{d+1, B(a, c_2 h)}$. -/
theorem abs_sub_polyInterp_le_closedBall {s d : ℕ} {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {c₂ h σ₀ : ℝ} (hc₂ : 0 < c₂) (hh : 0 < h) (hσ : 0 < σ₀)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hcard : τ.card = (s + d).choose d)
    (hmin : σ₀ ≤
      (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1))
    (hτ_ball : ∀ y ∈ τ, y ∈ Metric.closedBall a (c₂ * h))
    {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U)
    (hsub : Metric.closedBall a (c₂ * h) ⊆ U) {g : EuclideanSpace ℝ (Fin s) → ℝ}
    (hg : ContDiffOn ℝ (d + 1) g U) {z : EuclideanSpace ℝ (Fin s)}
    (hz : z ∈ Metric.closedBall a (c₂ * h)) :
    |g z - polyInterp s d τ g z| ≤
      localInterpConst s d c₂ * lebesgueBound B c₂ σ₀ * h ^ (d + 1) *
        derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g :=
  abs_sub_polyInterp_le_of_taylor B a hc₂ hh hσ hcard hmin hz
    (abs_sub_taylorPoly_le_closedBall (mul_nonneg hc₂.le hh.le) hU hsub hg hz)
    (fun y hy ↦ abs_sub_taylorPoly_le_closedBall (mul_nonneg hc₂.le hh.le) hU hsub hg
      (hτ_ball y hy))

/-- **Local polynomial interpolation error estimate on an open ball**: open-ball counterpart to
`Shepard.abs_sub_polyInterp_le_closedBall` requiring `Metric.ball a (c₂ * h) ⊆ U`,
`∀ y ∈ τ, y ∈ Metric.ball a (c₂ * h)`, and `BddAbove` of the $(d+1)$-st coordinate derivatives on
`Metric.ball a (c₂ * h)`. -/
theorem abs_sub_polyInterp_le_ball {s d : ℕ} {ιB : Type*} [Fintype ιB] [DecidableEq ιB]
    (B : Module.Basis ιB ℝ (RadialBasis.euclideanPolySubspace s d))
    (a : EuclideanSpace ℝ (Fin s)) {c₂ h σ₀ : ℝ} (hc₂ : 0 < c₂) (hh : 0 < h) (hσ : 0 < σ₀)
    {τ : Finset (EuclideanSpace ℝ (Fin s))} (hcard : τ.card = (s + d).choose d)
    (hmin : σ₀ ≤
      (scaledVandermonde B a h τ).toEuclideanLin.singularValues ((s + d).choose d - 1))
    (hτ_ball : ∀ y ∈ τ, y ∈ Metric.ball a (c₂ * h))
    {U : Set (EuclideanSpace ℝ (Fin s))} (hU : IsOpen U) (hsub : Metric.ball a (c₂ * h) ⊆ U)
    {g : EuclideanSpace ℝ (Fin s) → ℝ} (hg : ContDiffOn ℝ (d + 1) g U)
    (hbdd : ∀ w : Fin (d + 1) → Fin s, BddAbove
      ((fun x ↦ |iteratedFDeriv ℝ (d + 1) g x (fun i ↦ EuclideanSpace.single (w i) 1)|) ''
        Metric.ball a (c₂ * h)))
    {z : EuclideanSpace ℝ (Fin s)} (hz : z ∈ Metric.ball a (c₂ * h)) :
    |g z - polyInterp s d τ g z| ≤
      localInterpConst s d c₂ * lebesgueBound B c₂ σ₀ * h ^ (d + 1) *
        derivSeminorm (d + 1) (Metric.ball a (c₂ * h)) g :=
  abs_sub_polyInterp_le_of_taylor B a hc₂ hh hσ hcard hmin (Metric.ball_subset_closedBall hz)
    (abs_sub_taylorPoly_le_ball hU hsub hg hbdd hz)
    (fun y hy ↦ abs_sub_taylorPoly_le_ball hU hsub hg hbdd (hτ_ball y hy))

end TaylorAndError

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma mem_euclideanPolySubspace_fin_two_one_iff (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hp : p ∈ RadialBasis.euclideanPolySubspace 2 1) :
    ∃ c₀ c₁ c₂ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), p x = c₀ + c₁ * x 0 + c₂ * x 1 := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    have h01 : α.val 0 + α.val 1 ≤ 1 := by simpa [Fin.sum_univ_two] using α.property
    have hcases : (α.val 0 = 0 ∧ α.val 1 = 0) ∨ (α.val 0 = 1 ∧ α.val 1 = 0) ∨
        (α.val 0 = 0 ∧ α.val 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨1, 0, 0, fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]⟩
    · exact ⟨0, 1, 0, fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]⟩
    · exact ⟨0, 0, 1, fun x ↦ by
        simp [RadialBasis.euclideanMonomial_def, Fin.prod_univ_two, h0, h1]⟩
  | zero => exact ⟨0, 0, 0, fun _ ↦ by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a₀, a₁, a₂, hu⟩ := hu; obtain ⟨b₀, b₁, b₂, hv⟩ := hv
    exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, fun x ↦ by simp [hu x, hv x]; ring⟩
  | smul c u _ hu =>
    obtain ⟨a₀, a₁, a₂, hu⟩ := hu
    exact ⟨c * a₀, c * a₁, c * a₂, fun x ↦ by simp [hu x]; ring⟩

/-- Non-vacuity witness: the standard triangle $\{(0, 0), (1, 0), (0, 1)\}$ in $\mathbb{R}^2$
is unisolvent for degree-$1$ polynomials. -/
theorem isStencilUnisolvent_triangle_fin_two :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    IsStencilUnisolvent 2 1 ({0, e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0e0 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₀ := fun h ↦ by
    simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have h0e1 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ e₁ := fun h ↦ by
    simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  have he01 : e₀ ≠ e₁ := fun h ↦ by
    simpa [e₀, e₁] using congrFun (congrArg WithLp.ofLp h) 0
  have hcard : ({0, e₀, e₁} : Finset (EuclideanSpace ℝ (Fin 2))).card = (2 + 1).choose 1 := by
    rw [Finset.card_insert_of_notMem (by simp [h0e0, h0e1]),
      Finset.card_insert_of_notMem (by simp [he01]), Finset.card_singleton]; norm_num
  rw [isStencilUnisolvent_iff_isPolyUnisolventOn]
  refine ⟨fun p hp hvan ↦ ?_, hcard⟩
  obtain ⟨c₀, c₁, c₂, hpc⟩ := mem_euclideanPolySubspace_fin_two_one_iff p hp
  have hv0 : p 0 = 0 := hvan ⟨0, by simp⟩
  have hv1 : p e₀ = 0 := hvan ⟨e₀, by simp [e₀]⟩
  have hv2 : p e₁ = 0 := hvan ⟨e₁, by simp [e₁]⟩
  rw [hpc 0] at hv0; rw [hpc e₀] at hv1; rw [hpc e₁] at hv2
  simp only [PiLp.zero_apply, mul_zero, add_zero] at hv0
  have hc1 : c₁ = 0 := by simpa [e₀, hv0] using hv1
  have hc2 : c₂ = 0 := by simpa [e₁, hv0] using hv2
  ext x; simp [hpc x, hv0, hc1, hc2]

/-- Sharpness witness: the collinear 3-node stencil $\{(0, 0), (1, 0), (2, 0)\}$ in
$\mathbb{R}^2$ has cardinality $\binom{2 + 1}{1} = 3$ yet fails `IsStencilUnisolvent 2 1`. -/
theorem not_isStencilUnisolvent_collinear_fin_two :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    ¬ IsStencilUnisolvent 2 1 ({0, x₁, x₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  classical
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
  intro huni; let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 1
  have hp_mem : p ∈ RadialBasis.euclideanPolySubspace 2 1 := by
    have hmon : p = RadialBasis.euclideanMonomial 2 (Pi.single 1 1) :=
      funext fun x ↦ (RadialBasis.euclideanMonomial_single_one 2 1 x).symm
    rw [hmon]; exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by classical simp)
  have hp_van : ∀ y : ({0, x₁, x₂} : Finset (EuclideanSpace ℝ (Fin 2))), p y.val = 0 := by
    rintro ⟨y, hy⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [p, x₁, x₂]
  have h1 : p (EuclideanSpace.single 1 1) = 0 :=
    congrFun (huni.isPolyUnisolventOn p hp_mem hp_van) _
  simp [p] at h1

/-- Active witness for `Metric.separationRadius_le_fillDistance` on `Metric.ball 0 2` in
$\mathbb{R}^1$ with nodes $X = \{-1, 1\}$. -/
theorem separationRadius_le_fillDistance_witness :
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x₁, x₂}
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
    IsPreconnected Ω ∧ Bornology.IsBounded Ω ∧ X ⊆ closure Ω ∧ X.Nontrivial ∧
      Metric.separationRadius X = 1 ∧
      Metric.separationRadius X ≤ Metric.fillDistance X Ω := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  let x₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x₁, x₂}
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 2
  have hΩ_conn : IsPreconnected Ω := (convex_ball 0 2).isPreconnected
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hX_sub : X ⊆ closure Ω := fun x hx ↦ subset_closure <| by
    rcases hx with rfl | rfl <;> simp [Ω, Metric.mem_ball, dist_zero_right, x₁, x₂]
  have hne : x₁ ≠ x₂ := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [x₁, x₂] at this; linarith
  have hX_nt : X.Nontrivial := ⟨x₁, Or.inl rfl, x₂, Or.inr rfl, hne⟩
  have hdist : dist x₁ x₂ = 2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    have h0 : dist (x₁ 0) (x₂ 0) = 2 := by simp [x₁, x₂, Real.dist_eq]; norm_num
    rw [h0]; norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsep : Metric.separationRadius X = 1 := by
    have hset : (fun p : X × X ↦ dist p.1.val p.2.val) '' {p : X × X | p.1 ≠ p.2} = {2} := by
      ext r; constructor
      · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
        have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab' rfl).elim
        · exact hdist
        · change dist x₂ x₁ = 2; rw [dist_comm, hdist]
        · exact (hab' rfl).elim
      · rintro rfl
        exact ⟨(⟨x₁, Or.inl rfl⟩, ⟨x₂, Or.inr rfl⟩), fun h ↦ hne (congrArg Subtype.val h), hdist⟩
    rw [Metric.separationRadius_def, hset, csInf_singleton]; norm_num
  exact ⟨hΩ_conn, hΩ_bdd, hX_sub, hX_nt, hsep,
    Metric.separationRadius_le_fillDistance hΩ_conn hΩ_bdd hX_sub hX_nt⟩

end Witnesses

end Shepard
