module

public import PaperLib.Dynamics.Complex.GreenFunction
public import PaperLib.Dynamics.Complex.PolynomialLemniscate
public import PaperLib.SetTheory.Descriptive.CantorEngelking

import PaperLib.Dynamics.Complex.BlaschkeProduct
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Homotopy.Covering

/-!
# General Polynomial Fatou–Julia Connectedness, Lemniscate Topology, and Fatou Dust

This module establishes the general Fatou–Julia connectedness theorem, open polynomial lemniscate
connectedness characterization, escaping-set connectedness, planar boundary connectedness
equivalence, Fatou dust sufficiency, and cubic sharpness counterexample for complex polynomials of
degree $d \ge 2$:

1. **Planar boundary connectedness & escaping-set connectedness**:
   For a nonempty compact subset $K \subseteq \mathbb{C}$ with connected complement, $K$ is
   connected if and only if $\partial K$ is connected
   (`Complex.isConnected_iff_isConnected_frontier`) via Janiszewski's second plane-separation
   theorem. For any polynomial $P \in \mathbb{C}[X]$ of
   degree $d \ge 2$, the escaping set $I(P) = \mathbb{C} \setminus K(P)$ is connected
   (`Polynomial.isConnected_escapingSet`), so $K(P)$ is connected if and only if $\mathcal{J}(P)$ is
   connected (`Polynomial.isConnected_filledJuliaSet_iff_isConnected_juliaSet`).
2. **Critical-value characterization of connected open polynomial lemniscates**:
   For $Q \in \mathbb{C}[X]$ with $\mathrm{natDegree}(Q) \ge 1$ and $R > 0$, the open lemniscate
   $Q^{-1}(B(0, R))$ is connected if and only if $\lVert Q(c) \rVert < R$ for every
   $c \in \mathrm{Crit}(Q)$ (`Polynomial.isConnected_preimage_ball_iff`), proved via radial
   homotopy lifting over the critical-value-free exterior and Riemann-mapping Blaschke
   factorization with conjugate-reciprocal critical-point counting.

The Fatou–Julia connectedness theorem, Fatou dust Cantor-set sufficiency, and the degree-$3$
sharpness counterexample build on this module in
`PaperLib.Dynamics.Complex.PolynomialFatouJulia`.

## Main declarations

- `Complex.isConnected_iff_isConnected_frontier`
- `Polynomial.filledJuliaSet_subset_ball`, `Polynomial.isConnected_escapingSet`,
  `Polynomial.isConnected_filledJuliaSet_iff_isConnected_juliaSet`
- `Polynomial.isConnected_preimage_ball_iff`

## References

* Rui-Xi Wang, *$p$-adic alternated Julia sets*, arXiv:2507.02133 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Polynomial Set unitInterval
open scoped ComplexConjugate Polynomial Topology

/-! ### Part 1: Planar Boundary Connectedness and Escaping-Set Connectedness -/

namespace Complex

private lemma empty_of_frontier_subset_left_of_disjoint_open {K u v : Set ℂ}
    (hK_closed : IsClosed K) (hKc_ne : Kᶜ.Nonempty) (hu : IsOpen u) (hv : IsOpen v)
    (hKuv : K ⊆ u ∪ v) (hdisj : K ∩ (u ∩ v) = ∅) (hfr_u : frontier K ⊆ u) :
    ¬ (K ∩ v).Nonempty := fun hKv ↦ by
  have hcl : K ∩ v = K \ u := Subset.antisymm
    (fun z ⟨hzK, hzv⟩ ↦ ⟨hzK, fun hzu ↦ by
      have : z ∈ (∅ : Set ℂ) := hdisj ▸ ⟨hzK, hzu, hzv⟩; exact this⟩)
    (fun z ⟨hzK, hznu⟩ ↦ ⟨hzK, (hKuv hzK).resolve_left hznu⟩)
  have hop : K ∩ v = interior K ∩ v := Subset.antisymm
    (fun z ⟨hzK, hzv⟩ ↦ ⟨by_contra fun hni ↦ by
      have hzu : z ∈ u := hfr_u (hK_closed.frontier_eq.symm ▸ ⟨hzK, hni⟩)
      have : z ∈ (∅ : Set ℂ) := hdisj ▸ ⟨hzK, hzu, hzv⟩; exact this, hzv⟩)
    (inter_subset_inter_left v interior_subset)
  have hclopen : IsClopen (K ∩ v) := ⟨hcl ▸ hK_closed.sdiff hu, hop ▸ isOpen_interior.inter hv⟩
  obtain ⟨w, hw⟩ := hKc_ne
  exact hw (inter_subset_left ((hclopen.eq_univ hKv).symm ▸ mem_univ w))

/-- For any nonempty compact subset $K \subseteq \mathbb{C}$ whose complement $K^c$ is connected,
$K$ is connected if and only if its topological boundary $\partial K$ is connected. -/
theorem isConnected_iff_isConnected_frontier {K : Set ℂ} (hK_cpt : IsCompact K)
    (hK_ne : K.Nonempty) (hKc : IsConnected Kᶜ) :
    IsConnected K ↔ IsConnected (frontier K) := by
  have hK_closed : IsClosed K := hK_cpt.isClosed
  have hfr_sub : frontier K ⊆ K := frontier_subset_iff_isClosed.mpr hK_closed
  have hfr_ne : (frontier K).Nonempty := nonempty_frontier_iff.mpr ⟨hK_ne, fun hu ↦ by
    obtain ⟨w, hw⟩ := hKc.nonempty; exact hw (hu ▸ mem_univ w)⟩
  refine ⟨fun hK_conn ↦ ⟨hfr_ne, by_contra fun hnpre ↦ ?_⟩,
    fun hfr_conn ↦ ⟨hK_ne, fun u v hu hv hKuv hKu hKv ↦ by_contra fun hne ↦ ?_⟩⟩
  · have hfr_eq : K ∩ closure Kᶜ = frontier K := by
      rw [frontier_eq_closure_inter_closure, hK_closed.closure_eq]
    have hsep := TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter
      hK_closed isClosed_closure hK_conn.isPreconnected hKc.isPreconnected.closure
      (hK_cpt.isBounded.subset inter_subset_left) (hfr_eq ▸ hnpre)
    have huniv : K ∪ closure Kᶜ = univ :=
      eq_univ_of_forall fun z ↦ (em (z ∈ K)).imp_right fun h ↦ subset_closure h
    exact hsep (huniv ▸ compl_univ ▸ isPreconnected_empty)
  · have hdisj : K ∩ (u ∩ v) = ∅ := not_nonempty_iff_eq_empty.mp hne
    have hor : frontier K ⊆ u ∨ frontier K ⊆ v := by
      by_contra hnot; push Not at hnot
      obtain ⟨hnu, hnv⟩ := hnot
      rw [not_subset] at hnu hnv
      obtain ⟨x, hx, hxu⟩ := hnu
      obtain ⟨y, hy, hyv⟩ := hnv
      have hxv : x ∈ v := (hKuv (hfr_sub hx)).resolve_left hxu
      have hyu : y ∈ u := (hKuv (hfr_sub hy)).resolve_right hyv
      obtain ⟨z, hz_fr, hz_uv⟩ := hfr_conn.isPreconnected u v hu hv (hfr_sub.trans hKuv)
        ⟨y, hy, hyu⟩ ⟨x, hx, hxv⟩
      have : z ∈ (∅ : Set ℂ) := hdisj ▸ ⟨hfr_sub hz_fr, hz_uv⟩; exact this
    rcases hor with hfr_u | hfr_v
    · exact empty_of_frontier_subset_left_of_disjoint_open hK_closed hKc.nonempty hu hv hKuv
        hdisj hfr_u hKv
    · exact empty_of_frontier_subset_left_of_disjoint_open hK_closed hKc.nonempty hv hu
        (union_comm u v ▸ hKuv) (inter_comm u v ▸ hdisj) hfr_v hKu

end Complex

namespace Polynomial

private lemma preimage_closedBall_escapeRadius_subset_ball {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.eval ⁻¹' closedBall (0 : ℂ) P.escapeRadius ⊆ ball (0 : ℂ) P.escapeRadius :=
  fun z hz ↦ by_contra fun hnot ↦ by
    have hge : P.escapeRadius ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
    linarith [P.two_mul_norm_le_norm_eval hd hge, mem_closedBall_zero_iff.mp hz,
      P.escapeRadius_pos]

/-- For $\mathrm{natDegree}(P) \ge 2$, the filled Julia set $K(P)$ lies strictly inside the open
escape disc $B(0, R_P)$. -/
theorem filledJuliaSet_subset_ball {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.filledJuliaSet ⊆ ball (0 : ℂ) P.escapeRadius := fun z hz ↦
  preimage_closedBall_escapeRadius_subset_ball hd <|
    filledJuliaSet_subset_closedBall hd <| by
      rw [← P.preimage_filledJuliaSet] at hz
      exact hz

/-- For any polynomial $P \in \mathbb{C}[X]$ with $\mathrm{natDegree}(P) \ge 2$, the escaping set
$I(P) = \mathbb{C} \setminus K(P)$ is connected. -/
theorem isConnected_escapingSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    IsConnected P.escapingSet := by
  let S : ℕ → Set ℂ := fun n ↦ (P.polyIterate n).eval ⁻¹' closedBall (0 : ℂ) P.escapeRadius
  have hK_eq : P.filledJuliaSet = ⋂ n, S n := by
    rw [P.filledJuliaSet_eq_iInter hd]
    congr 1; ext n z; simp [S]
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun n z hz ↦
    ball_subset_closedBall <| preimage_closedBall_escapeRadius_subset_ball hd <| by
      simpa only [S, mem_preimage, polyIterate_succ, eval_comp] using hz
  have hS_conn : ∀ n, IsConnected (S n)ᶜ := fun n ↦
    isConnected_compl_preimage_closedBall
      (by rw [P.natDegree_polyIterate]; exact pow_pos (by omega) n) P.escapeRadius
  rw [escapingSet_def, hK_eq]
  exact Complex.isConnected_compl_iInter_antitone hS_anti hS_conn

/-- For any polynomial $P \in \mathbb{C}[X]$ with $\mathrm{natDegree}(P) \ge 2$, the filled Julia
set $K(P)$ is connected if and only if the Julia set $\mathcal{J}(P)$ is connected. -/
theorem isConnected_filledJuliaSet_iff_isConnected_juliaSet {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    IsConnected P.filledJuliaSet ↔ IsConnected (Dynamics.juliaSet P.eval) := by
  rw [juliaSet_eval_eq_frontier_filledJuliaSet hd]
  exact Complex.isConnected_iff_isConnected_frontier (isCompact_filledJuliaSet hd)
    (filledJuliaSet_nonempty hd) (isConnected_escapingSet hd)

/-! ### Part 2: Critical-Value Characterization of Connected Open Polynomial Lemniscates -/

section OpenLemniscateConnectivity

private lemma isConnected_compl_ball_zero_aux {R : ℝ} (hR : 0 < R) :
    IsConnected (ball (0 : ℂ) R)ᶜ := by
  have hcb : IsConnected (closedBall (0 : ℂ) R)ᶜ := by
    simpa only [eval_X, preimage_id'] using
      isConnected_compl_preimage_closedBall (P := Polynomial.X) (by simp) R
  refine ⟨hcb.nonempty.mono (compl_subset_compl.mpr ball_subset_closedBall),
    hcb.isPreconnected.subset_closure (compl_subset_compl.mpr ball_subset_closedBall) fun z hz ↦ ?_⟩
  have hRle : R ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  refine mem_closure_of_tendsto (f := fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * z)
    (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const z)
    (Eventually.of_forall fun n ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), not_le]
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

private lemma filledHull_eq_self_of_isBounded_of_isConnected_compl_aux {S : Set ℂ}
    (hS : IsBounded S) (hSc : IsConnected Sᶜ) : TauCeti.filledHull S = S :=
  TauCeti.filledHull_eq_self hSc.isPreconnected fun hbdd ↦
    NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self S) ▸ hS.union hbdd)

/-- A nonconstant complex polynomial induces a covering map over any open set avoiding all of its
critical values. -/
private lemma isCoveringMapOn_eval_of_disjoint_criticalValues {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_crit : ∀ c ∈ Q.criticalPoints, Q.eval c ∉ W) :
    IsCoveringMapOn Q.eval W := by
  refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hW_open (fun x hx ↦ ?_)
    fun K _ hKcpt ↦ (Q.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hQ)).isCompact_preimage
      hKcpt
  have hx_ncrit : x ∉ Q.criticalPoints := fun hc ↦ hW_crit x hc hx
  have hd_ne : deriv Q.eval x ≠ 0 := by rw [Q.deriv]; exact hx_ncrit
  have hstrict : HasStrictDerivAt Q.eval (deriv Q.eval x) x :=
    (Q.differentiable.analyticAt x).hasStrictDerivAt
  refine ⟨(hstrict.hasStrictFDerivAt_equiv hd_ne).toOpenPartialHomeomorph Q.eval,
    HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _,
    (HasStrictFDerivAt.toOpenPartialHomeomorph_coe _).symm⟩

/-- Reverse direction of `Polynomial.isConnected_preimage_ball_iff` via homotopy lifting of radial
deformation retraction over the critical-value-free exterior. -/
private lemma isConnected_preimage_ball_of_forall_criticalPoints {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {R : ℝ} (hR : 0 < R) (hcrit : ∀ c ∈ Q.criticalPoints, ‖Q.eval c‖ < R) :
    IsConnected (Q.eval ⁻¹' ball (0 : ℂ) R) := by
  classical
  set V : Set ℂ := Q.eval ⁻¹' ball (0 : ℂ) R
  obtain ⟨r₀, hr₀⟩ := Complex.exists_root (f := Q) (natDegree_pos_iff_degree_pos.mp hQ)
  have hr₀_eval : Q.eval r₀ = 0 := hr₀
  have hr₀V : r₀ ∈ V := by simp [V, hr₀_eval, hR]
  let Scrit : Finset ℝ := insert (R / 2) (Q.criticalPointsFinset.image fun c ↦ ‖Q.eval c‖)
  have hScrit_ne : Scrit.Nonempty := Finset.insert_nonempty _ _
  have hScrit_lt : Scrit.max' hScrit_ne < R :=
    (Finset.max'_lt_iff Scrit hScrit_ne).mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx_im
      · linarith
      · obtain ⟨c, hcFin, rfl⟩ := Finset.mem_image.mp hx_im
        exact hcrit c ((Q.coe_criticalPointsFinset hQ) ▸
          (hcFin : c ∈ (Q.criticalPointsFinset : Set ℂ)))
  let r_crit : ℝ := (Scrit.max' hScrit_ne + R) / 2
  have hrcrit_pos : 0 < r_crit := by
    have hle : R / 2 ≤ Scrit.max' hScrit_ne :=
      Finset.le_max' Scrit (R / 2) (Finset.mem_insert_self _ _)
    dsimp [r_crit]; linarith
  have hrcrit_lt : r_crit < R := by dsimp [r_crit]; linarith
  have hcrit_lt_rcrit : ∀ c ∈ Q.criticalPoints, ‖Q.eval c‖ < r_crit := fun c hc ↦ by
    have hcFin : c ∈ Q.criticalPointsFinset := by
      have : c ∈ (Q.criticalPointsFinset : Set ℂ) := (Q.coe_criticalPointsFinset hQ).symm ▸ hc
      exact this
    have hle : ‖Q.eval c‖ ≤ Scrit.max' hScrit_ne :=
      Finset.le_max' Scrit _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hcFin))
    dsimp [r_crit]; linarith
  let A : Set ℂ := {w : ℂ | r_crit < ‖w‖}
  have hA_open : IsOpen A := isOpen_lt continuous_const continuous_norm
  have hcov : IsCoveringMapOn Q.eval A :=
    isCoveringMapOn_eval_of_disjoint_criticalValues hQ hA_open
      fun c hc hw ↦ not_lt_of_ge (le_of_lt hw) (hcrit_lt_rcrit c hc)
  have hp : IsCoveringMap (A.restrictPreimage Q.eval) := hcov.isCoveringMap_restrictPreimage
  suffices hsub : V ⊆ connectedComponentIn V r₀ from
    Subset.antisymm hsub (connectedComponentIn_subset V r₀) ▸
      isConnected_connectedComponentIn_iff.mpr hr₀V
  intro z hzV
  have hz_norm : ‖Q.eval z‖ < R := mem_ball_zero_iff.mp hzV
  let R' : ℝ := (max r_crit ‖Q.eval z‖ + R) / 2
  have hrcrit_R' : r_crit < R' := by dsimp [R']; linarith [le_max_left r_crit ‖Q.eval z‖]
  have hz_R' : ‖Q.eval z‖ < R' := by dsimp [R']; linarith [le_max_right r_crit ‖Q.eval z‖]
  have hR'_lt_R : R' < R := by dsimp [R']; linarith [max_lt hrcrit_lt hz_norm]
  have hR'_pos : 0 < R' := hrcrit_pos.trans hrcrit_R'
  let ρ : I × ℂ → ℂ := fun tw ↦
    (((1 - (tw.1 : ℝ)) + (tw.1 : ℝ) * (R' / max R' ‖tw.2‖) : ℝ) : ℂ) * tw.2
  have hρ_cont : Continuous ρ := by
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_snd
    exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).add
      ((continuous_subtypeVal.comp continuous_fst).mul (continuous_const.div
        (continuous_const.max continuous_snd.norm) fun tw ↦
          ne_of_gt (hR'_pos.trans_le (le_max_left R' ‖tw.2‖))))
  have hρ_memA : ∀ (t : I) {w : ℂ}, w ∈ A → ρ (t, w) ∈ A := fun t {w} hw ↦ by
    have hw_gt : r_crit < ‖w‖ := hw
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
    have hmax_pos : 0 < max R' ‖w‖ := hR'_pos.trans_le (le_max_left R' ‖w‖)
    have hsc_nonneg : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (R' / max R' ‖w‖) := by positivity
    change r_crit < ‖ρ (t, w)‖
    dsimp [ρ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nonneg, add_mul, mul_assoc]
    have hprod_gt : r_crit < R' / max R' ‖w‖ * ‖w‖ := by
      rcases le_or_gt ‖w‖ R' with hle | hgt
      · rw [max_eq_left hle, div_self hR'_pos.ne', one_mul]; exact hw_gt
      · rw [max_eq_right hgt.le, div_mul_cancel₀ R' (hrcrit_pos.trans hw_gt).ne']; exact hrcrit_R'
    have hlin : r_crit = (1 - (t : ℝ)) * r_crit + (t : ℝ) * r_crit := by ring
    have h1 : (1 - (t : ℝ)) * r_crit ≤ (1 - (t : ℝ)) * ‖w‖ :=
      mul_le_mul_of_nonneg_left hw_gt.le ht1
    have h2 : (t : ℝ) * r_crit ≤ (t : ℝ) * (R' / max R' ‖w‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left hprod_gt.le ht0
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · rw [← ht_zero]; simp [hw_gt]
    · exact hlin ▸ add_lt_add_of_le_of_lt h1 (mul_lt_mul_of_pos_left hprod_gt ht_pos)
  have hρ_zero : ∀ w : ℂ, ρ (0, w) = w := fun w ↦ by simp [ρ]
  have hρ_one_le : ∀ w : ℂ, ‖ρ (1, w)‖ ≤ R' := fun w ↦ by
    dsimp [ρ]
    simp only [sub_self, zero_add, one_mul]
    have hmax_pos : 0 < max R' ‖w‖ := hR'_pos.trans_le (le_max_left R' ‖w‖)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rcases le_or_gt ‖w‖ R' with hle | hgt
    · rw [max_eq_left hle, div_self hR'_pos.ne', one_mul]; exact hle
    · rw [max_eq_right hgt.le, div_mul_cancel₀ R' (hR'_pos.trans hgt).ne']
  have hρ_fix : ∀ (t : I) {w : ℂ}, ‖w‖ ≤ R' → ρ (t, w) = w := fun t {w} hw ↦ by
    dsimp [ρ]
    rw [max_eq_left hw, div_self hR'_pos.ne', mul_one, sub_add_cancel]
    simp
  let E : Set ℂ := Q.eval ⁻¹' A
  let H : C(I × E, A) :=
    ⟨fun te ↦ ⟨ρ (te.1, Q.eval te.2.val), hρ_memA te.1 te.2.property⟩,
      (hρ_cont.comp (continuous_fst.prodMk
        (Q.continuous.comp (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _⟩
  have hH0 : ∀ e : E, H (0, e) = A.restrictPreimage Q.eval (ContinuousMap.id E e) :=
    fun e ↦ Subtype.ext (hρ_zero (Q.eval e.val))
  let L : C(I × E, E) := hp.liftHomotopy H (ContinuousMap.id E) hH0
  have hL_fix : ∀ e : E, ‖Q.eval e.val‖ ≤ R' → L (1, e) = e := fun e he ↦ by
    let γ : C(I, A) := H.comp ((ContinuousMap.id I).prodMk (.const I e))
    have hγ0 : γ 0 = A.restrictPreimage Q.eval e := hH0 e
    have hconst : γ = ContinuousMap.const I (A.restrictPreimage Q.eval e) := by
      ext t; exact hρ_fix t he
    have hlift_eq : hp.liftPath γ e hγ0 =
        hp.liftPath (ContinuousMap.const I (A.restrictPreimage Q.eval e)) e (by simp) := by
      congr 1
    have hL_path : L (1, e) = hp.liftPath γ e hγ0 1 := by rfl
    rw [hL_path, hlift_eq, hp.liftPath_const rfl]
    rfl
  let U₁ : Set ℂ := Q.eval ⁻¹' A
  let U₂ : Set ℂ := Q.eval ⁻¹' ball (0 : ℂ) R'
  have hU₁_open : IsOpen U₁ := hA_open.preimage Q.continuous
  have hU₂_open : IsOpen U₂ := isOpen_ball.preimage Q.continuous
  let r_map : ℂ → ℂ := fun x ↦ if hx : x ∈ U₁ then (L (1, ⟨x, hx⟩)).val else x
  have hr_U₂ : ∀ x ∈ U₂, r_map x = x := fun x hx₂ ↦ by
    dsimp [r_map]; split_ifs with hx₁
    · exact congrArg Subtype.val (hL_fix ⟨x, hx₁⟩ (mem_ball_zero_iff.mp hx₂).le)
    · rfl
  have hr_cont_U₁ : ContinuousOn r_map U₁ :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (continuous_subtypeVal.comp
        (L.continuous.comp (continuous_const.prodMk continuous_id))).congr
        fun y ↦ (dite_eq_left_iff.mpr fun h ↦ (h y.property).elim).symm
  have hr_cont_U₂ : ContinuousOn r_map U₂ := continuousOn_id.congr hr_U₂
  have hr_cont : Continuous r_map := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx₁ : x ∈ U₁
    · exact hr_cont_U₁.continuousAt (hU₁_open.mem_nhds hx₁)
    · have hx₂ : x ∈ U₂ := mem_ball_zero_iff.mpr <|
        (not_lt.mp (show ¬ r_crit < ‖Q.eval x‖ from hx₁)).trans_lt hrcrit_R'
      exact hr_cont_U₂.continuousAt (hU₂_open.mem_nhds hx₂)
  have hr_range : range r_map ⊆ V := by
    rintro _ ⟨x, rfl⟩
    dsimp [r_map]; split_ifs with hx₁
    · have hproj := congr_fun (hp.liftHomotopy_lifts H (ContinuousMap.id E) hH0) (1, ⟨x, hx₁⟩)
      have heval : Q.eval (L (1, ⟨x, hx₁⟩)).val = ρ (1, Q.eval x) :=
        congrArg Subtype.val hproj
      exact mem_ball_zero_iff.mpr (by
        change ‖Q.eval (L (1, ⟨x, hx₁⟩)).val‖ < R
        rw [heval]; exact (hρ_one_le _).trans_lt hR'_lt_R)
    · exact mem_ball_zero_iff.mpr <|
        (not_lt.mp (show ¬ r_crit < ‖Q.eval x‖ from hx₁)).trans_lt hrcrit_lt
  have hr₀_U₂ : r₀ ∈ U₂ := by simp [U₂, hr₀_eval, hR'_pos]
  have hz_U₂ : z ∈ U₂ := mem_ball_zero_iff.mpr hz_R'
  exact (isPreconnected_range hr_cont).subset_connectedComponentIn
    ⟨r₀, hr_U₂ r₀ hr₀_U₂⟩ hr_range ⟨z, hr_U₂ z hz_U₂⟩

/-- Conjugate-reciprocal polynomial transform of formal degree $m$:
$R_m(P)(X) = \sum_{k=0}^m \overline{p_k} X^{m - k}$. -/
private noncomputable def conjRecip (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1), C (starRingEnd ℂ (P.coeff k)) * X ^ (m - k)

private lemma coeff_conjRecip {m j : ℕ} (hj : j ≤ m) (P : ℂ[X]) :
    (conjRecip m P).coeff j = starRingEnd ℂ (P.coeff (m - j)) := by
  rw [conjRecip]
  change (lcoeff ℂ j) (∑ k ∈ Finset.range (m + 1), C (starRingEnd ℂ (P.coeff k)) * X ^ (m - k)) = _
  rw [map_sum]
  have heq : ∀ k ∈ Finset.range (m + 1),
      (lcoeff ℂ j) (C (starRingEnd ℂ (P.coeff k)) * X ^ (m - k)) =
        if k = m - j then starRingEnd ℂ (P.coeff k) else 0 := fun k hk ↦ by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
    have hiff : j = m - k ↔ k = m - j := by omega
    by_cases h : j = m - k
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, mul_one,
        ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mp h)).elim]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, mul_zero,
        ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mpr hc)).elim]
  rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq']
  exact ite_eq_left_iff.mpr fun hc ↦ (hc (Finset.mem_range.mpr (by omega))).elim

private lemma eval_conjRecip {m : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (conjRecip m P).eval z = z ^ m * starRingEnd ℂ (P.eval (starRingEnd ℂ z)⁻¹) := by
  rw [conjRecip]
  change (evalRingHom z)
    (∑ k ∈ Finset.range (m + 1), C (starRingEnd ℂ (P.coeff k)) * X ^ (m - k)) = _
  rw [map_sum, P.eval_eq_sum_range' (Nat.lt_succ_of_le hP), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [coe_evalRingHom, eval_C, eval_X, map_mul, map_pow, map_inv₀, starRingEnd_self_apply]
  have hzz : z ^ (m - k) * (z * z⁻¹) ^ k = z ^ m * z⁻¹ ^ k := by
    rw [mul_pow, ← mul_assoc (z ^ (m - k)), ← pow_add, Nat.sub_add_cancel hkm]
  calc starRingEnd ℂ (P.coeff k) * z ^ (m - k)
      = starRingEnd ℂ (P.coeff k) * (z ^ (m - k) * (z * z⁻¹) ^ k) := by
        rw [mul_inv_cancel₀ hz, one_pow, mul_one]
    _ = starRingEnd ℂ (P.coeff k) * (z ^ m * z⁻¹ ^ k) := by rw [hzz]
    _ = z ^ m * (starRingEnd ℂ (P.coeff k) * z⁻¹ ^ k) := by ring

private lemma poly_eq_of_eval_eq_of_ne_zero {P E : ℂ[X]}
    (heq : ∀ z : ℂ, z ≠ 0 → P.eval z = E.eval z) : P = E := by
  refine Polynomial.funext fun z ↦ ?_
  by_cases hz : z = 0
  · subst hz
    have hseq : ∀ n : ℕ, (((n : ℝ) + 1)⁻¹ : ℂ) ≠ 0 := fun n ↦
      inv_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne')
    have htend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ)) atTop (𝓝 0) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ one_div ((n : ℝ) + 1))
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).congr
        fun n ↦ by simp
    exact tendsto_nhds_unique
      ((P.continuous.continuousAt.tendsto.comp htend).congr fun n ↦ heq _ (hseq n))
      (E.continuous.continuousAt.tendsto.comp htend)
  · exact heq z hz

private lemma conjRecip_mul {a b : ℕ} {P E : ℂ[X]} (hP : P.natDegree ≤ a) (hE : E.natDegree ≤ b) :
    conjRecip (a + b) (P * E) = conjRecip a P * conjRecip b E :=
  poly_eq_of_eval_eq_of_ne_zero fun z hz ↦ by
    have hPE : (P * E).natDegree ≤ a + b := natDegree_mul_le.trans (add_le_add hP hE)
    rw [eval_conjRecip hPE hz]
    rw [eval_mul, eval_mul, eval_conjRecip hP hz, eval_conjRecip hE hz, map_mul, pow_add]
    ring

private lemma conjRecip_add_deg {m k : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ m) :
    conjRecip (m + k) P = X ^ k * conjRecip m P :=
  poly_eq_of_eval_eq_of_ne_zero fun z hz ↦ by
    rw [eval_conjRecip (hP.trans (Nat.le_add_right m k)) hz, eval_mul, eval_pow, eval_X,
      eval_conjRecip hP hz, pow_add]
    ring

private lemma conjRecip_sub (m : ℕ) (P E : ℂ[X]) :
    conjRecip m (P - E) = conjRecip m P - conjRecip m E := by
  simp only [conjRecip, coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

private lemma conjRecip_derivative {m : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ m) :
    conjRecip (m - 1) P.derivative =
      C (m : ℂ) * conjRecip m P - X * (conjRecip m P).derivative := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · rw [eq_C_of_natDegree_le_zero hP]; simp [conjRecip]
  have h1 : C (m : ℂ) * conjRecip m P - X * (conjRecip m P).derivative =
      ∑ k ∈ Finset.range (m + 1), C ((k : ℂ) * starRingEnd ℂ (P.coeff k)) * X ^ (m - k) := by
    rw [conjRecip, Finset.mul_sum, derivative_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · have hsub : 1 ≤ m - k := by omega
      rw [derivative_C_mul_X_pow]
      have hX : X * (C (starRingEnd ℂ (P.coeff k) * ((m - k : ℕ) : ℂ)) * X ^ (m - k - 1)) =
          C (starRingEnd ℂ (P.coeff k) * ((m - k : ℕ) : ℂ)) * X ^ (m - k) := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hsub]
      rw [hX, ← mul_assoc, ← C_mul, ← sub_mul, ← C_sub]
      congr 2; rw [Nat.cast_sub hkm]; ring
  rw [h1, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, C_0, add_zero]
  rw [conjRecip, show m - 1 + 1 = m by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have hexp : m - 1 - j = m - (j + 1) := by omega
  have hcoeff : P.derivative.coeff j = P.coeff (j + 1) * ((j + 1 : ℕ) : ℂ) := by
    rw [coeff_derivative]; push_cast; rfl
  rw [hcoeff, hexp]
  congr 1
  rw [map_mul, map_natCast, mul_comm]

private lemma natDegree_derivative_mul_sub_mul_derivative_le {D : ℕ} (hD : 1 ≤ D)
    {P E : ℂ[X]} (hP : P.natDegree ≤ D) (hE : E.natDegree ≤ D) :
    (P.derivative * E - P * E.derivative).natDegree ≤ 2 * D - 2 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_sub]
  rcases eq_or_lt_of_le (show 2 * D - 1 ≤ k by omega) with rfl | hgt
  · have hPE : (P.derivative * E).coeff (2 * D - 1) = (D : ℂ) * P.coeff D * E.coeff D := by
      rw [coeff_mul, Finset.sum_eq_single (D - 1, D)]
      · rw [coeff_derivative, show D - 1 + 1 = D by omega, Nat.cast_sub hD, Nat.cast_one]; ring
      · rintro ⟨i, j⟩ hij hne
        have hij_sum : i + j = 2 * D - 1 := Finset.mem_antidiagonal.mp hij
        by_cases hj : D < j
        · rw [coeff_eq_zero_of_natDegree_lt (hE.trans_lt hj), mul_zero]
        · have hi_ge : D - 1 ≤ i := by omega
          rcases eq_or_lt_of_le hi_ge with rfl | hi_gt
          · exact (hne (Prod.ext rfl (by omega))).elim
          · rw [coeff_derivative,
              coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega : D < i + 1)),
              zero_mul, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
    have hEP : (P * E.derivative).coeff (2 * D - 1) = P.coeff D * ((D : ℂ) * E.coeff D) := by
      rw [coeff_mul, Finset.sum_eq_single (D, D - 1)]
      · rw [coeff_derivative, show D - 1 + 1 = D by omega, Nat.cast_sub hD, Nat.cast_one]; ring
      · rintro ⟨i, j⟩ hij hne
        have hij_sum : i + j = 2 * D - 1 := Finset.mem_antidiagonal.mp hij
        by_cases hi : D < i
        · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hi), zero_mul]
        · have hj_ge : D - 1 ≤ j := by omega
          rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
          · exact (hne (Prod.ext (by omega) rfl)).elim
          · rw [coeff_derivative,
              coeff_eq_zero_of_natDegree_lt (hE.trans_lt (by omega : D < j + 1)),
              zero_mul, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
    rw [hPE, hEP]; ring
  · have hdeg1 : (P.derivative * E).natDegree < k :=
      natDegree_mul_le.trans_lt (by
        have := natDegree_derivative_le (p := P); omega)
    have hdeg2 : (P * E.derivative).natDegree < k :=
      natDegree_mul_le.trans_lt (by
        have := natDegree_derivative_le (p := E); omega)
    rw [coeff_eq_zero_of_natDegree_lt hdeg1, coeff_eq_zero_of_natDegree_lt hdeg2, sub_self]

private lemma rootMultiplicity_le_conjRecip {m : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ m) {α : ℂ}
    (hα : α ≠ 0) (hcr : conjRecip m P ≠ 0) :
    rootMultiplicity α P ≤ rootMultiplicity (starRingEnd ℂ α)⁻¹ (conjRecip m P) := by
  by_cases hP0 : P = 0
  · simp [hP0]
  set μ := rootMultiplicity α P
  obtain ⟨G, hPG⟩ := pow_rootMultiplicity_dvd P α
  have hG0 : G ≠ 0 := fun h0 ↦ hP0 (by rw [hPG, h0, mul_zero])
  have hd_eq : P.natDegree = μ + G.natDegree := by
    rw [hPG, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero α)) hG0, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  set d := P.natDegree
  have hlin : conjRecip 1 (X - C α) = C (-starRingEnd ℂ α) * (X - C (starRingEnd ℂ α)⁻¹) :=
    poly_eq_of_eval_eq_of_ne_zero fun z hz ↦ by
      have hcα : starRingEnd ℂ α ≠ 0 := fun h0 ↦ hα (by simpa using congrArg (starRingEnd ℂ) h0)
      rw [eval_conjRecip (natDegree_X_sub_C α).le hz]
      simp only [eval_sub, eval_X, eval_C, eval_mul, map_sub, map_inv₀, starRingEnd_self_apply]
      field_simp [hz, hcα]; ring
  have hpow : conjRecip μ ((X - C α) ^ μ) = (conjRecip 1 (X - C α)) ^ μ := by
    induction μ with
    | zero => simp [conjRecip]
    | succ k ih =>
      have hk_deg : ((X - C α) ^ k).natDegree ≤ k := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      rw [pow_succ, conjRecip_mul hk_deg (natDegree_X_sub_C α).le, ih, pow_succ]
  have hcrP : conjRecip m P =
      (X - C (starRingEnd ℂ α)⁻¹) ^ μ *
        (X ^ (m - d) * C (-starRingEnd ℂ α) ^ μ * conjRecip G.natDegree G) := by
    have hpow_deg : ((X - C α) ^ μ).natDegree ≤ μ := by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    calc conjRecip m P
        = X ^ (m - d) * conjRecip d P := by
          conv_lhs => rw [(Nat.add_sub_of_le hP).symm]
          exact conjRecip_add_deg le_rfl
      _ = X ^ (m - d) * (conjRecip μ ((X - C α) ^ μ) * conjRecip G.natDegree G) := by
          rw [show d = μ + G.natDegree from hd_eq]
          conv_lhs => rw [hPG]
          rw [conjRecip_mul hpow_deg le_rfl]
      _ = (X - C (starRingEnd ℂ α)⁻¹) ^ μ *
            (X ^ (m - d) * C (-starRingEnd ℂ α) ^ μ * conjRecip G.natDegree G) := by
          rw [hpow, hlin, mul_pow]; ring
  exact (le_rootMultiplicity_iff hcr).mpr ⟨_, hcrP⟩

private lemma rootMultiplicity_eq_of_conjRecip_eq {m : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ m)
    (hcr_eq : conjRecip m P = P) (hP0 : P ≠ 0) {α : ℂ} (hα : α ≠ 0) :
    rootMultiplicity (starRingEnd ℂ α)⁻¹ P = rootMultiplicity α P := by
  have hle1 : rootMultiplicity α P ≤ rootMultiplicity (starRingEnd ℂ α)⁻¹ P := by
    conv_rhs => rw [← hcr_eq]
    exact rootMultiplicity_le_conjRecip hP hα (by rw [hcr_eq]; exact hP0)
  have hcα : (starRingEnd ℂ α)⁻¹ ≠ 0 :=
    inv_ne_zero fun h0 ↦ hα (by simpa using congrArg (starRingEnd ℂ) h0)
  have hle2 : rootMultiplicity (starRingEnd ℂ α)⁻¹ P ≤ rootMultiplicity α P := by
    have hinv : (starRingEnd ℂ (starRingEnd ℂ α)⁻¹)⁻¹ = α := by
      rw [map_inv₀, starRingEnd_self_apply, inv_inv]
    conv_rhs => rw [← hinv, ← hcr_eq]
    exact rootMultiplicity_le_conjRecip hP hcα (by rw [hcr_eq]; exact hP0)
  exact le_antisymm hle2 hle1

private lemma natDegree_eq_sub_rootMultiplicity_zero_of_conjRecip_eq {m : ℕ} {P : ℂ[X]}
    (hP : P.natDegree ≤ m) (hcr_eq : conjRecip m P = P) (hP0 : P ≠ 0) :
    P.natDegree = m - rootMultiplicity 0 P := by
  set μ₀ := rootMultiplicity 0 P
  have hμ₀_le : μ₀ ≤ P.natDegree := by
    change P.rootMultiplicity 0 ≤ P.natDegree
    rw [← count_roots]; exact (Multiset.count_le_card 0 P.roots).trans P.card_roots'
  have hle1 : P.natDegree ≤ m - μ₀ := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    by_cases hkm : m < k
    · exact coeff_eq_zero_of_natDegree_lt (hP.trans_lt hkm)
    · have hk_le : k ≤ m := Nat.le_of_not_lt hkm
      rw [← hcr_eq, coeff_conjRecip hk_le, map_eq_zero]
      have hdvd : X ^ μ₀ ∣ P := by
        simpa only [C_0, sub_zero] using pow_rootMultiplicity_dvd P 0
      exact X_pow_dvd_iff.mp hdvd (m - k) (by omega)
  have hnz_coeff : (conjRecip m P).coeff (m - μ₀) ≠ 0 := by
    rw [coeff_conjRecip (Nat.sub_le m μ₀), Nat.sub_sub_self (hμ₀_le.trans hP),
      ne_eq, map_eq_zero]
    have hdvd : (X - C (0 : ℂ)) ^ μ₀ ∣ P := pow_rootMultiplicity_dvd P 0
    rw [C_0, sub_zero, X_pow_dvd_iff] at hdvd
    intro h0
    have hpow_succ : X ^ (μ₀ + 1) ∣ P := X_pow_dvd_iff.mpr fun j hj ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      exacts [hdvd j hlt, h0]
    exact (pow_rootMultiplicity_not_dvd hP0 0) (by simpa only [C_0, sub_zero] using hpow_succ)
  rw [hcr_eq] at hnz_coeff
  exact le_antisymm hle1 (le_natDegree_of_ne_zero hnz_coeff)

private lemma card_roots_lt_one_of_conjRecip_eq {m : ℕ} {P : ℂ[X]} (hm_even : ∃ k, m = 2 * k)
    (hP : P.natDegree ≤ m) (hcr_eq : conjRecip m P = P) (hP0 : P ≠ 0)
    (hsph : ∀ z ∈ sphere (0 : ℂ) 1, P.eval z ≠ 0) :
    (P.roots.filter fun r : ℂ ↦ ‖r‖ < 1).card = m / 2 := by
  classical
  have hdeg_eq : P.natDegree = m - rootMultiplicity 0 P :=
    natDegree_eq_sub_rootMultiplicity_zero_of_conjRecip_eq hP hcr_eq hP0
  have hμ₀_le : rootMultiplicity 0 P ≤ m :=
    ((by rw [← count_roots]; exact (Multiset.count_le_card 0 P.roots).trans P.card_roots') :
      rootMultiplicity 0 P ≤ P.natDegree).trans hP
  have hcard_total : P.roots.card = m - rootMultiplicity 0 P := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg_eq]
  let S_lt := P.roots.filter fun r : ℂ ↦ r ≠ 0 ∧ ‖r‖ < 1
  let S_gt := P.roots.filter fun r : ℂ ↦ 1 < ‖r‖
  have h_zero_split : (P.roots.filter fun r : ℂ ↦ ‖r‖ < 1).card =
      rootMultiplicity 0 P + S_lt.card := by
    have heq : P.roots.filter (fun r : ℂ ↦ ‖r‖ < 1) =
        P.roots.filter (fun r : ℂ ↦ r = 0) + S_lt := by
      ext r
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hr0]
    have hfilt0 : P.roots.filter (fun r : ℂ ↦ r = 0) =
        Multiset.replicate (P.roots.count 0) 0 := by
      ext r
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp [hr0, Ne.symm hr0]
    rw [heq, Multiset.card_add, hfilt0, Multiset.card_replicate, count_roots]
  have h_total_split : P.roots.card = (P.roots.filter fun r : ℂ ↦ ‖r‖ < 1).card + S_gt.card := by
    have heq : P.roots.filter (fun r : ℂ ↦ ¬ ‖r‖ < 1) = S_gt := by
      refine Multiset.filter_congr fun r hr ↦ ?_
      have hr1 : ‖r‖ ≠ 1 := fun h1 ↦ hsph r (mem_sphere_zero_iff_norm.mpr h1)
        (isRoot_of_mem_roots hr)
      exact ⟨fun hnot ↦ lt_of_le_of_ne (not_lt.mp hnot) hr1.symm, fun hgt ↦ not_lt_of_gt hgt⟩
    rw [← heq, ← Multiset.card_add, Multiset.filter_add_not]
  have h_bij : S_lt.card = S_gt.card := by
    let φ : ℂ → ℂ := fun r ↦ (starRingEnd ℂ r)⁻¹
    have hφ_inv : ∀ r, φ (φ r) = r := fun r ↦ by
      simp [φ, map_inv₀, inv_inv]
    have hφ_norm : ∀ r : ℂ, ‖φ r‖ = ‖r‖⁻¹ := fun r ↦ by
      simp [φ, norm_inv]
    have hmap : S_lt.map φ = S_gt := by
      ext y
      rw [Multiset.count_map]
      by_cases hy : 1 < ‖y‖
      · have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hφy0 : φ y ≠ 0 :=
          inv_ne_zero fun h0 ↦ hy0 (by simpa using congrArg (starRingEnd ℂ) h0)
        have hφy_lt : ‖φ y‖ < 1 := by rw [hφ_norm]; exact inv_lt_one_of_one_lt₀ hy
        have hsub : Multiset.filter (fun x ↦ y = φ x) S_lt =
            Multiset.replicate (S_lt.count (φ y)) (φ y) := by
          ext x
          rw [Multiset.count_filter, Multiset.count_replicate]
          by_cases hx : x = φ y
          · subst hx; simp [hφ_inv]
          · have hneq : y ≠ φ x := fun h ↦ hx (by rw [h, hφ_inv])
            simp [hneq, eq_comm, hx]
        rw [hsub, Multiset.card_replicate, Multiset.count_filter, ite_eq_left_iff.mpr (by tauto),
          Multiset.count_filter, ite_eq_left_iff.mpr (by tauto), count_roots, count_roots]
        change rootMultiplicity (φ y) P = rootMultiplicity y P
        exact rootMultiplicity_eq_of_conjRecip_eq hP hcr_eq hP0 hy0
      · rw [Multiset.count_filter, ite_eq_right_iff.mpr (fun h ↦ (hy h).elim),
          Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro x hx heqy
        rw [Multiset.mem_filter] at hx
        have hnorm_y : 1 < ‖y‖ := by
          rw [heqy, hφ_norm]
          exact one_lt_inv₀ (norm_pos_iff.mpr hx.2.1) |>.mpr hx.2.2
        exact hy hnorm_y
    rw [← hmap, Multiset.card_map]
  rcases hm_even with ⟨k, rfl⟩
  omega

private lemma eq_of_pow_mul_eq_on_ball {w : ℂ} {a b : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hf₁ : ContinuousAt f₁ w) (hf₂ : ContinuousAt f₂ w)
    (hf₁0 : f₁ w ≠ 0) (hf₂0 : f₂ w ≠ 0)
    (heq : ∀ ζ ∈ ball (0 : ℂ) 1, (ζ - w) ^ a * f₁ ζ = (ζ - w) ^ b * f₂ ζ) : a = b := by
  have hle : ∀ {m n : ℕ} {g₁ g₂ : ℂ → ℂ}, ContinuousAt g₁ w → ContinuousAt g₂ w → g₁ w ≠ 0 →
      (∀ ζ ∈ ball (0 : ℂ) 1, (ζ - w) ^ m * g₁ ζ = (ζ - w) ^ n * g₂ ζ) → n ≤ m :=
    fun {m n g₁ g₂} hg₁ hg₂ hg₁0 hmn ↦ by_contra fun hlt ↦ by
      have hgt : m < n := not_le.mp hlt
      have hev : g₁ =ᶠ[𝓝[≠] w] fun ζ ↦ (ζ - w) ^ (n - m) * g₂ ζ := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw), self_mem_nhdsWithin]
          with ζ hζ_ball hζ_ne
        have hpow_ne : (ζ - w) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hζ_ne)
        apply mul_left_cancel₀ hpow_ne
        rw [hmn ζ hζ_ball, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]
      have ht₁ : Tendsto g₁ (𝓝[≠] w) (𝓝 (g₁ w)) := hg₁.tendsto.mono_left nhdsWithin_le_nhds
      have ht₂ : Tendsto (fun ζ ↦ (ζ - w) ^ (n - m) * g₂ ζ) (𝓝[≠] w)
          (𝓝 ((w - w) ^ (n - m) * g₂ w)) :=
        (((continuousAt_id.sub continuousAt_const).pow (n - m)).mul hg₂).tendsto.mono_left
          nhdsWithin_le_nhds
      have hzero : g₁ w = 0 := by
        simpa [zero_pow (by omega : n - m ≠ 0)] using tendsto_nhds_unique (ht₁.congr' hev) ht₂
      exact hg₁0 hzero
  exact le_antisymm (hle hf₂ hf₁ hf₂0 fun ζ hζ ↦ (heq ζ hζ).symm) (hle hf₁ hf₂ hf₁0 heq)

private lemma norm_eq_one_of_bounds {x : ℝ} (hx_pos : 0 < x)
    (hbds : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → 1 - δ ≤ x ∧ x ≤ 1 / (1 - δ)) : x = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let δ := min (1 / 2) ((1 - x) / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have h := (hbds δ hδ0 (min_le_left _ _)).1
    linarith [min_le_right (1 / 2) ((1 - x) / 2)]
  · let δ := min (1 / 2) ((x - 1) / (2 * x))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have h := (hbds δ hδ0 hδ_le).2
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hmul : x * (1 - δ) ≤ 1 := (le_div_iff₀ h1δ_pos).mp h
    have hδ_bound : δ ≤ (x - 1) / (2 * x) := min_le_right _ _
    have hxδ : x * δ ≤ (x - 1) / 2 := by
      calc x * δ ≤ x * ((x - 1) / (2 * x)) := mul_le_mul_of_nonneg_left hδ_bound hx_pos.le
        _ = (x - 1) / 2 := by field_simp [hx_pos.ne']
    linarith

/-- Forward direction of `Polynomial.isConnected_preimage_ball_iff` via Riemann mapping, Blaschke
product factorization, and conjugate-reciprocal critical-point counting. -/
private lemma forall_criticalPoints_lt_of_isConnected_preimage_ball {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {R : ℝ} (hR : 0 < R)
    (hV_conn : IsConnected (Q.eval ⁻¹' ball (0 : ℂ) R)) :
    ∀ c ∈ Q.criticalPoints, ‖Q.eval c‖ < R := by
  classical
  set D := Q.natDegree
  rcases eq_or_lt_of_le hQ with hD1 | hD2
  · intro c hc
    have hsum := Q.sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hQ
    change ∑ c ∈ Q.criticalPointsFinset, (Q.localDegree c - 1) = D - 1 at hsum
    rw [← hD1, Nat.sub_self] at hsum
    have hcFin : c ∈ Q.criticalPointsFinset := by
      have : c ∈ (Q.criticalPointsFinset : Set ℂ) := (Q.coe_criticalPointsFinset hQ).symm ▸ hc
      exact this
    have hlt := (Q.one_lt_localDegree_iff_mem_criticalPoints hQ c).mpr hc
    have hle := Finset.single_le_sum (f := fun x ↦ Q.localDegree x - 1)
      (fun _ _ ↦ Nat.zero_le _) hcFin
    omega
  set V : Set ℂ := Q.eval ⁻¹' ball (0 : ℂ) R
  have hR_c_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0, D] at hD2
  have hV_open : IsOpen V := isOpen_ball.preimage Q.continuous
  have hV_bdd : IsBounded V := isBounded_preimage_eval_of_isBounded (by omega) isBounded_ball
  have hV_compl : IsConnected Vᶜ :=
    isConnected_compl_preimage_of_isOpen_of_isBounded (by omega) isOpen_ball isBounded_ball
      (isConnected_compl_ball_zero_aux hR)
  have hV_sc : IsSimplyConnected V :=
    TauCeti.isSimplyConnected_of_filledHull_subset hV_open hV_conn
      (filledHull_eq_self_of_isBounded_of_isConnected_compl_aux hV_bdd hV_compl).le
  have hV_ne_univ : V ≠ univ := fun hu ↦ NormedSpace.unbounded_univ ℝ ℂ (hu ▸ hV_bdd)
  obtain ⟨φ, hφ_bij, hφ_diff, hψ_diff, hψφ, hφψ⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hV_open hV_sc hV_ne_univ
  set ψ : ℂ → ℂ := Function.invFunOn φ V
  have hψ_maps : MapsTo ψ (ball 0 1) V := hφ_bij.surjOn.mapsTo_invFunOn
  have hψ_inj : InjOn ψ (ball 0 1) := hφψ.injOn
  have hψ_deriv_ne : ∀ w ∈ ball (0 : ℂ) 1, deriv ψ w ≠ 0 := fun w hw ↦
    TauCeti.deriv_ne_zero_of_injOn hψ_diff isOpen_ball hψ_inj hw
  -- Properness boundary limit: `‖Q (ψ w) / R‖ → 1` as `‖w‖ → 1⁻`
  let g : ℂ → ℂ := fun w ↦ Q.eval (ψ w) / (R : ℂ)
  have hg_lt_one : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ < 1 := fun w hw ↦ by
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]
    exact mem_ball_zero_iff.mp (hψ_maps hw)
  have hg_bdy : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ ρ_g : ℝ, 0 ≤ ρ_g ∧ ρ_g < 1 ∧ ∀ w : ℂ, ρ_g ≤ ‖w‖ → ‖w‖ < 1 → 1 - δ < ‖g w‖ :=
    fun δ hδ0 hδ_half ↦ by
      let r₁ : ℝ := R * (1 - δ)
      have hr₁_lt : r₁ < R := by dsimp [r₁]; nlinarith
      let K₁ : Set ℂ := Q.eval ⁻¹' closedBall (0 : ℂ) r₁
      have hK₁_sub : K₁ ⊆ V := preimage_mono (closedBall_subset_ball hr₁_lt)
      have hK₁_cpt : IsCompact K₁ := Metric.isCompact_of_isClosed_isBounded
        (isClosed_closedBall.preimage Q.continuous)
        (isBounded_preimage_eval_of_isBounded (by omega) isBounded_closedBall)
      let L₁ : Set ℂ := φ '' K₁
      have hL₁_cpt : IsCompact L₁ := hK₁_cpt.image_of_continuousOn
        (hφ_diff.continuousOn.mono hK₁_sub)
      have hL₁_sub : L₁ ⊆ ball (0 : ℂ) 1 := image_subset_iff.mpr (hK₁_sub.trans hφ_bij.mapsTo)
      obtain ⟨ρ₁, hρ₁0, hρ₁1, hρ₁_le⟩ : ∃ ρ₁ : ℝ, 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ ∀ u ∈ L₁, ‖u‖ ≤ ρ₁ := by
        by_cases hne : L₁.Nonempty
        · obtain ⟨u₀, hu₀, hmax⟩ := hL₁_cpt.exists_isMaxOn hne continuous_norm.continuousOn
          exact ⟨‖u₀‖, norm_nonneg _, mem_ball_zero_iff.mp (hL₁_sub hu₀), fun u hu ↦ hmax hu⟩
        · exact ⟨0, le_rfl, zero_lt_one, fun u hu ↦ (hne ⟨u, hu⟩).elim⟩
      refine ⟨(ρ₁ + 1) / 2, by linarith, by linarith, fun w hw_lo hw_hi ↦ ?_⟩
      have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_hi
      have hψw_not_K₁ : ψ w ∉ K₁ := fun hmem ↦ by
        have hwL₁ : w ∈ L₁ := hφψ hw_ball ▸ mem_image_of_mem φ hmem
        linarith [hρ₁_le w hwL₁]
      have hgt_r₁ : r₁ < ‖Q.eval (ψ w)‖ :=
        not_le.mp (show ¬ ‖Q.eval (ψ w)‖ ≤ r₁ from
          fun hle ↦ hψw_not_K₁ (mem_closedBall_zero_iff.mpr hle))
      dsimp [g]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, lt_div_iff₀ hR, mul_comm]
      exact hgt_r₁
  -- Factor roots of `Q` via `dslope` and Blaschke product
  have hroots_V : ∀ r ∈ Q.roots, r ∈ V := fun r hr ↦ by
    rw [mem_roots hQ_ne, IsRoot.def] at hr
    simp [V, hr, hR]
  let A : Multiset ℂ := Q.roots.map φ
  have hA_card : A.card = D := by
    simp [A, D, IsAlgClosed.card_roots_eq_natDegree]
  have hA_ne : A ≠ 0 := by
    intro h0; have := congrArg Multiset.card h0; rw [hA_card] at this; simp at this; omega
  have hA_zeros : Complex.IsUnitDiscBlaschkeZeros A := by
    rw [Complex.isUnitDiscBlaschkeZeros_iff]
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp ha
    exact mem_ball_zero_iff.mp (hφ_bij.mapsTo (hroots_V r hr))
  let q_fac : ℂ → ℂ → ℂ := fun r w ↦ (1 - starRingEnd ℂ (φ r) * w) * dslope ψ (φ r) w
  have hq_diff : ∀ r ∈ Q.roots, DifferentiableOn ℂ (q_fac r) (ball 0 1) := fun r _ ↦
    ((differentiable_const (1 : ℂ)).sub
      ((differentiable_const (starRingEnd ℂ (φ r))).mul differentiable_id)).differentiableOn.mul
      (((hψ_diff.analyticOnNhd isOpen_ball).dslope (φ r)).differentiableOn)
  have hq_ne : ∀ r ∈ Q.roots, ∀ w ∈ ball (0 : ℂ) 1, q_fac r w ≠ 0 := fun r hr w hw ↦ by
    have hφr_ball : φ r ∈ ball (0 : ℂ) 1 := hφ_bij.mapsTo (hroots_V r hr)
    have hden_ne : 1 - starRingEnd ℂ (φ r) * w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw).le (mem_ball_zero_iff.mp hφr_ball)
    refine mul_ne_zero hden_ne ?_
    rcases eq_or_ne w (φ r) with rfl | hne
    · rw [dslope_same]; exact hψ_deriv_ne (φ r) hφr_ball
    · intro hd0
      have hsub0 : ψ w - ψ (φ r) = 0 := by
        rw [← sub_smul_dslope ψ (φ r) w, hd0, smul_zero]
      exact hne (hψ_inj hw hφr_ball (sub_eq_zero.mp hsub0))
  have hq_mul_bf : ∀ r ∈ Q.roots, ∀ w ∈ ball (0 : ℂ) 1,
      Complex.blaschkeFactor (φ r) w * q_fac r w = ψ w - r := fun r hr w hw ↦ by
    have hrV : r ∈ V := hroots_V r hr
    have hden_ne : 1 - starRingEnd ℂ (φ r) * w ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw).le (mem_ball_zero_iff.mp (hφ_bij.mapsTo hrV))
    dsimp [q_fac]
    rw [Complex.blaschkeFactor_def, ← mul_assoc, div_mul_cancel₀ _ hden_ne,
      ← smul_eq_mul, sub_smul_dslope, hψφ hrV]
  let h_fn : ℂ → ℂ :=
    fun w ↦ (Q.leadingCoeff / (R : ℂ)) * (Q.roots.map fun r ↦ q_fac r w).prod
  have hh_diff : DifferentiableOn ℂ h_fn (ball 0 1) := by
    refine (differentiableOn_const _).mul ?_
    suffices ∀ (M : Multiset ℂ), (∀ r ∈ M, DifferentiableOn ℂ (q_fac r) (ball 0 1)) →
        DifferentiableOn ℂ (fun w ↦ (M.map fun r ↦ q_fac r w).prod) (ball 0 1) from
      this Q.roots hq_diff
    intro M hM
    induction M using Multiset.induction_on with
    | empty => simp [differentiableOn_const]
    | cons r s ih =>
      have heq : (fun w ↦ ((r ::ₘ s).map fun x ↦ q_fac x w).prod) =
          fun w ↦ q_fac r w * (s.map fun x ↦ q_fac x w).prod := by ext w; simp
      rw [heq]
      exact (hM r (Multiset.mem_cons_self r s)).mul
        (ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx))
  have hh_ne : ∀ w ∈ ball (0 : ℂ) 1, h_fn w ≠ 0 := fun w hw ↦ by
    refine mul_ne_zero (div_ne_zero (leadingCoeff_ne_zero.mpr hQ_ne) hR_c_ne) ?_
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨r, hr, hzero⟩ := Multiset.mem_map.mp h0
    exact hq_ne r hr w hw hzero
  have hg_eq_hB : ∀ w ∈ ball (0 : ℂ) 1,
      g w = h_fn w * Complex.blaschkeProduct 1 A w := fun w hw ↦ by
    have hQ_prod : Q.eval (ψ w) = Q.leadingCoeff * (Q.roots.map fun r ↦ ψ w - r).prod := by
      conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      congr 2; ext r; simp
    have hprod_eq : (Q.roots.map fun r ↦ q_fac r w).prod *
        (Q.roots.map fun r ↦ Complex.blaschkeFactor (φ r) w).prod =
        (Q.roots.map fun r ↦ ψ w - r).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      rw [mul_comm, hq_mul_bf r hr w hw]
    dsimp [g, h_fn, A]
    rw [Complex.blaschkeProduct_def, Circle.coe_one, one_mul, Multiset.map_map, Function.comp_def,
      mul_assoc, hprod_eq, hQ_prod, div_mul_eq_mul_div]
  have hB_bdy : ∀ δ : ℝ, 0 < δ →
      ∃ ρ_b : ℝ, 0 ≤ ρ_b ∧ ρ_b < 1 ∧
        ∀ w : ℂ, ρ_b ≤ ‖w‖ → ‖w‖ < 1 → 1 - δ < ‖Complex.blaschkeProduct 1 A w‖ :=
    fun δ hδ0 ↦ by
      have hucont := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
        (Complex.differentiableOn_blaschkeProduct_closedBall 1 hA_zeros).continuousOn
      obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuousOn_iff.mp hucont δ hδ0
      let ρ_b : ℝ := max (1 / 2) (1 - η / 2)
      refine ⟨ρ_b, le_trans (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun w hw_lo hw_hi ↦ ?_⟩
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hw_lo)
      have hw_1η : 1 - η / 2 ≤ ‖w‖ := (le_max_right _ _).trans hw_lo
      let y : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
      have hy_norm : ‖y‖ = 1 := by
        dsimp [y]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      have hy_sph : y ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hy_norm
      have hdist_wy : dist w y < η := by
        have hdiff : w - y = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) * w := by
          dsimp [y]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
        rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hw_pos).mpr hw_hi.le)), sub_mul,
          inv_mul_cancel₀ hw_pos.ne', one_mul]
        linarith
      have hB_dist : dist (Complex.blaschkeProduct 1 A w) (Complex.blaschkeProduct 1 A y) < δ :=
        hη w (mem_closedBall_zero_iff.mpr hw_hi.le) y (sphere_subset_closedBall hy_sph) hdist_wy
      have hBy1 : ‖Complex.blaschkeProduct 1 A y‖ = 1 :=
        Complex.norm_blaschkeProduct_eq_one 1 hA_zeros hy_sph
      have htri := norm_sub_norm_le (Complex.blaschkeProduct 1 A y) (Complex.blaschkeProduct 1 A w)
      rw [hBy1, ← dist_eq_norm, dist_comm] at htri
      linarith
  have hh_norm_one : ∀ w₀ ∈ ball (0 : ℂ) 1, ‖h_fn w₀‖ = 1 := fun w₀ hw₀ ↦ by
    have hw₀_pos : 0 < ‖h_fn w₀‖ := norm_pos_iff.mpr (hh_ne w₀ hw₀)
    refine norm_eq_one_of_bounds hw₀_pos fun δ hδ0 hδ_half ↦ ?_
    have h1δ : 0 < 1 - δ := by linarith
    obtain ⟨ρ_g, hρg0, hρg1, hg_lo⟩ := hg_bdy δ hδ0 hδ_half
    obtain ⟨ρ_b, hρb0, hρb1, hb_lo⟩ := hB_bdy δ hδ0
    let ρ : ℝ := (max ‖w₀‖ (max ρ_g ρ_b) + 1) / 2
    have hmax_lt1 : max ‖w₀‖ (max ρ_g ρ_b) < 1 :=
      max_lt (mem_ball_zero_iff.mp hw₀) (max_lt hρg1 hρb1)
    have hρ_gt_w₀ : ‖w₀‖ < ρ := by dsimp [ρ]; linarith [le_max_left ‖w₀‖ (max ρ_g ρ_b)]
    have hρ_gt_g : ρ_g < ρ := by
      dsimp [ρ]; linarith [le_max_right ‖w₀‖ (max ρ_g ρ_b), le_max_left ρ_g ρ_b]
    have hρ_gt_b : ρ_b < ρ := by
      dsimp [ρ]; linarith [le_max_right ‖w₀‖ (max ρ_g ρ_b), le_max_right ρ_g ρ_b]
    have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := (norm_nonneg w₀).trans_lt hρ_gt_w₀
    have hcl_sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hρ_lt1
    have hh_dc : DiffContOnCl ℂ h_fn (ball (0 : ℂ) ρ) :=
      (hh_diff.mono (closure_ball (0 : ℂ) hρ_pos.ne' ▸ hcl_sub)).diffContOnCl
    have hh_inv_dc : DiffContOnCl ℂ (fun z ↦ (h_fn z)⁻¹) (ball (0 : ℂ) ρ) :=
      ((hh_diff.mono (closure_ball (0 : ℂ) hρ_pos.ne' ▸ hcl_sub)).inv
        fun z hz ↦ hh_ne z (hcl_sub (closure_ball (0 : ℂ) hρ_pos.ne' ▸ hz))).diffContOnCl
    have hfr_eq : frontier (ball (0 : ℂ) ρ) = sphere (0 : ℂ) ρ :=
      frontier_ball (0 : ℂ) hρ_pos.ne'
    have h_upper : ‖h_fn w₀‖ ≤ 1 / (1 - δ) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hh_dc
        (fun z hz ↦ by
          have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp (hfr_eq ▸ hz)
          have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzn ▸ hρ_lt1)
          have hgz : ‖g z‖ < 1 := hg_lt_one z hz_ball
          have hBz : 1 - δ < ‖Complex.blaschkeProduct 1 A z‖ :=
            hb_lo z (hzn ▸ hρ_gt_b.le) (hzn ▸ hρ_lt1)
          have hprod_n : ‖g z‖ = ‖h_fn z‖ * ‖Complex.blaschkeProduct 1 A z‖ := by
            rw [hg_eq_hB z hz_ball, norm_mul]
          rw [le_div_iff₀ h1δ]
          nlinarith [norm_nonneg (h_fn z)])
        (subset_closure (mem_ball_zero_iff.mpr hρ_gt_w₀))
    have h_inv_upper : ‖(h_fn w₀)⁻¹‖ ≤ 1 / (1 - δ) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hh_inv_dc
        (fun z hz ↦ by
          have hzn : ‖z‖ = ρ := mem_sphere_zero_iff_norm.mp (hfr_eq ▸ hz)
          have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzn ▸ hρ_lt1)
          have hgz : 1 - δ < ‖g z‖ := hg_lo z (hzn ▸ hρ_gt_g.le) (hzn ▸ hρ_lt1)
          have hBz : ‖Complex.blaschkeProduct 1 A z‖ ≤ 1 :=
            Complex.norm_blaschkeProduct_le_one 1 hA_zeros hz_ball
          have hprod_n : ‖g z‖ = ‖h_fn z‖ * ‖Complex.blaschkeProduct 1 A z‖ := by
            rw [hg_eq_hB z hz_ball, norm_mul]
          have hhz_pos : 0 < ‖h_fn z‖ := norm_pos_iff.mpr (hh_ne z hz_ball)
          rw [norm_inv, inv_le_comm₀ hhz_pos (div_pos one_pos h1δ), one_div, inv_inv]
          nlinarith)
        (subset_closure (mem_ball_zero_iff.mpr hρ_gt_w₀))
    rw [norm_inv, inv_le_comm₀ hw₀_pos (div_pos one_pos h1δ), one_div, inv_inv] at h_inv_upper
    exact ⟨h_inv_upper, h_upper⟩
  have hh_const : EqOn h_fn (fun _ ↦ h_fn 0) (ball (0 : ℂ) 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hh_diff (mem_ball_self zero_lt_one) fun w hw ↦ by
        simp [Function.comp_apply, hh_norm_one w hw, hh_norm_one 0 (mem_ball_self zero_lt_one)]
  let u₀ : Circle :=
    ⟨h_fn 0, mem_sphere_zero_iff_norm.mpr (hh_norm_one 0 (mem_ball_self zero_lt_one))⟩
  have hg_eq_B : ∀ w ∈ ball (0 : ℂ) 1, g w = Complex.blaschkeProduct u₀ A w := fun w hw ↦ by
    rw [hg_eq_hB w hw, hh_const hw, Complex.blaschkeProduct_def, Complex.blaschkeProduct_def,
      Circle.coe_one, one_mul]
  let P_A : ℂ[X] := (A.map fun a ↦ X - C a).prod
  let D_A : ℂ[X] := (A.map fun a ↦ 1 - C (starRingEnd ℂ a) * X).prod
  let N_A : ℂ[X] := P_A.derivative * D_A - P_A * D_A.derivative
  have hPA_deg : P_A.natDegree = D := by
    dsimp [P_A]; rw [natDegree_multiset_prod_X_sub_C_eq_card, hA_card]
  have hDA_deg : D_A.natDegree ≤ D := by
    dsimp [D_A]
    refine (natDegree_multiset_prod_le _).trans ?_
    rw [Multiset.map_map]
    suffices ∀ (M : Multiset ℂ),
        (M.map (natDegree ∘ fun a ↦ 1 - C (starRingEnd ℂ a) * X)).sum ≤ M.card from
      (this A).trans_eq hA_card
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Function.comp_apply]
      have hle1 : (1 - C (starRingEnd ℂ a) * X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp)
          (natDegree_mul_le.trans (by simp : (C (starRingEnd ℂ a)).natDegree + X.natDegree ≤ 1)))
      calc (1 - C (starRingEnd ℂ a) * X).natDegree +
            (s.map (natDegree ∘ fun a ↦ 1 - C (starRingEnd ℂ a) * X)).sum
          ≤ 1 + s.card := Nat.add_le_add hle1 ih
        _ = s.card + 1 := add_comm 1 s.card
  have hNA_deg : N_A.natDegree ≤ 2 * D - 2 :=
    natDegree_derivative_mul_sub_mul_derivative_le (by omega) hPA_deg.le hDA_deg
  have hDA_ne_zero : ∀ z ∈ closedBall (0 : ℂ) 1, D_A.eval z ≠ 0 := fun z hz ↦ by
    dsimp [D_A]
    rw [eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h0
    exact (Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA_zeros ha hz)
      (by simpa using ha0)
  have hB_rat : ∀ z : ℂ, Complex.blaschkeProduct u₀ A z = (u₀ : ℂ) * P_A.eval z / D_A.eval z :=
    fun z ↦ by
      dsimp [P_A, D_A]
      rw [Complex.blaschkeProduct_def, eval_multiset_prod, eval_multiset_prod, Multiset.map_map,
        Multiset.map_map, mul_div_assoc]
      congr 1
      suffices ∀ M : Multiset ℂ,
          (M.map fun a ↦ Complex.blaschkeFactor a z).prod =
            (M.map (eval z ∘ fun a ↦ X - C a)).prod /
              (M.map (eval z ∘ fun a ↦ 1 - C (starRingEnd ℂ a) * X)).prod by
        simpa only [A, Multiset.map_map, Function.comp_apply] using this A
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        simp only [Multiset.map_cons, Multiset.prod_cons, Complex.blaschkeFactor_def,
          Function.comp_apply, eval_sub, eval_X, eval_C, eval_one, eval_mul]
        rw [div_mul_div_comm]
  have hB_deriv : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (Complex.blaschkeProduct u₀ A) z = (u₀ : ℂ) * N_A.eval z / (D_A.eval z) ^ 2 :=
    fun z hz ↦ by
      have hDz : D_A.eval z ≠ 0 := hDA_ne_zero z hz
      have hhd : HasDerivAt (fun w ↦ (u₀ : ℂ) * P_A.eval w / D_A.eval w)
          (((u₀ : ℂ) * P_A.derivative.eval z * D_A.eval z -
            ((u₀ : ℂ) * P_A.eval z) * D_A.derivative.eval z) / (D_A.eval z) ^ 2) z :=
        ((P_A.hasDerivAt z).const_mul (u₀ : ℂ)).div (D_A.hasDerivAt z) hDz
      have hfun : Complex.blaschkeProduct u₀ A = fun w ↦ (u₀ : ℂ) * P_A.eval w / D_A.eval w := by
        ext w; exact hB_rat w
      rw [hfun, hhd.deriv]
      dsimp [N_A]
      simp only [eval_sub, eval_mul]; ring
  have hNA_sphere_ne : ∀ z ∈ sphere (0 : ℂ) 1, N_A.eval z ≠ 0 := fun z hz ↦ by
    have hlog : z * deriv (Complex.blaschkeProduct u₀ A) z / Complex.blaschkeProduct u₀ A z =
        (((A.map fun a : ℂ ↦
          (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2).sum : ℝ) : ℂ) := by
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz1 ▸ one_ne_zero)
      have hz_closed : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
      suffices ∀ M : Multiset ℂ, Complex.IsUnitDiscBlaschkeZeros M →
          z * deriv (Complex.blaschkeProduct u₀ M) z / Complex.blaschkeProduct u₀ M z =
            (((M.map fun a : ℂ ↦
              (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2).sum : ℝ) : ℂ) from
        this A hA_zeros
      intro M hM
      induction M using Multiset.induction_on with
      | empty =>
        have heq : Complex.blaschkeProduct u₀ 0 = fun _ : ℂ ↦ (u₀ : ℂ) := by
          ext w; exact Complex.blaschkeProduct_zero u₀ w
        simp [heq]
      | cons a s ih =>
        rw [Complex.isUnitDiscBlaschkeZeros_cons] at hM
        have ha : ‖a‖ < 1 := hM.1
        have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 :=
          TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
        have hbf_ne : Complex.blaschkeFactor a z ≠ 0 :=
          norm_ne_zero_iff.mp ((Complex.norm_blaschkeFactor_eq_one ha hz) ▸ one_ne_zero)
        have hbs_ne : Complex.blaschkeProduct u₀ s z ≠ 0 :=
          norm_ne_zero_iff.mp ((Complex.norm_blaschkeProduct_eq_one u₀ hM.2 hz) ▸ one_ne_zero)
        have hd_bf : HasDerivAt (Complex.blaschkeFactor a)
            ((1 - a * starRingEnd ℂ a) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
          have hnum : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
          have hden : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-starRingEnd ℂ a) z := by
            have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w)
                (0 - starRingEnd ℂ a * 1) z :=
              (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (starRingEnd ℂ a))
            simpa only [zero_sub, mul_one] using hd1
          have hdiv : HasDerivAt (fun w : ℂ ↦ (w - a) / (1 - starRingEnd ℂ a * w))
              ((1 * (1 - starRingEnd ℂ a * z) - (z - a) * (-starRingEnd ℂ a)) /
                (1 - starRingEnd ℂ a * z) ^ 2) z :=
            hnum.div hden hden_ne
          refine (hdiv.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
          · exact Complex.blaschkeFactor_def a w
          · ring
        have hd_bs : DifferentiableAt ℂ (Complex.blaschkeProduct u₀ s) z :=
          Complex.differentiableAt_blaschkeProduct_of_mem_closedBall u₀ hM.2 hz_closed
        have hcons_eq : Complex.blaschkeProduct u₀ (a ::ₘ s) =
            fun w ↦ Complex.blaschkeFactor a w * Complex.blaschkeProduct u₀ s w := by
          ext w; exact Complex.blaschkeProduct_cons u₀ a s w
        have hd_prod : deriv (Complex.blaschkeProduct u₀ (a ::ₘ s)) z =
            ((1 - a * starRingEnd ℂ a) / (1 - starRingEnd ℂ a * z) ^ 2) *
              Complex.blaschkeProduct u₀ s z +
            Complex.blaschkeFactor a z * deriv (Complex.blaschkeProduct u₀ s) z := by
          rw [hcons_eq]; exact (hd_bf.mul hd_bs.hasDerivAt).deriv
        have hsplit : z * deriv (Complex.blaschkeProduct u₀ (a ::ₘ s)) z /
            Complex.blaschkeProduct u₀ (a ::ₘ s) z =
            z * ((1 - a * starRingEnd ℂ a) / (1 - starRingEnd ℂ a * z) ^ 2) /
              Complex.blaschkeFactor a z +
            z * deriv (Complex.blaschkeProduct u₀ s) z / Complex.blaschkeProduct u₀ s z := by
          rw [hd_prod, Complex.blaschkeProduct_cons]
          field_simp [hbf_ne, hbs_ne]
        have hfac_term : z * ((1 - a * starRingEnd ℂ a) / (1 - starRingEnd ℂ a * z) ^ 2) /
            Complex.blaschkeFactor a z =
            (((1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 : ℝ) : ℂ) := by
          have hzz : z * starRingEnd ℂ z = 1 := by
            rw [Complex.mul_conj', hz1, Complex.ofReal_one, one_pow]
          have hza : z - a = z * starRingEnd ℂ (1 - starRingEnd ℂ a * z) := by
            simp only [map_sub, map_one, map_mul, starRingEnd_self_apply]
            calc z - a = z - a * (z * starRingEnd ℂ z) := by rw [hzz, mul_one]
              _ = z * (1 - a * starRingEnd ℂ z) := by ring
          have hza_ne : z - a ≠ 0 := fun h0 ↦ by
            rw [sub_eq_zero.mp h0] at hz1; exact ha.ne hz1
          rw [Complex.blaschkeFactor_def]
          have hsimp : z * ((1 - a * starRingEnd ℂ a) / (1 - starRingEnd ℂ a * z) ^ 2) /
              ((z - a) / (1 - starRingEnd ℂ a * z)) =
              z * (1 - a * starRingEnd ℂ a) / ((z - a) * (1 - starRingEnd ℂ a * z)) := by
            field_simp [hden_ne, hza_ne]
          rw [hsimp, hza, mul_assoc z, Complex.conj_mul', Complex.mul_conj' a]
          rw [mul_div_mul_left _ _ hz_ne]
          push_cast; rfl
        rw [hsplit, hfac_term, ih hM.2, Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add]
    obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero hA_ne
    obtain ⟨s₀, hAs₀⟩ := Multiset.exists_cons_of_mem ha₀
    have ha₀_lt : ‖a₀‖ < 1 := hA_zeros a₀ ha₀
    have hden_a₀ : 0 < ‖1 - starRingEnd ℂ a₀ * z‖ :=
      norm_pos_iff.mpr (Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA_zeros ha₀
        (sphere_subset_closedBall hz))
    have hs₀_nonneg : 0 ≤ (s₀.map fun a ↦ (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨a, ha_s, rfl⟩ := Multiset.mem_map.mp hx
        have ha_lt : ‖a‖ < 1 := hA_zeros a (hAs₀ ▸ Multiset.mem_cons_of_mem ha_s)
        exact div_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _)
    have hsum_pos : 0 < (A.map fun a ↦ (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2).sum := by
      rw [hAs₀, Multiset.map_cons, Multiset.sum_cons]
      have hpos₀ : 0 < (1 - ‖a₀‖ ^ 2) / ‖1 - starRingEnd ℂ a₀ * z‖ ^ 2 :=
        div_pos (by nlinarith [norm_nonneg a₀]) (sq_pos_of_pos hden_a₀)
      linarith
    have hderiv_ne : deriv (Complex.blaschkeProduct u₀ A) z ≠ 0 := fun hd0 ↦ by
      rw [hd0, mul_zero, zero_div] at hlog
      have hre := congrArg Complex.re hlog
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      linarith
    rw [hB_deriv z (sphere_subset_closedBall hz)] at hderiv_ne
    intro hNA0
    exact hderiv_ne (by simp [hNA0])
  have hNA_ne : N_A ≠ 0 := fun h0 ↦ hNA_sphere_ne 1 (by simp) (by simp [h0])
  have hcr_PA : conjRecip D P_A = D_A :=
    poly_eq_of_eval_eq_of_ne_zero fun z hz ↦ by
      rw [eval_conjRecip hPA_deg.le hz]
      dsimp [P_A, D_A]
      rw [eval_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      have hzD : z ^ D = (A.map fun _ ↦ z).prod := by simp [hA_card]
      rw [hzD, map_multiset_prod, Multiset.map_map]
      suffices ∀ M : Multiset ℂ,
          (M.map fun _ ↦ z).prod *
            (M.map (⇑(starRingEnd ℂ) ∘ (eval ((starRingEnd ℂ) z)⁻¹ ∘ fun a ↦ X - C a))).prod =
            (M.map (eval z ∘ fun a ↦ 1 - C ((starRingEnd ℂ) a) * X)).prod by
        simpa only [A, Multiset.map_map, Function.comp_apply] using this A
      intro M
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun a _ ↦ ?_
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C, eval_one, eval_mul, map_sub,
        map_inv₀, starRingEnd_self_apply]
      field_simp [hz]
  have hcr_DA : conjRecip D D_A = P_A :=
    poly_eq_of_eval_eq_of_ne_zero fun z hz ↦ by
      rw [eval_conjRecip hDA_deg hz]
      dsimp [P_A, D_A]
      rw [eval_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
      have hzD : z ^ D = (A.map fun _ ↦ z).prod := by simp [hA_card]
      rw [hzD, map_multiset_prod, Multiset.map_map]
      suffices ∀ M : Multiset ℂ,
          (M.map fun _ ↦ z).prod *
            (M.map (⇑(starRingEnd ℂ) ∘
              (Polynomial.eval ((starRingEnd ℂ) z)⁻¹ ∘
                fun a : ℂ ↦ 1 - C ((starRingEnd ℂ) a) * X))).prod =
            (M.map (Polynomial.eval z ∘ fun a : ℂ ↦ X - C a)).prod by
        simpa only [A, Multiset.map_map, Function.comp_apply] using this A
      intro M
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun a _ ↦ ?_
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_one, Polynomial.eval_mul, map_sub, map_one, map_mul, map_inv₀,
        starRingEnd_self_apply]
      field_simp [hz]
  have hcr_NA : conjRecip (2 * D - 2) N_A = N_A := by
    have hm2 : (D - 1) + D = D + (D - 1) := add_comm _ _
    have h1 := conjRecip_derivative hPA_deg.le
    have h2 := conjRecip_derivative hDA_deg
    rw [hcr_PA] at h1
    rw [hcr_DA] at h2
    have hdPA' : P_A.derivative.natDegree ≤ D - 1 :=
      (natDegree_derivative_le (p := P_A)).trans (by omega)
    have hdDA' : D_A.derivative.natDegree ≤ D - 1 :=
      (natDegree_derivative_le (p := D_A)).trans (by omega)
    apply mul_left_cancel₀ X_ne_zero
    have hm_sum : 2 * D - 2 + 1 = (D - 1) + D := by omega
    calc X * conjRecip (2 * D - 2) N_A
        = X ^ 1 * conjRecip (2 * D - 2) N_A := by rw [pow_one]
      _ = conjRecip (2 * D - 2 + 1) N_A := (conjRecip_add_deg hNA_deg).symm
      _ = conjRecip ((D - 1) + D) (P_A.derivative * D_A) -
            conjRecip (D + (D - 1)) (P_A * D_A.derivative) := by
          rw [hm_sum]; dsimp [N_A]; rw [conjRecip_sub, hm2]
      _ = conjRecip (D - 1) P_A.derivative * conjRecip D D_A -
            conjRecip D P_A * conjRecip (D - 1) D_A.derivative := by
          rw [conjRecip_mul hdPA' hDA_deg, conjRecip_mul hPA_deg.le hdDA']
      _ = (C (D : ℂ) * D_A - X * D_A.derivative) * P_A -
            D_A * (C (D : ℂ) * P_A - X * P_A.derivative) := by
          rw [hcr_PA, hcr_DA, h1, h2]
      _ = X * N_A := by dsimp [N_A]; ring
  have hNA_card_lt : (N_A.roots.filter fun r : ℂ ↦ ‖r‖ < 1).card = D - 1 := by
    have h := card_roots_lt_one_of_conjRecip_eq ⟨D - 1, by omega⟩ hNA_deg hcr_NA
      hNA_ne hNA_sphere_ne
    rwa [show (2 * D - 2) / 2 = D - 1 by omega] at h
  have hmult_match : ∀ w ∈ ball (0 : ℂ) 1,
      rootMultiplicity w N_A = rootMultiplicity (ψ w) Q.derivative := fun w hw ↦ by
    set z₀ := ψ w
    have hDz₀ : D_A.eval w ≠ 0 := hDA_ne_zero w (ball_subset_closedBall hw)
    let M_w : ℂ[X] := C (D_A.eval w) * P_A - C (P_A.eval w) * D_A
    have hMw_eval : M_w.eval w = 0 := by dsimp [M_w]; simp [mul_comm]
    have hMw_ne : M_w ≠ 0 := fun h0 ↦ by
      have hMw_deriv0 : M_w.derivative * D_A - M_w * D_A.derivative = 0 := by simp [h0]
      have hid : M_w.derivative * D_A - M_w * D_A.derivative = C (D_A.eval w) * N_A := by
        dsimp [M_w, N_A]; simp only [derivative_sub, derivative_mul, derivative_C, zero_mul,
          zero_add]; ring
      rw [hid] at hMw_deriv0
      exact (mul_ne_zero (C_ne_zero.mpr hDz₀) hNA_ne) hMw_deriv0
    set m_w := rootMultiplicity w M_w
    have hm_w_pos : 1 ≤ m_w := (rootMultiplicity_pos hMw_ne).mpr hMw_eval
    obtain ⟨G_w, hMw_fac, hGw_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd M_w hMw_ne w
    have hGw_ne : G_w.eval w ≠ 0 := fun h0 ↦ hGw_ndvd (dvd_iff_isRoot.mpr h0)
    have hNA_mult : rootMultiplicity w N_A = m_w - 1 := by
      have hid : C (D_A.eval w) * N_A = M_w.derivative * D_A - M_w * D_A.derivative := by
        dsimp [M_w, N_A]; simp only [derivative_sub, derivative_mul, derivative_C, zero_mul,
          zero_add]; ring
      let R_w : ℂ[X] := C (m_w : ℂ) * G_w * D_A +
        (X - C w) * (G_w.derivative * D_A - G_w * D_A.derivative)
      have hfac_deriv : M_w.derivative * D_A - M_w * D_A.derivative =
          (X - C w) ^ (m_w - 1) * R_w := by
        conv_lhs => rw [hMw_fac, derivative_mul, derivative_X_sub_C_pow,
          show (X - C w) ^ m_w = (X - C w) ^ (m_w - 1) * (X - C w) by
            rw [← pow_succ, Nat.sub_add_cancel hm_w_pos]]
        dsimp [R_w]; ring
      have hRw_ne : R_w.eval w ≠ 0 := by
        dsimp [R_w]
        simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero]
        exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hGw_ne) hDz₀
      have hCN_ne : C (D_A.eval w) * N_A ≠ 0 := mul_ne_zero (C_ne_zero.mpr hDz₀) hNA_ne
      have hrm_lhs : rootMultiplicity w (C (D_A.eval w) * N_A) = rootMultiplicity w N_A := by
        rw [rootMultiplicity_mul hCN_ne, rootMultiplicity_C, zero_add]
      have hrm_rhs : rootMultiplicity w ((X - C w) ^ (m_w - 1) * R_w) = m_w - 1 := by
        have hmul_ne : (X - C w) ^ (m_w - 1) * R_w ≠ 0 := by
          rw [← hfac_deriv, ← hid]; exact hCN_ne
        rw [rootMultiplicity_mul hmul_ne, rootMultiplicity_X_sub_C_pow,
          rootMultiplicity_eq_zero hRw_ne, add_zero]
      rw [← hrm_lhs, hid, hfac_deriv, hrm_rhs]
    set k := rootMultiplicity z₀ Q.derivative
    have hk_eq : k + 1 = Q.localDegree z₀ := by
      have := Q.rootMultiplicity_derivative_eq_localDegree_sub_one hQ z₀
      have h1 := Q.one_le_localDegree hQ z₀
      omega
    have hQz_ne : Q - C (Q.eval z₀) ≠ 0 := Q.sub_C_ne_zero_of_one_le_natDegree hQ (Q.eval z₀)
    obtain ⟨H_z, hQ_fac, hHz_ndvd⟩ :=
      exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Q - C (Q.eval z₀)) hQz_ne z₀
    have hHz_ne : H_z.eval z₀ ≠ 0 := fun h0 ↦ hHz_ndvd (dvd_iff_isRoot.mpr h0)
    have hQ_eval_diff : ∀ ζ ∈ ball (0 : ℂ) 1,
        (ζ - w) ^ m_w * (((R : ℂ) * (u₀ : ℂ) / (D_A.eval w * D_A.eval ζ)) * G_w.eval ζ) =
        (ζ - w) ^ (k + 1) * (dslope ψ w ζ ^ (k + 1) * H_z.eval (ψ ζ)) := fun ζ hζ ↦ by
      have hDζ : D_A.eval ζ ≠ 0 := hDA_ne_zero ζ (ball_subset_closedBall hζ)
      have hg_w : Q.eval z₀ / (R : ℂ) = (u₀ : ℂ) * P_A.eval w / D_A.eval w := by
        have hw1 := hg_eq_B w hw
        have hw2 := hB_rat w
        exact hw1.trans hw2
      have hg_ζ : Q.eval (ψ ζ) / (R : ℂ) = (u₀ : ℂ) * P_A.eval ζ / D_A.eval ζ := by
        have hζ1 := hg_eq_B ζ hζ
        have hζ2 := hB_rat ζ
        exact hζ1.trans hζ2
      have hQ_sub : Q.eval (ψ ζ) - Q.eval z₀ =
          (R : ℂ) * (u₀ : ℂ) / (D_A.eval w * D_A.eval ζ) * M_w.eval ζ := by
        have h1 : Q.eval (ψ ζ) = (R : ℂ) * ((u₀ : ℂ) * P_A.eval ζ / D_A.eval ζ) := by
          rw [← hg_ζ, mul_div_cancel₀ _ hR_c_ne]
        have h2 : Q.eval z₀ = (R : ℂ) * ((u₀ : ℂ) * P_A.eval w / D_A.eval w) := by
          rw [← hg_w, mul_div_cancel₀ _ hR_c_ne]
        dsimp [M_w]
        simp only [eval_sub, eval_mul, eval_C]
        rw [h1, h2]
        field_simp [hDz₀, hDζ]
      have hQ_sub2 : Q.eval (ψ ζ) - Q.eval z₀ =
          (ζ - w) ^ (k + 1) * (dslope ψ w ζ ^ (k + 1) * H_z.eval (ψ ζ)) := by
        have hfac := congrArg (eval (ψ ζ)) hQ_fac
        simp only [eval_sub, eval_C, eval_mul, eval_pow, eval_X] at hfac
        rw [← Q.localDegree_def z₀, ← hk_eq] at hfac
        have hslope : ψ ζ - z₀ = (ζ - w) * dslope ψ w ζ := by
          simpa only [z₀, smul_eq_mul] using (sub_smul_dslope ψ w ζ).symm
        rw [hfac, hslope, mul_pow, mul_assoc]
      have hMw_ev : M_w.eval ζ = (ζ - w) ^ m_w * G_w.eval ζ := by
        have := congrArg (eval ζ) hMw_fac
        simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using this
      rw [← hQ_sub2, hQ_sub, hMw_ev]; ring
    have hf₁_cont : ContinuousAt
        (fun ζ ↦ (R : ℂ) * (u₀ : ℂ) / (D_A.eval w * D_A.eval ζ) * G_w.eval ζ) w :=
      ((continuousAt_const.div (continuousAt_const.mul D_A.continuous.continuousAt)
        (mul_ne_zero hDz₀ hDz₀)).mul G_w.continuous.continuousAt)
    have hf₂_cont : ContinuousAt (fun ζ ↦ dslope ψ w ζ ^ (k + 1) * H_z.eval (ψ ζ)) w := by
      have hds_c : ContinuousAt (dslope ψ w) w :=
        continuousAt_dslope_same.mpr (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw))
      have hψ_c : ContinuousAt ψ w :=
        (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt
      exact (hds_c.pow (k + 1)).mul (H_z.continuous.continuousAt.comp hψ_c)
    have hf₁_ne : (R : ℂ) * (u₀ : ℂ) / (D_A.eval w * D_A.eval w) * G_w.eval w ≠ 0 :=
      mul_ne_zero (div_ne_zero (mul_ne_zero hR_c_ne (Circle.coe_ne_zero u₀))
        (mul_ne_zero hDz₀ hDz₀)) hGw_ne
    have hf₂_ne : dslope ψ w w ^ (k + 1) * H_z.eval z₀ ≠ 0 := by
      rw [dslope_same]
      exact mul_ne_zero (pow_ne_zero _ (hψ_deriv_ne w hw)) hHz_ne
    have hm_eq : m_w = k + 1 :=
      eq_of_pow_mul_eq_on_ball hw hf₁_cont hf₂_cont hf₁_ne hf₂_ne hQ_eval_diff
    rw [hNA_mult, hm_eq, Nat.add_sub_cancel]
  let B_fin : Finset ℂ := (N_A.roots.filter fun r : ℂ ↦ ‖r‖ < 1).toFinset
  have hB_ball : ∀ w ∈ B_fin, w ∈ ball (0 : ℂ) 1 := fun w hw ↦
    mem_ball_zero_iff.mpr (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
  have hB_sum : ∑ w ∈ B_fin, rootMultiplicity w N_A = D - 1 := by
    have hcongr : ∑ w ∈ B_fin, rootMultiplicity w N_A =
        ∑ w ∈ B_fin, (N_A.roots.filter fun r : ℂ ↦ ‖r‖ < 1).count w := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦
        (h (mem_ball_zero_iff.mp (hB_ball w hw))).elim, count_roots]
    rw [hcongr, Multiset.toFinset_sum_count_eq, hNA_card_lt]
  have hψ_mem_crit : ∀ w ∈ B_fin, ψ w ∈ Q.criticalPointsFinset := fun w hw ↦ by
    have hw_root : w ∈ N_A.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).1
    have hw_pos : 1 ≤ rootMultiplicity w N_A :=
      (rootMultiplicity_pos hNA_ne).mpr (isRoot_of_mem_roots hw_root)
    have hcrit_pos : 1 ≤ rootMultiplicity (ψ w) Q.derivative := by
      rw [← hmult_match w (hB_ball w hw)]; exact hw_pos
    have hQd_ne : Q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    rw [Q.mem_criticalPointsFinset hQd_ne, mem_criticalPoints]
    exact ((rootMultiplicity_pos hQd_ne).mp hcrit_pos).eq_zero
  have hQ_sum : ∑ c ∈ Q.criticalPointsFinset, rootMultiplicity c Q.derivative = D - 1 := by
    have hcongr : ∑ c ∈ Q.criticalPointsFinset, rootMultiplicity c Q.derivative =
        ∑ c ∈ Q.criticalPointsFinset, (Q.localDegree c - 1) :=
      Finset.sum_congr rfl fun c _ ↦ Q.rootMultiplicity_derivative_eq_localDegree_sub_one hQ c
    rw [hcongr, Q.sum_localDegree_sub_one_criticalPoints_eq_natDegree_sub_one hQ]
  have h_image_le : ∑ c ∈ B_fin.image ψ, rootMultiplicity c Q.derivative ≤
      ∑ c ∈ Q.criticalPointsFinset, rootMultiplicity c Q.derivative :=
    Finset.sum_le_sum_of_subset fun c hc ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc; exact hψ_mem_crit w hw
  have h_image_eq_sum : ∑ c ∈ B_fin.image ψ, rootMultiplicity c Q.derivative =
      ∑ w ∈ B_fin, rootMultiplicity w N_A := by
    rw [Finset.sum_image fun w₁ hw₁ w₂ hw₂ h ↦ hψ_inj (hB_ball w₁ hw₁) (hB_ball w₂ hw₂) h]
    exact Finset.sum_congr rfl fun w hw ↦ (hmult_match w (hB_ball w hw)).symm
  have h_all_eq : ∑ c ∈ B_fin.image ψ, rootMultiplicity c Q.derivative =
      ∑ c ∈ Q.criticalPointsFinset, rootMultiplicity c Q.derivative :=
    le_antisymm h_image_le (by rw [h_image_eq_sum, hB_sum, hQ_sum])
  have hsdiff_zero : ∑ c ∈ Q.criticalPointsFinset \ B_fin.image ψ,
      rootMultiplicity c Q.derivative = 0 := by
    have hsub : B_fin.image ψ ⊆ Q.criticalPointsFinset := fun c hc ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc; exact hψ_mem_crit w hw
    have hsum_add := Finset.sum_sdiff hsub (f := fun c ↦ rootMultiplicity c Q.derivative)
    rw [h_all_eq] at hsum_add
    exact Nat.add_right_cancel (hsum_add.trans (zero_add _).symm)
  intro c hc
  have hQd_ne : Q.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hc_fin : c ∈ Q.criticalPointsFinset := (Q.mem_criticalPointsFinset hQd_ne).mpr hc
  have hc_im : c ∈ B_fin.image ψ := by_contra fun hc_nmem ↦ by
    have hc_sdiff : c ∈ Q.criticalPointsFinset \ B_fin.image ψ :=
      Finset.mem_sdiff.mpr ⟨hc_fin, hc_nmem⟩
    have hpos : 1 ≤ rootMultiplicity c Q.derivative :=
      (rootMultiplicity_pos hQd_ne).mpr ((Q.mem_criticalPoints).mp hc)
    have hle := Finset.single_le_sum (f := fun x ↦ rootMultiplicity x Q.derivative)
      (fun _ _ ↦ Nat.zero_le _) hc_sdiff
    rw [hsdiff_zero] at hle
    omega
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc_im
  exact mem_ball_zero_iff.mp (hψ_maps (hB_ball w hw))

/-- **Critical-value characterization of connected open polynomial lemniscates**: for any complex
polynomial $Q \in \mathbb{C}[X]$ of degree $\mathrm{natDegree}(Q) \ge 1$ and any radius $R > 0$,
the open lemniscate $Q^{-1}(B(0, R))$ is connected if and only if $\lVert Q(c) \rVert < R$ for
every critical point $c \in \mathrm{Crit}(Q)$. -/
theorem isConnected_preimage_ball_iff {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {R : ℝ} (hR : 0 < R) :
    IsConnected (Q.eval ⁻¹' ball (0 : ℂ) R) ↔ ∀ c ∈ Q.criticalPoints, ‖Q.eval c‖ < R :=
  ⟨forall_criticalPoints_lt_of_isConnected_preimage_ball hQ hR,
    isConnected_preimage_ball_of_forall_criticalPoints hQ hR⟩

end OpenLemniscateConnectivity

end Polynomial
