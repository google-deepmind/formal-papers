module

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import PaperLib.Dynamics.Complex.PolynomialLemniscate
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Topology.ConnectedComponents

/-!
# Connected Components and Critical Points of Polynomial Lemniscates

This module establishes the Fatou–Radó proper unit-disc factorization, the Walsh–Blaschke
critical-point count for finite Blaschke products, and the Walsh–Titchmarsh formula relating the
number of connected components of a complex polynomial lemniscate to its critical points.

## Main declarations

- `Polynomial.lemniscate`, `Polynomial.lemniscate_def`, `Polynomial.mem_lemniscate`: open
  polynomial sublevel lemniscates $\{z \in \mathbb{C} \mid \lVert Q(z) \rVert < t\}$.
- `Polynomial.image_connectedComponentIn_lemniscate`,
  `Polynomial.exists_root_mem_connectedComponentIn_lemniscate`,
  `Polynomial.finite_connectedComponents_lemniscate`,
  `Polynomial.natCard_connectedComponents_lemniscate_le_natDegree`: component-wise surjection
  onto $B(0, t)$, root containment, finiteness, and degree upper bound.
- `Polynomial.isSimplyConnected_connectedComponentIn_lemniscate`,
  `Polynomial.exists_biholomorph_ball_connectedComponentIn_lemniscate`: simple connectedness,
  properness, and Riemann biholomorphism onto each lemniscate component.
- `Complex.eqOn_blaschkeProduct_of_tendsto_norm_sphere`: Fatou–Radó factorization of proper
  holomorphic self-maps of the open unit disc as finite Blaschke products.
- `Complex.one_add_finsum_analyticOrderNatAt_deriv_blaschkeProduct`: Walsh–Blaschke critical
  point theorem showing a degree-$k$ finite Blaschke product has $k - 1$ critical points in
  $B(0, 1)$ counted with multiplicity.
- `Polynomial.sum_rootMultiplicity_connectedComponentIn_lemniscate`,
  `Polynomial.natCard_connectedComponents_lemniscate_eq`,
  `Polynomial.one_add_card_criticalPointsFinset_le_natCard_connectedComponents_lemniscate`,
  `Polynomial.natCard_connectedComponents_lemniscate_eq_one_add_card_of_rootMultiplicity_eq_one`,
  `Polynomial.natCard_connectedComponents_lemniscate_eq_one_add_card_of_separable`:
  component-wise critical-point identity and the global Walsh–Titchmarsh component formula.

## References

* Subhajit Ghosh, *On the number of components of random polynomial lemniscates*,
  arXiv:2306.10795 (2023) (source licensed under CC BY 4.0).
-/

open Complex Filter Metric Polynomial Set Topology
open scoped ComplexConjugate Polynomial

private lemma exists_norm_lt_of_isCompact_subset_ball {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ δ < (1 : ℝ), ∀ w ∈ K, ‖w‖ < δ := by
  by_cases hne : K.Nonempty
  · obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne continuousOn_id.norm
    have hm : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hw₀)
    refine ⟨(‖w₀‖ + 1) / 2, by linarith, fun w hw ↦ ?_⟩
    have hle : ‖w‖ ≤ ‖w₀‖ := hmax hw
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, zero_lt_one, fun _ hw ↦ False.elim hw⟩

namespace Polynomial

/-! ### 1. Polynomial Lemniscates and Component Finiteness -/

public section

/-- Open polynomial sublevel lemniscate $\{z \in \mathbb{C} \mid \lVert Q(z) \rVert < t\}$. -/
@[expose] noncomputable def lemniscate (Q : ℂ[X]) (t : ℝ) : Set ℂ :=
  Q.eval ⁻¹' Metric.ball (0 : ℂ) t

/-- Definitional unfolding of `Polynomial.lemniscate`. -/
theorem lemniscate_def (Q : ℂ[X]) (t : ℝ) :
    Q.lemniscate t = Q.eval ⁻¹' Metric.ball (0 : ℂ) t := rfl

/-- Membership characterization for `Polynomial.lemniscate`. -/
@[simp, grind =]
theorem mem_lemniscate {Q : ℂ[X]} {t : ℝ} {z : ℂ} :
    z ∈ Q.lemniscate t ↔ ‖Q.eval z‖ < t := by
  simp only [lemniscate_def, mem_preimage, mem_ball_zero_iff]

/-- Every polynomial lemniscate of nonpositive level `t ≤ 0` is empty. -/
theorem lemniscate_eq_empty {Q : ℂ[X]} {t : ℝ} (ht : t ≤ 0) :
    Q.lemniscate t = ∅ := by
  ext z
  simp only [mem_lemniscate, mem_empty_iff_false, iff_false, not_lt]
  exact ht.trans (norm_nonneg _)

/-- `Polynomial.lemniscate` is monotone in the level parameter. -/
theorem lemniscate_mono {Q : ℂ[X]} {s t : ℝ} (hst : s ≤ t) :
    Q.lemniscate s ⊆ Q.lemniscate t :=
  fun _ hz ↦ mem_lemniscate.mpr (lt_of_lt_of_le (mem_lemniscate.mp hz) hst)

/-- Lemniscate of a constant polynomial `C c`. -/
theorem lemniscate_C (c : ℂ) (t : ℝ) :
    (C c).lemniscate t = if ‖c‖ < t then Set.univ else ∅ := by
  ext z
  split_ifs with h <;> simp [h]

/-- Every polynomial lemniscate `Q.lemniscate t` is open in `ℂ`. -/
theorem isOpen_lemniscate (Q : ℂ[X]) (t : ℝ) : IsOpen (Q.lemniscate t) :=
  isOpen_ball.preimage Q.continuous

/-- Every lemniscate of a nonconstant polynomial `1 ≤ Q.natDegree` is bounded. -/
theorem isBounded_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) (t : ℝ) :
    Bornology.IsBounded (Q.lemniscate t) :=
  Q.isBounded_preimage_eval_of_isBounded hQ isBounded_ball

/-- The closure of every lemniscate of a nonconstant polynomial is compact. -/
theorem isCompact_closure_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) (t : ℝ) :
    IsCompact (closure (Q.lemniscate t)) :=
  (isBounded_lemniscate hQ t).isCompact_closure

end

private lemma isConnected_compl_ball_zero {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball (0 : ℂ) r)ᶜ := by
  have hcb : IsConnected (Metric.closedBall (0 : ℂ) r)ᶜ := by
    simpa only [eval_X, preimage_id'] using
      Polynomial.isConnected_compl_preimage_closedBall (P := Polynomial.X) (by simp) r
  refine ⟨hcb.nonempty.mono (compl_subset_compl.mpr ball_subset_closedBall),
    hcb.isPreconnected.subset_closure (compl_subset_compl.mpr ball_subset_closedBall) fun z hz ↦ ?_⟩
  have hle : r ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  refine mem_closure_of_tendsto (f := fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * z)
    (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const z)
    (Eventually.of_forall fun n ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), not_le]
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

private lemma isEmpty_connectedComponents_empty :
    IsEmpty (ConnectedComponents ↥(∅ : Set ℂ)) :=
  ⟨fun c ↦ let ⟨x, _⟩ := ConnectedComponents.surjective_coe c; x.property⟩

public section

/-- For `1 ≤ Q.natDegree` and `0 < t`, the complement `(Q.lemniscate t)ᶜ` is connected. -/
theorem isConnected_compl_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ} (ht : 0 < t) :
    IsConnected (Q.lemniscate t)ᶜ :=
  Q.isConnected_compl_preimage_of_isOpen_of_isBounded hQ isOpen_ball isBounded_ball
    (isConnected_compl_ball_zero ht)

/-- For `1 ≤ Q.natDegree` and `0 < t`, every connected component of `Q.lemniscate t` maps
surjectively onto `Metric.ball 0 t` under `Q.eval`. -/
theorem image_connectedComponentIn_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ}
    (ht : 0 < t) {z₀ : ℂ} (hz₀ : z₀ ∈ Q.lemniscate t) :
    Q.eval '' connectedComponentIn (Q.lemniscate t) z₀ = Metric.ball (0 : ℂ) t :=
  Q.image_connectedComponentIn_preimage_eval hQ isOpen_ball
    ((convex_ball (0 : ℂ) t).isConnected (nonempty_ball.mpr ht)) isBounded_ball hz₀

/-- Every connected component of `Q.lemniscate t` (`1 ≤ Q.natDegree`, `0 < t`) contains at least
one root of `Q`. -/
theorem exists_root_mem_connectedComponentIn_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ}
    (ht : 0 < t) {z₀ : ℂ} (hz₀ : z₀ ∈ Q.lemniscate t) :
    ∃ α ∈ connectedComponentIn (Q.lemniscate t) z₀, Q.IsRoot α := by
  have hmem : (0 : ℂ) ∈ Q.eval '' connectedComponentIn (Q.lemniscate t) z₀ := by
    rw [image_connectedComponentIn_lemniscate hQ ht hz₀]
    exact mem_ball_self ht
  obtain ⟨α, hαU, hα0⟩ := hmem
  exact ⟨α, hαU, hα0⟩

end

private lemma finite_connectedComponents_lemniscate_pos {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {t : ℝ} (ht : 0 < t) :
    Finite (ConnectedComponents ↥(Q.lemniscate t)) ∧
      Nat.card (ConnectedComponents ↥(Q.lemniscate t)) ≤ Q.roots.toFinset.card := by
  classical
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ; omega
  have hchoose : ∀ c : ConnectedComponents ↥(Q.lemniscate t),
      ∃ α : Q.roots.toFinset,
        (α : ℂ) ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val := by
    intro c
    obtain ⟨α, hαU, hαr⟩ :=
      exists_root_mem_connectedComponentIn_lemniscate hQ ht (Quotient.out c).property
    refine ⟨⟨α, Multiset.mem_toFinset.mpr ((mem_roots hQ0).mpr hαr)⟩, hαU⟩
  choose f hf using hchoose
  have hinj : Function.Injective f := by
    intro c₁ c₂ heq
    have hmem₁ := hf c₁
    have hmem₂ : (f c₁ : ℂ) ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c₂).val := by
      rw [heq]
      exact hf c₂
    have hcomp : connectedComponentIn (Q.lemniscate t) (Quotient.out c₁).val =
        connectedComponentIn (Q.lemniscate t) (Quotient.out c₂).val :=
      (connectedComponentIn_eq hmem₁).trans (connectedComponentIn_eq hmem₂).symm
    exact (Quotient.out_eq' c₁).symm.trans <|
      ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out c₁).property (Quotient.out c₂).property).mpr hcomp).trans
        (Quotient.out_eq' c₂)
  refine ⟨Finite.of_injective f hinj, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective f hinj

public section

/-- Every polynomial lemniscate `Q.lemniscate t` has finitely many connected components. -/
theorem finite_connectedComponents_lemniscate (Q : ℂ[X]) (t : ℝ) :
    Finite (ConnectedComponents ↥(Q.lemniscate t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [lemniscate_eq_empty ht]
    have : IsEmpty (ConnectedComponents ↥(∅ : Set ℂ)) := isEmpty_connectedComponents_empty
    infer_instance
  · by_cases hQ : 1 ≤ Q.natDegree
    · exact (finite_connectedComponents_lemniscate_pos hQ ht).1
    · have hQ0 : Q.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero hQ0]
      by_cases hc : ‖Q.coeff 0‖ < t
      · have hL : (C (Q.coeff 0)).lemniscate t = Set.univ := by simp [lemniscate_C, hc]
        rw [hL]
        have : PreconnectedSpace ↥(Set.univ : Set ℂ) :=
          isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
        exact Finite.of_subsingleton
      · have hL : (C (Q.coeff 0)).lemniscate t = ∅ := by simp [lemniscate_C, hc]
        rw [hL]
        have : IsEmpty (ConnectedComponents ↥(∅ : Set ℂ)) := isEmpty_connectedComponents_empty
        infer_instance

/-- The set of connected components of `Q.lemniscate t` is finite. -/
theorem finite_components_lemniscate (Q : ℂ[X]) (t : ℝ) :
    {U : Set ℂ | ∃ z ∈ Q.lemniscate t, U = connectedComponentIn (Q.lemniscate t) z}.Finite := by
  have : Finite (ConnectedComponents ↥(Q.lemniscate t)) :=
    finite_connectedComponents_lemniscate Q t
  have hsub : {U : Set ℂ | ∃ z ∈ Q.lemniscate t, U = connectedComponentIn (Q.lemniscate t) z} ⊆
      Set.range (fun c : ConnectedComponents ↥(Q.lemniscate t) ↦
        connectedComponentIn (Q.lemniscate t) (Quotient.out c).val) := by
    rintro U ⟨z, hz, rfl⟩
    let c : ConnectedComponents ↥(Q.lemniscate t) := ConnectedComponents.mk ⟨z, hz⟩
    refine ⟨c, ?_⟩
    exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out c).property hz).mp (Quotient.out_eq' c)
  exact (Set.finite_range _).subset hsub

/-- For `t ≤ 0`, `Q.lemniscate t` is empty and hence has `0` connected components. -/
theorem natCard_connectedComponents_lemniscate_of_nonpos {Q : ℂ[X]} {t : ℝ} (ht : t ≤ 0) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) = 0 := by
  rw [lemniscate_eq_empty ht]
  have : IsEmpty (ConnectedComponents ↥(∅ : Set ℂ)) := isEmpty_connectedComponents_empty
  exact Nat.card_of_isEmpty

/-- Connected component count of the lemniscate of a constant polynomial `C c`. -/
theorem natCard_connectedComponents_lemniscate_C (c : ℂ) (t : ℝ) :
    Nat.card (ConnectedComponents ↥((C c).lemniscate t)) = if ‖c‖ < t then 1 else 0 := by
  by_cases h : ‖c‖ < t
  · have hL : (C c).lemniscate t = Set.univ := by simp [lemniscate_C, h]
    rw [hL]
    have : PreconnectedSpace ↥(Set.univ : Set ℂ) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
    have : Nonempty (ConnectedComponents ↥(Set.univ : Set ℂ)) :=
      ⟨ConnectedComponents.mk ⟨0, mem_univ 0⟩⟩
    rw [Nat.card_unique]
    simp [h]
  · have hL : (C c).lemniscate t = ∅ := by simp [lemniscate_C, h]
    rw [hL]
    have : IsEmpty (ConnectedComponents ↥(∅ : Set ℂ)) := isEmpty_connectedComponents_empty
    rw [Nat.card_of_isEmpty]
    simp [h]

/-- Connected component count for a polynomial of `natDegree = 0`. -/
theorem natCard_connectedComponents_lemniscate_of_natDegree_eq_zero {Q : ℂ[X]}
    (hQ : Q.natDegree = 0) (t : ℝ) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) = if ‖Q.eval 0‖ < t then 1 else 0 := by
  rw [eq_C_of_natDegree_eq_zero hQ, natCard_connectedComponents_lemniscate_C, eval_C]

/-- For `1 ≤ Q.natDegree` and `0 < t`, `Q.lemniscate t` has at least `1` connected component. -/
theorem one_le_natCard_connectedComponents_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ}
    (ht : 0 < t) :
    1 ≤ Nat.card (ConnectedComponents ↥(Q.lemniscate t)) := by
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0, natDegree_zero] at hQ; omega)]
    exact_mod_cast hQ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Q hdeg.ne'
  have hmem : α ∈ Q.lemniscate t := by
    rw [mem_lemniscate, hα.eq_zero, norm_zero]
    exact ht
  have : Nonempty (ConnectedComponents ↥(Q.lemniscate t)) :=
    ⟨ConnectedComponents.mk ⟨α, hmem⟩⟩
  have : Finite (ConnectedComponents ↥(Q.lemniscate t)) :=
    finite_connectedComponents_lemniscate Q t
  exact Nat.card_pos

/-- The number of connected components of `Q.lemniscate t` is at most the number of distinct roots
of `Q`. -/
theorem natCard_connectedComponents_lemniscate_le_card_roots_toFinset {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {t : ℝ} (ht : 0 < t) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) ≤ Q.roots.toFinset.card :=
  (finite_connectedComponents_lemniscate_pos hQ ht).2

/-- The number of connected components of `Q.lemniscate t` is at most `Q.natDegree`. -/
theorem natCard_connectedComponents_lemniscate_le_natDegree {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {t : ℝ} (ht : 0 < t) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) ≤ Q.natDegree :=
  (natCard_connectedComponents_lemniscate_le_card_roots_toFinset hQ ht).trans
    ((Multiset.toFinset_card_le Q.roots).trans Q.card_roots')

/-! ### 2. Simple Connectedness, Properness, and Riemann Biholomorphism -/

/-- Every connected component of `Q.lemniscate t` (`1 ≤ Q.natDegree`, `0 < t`) is simply
connected. -/
theorem isSimplyConnected_connectedComponentIn_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {t : ℝ} (ht : 0 < t) {z₀ : ℂ} (hz₀ : z₀ ∈ Q.lemniscate t) :
    IsSimplyConnected (connectedComponentIn (Q.lemniscate t) z₀) := by
  have hU_open : IsOpen (connectedComponentIn (Q.lemniscate t) z₀) :=
    (isOpen_lemniscate Q t).connectedComponentIn
  have hU_conn : IsConnected (connectedComponentIn (Q.lemniscate t) z₀) :=
    isConnected_connectedComponentIn_iff.mpr hz₀
  have hU_bdd : Bornology.IsBounded (connectedComponentIn (Q.lemniscate t) z₀) :=
    (isBounded_lemniscate hQ t).subset (connectedComponentIn_subset _ _)
  have hU_compl : IsConnected (connectedComponentIn (Q.lemniscate t) z₀)ᶜ :=
    Q.isConnected_compl_connectedComponentIn_preimage hQ isOpen_ball isBounded_ball
      (isConnected_compl_ball_zero ht) z₀
  have hfill : TauCeti.filledHull (connectedComponentIn (Q.lemniscate t) z₀) =
      connectedComponentIn (Q.lemniscate t) z₀ :=
    TauCeti.filledHull_eq_self hU_compl.isPreconnected fun hbdd ↦
      NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self _).symm ▸ hU_bdd.union hbdd)
  exact TauCeti.isSimplyConnected_of_filledHull_subset hU_open hU_conn hfill.le

/-- For `r < t`, the sublevel intersection with `connectedComponentIn (Q.lemniscate t) z₀` equals
its intersection with `closure (connectedComponentIn (Q.lemniscate t) z₀)`. -/
theorem connectedComponentIn_lemniscate_inter_preimage_closedBall_eq {Q : ℂ[X]} {t r : ℝ}
    (hrt : r < t) (z₀ : ℂ) :
    connectedComponentIn (Q.lemniscate t) z₀ ∩ Q.eval ⁻¹' Metric.closedBall (0 : ℂ) r =
      closure (connectedComponentIn (Q.lemniscate t) z₀) ∩
        Q.eval ⁻¹' Metric.closedBall (0 : ℂ) r := by
  ext z
  constructor
  · exact fun ⟨hzU, hzr⟩ ↦ ⟨subset_closure hzU, hzr⟩
  · rintro ⟨hzcl, hzr⟩
    have hzL : z ∈ Q.lemniscate t :=
      mem_lemniscate.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hzr) hrt)
    refine ⟨?_, hzr⟩
    by_contra hzU
    have hfr : z ∈ frontier (connectedComponentIn (Q.lemniscate t) z₀) :=
      ⟨hzcl, by rwa [(isOpen_lemniscate Q t).connectedComponentIn.interior_eq]⟩
    exact TauCeti.frontier_connectedComponentIn_subset_compl (isOpen_lemniscate Q t) z₀ hfr hzL

/-- For `1 ≤ Q.natDegree` and `r < t`, the sublevel intersection with a lemniscate component is
compact. -/
theorem isCompact_connectedComponentIn_lemniscate_inter_preimage_closedBall {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {t r : ℝ} (hrt : r < t) (z₀ : ℂ) :
    IsCompact
      (connectedComponentIn (Q.lemniscate t) z₀ ∩ Q.eval ⁻¹' Metric.closedBall (0 : ℂ) r) := by
  rw [connectedComponentIn_lemniscate_inter_preimage_closedBall_eq hrt z₀]
  have hcl_cpt : IsCompact (closure (connectedComponentIn (Q.lemniscate t) z₀)) :=
    ((isBounded_lemniscate hQ t).subset (connectedComponentIn_subset _ _)).isCompact_closure
  exact hcl_cpt.inter_right (isClosed_closedBall.preimage Q.continuous)

/-- Riemann biholomorphism between `Metric.ball 0 1` and a connected component `U` of
`Q.lemniscate t` (`1 ≤ Q.natDegree`, `0 < t`), together with uniform boundary modulus convergence
`‖(t : ℂ)⁻¹ * Q.eval (φ w)‖ → 1` as `‖w‖ → 1⁻`. -/
theorem exists_biholomorph_ball_connectedComponentIn_lemniscate {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {t : ℝ} (ht : 0 < t) {z₀ : ℂ} (hz₀ : z₀ ∈ Q.lemniscate t) :
    ∃ φ ψ : ℂ → ℂ,
      Set.BijOn φ (Metric.ball (0 : ℂ) 1) (connectedComponentIn (Q.lemniscate t) z₀) ∧
      Set.BijOn ψ (connectedComponentIn (Q.lemniscate t) z₀) (Metric.ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ ψ (connectedComponentIn (Q.lemniscate t) z₀) ∧
      Set.LeftInvOn ψ φ (Metric.ball (0 : ℂ) 1) ∧
      Set.RightInvOn ψ φ (connectedComponentIn (Q.lemniscate t) z₀) ∧
      (∀ ρ < (1 : ℝ), ∃ δ < (1 : ℝ), ∀ w ∈ Metric.ball (0 : ℂ) 1,
        δ ≤ ‖w‖ → ρ ≤ ‖(t : ℂ)⁻¹ * Q.eval (φ w)‖) := by
  set U := connectedComponentIn (Q.lemniscate t) z₀
  have hUo : IsOpen U := (isOpen_lemniscate Q t).connectedComponentIn
  have hUsc : IsSimplyConnected U := isSimplyConnected_connectedComponentIn_lemniscate hQ ht hz₀
  have hUne : U ≠ Set.univ := fun heq ↦ NormedSpace.unbounded_univ ℝ ℂ
    (heq ▸ (isBounded_lemniscate hQ t).subset (connectedComponentIn_subset _ _))
  obtain ⟨ψ, hψbij, hψdiff, hφdiff, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hUo hUsc hUne
  set φ := Function.invFunOn ψ U
  have hφbij : Set.BijOn φ (Metric.ball (0 : ℂ) 1) U :=
    ⟨hψbij.surjOn.mapsTo_invFunOn, hright.injOn, fun z hz ↦
      ⟨ψ z, hψbij.mapsTo hz, hleft hz⟩⟩
  refine ⟨φ, ψ, hφbij, hψbij, hφdiff, hψdiff, hright, hleft, fun ρ hρ ↦ ?_⟩
  set K := U ∩ Q.eval ⁻¹' Metric.closedBall (0 : ℂ) (ρ * t)
  have hKcpt : IsCompact K :=
    isCompact_connectedComponentIn_lemniscate_inter_preimage_closedBall hQ
      (by nlinarith : ρ * t < t) z₀
  have hCsub : ψ '' K ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro w ⟨z, hzK, rfl⟩
    exact hψbij.mapsTo hzK.1
  obtain ⟨δ, hδ1, hδlt⟩ := exists_norm_lt_of_isCompact_subset_ball
    (hKcpt.image_of_continuousOn (hψdiff.continuousOn.mono inter_subset_left)) hCsub
  refine ⟨δ, hδ1, fun w hw hδw ↦ ?_⟩
  by_contra! hlt
  have hnorm_tinv : ‖(t : ℂ)⁻¹‖ = t⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
  rw [norm_mul, hnorm_tinv] at hlt
  have hQlt : ‖Q.eval (φ w)‖ < ρ * t := by
    calc ‖Q.eval (φ w)‖ = t * (t⁻¹ * ‖Q.eval (φ w)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      _ < t * ρ := mul_lt_mul_of_pos_left hlt ht
      _ = ρ * t := mul_comm t ρ
  have hw_mem : w ∈ ψ '' K := by
    refine ⟨φ w, ⟨hφbij.mapsTo hw, ?_⟩, hright hw⟩
    simpa [mem_closedBall_zero_iff] using hQlt.le
  exact (hδlt w hw_mem).not_ge hδw

end

end Polynomial

/-! ### 3. Fatou–Radó Factorization and Walsh–Blaschke Critical Point Theorem -/

namespace Complex

private lemma one_sub_conj_mul_ne_zero_of_norm_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a * z ≠ 0 := by
  intro h
  have h1 : ‖starRingEnd ℂ a * z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

public section

/-- Analytic order of a Blaschke factor `blaschkeFactor a` (`‖a‖ < 1`) at any point of the
closed unit disc `closedBall 0 1`. -/
theorem analyticOrderAt_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    analyticOrderAt (blaschkeFactor a) z = if z = a then 1 else 0 := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one ha (mem_closedBall_zero_iff.mp hz)
  have hfn : blaschkeFactor a =
      (fun w ↦ w - a) * (fun w ↦ (1 - starRingEnd ℂ a * w)⁻¹) :=
    funext fun w ↦ by simp only [blaschkeFactor_def, Pi.mul_apply, div_eq_mul_inv]
  have hd_an : AnalyticAt ℂ (fun w ↦ (1 - starRingEnd ℂ a * w)⁻¹) z :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden
  have hd_ord : analyticOrderAt (fun w ↦ (1 - starRingEnd ℂ a * w)⁻¹) z = 0 :=
    hd_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero hden)
  have hnum_an : AnalyticAt ℂ (fun w ↦ w - a) z := analyticAt_id.sub analyticAt_const
  rw [hfn, analyticOrderAt_mul hnum_an hd_an, hd_ord, add_zero]
  by_cases hza : z = a
  · subst hza
    simp [analyticOrderAt_id_sub_const_self]
  · simp [hza, hnum_an.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hza)]

/-- Analytic order of a finite Blaschke product `blaschkeProduct u A` at any point of
`closedBall 0 1`. -/
theorem analyticOrderAt_blaschkeProduct_closedBall (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    analyticOrderAt (blaschkeProduct u A) z = A.count z := by
  induction A using Multiset.induction_on with
  | empty =>
    have hfn : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
    rw [hfn, analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u)]
    simp
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    have hfn : blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s :=
      funext (blaschkeProduct_cons u a s)
    have hmem : z ∈ {w : ℂ | starRingEnd ℂ a * w ≠ 1} := fun heq ↦
      one_sub_conj_mul_ne_zero_of_norm_le_one hA.1 (mem_closedBall_zero_iff.mp hz)
        (sub_eq_zero.mpr heq.symm)
    have hfa : AnalyticAt ℂ (blaschkeFactor a) z := analyticOnNhd_blaschkeFactor a z hmem
    have hBs : AnalyticAt ℂ (blaschkeProduct u s) z :=
      analyticOnNhd_blaschkeProduct_closedBall u hA.2 z hz
    rw [hfn, analyticOrderAt_mul hfa hBs, analyticOrderAt_blaschkeFactor hA.1 hz, ih hA.2,
      Multiset.count_cons]
    by_cases h : z = a <;> simp [h, add_comm]

/-- Natural analytic order of `blaschkeProduct u A` at any point of `closedBall 0 1`. -/
theorem analyticOrderNatAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    analyticOrderNatAt (blaschkeProduct u A) z = A.count z := by
  rw [analyticOrderNatAt, analyticOrderAt_blaschkeProduct_closedBall u hA hz, ENat.toNat_natCast]

/-- Poisson-kernel boundary formula for a single Blaschke factor on `sphere 0 1`. -/
theorem mul_logDeriv_blaschkeFactor {a w : ℂ} (ha : ‖a‖ < 1)
    (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w * logDeriv (blaschkeFactor a) w = ((1 - ‖a‖ ^ 2) / ‖w - a‖ ^ 2 : ℝ) := by
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hden : 1 - starRingEnd ℂ a * w ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one ha hw1.le
  have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [h] at hw1
    linarith
  have hfn : blaschkeFactor a = fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z) :=
    funext fun z ↦ blaschkeFactor_def a z
  have hd_num : HasDerivAt (fun z : ℂ ↦ z - a) 1 w := (hasDerivAt_id w).sub_const a
  have hd_den : HasDerivAt (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (-starRingEnd ℂ a) w := by
    simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
  have hd : HasDerivAt (blaschkeFactor a)
      ((1 * (1 - starRingEnd ℂ a * w) - (w - a) * (-starRingEnd ℂ a)) /
        (1 - starRingEnd ℂ a * w) ^ 2) w := by
    rw [hfn]
    exact hd_num.div hd_den hden
  have hnum_eq : 1 * (1 - starRingEnd ℂ a * w) - (w - a) * (-starRingEnd ℂ a) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hac : a * starRingEnd ℂ a = (‖a‖ : ℂ) ^ 2 := Complex.mul_conj' a
    push_cast
    linear_combination -hac
  have hlog : logDeriv (blaschkeFactor a) w =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((w - a) * (1 - starRingEnd ℂ a * w)) := by
    rw [logDeriv_apply, hd.deriv, hnum_eq, blaschkeFactor_def]
    field_simp [hden, hwa]
  have hw_conj : w * starRingEnd ℂ w = 1 := by
    simp [hw1]
  have hwa_conj : (w - a) * starRingEnd ℂ (w - a) = (‖w - a‖ : ℂ) ^ 2 :=
    Complex.mul_conj' (w - a)
  have hwa_conj_ne : starRingEnd ℂ (w - a) ≠ 0 := fun h ↦
    hwa ((starRingEnd ℂ).injective (by simpa only [map_zero] using h))
  have hfactor :
      (w - a) * (1 - starRingEnd ℂ a * w) = w * ((w - a) * starRingEnd ℂ (w - a)) := by
    calc (w - a) * (1 - starRingEnd ℂ a * w)
        = (w - a) * (w * starRingEnd ℂ w - starRingEnd ℂ a * w) := by rw [hw_conj]
      _ = w * ((w - a) * (starRingEnd ℂ w - starRingEnd ℂ a)) := by ring
      _ = w * ((w - a) * starRingEnd ℂ (w - a)) := by rw [map_sub]
  have hwne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw1]; exact one_ne_zero)
  rw [hlog, hfactor, hwa_conj]
  push_cast
  field_simp [hwa, hwne]

/-- Poisson-kernel boundary formula for a finite Blaschke product on `sphere 0 1`. -/
theorem mul_logDeriv_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w * logDeriv (blaschkeProduct u A) w =
      ((A.map fun a : ℂ ↦ (1 - ‖a‖ ^ 2) / ‖w - a‖ ^ 2).sum : ℝ) := by
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  induction A using Multiset.induction_on with
  | empty =>
    have hfn : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
    rw [hfn, logDeriv_const]
    simp
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    have hfn : blaschkeProduct u (a ::ₘ s) =
        fun z ↦ blaschkeFactor a z * blaschkeProduct u s z :=
      funext (blaschkeProduct_cons u a s)
    have hfa : blaschkeFactor a w ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_blaschkeFactor_eq_one hA.1 hw]
      exact one_ne_zero
    have hBs : blaschkeProduct u s w ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_blaschkeProduct_eq_one u hA.2 hw]
      exact one_ne_zero
    have hmem : w ∈ {z : ℂ | starRingEnd ℂ a * z ≠ 1} := fun heq ↦
      one_sub_conj_mul_ne_zero_of_norm_le_one hA.1 hw1.le (sub_eq_zero.mpr heq.symm)
    have hda : DifferentiableAt ℂ (blaschkeFactor a) w :=
      (analyticOnNhd_blaschkeFactor a w hmem).differentiableAt
    have hds : DifferentiableAt ℂ (blaschkeProduct u s) w :=
      (analyticOnNhd_blaschkeProduct_closedBall u hA.2 w
        (mem_closedBall_zero_iff.mpr hw1.le)).differentiableAt
    rw [hfn, logDeriv_fun_mul w hfa hBs hda hds, mul_add,
      mul_logDeriv_blaschkeFactor hA.1 hw, ih hA.2]
    simp [Multiset.map_cons, Multiset.sum_cons, Complex.ofReal_add]

end

private lemma exists_mem_ball_notMem_multiset (A : Multiset ℂ) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, w ∉ A := by
  let f : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective f := by
    intro m n h
    have hre : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) := congrArg Complex.re h
    have hmn : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_injective (by simpa [one_div] using hre)
    exact Nat.cast_injective (R := ℝ) (add_right_cancel hmn)
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj
  obtain ⟨w, hw_range, hwA⟩ := (hinf.sdiff A.finite_toSet).nonempty
  obtain ⟨n, rfl⟩ := hw_range
  refine ⟨f n, ?_, hwA⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_lt_one (by positivity)]
  linarith

private lemma exists_delta_norm_blaschkeProduct_gt (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ δ < (1 : ℝ), ∀ w ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖w‖ → ρ < ‖blaschkeProduct u A w‖ := by
  set B := blaschkeProduct u A
  set K := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | ‖B z‖ ≤ ρ}
  have hB_cont : ContinuousOn B (Metric.closedBall (0 : ℂ) 1) :=
    (analyticOnNhd_blaschkeProduct_closedBall u hA).continuousOn
  have : CompactSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hpre : IsClosed {z : ↥(Metric.closedBall (0 : ℂ) 1) | ‖B z‖ ≤ ρ} :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hB_cont).norm
  have hK_eq : K = ((↑) : ↥(Metric.closedBall (0 : ℂ) 1) → ℂ) ''
      {z : ↥(Metric.closedBall (0 : ℂ) 1) | ‖B z‖ ≤ ρ} := by
    ext z
    simp only [K, mem_inter_iff, mem_ofPred_eq, mem_image, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hz, hB⟩ ↦ ⟨hz, hB⟩, fun ⟨hz, hB⟩ ↦ ⟨hz, hB⟩⟩
  have hK_cpt : IsCompact K := hK_eq ▸ hpre.isCompact.image continuous_subtypeVal
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z ⟨hzcl, hBz⟩
    rw [mem_closedBall_zero_iff] at hzcl
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne hzcl fun h1 ↦ ?_
    have hnorm1 : ‖B z‖ = 1 :=
      norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr h1)
    have hle : ‖B z‖ ≤ ρ := hBz
    linarith
  obtain ⟨δ, hδ1, hδlt⟩ := exists_norm_lt_of_isCompact_subset_ball hK_cpt hK_sub
  refine ⟨δ, hδ1, fun w hw hδw ↦ ?_⟩
  by_contra! hle
  exact (hδlt w ⟨ball_subset_closedBall hw, hle⟩).not_ge hδw

private lemma norm_le_of_forall_mem_ball_ge_norm_le {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) {δ M : ℝ} (hδ : δ < 1)
    (hle : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖ζ‖ → ‖h ζ‖ ≤ M) :
    ‖h w‖ ≤ M := by
  let r : ℝ := (max (max 0 δ) ‖w‖ + 1) / 2
  have h0 : 0 ≤ max (max 0 δ) ‖w‖ := le_trans (le_max_left 0 δ) (le_max_left _ _)
  have hm : max (max 0 δ) ‖w‖ < 1 :=
    max_lt (max_lt zero_lt_one hδ) (mem_ball_zero_iff.mp hw)
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hw_r : w ∈ closure (Metric.ball (0 : ℂ) r) :=
    subset_closure (mem_ball_zero_iff.mpr (by
      have hle_w : ‖w‖ ≤ max (max 0 δ) ‖w‖ := le_max_right _ _
      dsimp [r]; linarith))
  have hdcl : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) r) :=
    ⟨hh.mono (ball_subset_ball hr_lt.le),
      (hh.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt))).continuousOn⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdcl (fun ζ hζ ↦ ?_) hw_r
  rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hζ
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ ▸ hr_lt)
  have hζ_ge : δ ≤ ‖ζ‖ := by
    have hle_δ : δ ≤ max (max 0 δ) ‖w‖ := le_trans (le_max_right 0 δ) (le_max_left _ _)
    dsimp [r] at hζ; linarith
  exact hle ζ hζ_ball hζ_ge

public section

/-- **Fatou–Radó proper unit-disc factorization**: any bounded holomorphic function on
`ball (0 : ℂ) 1` (`‖f w‖ ≤ 1`), not identically zero, whose modulus approaches `1` uniformly
toward `sphere (0 : ℂ) 1`, has finitely many zeros `A` in `ball 0 1` (counted with
`analyticOrderNatAt`) and equals `blaschkeProduct u A` on `ball 0 1` for some `u : Circle`. -/
theorem eqOn_blaschkeProduct_of_tendsto_norm_sphere {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hnorm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1)
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) 1, f w ≠ 0)
    (hboundary : ∀ ρ < (1 : ℝ), ∃ δ < (1 : ℝ), ∀ w ∈ Metric.ball (0 : ℂ) 1,
      δ ≤ ‖w‖ → ρ ≤ ‖f w‖) :
    ∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧
      (∀ a ∈ Metric.ball (0 : ℂ) 1, A.count a = analyticOrderNatAt f a) ∧
      Set.EqOn f (blaschkeProduct u A) (Metric.ball (0 : ℂ) 1) := by
  classical
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  obtain ⟨δ₀, hδ₀, hbd₀⟩ := hboundary (1 / 2) (by norm_num)
  set r₀ := max 0 δ₀
  have hr₀_lt : r₀ < 1 := max_lt zero_lt_one hδ₀
  obtain ⟨w₀, hw₀, hfw₀⟩ := hne
  have hfin : {w ∈ Metric.closedBall (0 : ℂ) r₀ | f w = 0}.Finite :=
    hf_an.finite_setOf_mem_and_eq_zero_of_isCompact (convex_ball (0 : ℂ) 1).isPreconnected
      hw₀ hfw₀ (isCompact_closedBall 0 r₀) (closedBall_subset_ball hr₀_lt)
  set S : Finset ℂ := hfin.toFinset
  have hS_iff : ∀ a : ℂ, a ∈ S ↔ a ∈ Metric.ball (0 : ℂ) 1 ∧ f a = 0 := by
    intro a
    simp only [S, Set.Finite.mem_toFinset, mem_ofPred_eq]
    constructor
    · exact fun ⟨ha, hfa⟩ ↦ ⟨closedBall_subset_ball hr₀_lt ha, hfa⟩
    · rintro ⟨ha, hfa⟩
      refine ⟨mem_closedBall_zero_iff.mpr ?_, hfa⟩
      by_contra! hgt
      have hhalf : (1 / 2 : ℝ) ≤ ‖f a‖ := hbd₀ a ha (le_trans (le_max_right 0 δ₀) hgt.le)
      rw [hfa, norm_zero] at hhalf
      norm_num at hhalf
  set A : Multiset ℂ := ∑ a ∈ S, Multiset.replicate (analyticOrderNatAt f a) a
  have hcount : ∀ a ∈ Metric.ball (0 : ℂ) 1, A.count a = analyticOrderNatAt f a := by
    intro a ha
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    rw [Finset.sum_ite_eq']
    split_ifs with haS
    · rfl
    · have hfa : f a ≠ 0 := fun h0 ↦ haS ((hS_iff a).mpr ⟨ha, h0⟩)
      symm
      simp [analyticOrderNatAt, (hf_an a ha).analyticOrderAt_eq_zero.mpr hfa]
  have hA : IsUnitDiscBlaschkeZeros A := by
    rw [isUnitDiscBlaschkeZeros_iff]
    intro a haA
    have hcnt : 0 < A.count a := Multiset.count_pos.mpr haA
    rw [Multiset.count_sum'] at hcnt
    obtain ⟨b, hbS, hbrep⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcnt.ne'
    simp only [Multiset.count_replicate, ne_eq, ite_eq_right_iff, not_forall] at hbrep
    obtain ⟨hba, _⟩ := hbrep
    subst hba
    exact mem_ball_zero_iff.mp ((hS_iff b).mp hbS).1
  set B := blaschkeProduct 1 A
  have hB_an : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) 1) :=
    analyticOnNhd_blaschkeProduct_closedBall 1 hA
  have hB_ball : AnalyticOnNhd ℂ B (Metric.ball (0 : ℂ) 1) :=
    hB_an.mono ball_subset_closedBall
  have hdiv : MeromorphicOn.divisor f (Metric.ball (0 : ℂ) 1) =
      MeromorphicOn.divisor B (Metric.ball (0 : ℂ) 1) := by
    ext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [hf_an.meromorphicOn.divisor_eq_analyticOrderNatAt (hf_an z hz) hz,
        hB_ball.meromorphicOn.divisor_eq_analyticOrderNatAt (hB_ball z hz) hz,
        analyticOrderNatAt_blaschkeProduct 1 hA (ball_subset_closedBall hz), hcount z hz]
    · have h1 : MeromorphicOn.divisor f (Metric.ball (0 : ℂ) 1) z = 0 :=
        not_not.mp fun h ↦ hz ((MeromorphicOn.divisor f (Metric.ball 0 1)).supportWithinDomain h)
      have h2 : MeromorphicOn.divisor B (Metric.ball (0 : ℂ) 1) z = 0 :=
        not_not.mp fun h ↦ hz ((MeromorphicOn.divisor B (Metric.ball 0 1)).supportWithinDomain h)
      rw [h1, h2]
  have hB_ne : ∃ w ∈ Metric.ball (0 : ℂ) 1, B w ≠ 0 := by
    obtain ⟨w, hw, hwA⟩ := exists_mem_ball_notMem_multiset A
    exact ⟨w, hw, mt (blaschkeProduct_eq_zero_iff 1 hA hw).mp hwA⟩
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball (0 : ℂ) 1) (nonempty_ball.mpr one_pos)
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL, hfg⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hsc isOpen_ball hf_an hB_ball ⟨w₀, hw₀, hfw₀⟩ hB_ne hdiv
  set g : ℂ → ℂ := fun w ↦ Complex.exp (L w)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hL.cexp
  have hg_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ = 1 := by
    intro w hw
    apply le_antisymm
    · by_contra! hgt
      let ρ : ℝ := (1 + ‖g w‖⁻¹) / 2
      have hinv_lt : ‖g w‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
      have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
      obtain ⟨δ, hδ1, hδB⟩ := exists_delta_norm_blaschkeProduct_gt 1 hA hρ_lt
      have hle_r : ‖g w‖ ≤ ρ⁻¹ := by
        refine norm_le_of_forall_mem_ball_ge_norm_le hg_diff hw hδ1 fun ζ hζ_ball hζ_ge ↦ ?_
        have hBρ : ρ < ‖B ζ‖ := hδB ζ hζ_ball hζ_ge
        have hBζ_eq : B ζ * g ζ = f ζ := (hfg hζ_ball).symm
        have hfζ : ‖B ζ‖ * ‖g ζ‖ ≤ 1 := by rw [← norm_mul, hBζ_eq]; exact hnorm ζ hζ_ball
        calc ‖g ζ‖ ≤ 1 / ‖B ζ‖ := (le_div_iff₀' (hρ_pos.trans hBρ)).mpr hfζ
          _ ≤ 1 / ρ := one_div_le_one_div_of_le hρ_pos hBρ.le
          _ = ρ⁻¹ := one_div ρ
      have hρ_inv_lt : ρ⁻¹ < ‖g w‖ := by
        rw [inv_lt_iff_one_lt_mul₀ hρ_pos]
        have hlt : ‖g w‖⁻¹ < ρ := by dsimp [ρ]; linarith
        have hgw_pos : 0 < ‖g w‖ := zero_lt_one.trans hgt
        calc 1 = ‖g w‖⁻¹ * ‖g w‖ := (inv_mul_cancel₀ hgw_pos.ne').symm
          _ < ρ * ‖g w‖ := mul_lt_mul_of_pos_right hlt hgw_pos
          _ = ‖g w‖ * ρ := mul_comm ρ ‖g w‖
      linarith
    · by_contra! hlt
      have hgw_pos : 0 < ‖g w‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
      let ρ : ℝ := (‖g w‖ + 1) / 2
      have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
      have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
      obtain ⟨δ, hδ1, hδbd⟩ := hboundary ρ hρ_lt
      have hinv_diff : DifferentiableOn ℂ (fun z ↦ (g z)⁻¹) (Metric.ball (0 : ℂ) 1) :=
        hg_diff.inv fun _ _ ↦ Complex.exp_ne_zero _
      have hle_r : ‖(g w)⁻¹‖ ≤ ρ⁻¹ := by
        refine norm_le_of_forall_mem_ball_ge_norm_le hinv_diff hw hδ1 fun ζ hζ_ball hζ_ge ↦ ?_
        have hfρ : ρ ≤ ‖f ζ‖ := hδbd ζ hζ_ball hζ_ge
        have hB1 : ‖B ζ‖ ≤ 1 := norm_blaschkeProduct_le_one 1 hA hζ_ball
        have hfgζ : f ζ = B ζ * g ζ := hfg hζ_ball
        have hg_ge : ρ ≤ ‖g ζ‖ := by
          calc ρ ≤ ‖f ζ‖ := hfρ
            _ = ‖B ζ‖ * ‖g ζ‖ := by rw [hfgζ, norm_mul]
            _ ≤ 1 * ‖g ζ‖ := mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)
            _ = ‖g ζ‖ := one_mul _
        rw [norm_inv]
        exact inv_anti₀ hρ_pos hg_ge
      rw [norm_inv] at hle_r
      have hρ_le : ρ ≤ ‖g w‖ := (inv_le_inv₀ hgw_pos hρ_pos).mp hle_r
      dsimp [ρ] at hρ_le
      linarith
  have hg_const : Set.EqOn g (Function.const ℂ (g 0)) (Metric.ball (0 : ℂ) 1) :=
    Complex.eq_const_of_exists_max hg_diff (mem_ball_self zero_lt_one) fun w hw ↦
      le_of_eq ((hg_norm w hw).trans (hg_norm 0 (mem_ball_self zero_lt_one)).symm)
  let u : Circle := ⟨g 0, mem_sphere_zero_iff_norm.mpr (hg_norm 0 (mem_ball_self zero_lt_one))⟩
  refine ⟨u, A, hA, hcount, fun w hw ↦ ?_⟩
  calc f w = B w * g w := hfg hw
    _ = blaschkeProduct 1 A w * (u : ℂ) := by rw [hg_const hw]; rfl
    _ = blaschkeProduct 1 A w * blaschkeProduct u 0 w := by rw [blaschkeProduct_zero]
    _ = blaschkeProduct u A w := by
        rw [blaschkeProduct_mul_blaschkeProduct 1 u A 0 w, one_mul, add_zero]

end

private lemma multiset_mem_le_sum_of_nonneg {m : Multiset ℝ} {x : ℝ} (hx : x ∈ m)
    (hnonneg : ∀ y ∈ m, 0 ≤ y) : x ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : 0 ≤ a := hnonneg a (Multiset.mem_cons_self a s)
    have hs : ∀ y ∈ s, 0 ≤ y := fun y hy ↦ hnonneg y (Multiset.mem_cons_of_mem hy)
    rcases Multiset.mem_cons.mp hx with rfl | hxs
    · exact le_add_of_nonneg_right (Multiset.sum_nonneg hs)
    · exact le_add_of_nonneg_of_le ha (ih hxs hs)

public section

/-- **Walsh–Blaschke critical point theorem**: for any finite Blaschke product
`B = blaschkeProduct u A` of degree `A.card ≥ 1` (`A ≠ 0`), the critical points of `B` in
`ball (0 : ℂ) 1` counted with multiplicity total `A.card - 1`:
`1 + ∑ᶠ w ∈ ball 0 1, analyticOrderNatAt (deriv (blaschkeProduct u A)) w = A.card`. -/
theorem one_add_finsum_analyticOrderNatAt_deriv_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (hAne : A ≠ 0) :
    1 + ∑ᶠ w ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (deriv (blaschkeProduct u A)) w = A.card := by
  set B := blaschkeProduct u A
  have hB_an : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) 1) :=
    analyticOnNhd_blaschkeProduct_closedBall u hA
  have hD_an : AnalyticOnNhd ℂ (deriv B) (Metric.closedBall (0 : ℂ) 1) := hB_an.deriv
  have hf_an : AnalyticOnNhd ℂ (fun w ↦ w * deriv B w) (Metric.closedBall (0 : ℂ) 1) :=
    (analyticOnNhd_id (𝕜 := ℂ)).mul hD_an
  have hL_pos : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      0 < (A.map fun a : ℂ ↦ (1 - ‖a‖ ^ 2) / ‖w - a‖ ^ 2).sum := by
    intro w hw
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero hAne
    have hnonneg : ∀ x ∈ A.map fun a : ℂ ↦ (1 - ‖a‖ ^ 2) / ‖w - a‖ ^ 2, 0 ≤ x := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      have ha1 : ‖a‖ < 1 := isUnitDiscBlaschkeZeros_iff.mp hA a ha
      have hnum : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      positivity
    have ha₀_lt : ‖a₀‖ < 1 := isUnitDiscBlaschkeZeros_iff.mp hA a₀ ha₀
    have hwa₀ : w - a₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hw1; linarith
    have hterm_pos : 0 < (1 - ‖a₀‖ ^ 2) / ‖w - a₀‖ ^ 2 :=
      div_pos (by nlinarith [norm_nonneg a₀]) (sq_pos_of_pos (norm_pos_iff.mpr hwa₀))
    exact lt_of_lt_of_le hterm_pos
      (multiset_mem_le_sum_of_nonneg (Multiset.mem_map_of_mem _ ha₀) hnonneg)
  have hmul_eq : ∀ w ∈ Metric.sphere (0 : ℂ) 1,
      w * deriv B w =
        (((A.map fun a : ℂ ↦ (1 - ‖a‖ ^ 2) / ‖w - a‖ ^ 2).sum : ℝ) : ℂ) * B w := by
    intro w hw
    have hBw0 : B w ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_blaschkeProduct_eq_one u hA hw]
      exact one_ne_zero
    calc w * deriv B w = (w * logDeriv B w) * B w := by
          rw [logDeriv_apply, mul_assoc, div_mul_cancel₀ _ hBw0]
      _ = _ := by rw [mul_logDeriv_blaschkeProduct u hA hw]
  have hrouche :
      ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖w * deriv B w - B w‖ < ‖w * deriv B w‖ + ‖B w‖ := by
    intro w hw
    set L := (A.map fun a : ℂ ↦ (1 - ‖a‖ ^ 2) / ‖w - a‖ ^ 2).sum
    have hLpos : 0 < L := hL_pos w hw
    have hBw_norm : ‖B w‖ = 1 := norm_blaschkeProduct_eq_one u hA hw
    have hsub : w * deriv B w - B w = ((L - 1 : ℝ) : ℂ) * B w := by
      rw [hmul_eq w hw]
      push_cast
      ring
    rw [hsub, hmul_eq w hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hBw_norm, mul_one, mul_one, abs_of_pos hLpos]
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hcount := TauCeti.rouche_symm hf_an hB_an hrouche
  have hrhs : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt B w) = A.card := by
    have hcongr : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt B w) =
        ∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, A.count w :=
      finsum_mem_congr rfl fun w hw ↦
        analyticOrderNatAt_blaschkeProduct u hA (ball_subset_closedBall hw)
    rw [hcongr]
    have hsub1 : Metric.ball (0 : ℂ) 1 ∩ Function.support (fun w ↦ A.count w) ⊆
        (A.toFinset : Set ℂ) := by
      rintro w ⟨_, hws⟩
      simp only [Function.mem_support, ne_eq, Multiset.count_eq_zero] at hws
      exact Multiset.mem_toFinset.mpr (not_not.mp hws)
    have hsub2 : (A.toFinset : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      exact mem_ball_zero_iff.mpr
        (isUnitDiscBlaschkeZeros_iff.mp hA w (Multiset.mem_toFinset.mp hw))
    rw [finsum_mem_eq_sum_of_subset _ hsub1 hsub2, Multiset.toFinset_sum_count_eq]
  have hD1 : deriv B 1 ≠ 0 := by
    have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
    have hmul := hmul_eq 1 h1
    rw [one_mul] at hmul
    rw [hmul]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (hL_pos 1 h1).ne') ?_
    rw [← norm_ne_zero_iff, norm_blaschkeProduct_eq_one u hA h1]
    exact one_ne_zero
  have hD_ntop : ∀ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderAt (deriv B) w ≠ ⊤ := fun w hw ↦
    hD_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall (0 : ℂ) 1).isPreconnected
      (by simp : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1) (ball_subset_closedBall hw)
      (by simp [(hD_an 1 (by simp)).analyticOrderAt_eq_zero.mpr hD1])
  have hlhs_pt : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (fun z ↦ z * deriv B z) w =
        (if w = 0 then 1 else 0) + analyticOrderNatAt (deriv B) w := by
    intro w hw
    have hid_ntop : analyticOrderAt (id : ℂ → ℂ) w ≠ ⊤ := by
      by_cases hw0 : w = 0
      · subst hw0; simp [analyticOrderAt_id]
      · simp [(analyticAt_id.analyticOrderAt_eq_zero.mpr hw0)]
    have hmul_ord : analyticOrderNatAt (fun z ↦ z * deriv B z) w =
        analyticOrderNatAt (id : ℂ → ℂ) w + analyticOrderNatAt (deriv B) w :=
      analyticOrderNatAt_mul analyticAt_id (hD_an w (ball_subset_closedBall hw)) hid_ntop
        (hD_ntop w hw)
    rw [hmul_ord]
    by_cases hw0 : w = 0
    · subst hw0
      simp [analyticOrderNatAt, analyticOrderAt_id]
    · simp [hw0, analyticOrderNatAt, analyticAt_id.analyticOrderAt_eq_zero.mpr hw0]
  have hsupp_zero : (Metric.ball (0 : ℂ) 1 ∩
      Function.support (fun w : ℂ ↦ if w = 0 then (1 : ℕ) else 0)).Finite :=
    (Set.finite_singleton (0 : ℂ)).subset fun w hw ↦ by
      simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hw
      exact hw.2
  obtain ⟨S_D, hS_D_iff, _⟩ := hD_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (by simp : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1) hD1
  have hsupp_D : (Metric.ball (0 : ℂ) 1 ∩
      Function.support (fun w ↦ analyticOrderNatAt (deriv B) w)).Finite :=
    S_D.finite_toSet.subset fun w hw ↦ by
      rw [Finset.mem_coe, hS_D_iff]
      exact ⟨hw.1, apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hw.2)⟩
  have hlhs : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun z ↦ z * deriv B z) w) =
      1 + ∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (deriv B) w := by
    rw [finsum_mem_congr rfl hlhs_pt, finsum_mem_add_distrib' hsupp_zero hsupp_D]
    have hzero_sum : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, if w = (0 : ℂ) then 1 else 0) = 1 := by
      have hs1 : Metric.ball (0 : ℂ) 1 ∩
          Function.support (fun w : ℂ ↦ if w = 0 then (1 : ℕ) else 0) ⊆
          (({0} : Finset ℂ) : Set ℂ) := by
        intro w hw
        simp only [mem_inter_iff, Function.mem_support, ne_eq, ite_eq_right_iff,
          one_ne_zero, imp_false, not_not] at hw
        simp [hw.2]
      rw [finsum_mem_eq_sum_of_subset _ hs1 (by simp [mem_ball_self zero_lt_one])]
      simp
    rw [hzero_sum]
  rw [← hlhs, hcount, hrhs]

end

end Complex

/-! ### 4. Component-wise Critical Point Identity and Global Walsh–Titchmarsh Formula -/

namespace Polynomial

private lemma finsum_ball_comp_eq_sum_filter {φ ψ : ℂ → ℂ} {U : Set ℂ}
    (hψbij : Set.BijOn ψ U (Metric.ball (0 : ℂ) 1))
    (hleft : Set.LeftInvOn ψ φ (Metric.ball (0 : ℂ) 1))
    (hright : Set.RightInvOn ψ φ U)
    {g f_ord : ℂ → ℕ} {S : Finset ℂ} (hS : ∀ z, z ∈ S ↔ z ∈ U ∧ g z ≠ 0)
    (hf_ord : ∀ w ∈ Metric.ball (0 : ℂ) 1, f_ord w = g (φ w))
    (hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) U) :
    (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, f_ord w) = ∑ z ∈ S, g z := by
  classical
  rw [finsum_mem_congr rfl hf_ord]
  have hsub1 : Metric.ball (0 : ℂ) 1 ∩ Function.support (fun w ↦ g (φ w)) ⊆
      ((S.image ψ : Finset ℂ) : Set ℂ) := by
    rintro w ⟨hw, hgw⟩
    simp only [Function.mem_support, ne_eq] at hgw
    have hφS : φ w ∈ S := (hS (φ w)).mpr ⟨hφ_maps hw, hgw⟩
    rw [Finset.coe_image]
    exact ⟨φ w, hφS, hleft hw⟩
  have hsub2 : ((S.image ψ : Finset ℂ) : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Finset.coe_image] at hw
    obtain ⟨z, hzS, rfl⟩ := hw
    exact hψbij.mapsTo ((hS z).mp hzS).1
  rw [finsum_mem_eq_sum_of_subset _ hsub1 hsub2,
    Finset.sum_image (fun z₁ hz₁ z₂ hz₂ heq ↦
      hψbij.injOn ((hS z₁).mp hz₁).1 ((hS z₂).mp hz₂).1 heq)]
  refine Finset.sum_congr rfl fun z hzS ↦ ?_
  rw [hright ((hS z).mp hzS).1]

end Polynomial

public section

namespace Polynomial

/-- **Component-wise critical-point identity**: on any connected component `U` of
`Q.lemniscate t` (`1 ≤ Q.natDegree`, `0 < t`), the number of roots of `Q` in `U` (counted with
multiplicity) exceeds the number of critical points of `Q` in `U` (counted with multiplicity as
roots of `Q'`) by `1`. -/
theorem sum_rootMultiplicity_connectedComponentIn_lemniscate {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {t : ℝ} (ht : 0 < t) {z₀ : ℂ} (hz₀ : z₀ ∈ Q.lemniscate t) :
    ∑ α ∈ @Finset.filter _ (· ∈ connectedComponentIn (Q.lemniscate t) z₀)
        (Classical.decPred _) Q.roots.toFinset, Q.rootMultiplicity α =
      1 + ∑ β ∈ @Finset.filter _ (· ∈ connectedComponentIn (Q.lemniscate t) z₀)
          (Classical.decPred _) Q.derivative.roots.toFinset,
        Q.derivative.rootMultiplicity β := by
  classical
  set U := connectedComponentIn (Q.lemniscate t) z₀
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ; omega
  have hQ'0 : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  obtain ⟨φ, ψ, hφbij, hψbij, hφdiff, _, hleft, hright, hboundary⟩ :=
    exists_biholomorph_ball_connectedComponentIn_lemniscate hQ ht hz₀
  set f : ℂ → ℂ := fun w ↦ (t : ℂ)⁻¹ * Q.eval (φ w)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    ((Q.differentiable.differentiableOn.comp hφdiff
      (hφbij.mapsTo.mono_right (subset_univ _))).const_mul _)
  have hf_norm : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1 := by
    intro w hw
    have hlt : ‖Q.eval (φ w)‖ < t :=
      mem_lemniscate.mp (connectedComponentIn_subset _ _ (hφbij.mapsTo hw))
    have hnorm_tinv : ‖(t : ℂ)⁻¹‖ = t⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [norm_mul, hnorm_tinv, ← div_eq_inv_mul, div_le_one ht]
    exact hlt.le
  have hf_ne : ∃ w ∈ Metric.ball (0 : ℂ) 1, f w ≠ 0 := by
    have hmem : ((t / 2 : ℝ) : ℂ) ∈ Q.eval '' U := by
      rw [image_connectedComponentIn_lemniscate hQ ht hz₀, mem_ball_zero_iff,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨z, hzU, hz_eq⟩ := hmem
    refine ⟨ψ z, hψbij.mapsTo hzU, ?_⟩
    simp only [f, hright hzU, hz_eq]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
      (Complex.ofReal_ne_zero.mpr (by positivity))
  obtain ⟨u, A, hA, hcount, hf_eq⟩ :=
    Complex.eqOn_blaschkeProduct_of_tendsto_norm_sphere hf_diff hf_norm hf_ne hboundary
  have hAne : A ≠ 0 := by
    obtain ⟨α, hαU, hαr⟩ := exists_root_mem_connectedComponentIn_lemniscate hQ ht hz₀
    have hwα : ψ α ∈ Metric.ball (0 : ℂ) 1 := hψbij.mapsTo hαU
    have hB0 : Complex.blaschkeProduct u A (ψ α) = 0 := by
      rw [← hf_eq hwα]
      simp [f, hright hαU, hαr.eq_zero]
    have hmemA : ψ α ∈ A := (Complex.blaschkeProduct_eq_zero_iff u hA hwα).mp hB0
    intro h0
    simp [h0] at hmemA
  have hwb := Complex.one_add_finsum_analyticOrderNatAt_deriv_blaschkeProduct u hA hAne
  have hA_card : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt f w) = A.card := by
    rw [← finsum_mem_congr rfl hcount]
    have hsub1 : Metric.ball (0 : ℂ) 1 ∩ Function.support (fun w ↦ A.count w) ⊆
        (A.toFinset : Set ℂ) := by
      rintro w ⟨_, hws⟩
      simp only [Function.mem_support, ne_eq, Multiset.count_eq_zero] at hws
      exact Multiset.mem_toFinset.mpr (not_not.mp hws)
    have hsub2 : (A.toFinset : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      exact mem_ball_zero_iff.mpr
        ((Complex.isUnitDiscBlaschkeZeros_iff.mp hA) w (Multiset.mem_toFinset.mp hw))
    rw [finsum_mem_eq_sum_of_subset _ hsub1 hsub2, Multiset.toFinset_sum_count_eq]
  have hderiv_eq : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (deriv f) w) =
      ∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (deriv (Complex.blaschkeProduct u A)) w := by
    refine finsum_mem_congr rfl fun w hw ↦ ?_
    have hev : f =ᶠ[𝓝 w] Complex.blaschkeProduct u A :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hf_eq
    exact TauCeti.analyticOrderNatAt_congr hev.deriv
  have hbal : (∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt f w) =
      1 + ∑ᶠ w ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (deriv f) w := by
    rw [hA_card, hderiv_eq, hwb]
  have hord_f : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt f w = Q.rootMultiplicity (φ w) := by
    intro w hw
    have hφ_an : AnalyticAt ℂ φ w := hφdiff.analyticAt (isOpen_ball.mem_nhds hw)
    have hφ' : deriv φ w ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hφdiff isOpen_ball hφbij.injOn hw
    have hcomp : analyticOrderAt f w =
        analyticOrderAt (fun z ↦ (t : ℂ)⁻¹ * Q.eval z) (φ w) := by
      change analyticOrderAt ((fun z ↦ (t : ℂ)⁻¹ * Q.eval z) ∘ φ) w = _
      exact analyticOrderAt_comp_of_deriv_ne_zero hφ_an hφ'
    have hcmul : analyticOrderAt (fun z ↦ (t : ℂ)⁻¹ * Q.eval z) (φ w) =
        analyticOrderAt (fun z ↦ Q.eval z) (φ w) := by
      have hc : AnalyticAt ℂ (fun _ : ℂ ↦ (t : ℂ)⁻¹) (φ w) := analyticAt_const
      have hQan : AnalyticAt ℂ (fun z ↦ Q.eval z) (φ w) :=
        (AnalyticOnNhd.eval_polynomial Q) (φ w) (mem_univ _)
      have hc0 : analyticOrderAt (fun _ : ℂ ↦ (t : ℂ)⁻¹) (φ w) = 0 :=
        hc.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))
      change analyticOrderAt ((fun _ : ℂ ↦ (t : ℂ)⁻¹) * (fun z ↦ Q.eval z)) (φ w) = _
      rw [analyticOrderAt_mul hc hQan, hc0, zero_add]
    rw [analyticOrderNatAt, hcomp, hcmul, Polynomial.analyticOrderAt_eval hQ0 (φ w),
      ENat.toNat_natCast]
  have hord_df : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (deriv f) w = Q.derivative.rootMultiplicity (φ w) := by
    intro w hw
    have hφ_an : AnalyticAt ℂ φ w := hφdiff.analyticAt (isOpen_ball.mem_nhds hw)
    have hφ' : deriv φ w ≠ 0 :=
      TauCeti.deriv_ne_zero_of_injOn hφdiff isOpen_ball hφbij.injOn hw
    have hev : deriv f =ᶠ[𝓝 w] fun y ↦ ((t : ℂ)⁻¹ * deriv φ y) * Q.derivative.eval (φ y) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      have hdφ : HasDerivAt φ (deriv φ y) y :=
        (hφdiff.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt
      have hdf : HasDerivAt f ((t : ℂ)⁻¹ * (Q.derivative.eval (φ y) * deriv φ y)) y :=
        ((Q.hasDerivAt (φ y)).comp y hdφ).const_mul (t : ℂ)⁻¹
      rw [hdf.deriv]
      ring
    have hg_an : AnalyticAt ℂ (fun y ↦ (t : ℂ)⁻¹ * deriv φ y) w :=
      analyticAt_const.mul hφ_an.deriv
    have hg_ord : analyticOrderAt (fun y ↦ (t : ℂ)⁻¹ * deriv φ y) w = 0 :=
      hg_an.analyticOrderAt_eq_zero.mpr
        (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne')) hφ')
    have hQ'φ_an : AnalyticAt ℂ (fun y ↦ Q.derivative.eval (φ y)) w :=
      ((AnalyticOnNhd.eval_polynomial Q.derivative) (φ w) (mem_univ _)).comp hφ_an
    have hcomp : analyticOrderAt (fun y ↦ Q.derivative.eval (φ y)) w =
        analyticOrderAt (fun z ↦ Q.derivative.eval z) (φ w) := by
      change analyticOrderAt ((fun z ↦ Q.derivative.eval z) ∘ φ) w = _
      exact analyticOrderAt_comp_of_deriv_ne_zero hφ_an hφ'
    rw [analyticOrderNatAt, analyticOrderAt_congr hev]
    change (analyticOrderAt
      ((fun y ↦ (t : ℂ)⁻¹ * deriv φ y) * (fun y ↦ Q.derivative.eval (φ y))) w).toNat = _
    rw [analyticOrderAt_mul hg_an hQ'φ_an, hg_ord, zero_add, hcomp,
      Polynomial.analyticOrderAt_eval hQ'0 (φ w), ENat.toNat_natCast]
  have hS_Q : ∀ z, z ∈ Q.roots.toFinset.filter (· ∈ U) ↔ z ∈ U ∧ Q.rootMultiplicity z ≠ 0 := by
    intro z
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def]
    rw [← pos_iff_ne_zero, rootMultiplicity_pos hQ0, IsRoot.def, and_comm]
  have hS_Q' : ∀ z, z ∈ Q.derivative.roots.toFinset.filter (· ∈ U) ↔
      z ∈ U ∧ Q.derivative.rootMultiplicity z ≠ 0 := by
    intro z
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hQ'0, IsRoot.def]
    rw [← pos_iff_ne_zero, rootMultiplicity_pos hQ'0, IsRoot.def, and_comm]
  rw [finsum_ball_comp_eq_sum_filter hψbij hleft hright hS_Q hord_f hφbij.mapsTo,
    finsum_ball_comp_eq_sum_filter hψbij hleft hright hS_Q' hord_df hφbij.mapsTo] at hbal
  convert hbal

/-- Local-degree formulation of the component-wise critical-point identity. -/
theorem sum_rootMultiplicity_eq_one_add_sum_localDegree_sub_one_lemniscate {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {t : ℝ} (ht : 0 < t) {z₀ : ℂ} (hz₀ : z₀ ∈ Q.lemniscate t) :
    ∑ α ∈ @Finset.filter _ (· ∈ connectedComponentIn (Q.lemniscate t) z₀)
        (Classical.decPred _) Q.roots.toFinset, Q.rootMultiplicity α =
      1 + ∑ β ∈ @Finset.filter _ (· ∈ connectedComponentIn (Q.lemniscate t) z₀)
          (Classical.decPred _) Q.criticalPointsFinset,
        (Q.localDegree β - 1) := by
  rw [sum_rootMultiplicity_connectedComponentIn_lemniscate hQ ht hz₀]
  congr 1
  simp only [criticalPointsFinset_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact rootMultiplicity_derivative_eq_localDegree_sub_one hQ β

private lemma sum_connectedComponents_filter_eq {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ}
    (ht : 0 < t) (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ Q.lemniscate t) (g : ℂ → ℕ) :
    let _ : Finite (ConnectedComponents ↥(Q.lemniscate t)) :=
      finite_connectedComponents_lemniscate Q t
    let _ : Fintype (ConnectedComponents ↥(Q.lemniscate t)) :=
      Fintype.ofFinite _
    ∑ c : ConnectedComponents ↥(Q.lemniscate t),
        ∑ z ∈ @Finset.filter _ (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val)
          (Classical.decPred _) S, g z =
      ∑ z ∈ S, g z := by
  classical
  have : Finite (ConnectedComponents ↥(Q.lemniscate t)) :=
    finite_connectedComponents_lemniscate Q t
  let _ : Fintype (ConnectedComponents ↥(Q.lemniscate t)) := Fintype.ofFinite _
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0, natDegree_zero] at hQ; omega)]
    exact_mod_cast hQ
  obtain ⟨α₀, hα₀⟩ := IsAlgClosed.exists_root Q hdeg.ne'
  have hα₀_mem : α₀ ∈ Q.lemniscate t := by
    rw [mem_lemniscate, hα₀.eq_zero, norm_zero]
    exact ht
  let f : ℂ → ConnectedComponents ↥(Q.lemniscate t) := fun z ↦
    if hz : z ∈ Q.lemniscate t then ConnectedComponents.mk ⟨z, hz⟩
    else ConnectedComponents.mk ⟨α₀, hα₀_mem⟩
  have hfilt : ∀ c : ConnectedComponents ↥(Q.lemniscate t),
      @Finset.filter _ (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val)
          (Classical.decPred _) S =
        S.filter (fun z ↦ f z = c) := by
    intro c
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hzS, hzU⟩
      have hzL : z ∈ Q.lemniscate t := hS z hzS
      refine ⟨hzS, ?_⟩
      simp only [f, hzL, ↓reduceDIte]
      have hcomp : connectedComponentIn (Q.lemniscate t) z =
          connectedComponentIn (Q.lemniscate t) (Quotient.out c).val :=
        (connectedComponentIn_eq hzU).symm
      exact ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        hzL (Quotient.out c).property).mpr hcomp).trans (Quotient.out_eq' c)
    · rintro ⟨hzS, hfc⟩
      have hzL : z ∈ Q.lemniscate t := hS z hzS
      refine ⟨hzS, ?_⟩
      simp only [f, hzL, ↓reduceDIte] at hfc
      have hcomp : connectedComponentIn (Q.lemniscate t) z =
          connectedComponentIn (Q.lemniscate t) (Quotient.out c).val :=
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzL
          (Quotient.out c).property).mp (hfc.trans (Quotient.out_eq' c).symm)
      exact hcomp ▸ mem_connectedComponentIn hzL
  have hsum : ∑ c : ConnectedComponents ↥(Q.lemniscate t),
      ∑ z ∈ S.filter (fun z ↦ f z = c), g z = ∑ z ∈ S, g z :=
    Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ConnectedComponents _)))
      (fun _ _ ↦ Finset.mem_univ _) g
  simpa only [hfilt] using hsum

/-- **Global Walsh–Titchmarsh component formula**: for any complex polynomial `Q` of degree at
least `1` and any level `t > 0`, the number of connected components of `Q.lemniscate t` equals
`1 + ∑ β, Q.derivative.rootMultiplicity β` summed over critical points `β` of `Q` satisfying
`t ≤ ‖Q.eval β‖`. -/
theorem natCard_connectedComponents_lemniscate_eq {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ}
    (ht : 0 < t) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) =
      1 + ∑ β ∈ Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖),
        Q.derivative.rootMultiplicity β := by
  classical
  have : Finite (ConnectedComponents ↥(Q.lemniscate t)) :=
    finite_connectedComponents_lemniscate Q t
  let _ : Fintype (ConnectedComponents ↥(Q.lemniscate t)) := Fintype.ofFinite _
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ; omega
  have hQ'0 : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have hcomp_id : ∀ c : ConnectedComponents ↥(Q.lemniscate t),
      ∑ α ∈ Q.roots.toFinset.filter
          (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val), Q.rootMultiplicity α =
        1 + ∑ β ∈ Q.derivative.roots.toFinset.filter
            (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val),
          Q.derivative.rootMultiplicity β := fun c ↦
    sum_rootMultiplicity_connectedComponentIn_lemniscate hQ ht (Quotient.out c).property
  have hsum_all := Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) ↦ hcomp_id c
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum_all
  have hroots_mem : ∀ α ∈ Q.roots.toFinset, α ∈ Q.lemniscate t := by
    intro α hα
    have hαr : Q.eval α = 0 := (mem_roots hQ0).mp (Multiset.mem_toFinset.mp hα)
    simp [hαr, ht]
  have hlhs : ∑ c : ConnectedComponents ↥(Q.lemniscate t),
      ∑ α ∈ Q.roots.toFinset.filter
        (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val),
        Q.rootMultiplicity α = Q.natDegree := by
    rw [sum_connectedComponents_filter_eq hQ ht Q.roots.toFinset hroots_mem Q.rootMultiplicity]
    have hcnt : ∑ α ∈ Q.roots.toFinset, Q.rootMultiplicity α = Q.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq Q.roots]
      exact Finset.sum_congr rfl fun α _ ↦ (Q.count_roots).symm
    rw [hcnt, IsAlgClosed.card_roots_eq_natDegree]
  have hfilt_eq : ∀ c : ConnectedComponents ↥(Q.lemniscate t),
      Q.derivative.roots.toFinset.filter
          (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val) =
        (Q.derivative.roots.toFinset.filter (· ∈ Q.lemniscate t)).filter
          (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val) := by
    intro c
    ext β
    simp only [Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hβ, hβU⟩
      exact ⟨hβ, connectedComponentIn_subset _ _ hβU, hβU⟩
    · rintro ⟨hβ, _, hβU⟩
      exact ⟨hβ, hβU⟩
  have hS_in : ∑ c : ConnectedComponents ↥(Q.lemniscate t),
      ∑ β ∈ Q.derivative.roots.toFinset.filter
        (· ∈ connectedComponentIn (Q.lemniscate t) (Quotient.out c).val),
        Q.derivative.rootMultiplicity β =
      ∑ β ∈ Q.derivative.roots.toFinset.filter (· ∈ Q.lemniscate t),
        Q.derivative.rootMultiplicity β := by
    simp_rw [hfilt_eq]
    exact sum_connectedComponents_filter_eq hQ ht
      (Q.derivative.roots.toFinset.filter (· ∈ Q.lemniscate t))
      (fun _ hβ ↦ (Finset.mem_filter.mp hβ).2) Q.derivative.rootMultiplicity
  have hS_total : (∑ β ∈ Q.derivative.roots.toFinset.filter (· ∈ Q.lemniscate t),
        Q.derivative.rootMultiplicity β) +
      (∑ β ∈ Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖),
        Q.derivative.rootMultiplicity β) = Q.natDegree - 1 := by
    have hnot : Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖) =
        Q.derivative.roots.toFinset.filter (fun β ↦ ¬ (β ∈ Q.lemniscate t)) := by
      ext β
      simp [mem_lemniscate]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
    have hcnt : ∑ β ∈ Q.derivative.roots.toFinset, Q.derivative.rootMultiplicity β =
        Q.derivative.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq Q.derivative.roots]
      exact Finset.sum_congr rfl fun β _ ↦ (Q.derivative.count_roots).symm
    rw [hcnt, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_derivative]
  rw [hlhs, hS_in] at hsum_all
  rw [Nat.card_eq_fintype_card]
  omega

/-- Local-degree formulation of the global Walsh–Titchmarsh component formula. -/
theorem natCard_connectedComponents_lemniscate_eq_localDegree {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {t : ℝ} (ht : 0 < t) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) =
      1 + ∑ β ∈ Q.criticalPointsFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖),
        (Q.localDegree β - 1) := by
  rw [natCard_connectedComponents_lemniscate_eq hQ ht]
  congr 1
  simp only [criticalPointsFinset_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  exact rootMultiplicity_derivative_eq_localDegree_sub_one hQ β

/-- Distinct-critical-point lower bound: the number of connected components of `Q.lemniscate t` is
at least `1` plus the number of distinct critical points `β` with `t ≤ ‖Q.eval β‖`. -/
theorem one_add_card_criticalPointsFinset_le_natCard_connectedComponents_lemniscate {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) {t : ℝ} (ht : 0 < t) :
    1 + (Q.criticalPointsFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖)).card ≤
      Nat.card (ConnectedComponents ↥(Q.lemniscate t)) := by
  have hQ'0 : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  rw [natCard_connectedComponents_lemniscate_eq hQ ht, criticalPointsFinset_def]
  refine Nat.add_le_add_left ?_ 1
  have hcard : (Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖)).card =
      ∑ _β ∈ Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖), 1 := by simp
  rw [hcard]
  refine Finset.sum_le_sum fun β hβ ↦ ?_
  have hβr : Q.derivative.IsRoot β :=
    (mem_roots hQ'0).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hβ).1)
  exact (rootMultiplicity_pos hQ'0).mpr hβr

/-- Exact distinct-critical-point equality when every critical point `β` with `t ≤ ‖Q.eval β‖`
is a simple root of `Q'`. -/
theorem natCard_connectedComponents_lemniscate_eq_one_add_card_of_rootMultiplicity_eq_one
    {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree) {t : ℝ} (ht : 0 < t)
    (hsimple : ∀ β ∈ Q.criticalPointsFinset, t ≤ ‖Q.eval β‖ → Q.derivative.rootMultiplicity β = 1) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) =
      1 + (Q.criticalPointsFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖)).card := by
  rw [natCard_connectedComponents_lemniscate_eq hQ ht, criticalPointsFinset_def]
  congr 1
  have hcard : (Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖)).card =
      ∑ _β ∈ Q.derivative.roots.toFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖), 1 := by simp
  rw [hcard]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hmem := Finset.mem_filter.mp hβ
  exact hsimple β (by rw [criticalPointsFinset_def]; exact hmem.1) hmem.2

/-- Exact distinct-critical-point equality whenever `Q'` is separable (all critical points are
simple roots of `Q'`). -/
theorem natCard_connectedComponents_lemniscate_eq_one_add_card_of_separable {Q : ℂ[X]}
    (hQ : 1 ≤ Q.natDegree) (hsep : Q.derivative.Separable) {t : ℝ} (ht : 0 < t) :
    Nat.card (ConnectedComponents ↥(Q.lemniscate t)) =
      1 + (Q.criticalPointsFinset.filter (fun β ↦ t ≤ ‖Q.eval β‖)).card := by
  have hQ'0 : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  refine natCard_connectedComponents_lemniscate_eq_one_add_card_of_rootMultiplicity_eq_one hQ ht ?_
  intro β hβ _
  rw [criticalPointsFinset_def, Multiset.mem_toFinset, mem_roots hQ'0] at hβ
  have h1 : 1 ≤ Q.derivative.rootMultiplicity β := (rootMultiplicity_pos hQ'0).mpr hβ
  have h2 : Q.derivative.rootMultiplicity β ≤ 1 := rootMultiplicity_le_one_of_separable hsep β
  omega

/-! ### 5. Explicit Witnesses -/

/-- Positive separable witness: `(X ^ 2 - 1 : ℂ[X]).lemniscate (1 / 2)` has `2` connected
components, matching `1` simple critical point `0` with `1 / 2 ≤ ‖(X ^ 2 - 1).eval 0‖`. -/
theorem natCard_connectedComponents_lemniscate_X_sq_sub_one :
    Nat.card (ConnectedComponents ↥((X ^ 2 - 1 : ℂ[X]).lemniscate (1 / 2))) = 2 := by
  set Q : ℂ[X] := X ^ 2 - 1
  have hQ : 1 ≤ Q.natDegree := by
    have : Q.natDegree = 2 := by
      simpa [Q] using natDegree_X_pow_sub_C (n := 2) (a := (1 : ℂ))
    omega
  have hQ' : Q.derivative = C (2 : ℂ) * X := by
    simp only [Q, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsep : Q.derivative.Separable := by
    rw [hQ']
    exact separable_X.unit_mul (isUnit_C.mpr (by norm_num))
  have hcrit : Q.criticalPointsFinset = {0} := by
    have hQ'0 : Q.derivative ≠ 0 := by
      rw [hQ']
      exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) X_ne_zero
    ext β
    rw [mem_criticalPointsFinset hQ'0, mem_criticalPoints, hQ']
    simp
  rw [natCard_connectedComponents_lemniscate_eq_one_add_card_of_separable hQ hsep (by norm_num),
    hcrit]
  have heval0 : (1 / 2 : ℝ) ≤ ‖Q.eval 0‖ := by
    simp [Q]
    norm_num
  have hfilt : ({0} : Finset ℂ).filter (fun β ↦ (1 / 2 : ℝ) ≤ ‖Q.eval β‖) = {0} :=
    Finset.filter_eq_self.mpr fun β hβ ↦ by rw [Finset.mem_singleton.mp hβ]; exact heval0
  rw [hfilt]
  norm_num

/-- Multiplicity witness: `(X ^ 3 - 1 : ℂ[X]).lemniscate 1` has `3` connected components while
`X ^ 3 - 1` has only `1` distinct critical point `0` (of multiplicity `2` as a root of `Q'`),
giving `2 < 3` and proving multiplicity cannot be omitted in general. -/
theorem natCard_connectedComponents_lemniscate_X_cube_sub_one :
    Nat.card (ConnectedComponents ↥((X ^ 3 - 1 : ℂ[X]).lemniscate 1)) = 3 ∧
      1 + ((X ^ 3 - 1 : ℂ[X]).criticalPointsFinset.filter
        (fun β ↦ 1 ≤ ‖(X ^ 3 - 1 : ℂ[X]).eval β‖)).card = 2 := by
  set Q : ℂ[X] := X ^ 3 - 1
  have hQ : 1 ≤ Q.natDegree := by
    have : Q.natDegree = 3 := by
      simpa [Q] using natDegree_X_pow_sub_C (n := 3) (a := (1 : ℂ))
    omega
  have hQ' : Q.derivative = C (3 : ℂ) * X ^ 2 := by
    simp only [Q, derivative_sub, derivative_X_pow, derivative_one, sub_zero,
      Nat.cast_ofNat, Nat.add_one_sub_one]
  have hQ'0 : Q.derivative ≠ 0 := by
    rw [hQ']
    exact mul_ne_zero (C_ne_zero.mpr (by norm_num)) (pow_ne_zero 2 X_ne_zero)
  have hcrit : Q.criticalPointsFinset = {0} := by
    ext β
    rw [mem_criticalPointsFinset hQ'0, mem_criticalPoints, hQ']
    simp
  have heval0 : (1 : ℝ) ≤ ‖Q.eval 0‖ := by
    simp [Q]
  have hrm0 : Q.derivative.rootMultiplicity 0 = 2 := by
    rw [hQ', rootMultiplicity_mul (by rw [← hQ']; exact hQ'0),
      rootMultiplicity_C, zero_add]
    simpa using rootMultiplicity_X_sub_C_pow (0 : ℂ) 2
  have hfilt : ({0} : Finset ℂ).filter (fun β ↦ (1 : ℝ) ≤ ‖Q.eval β‖) = {0} :=
    Finset.filter_eq_self.mpr fun β hβ ↦ by rw [Finset.mem_singleton.mp hβ]; exact heval0
  refine ⟨?_, ?_⟩
  · rw [natCard_connectedComponents_lemniscate_eq hQ one_pos, ← criticalPointsFinset_def, hcrit,
      hfilt]
    simp [hrm0]
  · rw [hcrit, hfilt]
    norm_num

/-- Linear witness: `(X : ℂ[X]).lemniscate 1` has `1` connected component and no critical points. -/
theorem natCard_connectedComponents_lemniscate_X :
    Nat.card (ConnectedComponents ↥((X : ℂ[X]).lemniscate 1)) = 1 := by
  have hQ : 1 ≤ (X : ℂ[X]).natDegree := by simp
  have hsep : (X : ℂ[X]).derivative.Separable := by simp [separable_one]
  rw [natCard_connectedComponents_lemniscate_eq_one_add_card_of_separable hQ hsep one_pos]
  simp [criticalPointsFinset_def]

/-- Degenerate nonpositive-level witness: `(X ^ 2 - 1 : ℂ[X]).lemniscate 0` is empty and has `0`
connected components, while `(C (1 : ℂ)).lemniscate 2` has `1` connected component. -/
theorem natCard_connectedComponents_lemniscate_degenerate_witnesses :
    Nat.card (ConnectedComponents ↥((X ^ 2 - 1 : ℂ[X]).lemniscate 0)) = 0 ∧
      Nat.card (ConnectedComponents ↥((C (1 : ℂ)).lemniscate 2)) = 1 := by
  refine ⟨natCard_connectedComponents_lemniscate_of_nonpos le_rfl, ?_⟩
  rw [natCard_connectedComponents_lemniscate_C]
  norm_num

end Polynomial

end
