module

public import PaperLib.Dynamics.Complex.GreenFunction
public import PaperLib.SetTheory.Descriptive.CantorEngelking

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Polynomial Lemniscate Complements, Unicritical Riemann–Hurwitz, and Connected–Cantor Dichotomy

Planar polynomial lemniscate topology, connected-component cardinality transfer for nested
bounded exhaustions, Riemann–Hurwitz pullback component counting for unicritical maps
$P(z) = a z^d + b$ ($a \ne 0$, $d \ge 1$), and the autonomous connected-versus-Cantor dichotomy
for filled Julia sets $K(P)$.

## Main declarations

- **Lemniscate complements**: `Polynomial.isConnected_compl_preimage_closedBall`,
  `Polynomial.isOpenMap_eval`, `Polynomial.image_connectedComponentIn_preimage_eval`,
  `Polynomial.isConnected_compl_preimage_of_isOpen_of_isBounded`,
  `Polynomial.isConnected_compl_connectedComponentIn_preimage`,
  `Complex.isConnected_compl_iInter_antitone`.
- **Nested intersections & component counts**: `Complex.isConnected_iInter_of_isCompact_antitone`,
  `Complex.enatCard_connectedComponents_le_of_iInter`,
  `Complex.le_enatCard_connectedComponents_of_iInter`,
  `Complex.enatCard_connectedComponents_eq_of_eventually_eq`, and `Nat.card` counterparts.
- **Unicritical Riemann–Hurwitz**: `Complex.unicriticalPoly`, `Complex.unicriticalMap`,
  `Complex.preimage_unicriticalMap_of_mem`,
  `Complex.exists_components_preimage_unicriticalMap_of_notMem`,
  `Complex.connectedComponentIn_preimage_unicriticalMap_props`, and `ENat.card`/`Nat.card`
  pullback component-count recursions (`b ∉ U` and `b ∈ U`).
- **Autonomous dichotomy**: `Complex.isConnected_filledJuliaSet_unicriticalPoly_of_zero_mem`,
  `Complex.isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem`,
  `Complex.isConnected_filledJuliaSet_unicriticalPoly_iff`,
  `Complex.isCantorSet_filledJuliaSet_unicriticalPoly_iff`, and witnesses `z^2`, `z^2 - 3`.
-/

@[expose] public section

open Bornology Filter Function Metric Polynomial Set
open scoped ComplexConjugate Polynomial Topology

/-! ### Helper: Planar Filled Hull and Clopen Partitions -/

private lemma isConnected_compl_of_isBounded_of_filledHull_subset {S : Set ℂ}
    (hS : IsBounded S) (hfill : TauCeti.filledHull S ⊆ S) : IsConnected Sᶜ :=
  (Subset.antisymm hfill TauCeti.subset_filledHull) ▸
    TauCeti.isConnected_compl_filledHull (by rw [Complex.rank_real_complex]; norm_num) hS

private lemma filledHull_eq_self_of_isBounded_of_isConnected_compl {S : Set ℂ}
    (hS : IsBounded S) (hSc : IsConnected Sᶜ) : TauCeti.filledHull S = S :=
  TauCeti.filledHull_eq_self hSc.isPreconnected fun hbdd ↦
    NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self S) ▸ hS.union hbdd)

private lemma isClopen_of_pairwiseDisjoint_isOpen_iUnion {X ι : Type*} [TopologicalSpace X]
    {U : ι → Set X} (ho : ∀ k, IsOpen (U k)) (hd : Pairwise (Disjoint on U))
    (hcov : ⋃ k, U k = univ) (k : ι) : IsClopen (U k) :=
  ⟨isOpen_compl_iff.mp <| (by
    ext x; simp only [mem_compl_iff, mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ let ⟨j, hj⟩ := mem_iUnion.mp (hcov ▸ mem_univ x); ⟨j, fun h ↦ hx (h ▸ hj), hj⟩,
      fun ⟨_, hjk, hxj⟩ hxk ↦ disjoint_left.mp (hd hjk) hxj hxk⟩ : (U k)ᶜ = ⋃ j ≠ k, U j) ▸
    isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ ho j, ho k⟩

/-! ### Connectedness of Polynomial Lemniscate Complements -/

namespace Polynomial

/-- For any nonconstant complex polynomial $P$, the preimage of a bounded set under `P.eval` is
bounded. -/
theorem isBounded_preimage_eval_of_isBounded {P : ℂ[X]} (hP : 0 < P.natDegree) {S : Set ℂ}
    (hS : IsBounded S) : IsBounded (P.eval ⁻¹' S) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
  obtain ⟨M, _, hM⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp <|
    (P.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hP)
      tendsto_norm_cobounded_atTop).eventually_gt_atTop R
  exact (isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset fun z hz ↦ by_contra fun hnot ↦
    not_lt_of_ge (hR (P.eval z) hz) (hM hnot)

/-- Every nonconstant complex polynomial induces an open map `P.eval : ℂ → ℂ`. -/
theorem isOpenMap_eval {P : ℂ[X]} (hP : 0 < P.natDegree) : IsOpenMap P.eval := fun _ hU ↦
  isOpen_iff_mem_nhds.mpr fun _ ⟨z, hz, h⟩ ↦ h ▸
    (P.differentiable.analyticAt z).eventually_constant_or_nhds_le_map_nhds.elim
      (fun hconst ↦ absurd (Polynomial.funext (p := P - C (P.eval z)) (q := 0) fun w ↦ by
        have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
          (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) analyticOnNhd_const
          isPreconnected_univ (mem_univ z) hconst (mem_univ w)
        simpa [eval_sub, eval_C] using sub_eq_zero.mpr this) fun h0 ↦ by
        have := natDegree_sub_C (p := P) (a := P.eval z); rw [h0, natDegree_zero] at this; omega)
      fun hle ↦ hle (image_mem_map (hU.mem_nhds hz))

/-- For any nonconstant polynomial $P \in \mathbb{C}[X]$ and any radius $R \in \mathbb{R}$, the
complement of the closed polynomial lemniscate $P^{-1}(\overline{B}(0, R))$ is connected. -/
theorem isConnected_compl_preimage_closedBall {P : ℂ[X]} (hP : 0 < P.natDegree) (R : ℝ) :
    IsConnected (P.eval ⁻¹' closedBall (0 : ℂ) R)ᶜ := by
  set K : Set ℂ := P.eval ⁻¹' closedBall (0 : ℂ) R
  refine isConnected_compl_of_isBounded_of_filledHull_subset
    (isBounded_preimage_eval_of_isBounded hP isBounded_closedBall) fun z hz ↦ by_contra fun hzK ↦ ?_
  have hfr : ∀ w ∈ frontier (connectedComponentIn Kᶜ z), ‖P.eval w‖ ≤ R := fun w hw ↦
    mem_closedBall_zero_iff.mp (show w ∈ K from by
      simpa only [compl_compl] using TauCeti.frontier_connectedComponentIn_subset_compl
        (isClosed_closedBall.preimage P.continuous).isOpen_compl z hw)
  exact hzK <| mem_closedBall_zero_iff.mpr <| Complex.norm_le_of_forall_mem_frontier_norm_le
    (TauCeti.mem_filledHull_iff.mp hz) P.differentiable.diffContOnCl hfr
    (subset_closure (mem_connectedComponentIn hzK))

/-- For a nonconstant complex polynomial $P$ and a bounded open connected set $W \subseteq
\mathbb{C}$, every connected component of $P^{-1}(W)$ maps surjectively onto $W$. -/
theorem image_connectedComponentIn_preimage_eval {P : ℂ[X]} (hP : 0 < P.natDegree) {W : Set ℂ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_bdd : IsBounded W) {z : ℂ}
    (hz : z ∈ P.eval ⁻¹' W) :
    P.eval '' connectedComponentIn (P.eval ⁻¹' W) z = W := by
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' W) z
  have hV_open : IsOpen V := (hW_open.preimage P.continuous).connectedComponentIn
  have hcl_sub : closure (P.eval '' V) ∩ W ⊆ P.eval '' V := fun _ ⟨hw_cl, hwW⟩ ↦ by
    obtain ⟨x, hx_cl, rfl⟩ := closure_minimal (image_mono subset_closure)
      (((isBounded_preimage_eval_of_isBounded hP hW_bdd).subset
        (connectedComponentIn_subset _ _)).isCompact_closure.image P.continuous).isClosed hw_cl
    refine ⟨x, hV_open.interior_eq ▸ by_contra fun hni ↦
      TauCeti.frontier_connectedComponentIn_subset_compl (hW_open.preimage P.continuous) z
        ⟨hx_cl, hni⟩ hwW, rfl⟩
  have hsub_clopen : IsClopen (((↑) : W → ℂ) ⁻¹' (P.eval '' V)) :=
    ⟨(by ext ⟨_, hwW⟩; exact ⟨fun hw ↦ subset_closure hw, fun hw ↦ hcl_sub ⟨hw, hwW⟩⟩ :
        ((↑) : W → ℂ) ⁻¹' (P.eval '' V) = ((↑) : W → ℂ) ⁻¹' closure (P.eval '' V)) ▸
        isClosed_closure.preimage continuous_subtypeVal,
      (isOpenMap_eval hP V hV_open).preimage continuous_subtypeVal⟩
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hW_conn.isPreconnected
  have huniv := hsub_clopen.eq_univ ⟨⟨P.eval z, hz⟩, z, mem_connectedComponentIn hz, rfl⟩
  exact Subset.antisymm (image_subset_iff.mpr (connectedComponentIn_subset _ _)) fun w hwW ↦
    (huniv ▸ mem_univ (⟨w, hwW⟩ : W) : (⟨w, hwW⟩ : W) ∈ ((↑) : W → ℂ) ⁻¹' (P.eval '' V))

private lemma subset_preimage_eval_of_frontier_subset {P : ℂ[X]} (hP : 0 < P.natDegree)
    {W U : Set ℂ} (hW_bdd : IsBounded W) (hW_compl : IsConnected Wᶜ) (hU_open : IsOpen U)
    (hU_cpt : IsCompact (closure U)) (hfr : frontier U ⊆ P.eval ⁻¹' W) : U ⊆ P.eval ⁻¹' W :=
  image_subset_iff.mp <| filledHull_eq_self_of_isBounded_of_isConnected_compl hW_bdd hW_compl ▸
    TauCeti.subset_filledHull_of_frontier_subset
      ((hU_cpt.image P.continuous).isBounded.subset (image_mono subset_closure)) fun _ hy ↦ by
        obtain ⟨x, hx_cl, rfl⟩ :=
          closure_minimal (image_mono subset_closure) (hU_cpt.image P.continuous).isClosed hy.1
        exact hfr ⟨hx_cl, hU_open.interior_eq.symm ▸ fun hxU ↦
          hy.2 ((isOpenMap_eval hP U hU_open).interior_eq.symm ▸ mem_image_of_mem P.eval hxU)⟩

/-- For any nonconstant polynomial $P \in \mathbb{C}[X]$ and any bounded open set $W \subseteq
\mathbb{C}$ with connected complement, the preimage $P^{-1}(W)$ has connected complement. -/
theorem isConnected_compl_preimage_of_isOpen_of_isBounded {P : ℂ[X]} (hP : 0 < P.natDegree)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_bdd : IsBounded W) (hW_compl : IsConnected Wᶜ) :
    IsConnected (P.eval ⁻¹' W)ᶜ := by
  have hpre_open : IsOpen (P.eval ⁻¹' W) := hW_open.preimage P.continuous
  refine isConnected_compl_of_isBounded_of_filledHull_subset
    (isBounded_preimage_eval_of_isBounded hP hW_bdd) fun z hz ↦ by_contra fun hz_not ↦ ?_
  obtain ⟨U, hU_open, hCU, hU_cpt, hfr_disj⟩ :=
    hpre_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hpre_open.isClosed_compl.connectedComponentIn
        (TauCeti.mem_filledHull_iff.mp hz))
  exact hz_not <| subset_preimage_eval_of_frontier_subset hP hW_bdd hW_compl hU_open hU_cpt
    (fun _ hx ↦ by_contra fun hx' ↦ disjoint_left.mp hfr_disj hx hx')
    (hCU (mem_connectedComponentIn hz_not))

/-- For any nonconstant polynomial $P \in \mathbb{C}[X]$ and any bounded open set $W \subseteq
\mathbb{C}$ with connected complement, every connected component of $P^{-1}(W)$ has connected
complement. -/
theorem isConnected_compl_connectedComponentIn_preimage {P : ℂ[X]} (hP : 0 < P.natDegree)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_bdd : IsBounded W) (hW_compl : IsConnected Wᶜ) (z₀ : ℂ) :
    IsConnected (connectedComponentIn (P.eval ⁻¹' W) z₀)ᶜ := by
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' W) z₀
  have hV_open : IsOpen V := (hW_open.preimage P.continuous).connectedComponentIn
  refine isConnected_compl_of_isBounded_of_filledHull_subset
    ((isBounded_preimage_eval_of_isBounded hP hW_bdd).subset (connectedComponentIn_subset _ _))
    fun z hz ↦ by_contra fun hzV ↦ ?_
  obtain ⟨U, hU_open, hCU, hU_cpt, hfr_disj⟩ :=
    hV_open.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier
      (Metric.isCompact_of_isClosed_isBounded hV_open.isClosed_compl.connectedComponentIn
        (TauCeti.mem_filledHull_iff.mp hz))
  have hfrU : frontier U ⊆ V := fun _ hx ↦ by_contra fun hx' ↦ disjoint_left.mp hfr_disj hx hx'
  set U₀ : Set ℂ := connectedComponentIn U z
  have hzU₀ : z ∈ U₀ := mem_connectedComponentIn (hCU (mem_connectedComponentIn hzV))
  have hU₀_cpt : IsCompact (closure U₀) :=
    hU_cpt.of_isClosed_subset isClosed_closure (closure_mono (connectedComponentIn_subset U z))
  have hfrU₀_sub : frontier U₀ ⊆ frontier U := fun _ hx ↦
    ⟨closure_mono (connectedComponentIn_subset U z) hx.1,
      hU_open.interior_eq.symm ▸ TauCeti.frontier_connectedComponentIn_subset_compl hU_open z hx⟩
  have hU₀_pre : U₀ ⊆ P.eval ⁻¹' W := subset_preimage_eval_of_frontier_subset hP hW_bdd hW_compl
    hU_open.connectedComponentIn hU₀_cpt
    (hfrU₀_sub.trans (hfrU.trans (connectedComponentIn_subset _ _)))
  obtain ⟨_, hw_fr⟩ := nonempty_frontier_iff.mpr ⟨⟨z, hzU₀⟩, fun huniv ↦
    NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hU₀_cpt.isBounded.subset subset_closure)⟩
  obtain ⟨_, hxV, hxU₀⟩ := mem_closure_iff.mp hw_fr.1 V hV_open (hfrU (hfrU₀_sub hw_fr))
  exact hzV <| by
    change z ∈ connectedComponentIn (P.eval ⁻¹' W) z₀; rw [connectedComponentIn_eq hxV]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxU₀ hU₀_pre hzU₀

end Polynomial

/-! ### Nested Antitone Intersections and Connected-Component Cardinality Transfer -/

namespace Complex

/-- If $S : \mathbb{N} \to \mathcal{P}(\mathbb{C})$ is antitone and every complement $(S_n)^c$ is
connected, then the complement $(\bigcap_n S_n)^c$ is connected. -/
theorem isConnected_compl_iInter_antitone {S : ℕ → Set ℂ} (hS : Antitone S)
    (hconn : ∀ n, IsConnected (S n)ᶜ) : IsConnected (⋂ n, S n)ᶜ := by
  rw [compl_iInter, ← sUnion_range]
  exact ⟨nonempty_sUnion.mpr ⟨(S 0)ᶜ, ⟨0, rfl⟩, (hconn 0).nonempty⟩,
    IsPreconnected.sUnion_directed (fun _ ⟨m, hm⟩ _ ⟨n, hn⟩ ↦
      ⟨(S (max m n))ᶜ, ⟨max m n, rfl⟩, hm ▸ compl_subset_compl.mpr (hS (le_max_left m n)),
        hn ▸ compl_subset_compl.mpr (hS (le_max_right m n))⟩)
      fun _ ⟨n, hn⟩ ↦ hn ▸ (hconn n).isPreconnected⟩

/-- An antitone intersection of compact connected subsets of $\mathbb{C}$ is connected. -/
theorem isConnected_iInter_of_isCompact_antitone {K : ℕ → Set ℂ} (hK : Antitone K)
    (hcpt : ∀ n, IsCompact (K n)) (hconn : ∀ n, IsConnected (K n)) :
    IsConnected (⋂ n, K n) :=
  TauCeti.isConnected_iInter_of_directed
    (fun m n ↦ ⟨max m n, hK (le_max_left m n), hK (le_max_right m n)⟩)
    (fun n ↦ (hconn n).nonempty) hcpt fun n ↦ (hconn n).isPreconnected

private lemma antitone_of_closure_succ_subset {U : ℕ → Set ℂ}
    (hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n) : Antitone U :=
  antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hU_nest n)

private lemma iInter_eq_iInter_closure_of_nest {U : ℕ → Set ℂ}
    (hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n) : (⋂ n, U n) = ⋂ n, closure (U n) :=
  Subset.antisymm (iInter_mono fun _ ↦ subset_closure)
    (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans (hU_nest n))

private lemma exists_injective_fin_of_le_enatCard {α : Type*} {n : ℕ}
    (h : (n : ℕ∞) ≤ ENat.card α) : ∃ f : Fin n → α, Function.Injective f := by
  classical
  rcases finite_or_infinite α with _ | _
  · let _ : Fintype α := Fintype.ofFinite α
    have hle : n ≤ Fintype.card α := by simpa [ENat.card_eq_coe_fintype_card] using h
    exact ⟨fun i ↦ (Fintype.equivFin α).symm (Fin.castLE hle i),
      (Fintype.equivFin α).symm.injective.comp (Fin.castLE_injective hle)⟩
  · exact ⟨fun i ↦ Infinite.natEmbedding α i.val,
      (Infinite.natEmbedding α).injective.comp Fin.val_injective⟩

private lemma exists_clopen_partition_of_injective_connectedComponents {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∀ {r : ℕ} (x : Fin (r + 1) → X),
      Function.Injective (fun i ↦ (x i : ConnectedComponents X)) →
      ∃ P : Fin (r + 1) → Set X, (∀ i, IsClopen (P i)) ∧ (∀ i, x i ∈ P i) ∧
        Pairwise (Disjoint on P) ∧ ⋃ i, P i = univ
  | 0, _, _ => ⟨fun _ ↦ univ, fun _ ↦ isClopen_univ, fun _ ↦ mem_univ _,
      fun _ _ hij ↦ absurd (Fin.ext (by omega)) hij, by ext; simp⟩
  | r + 1, x, hinj => by
    classical
    obtain ⟨Q, hQc, hQm, hQd, hQv⟩ := exists_clopen_partition_of_injective_connectedComponents
      (fun i : Fin (r + 1) ↦ x i.castSucc) fun _ _ h ↦ Fin.castSucc_injective _ (hinj h)
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hQv ▸ mem_univ (x (Fin.last (r + 1))))
    have hnm : x (Fin.last (r + 1)) ∉ connectedComponent (x i₀.castSucc) := fun h ↦
      (Fin.castSucc_lt_last i₀).ne (hinj (ConnectedComponents.coe_eq_coe'.mpr h).symm)
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter, not_forall] at hnm
    obtain ⟨⟨S, hSc, hSm⟩, hSn⟩ := hnm
    let P : Fin (r + 2) → Set X :=
      Fin.lastCases (Q i₀ ∩ Sᶜ) fun i ↦ if i = i₀ then Q i₀ ∩ S else Q i
    have hdl : ∀ j : Fin (r + 1), Disjoint (P (Fin.last (r + 1))) (P j.castSucc) := fun j ↦ by
      simp only [P, Fin.lastCases_last, Fin.lastCases_castSucc]; split_ifs with hj
      exacts [disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2,
        (hQd (Ne.symm hj)).mono_left inter_subset_left]
    refine ⟨P,
      Fin.lastCases (by simp only [P, Fin.lastCases_last]; exact (hQc i₀).inter hSc.compl)
        fun i ↦ by
          simp only [P, Fin.lastCases_castSucc]; split_ifs; exacts [(hQc i₀).inter hSc, hQc i],
      Fin.lastCases (by simp only [P, Fin.lastCases_last]; exact ⟨hi₀, hSn⟩) fun i ↦ by
        simp only [P, Fin.lastCases_castSucc]; split_ifs with h
        · subst h; exact ⟨hQm i, hSm⟩
        · exact hQm i,
      Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ hdl j) fun i ↦
        Fin.lastCases (fun _ ↦ (hdl i).symm) fun j hne ↦ by
          have hij : i ≠ j := fun h ↦ hne (congrArg Fin.castSucc h)
          simp only [Function.onFun, P, Fin.lastCases_castSucc]
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp only [hi, hj, ↓reduceIte]
          exacts [absurd (hi.trans hj.symm) hij, (hQd (hi ▸ hij)).mono_left inter_subset_left,
            (hQd (hj ▸ hij)).mono_right inter_subset_left, hQd hij],
      eq_univ_of_forall fun z ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hQv ▸ mem_univ z)
        by_cases hii₀ : i = i₀
        · subst hii₀; by_cases hzS : z ∈ S
          exacts [mem_iUnion.mpr ⟨i.castSucc, by simp [P, hi, hzS]⟩,
            mem_iUnion.mpr ⟨Fin.last (r + 1), by simp [P, hi, hzS]⟩]
        · exact mem_iUnion.mpr ⟨i.castSucc, by simp [P, hii₀, hi]⟩⟩

private lemma exists_pairwiseDisjoint_open_nhds_of_isCompact {r : ℕ} {K : Fin r → Set ℂ}
    (hcpt : ∀ i, IsCompact (K i)) (hdisj : Pairwise (Disjoint on K)) :
    ∃ V : Fin r → Set ℂ, (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧ Pairwise (Disjoint on V) := by
  classical
  choose W₁ W₂ hW using fun i j (h : i ≠ j) ↦
    SeparatedNhds.of_isCompact_isCompact (hcpt i) (hcpt j) (hdisj h)
  let W : Fin r → Fin r → Set ℂ := fun i j ↦
    if h : i < j then W₁ i j h.ne else if h' : j < i then W₂ j i h'.ne else univ
  refine ⟨fun i ↦ ⋂ j, W i j,
    fun i ↦ isOpen_iInter_of_finite fun j ↦ by
      dsimp only [W]; split_ifs with h1 h2
      exacts [(hW i j h1.ne).1, (hW j i h2.ne).2.1, isOpen_univ],
    fun i ↦ subset_iInter fun j ↦ by
      dsimp only [W]; split_ifs with h1 h2
      exacts [(hW i j h1.ne).2.2.1, (hW j i h2.ne).2.2.2.1, subset_univ _],
    fun i j hij ↦ (by
      dsimp only [W]; rcases lt_or_gt_of_ne hij with h | h <;>
        simp only [h, not_lt.mpr h.le, ↓reduceDIte]
      exacts [(hW i j h.ne).2.2.2.2, (hW j i h.ne).2.2.2.2.symm] :
        Disjoint (W i j) (W j i)).mono (iInter_subset _ j) (iInter_subset _ i)⟩

private lemma connectedComponentIn_subset_of_disjoint_open_cover {ι : Type*} {S : Set ℂ}
    {V : ι → Set ℂ} (hVo : ∀ j, IsOpen (V j)) (hVd : Pairwise (Disjoint on V))
    (hcov : S ⊆ ⋃ j, V j) {k : ι} {z : ℂ} (hzS : z ∈ S) (hzV : z ∈ V k) :
    connectedComponentIn S z ⊆ V k :=
  isPreconnected_connectedComponentIn.subset_left_of_subset_union (hVo k)
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hVo j)
    (disjoint_iUnion_right.mpr fun _ ↦ disjoint_iUnion_right.mpr fun (hjk : _ ≠ k) ↦ hVd hjk.symm)
    ((connectedComponentIn_subset _ _).trans (hcov.trans fun _ hw ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hw
      by_cases hjk : j = k
      exacts [Or.inl (hjk ▸ hj), Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjk, hj⟩⟩)]))
    ⟨z, mem_connectedComponentIn hzS, hzV⟩

private lemma connectedComponentIn_eq_of_pairwiseDisjoint_open_cover {ι : Type*}
    {S : Set ℂ} {V : ι → Set ℂ} (hV_open : ∀ k, IsOpen (V k)) (hV_conn : ∀ k, IsConnected (V k))
    (hV_disj : Pairwise (Disjoint on V)) (hV_cov : ⋃ k, V k = S) {k : ι} {z : ℂ} (hz : z ∈ V k) :
    connectedComponentIn S z = V k :=
  Subset.antisymm (connectedComponentIn_subset_of_disjoint_open_cover hV_open hV_disj
      hV_cov.symm.subset (hV_cov ▸ subset_iUnion V k <| hz) hz)
    ((hV_conn k).isPreconnected.subset_connectedComponentIn hz (hV_cov ▸ subset_iUnion V k))

/-- Upper bound on connected-component cardinality under a nested bounded intersection:
if `U : ℕ → Set ℂ` are bounded, satisfy `closure (U (n + 1)) ⊆ U n`, and each `U n` has at
most `M` connected components, then `⋂ n, U n` has at most `M` connected components. -/
theorem enatCard_connectedComponents_le_of_iInter {U : ℕ → Set ℂ} {M : ℕ∞}
    (hU_bdd : ∀ n, IsBounded (U n)) (hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hcard : ∀ n, ENat.card (ConnectedComponents (U n)) ≤ M) :
    ENat.card (ConnectedComponents (⋂ n, U n)) ≤ M := by
  cases M with
  | top => exact le_top
  | coe m =>
    by_contra hgt; push Not at hgt
    set K : Set ℂ := ⋂ n, U n
    have hK_eq : K = ⋂ n, closure (U n) := iInter_eq_iInter_closure_of_nest hU_nest
    have : CompactSpace K := isCompact_iff_compactSpace.mp <| hK_eq ▸
      (hU_bdd 0).isCompact_closure.of_isClosed_subset
        (isClosed_iInter fun _ ↦ isClosed_closure) (iInter_subset _ 0)
    obtain ⟨f, hf_inj⟩ := exists_injective_fin_of_le_enatCard (n := m + 1)
      (by simpa using Order.add_one_le_of_lt hgt)
    choose x hx using fun i : Fin (m + 1) ↦ ConnectedComponents.surjective_coe (f i)
    obtain ⟨P, hPc, hPm, hPd, hPv⟩ := exists_clopen_partition_of_injective_connectedComponents x
      fun i j hij ↦ hf_inj ((hx i).symm.trans (hij.trans (hx j)))
    obtain ⟨V, hVo, hVs, hVd⟩ := exists_pairwiseDisjoint_open_nhds_of_isCompact
      (fun i ↦ (hPc i).isClosed.isCompact.image continuous_subtypeVal)
      (fun _ _ hij ↦ Set.disjoint_image_of_injective Subtype.val_injective (hPd hij))
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (V := fun n ↦ closure (U n))
      (fun a b ↦ ⟨max a b, closure_mono (antitone_of_closure_succ_subset hU_nest (le_max_left a b)),
        closure_mono (antitone_of_closure_succ_subset hU_nest (le_max_right a b))⟩)
      (fun k ↦ (hU_bdd k).isCompact_closure)
      ((isOpen_iUnion hVo).mem_nhdsSet.mpr <| hK_eq ▸ fun z hz ↦
        let ⟨i, hi⟩ := mem_iUnion.mp (hPv ▸ mem_univ (⟨z, hz⟩ : K))
        mem_iUnion.mpr ⟨i, hVs i ⟨⟨z, hz⟩, hi, rfl⟩⟩)
    have hle_Un : ((m + 1 : ℕ) : ℕ∞) ≤ ENat.card (ConnectedComponents (U n)) := by
      simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using
        ENat.card_le_card_of_injective
          (f := fun i : Fin (m + 1) ↦
            ConnectedComponents.mk (⟨(x i).val, iInter_subset U n
                (x i).property⟩ : U n)) fun i j hij ↦
          by_contra fun hne ↦ disjoint_left.mp (hVd hne)
            (connectedComponentIn_subset_of_disjoint_open_cover hVo hVd (subset_closure.trans hn)
              (iInter_subset U n (x i).property) (hVs i ⟨x i, hPm i, rfl⟩)
              (((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
                (iInter_subset U n (x i).property) (iInter_subset U n (x j).property)).mp hij) ▸
                mem_connectedComponentIn (iInter_subset U n (x j).property)))
            (hVs j ⟨x j, hPm j, rfl⟩)
    exact Nat.not_succ_le_self m (Nat.cast_le.mp (hle_Un.trans (hcard n)))

/-- Finite `Nat.card` form of `Complex.enatCard_connectedComponents_le_of_iInter`. -/
theorem finite_and_natCard_connectedComponents_le_of_iInter {U : ℕ → Set ℂ} {M : ℕ}
    (hU_bdd : ∀ n, IsBounded (U n)) (hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hcard : ∀ n, ENat.card (ConnectedComponents (U n)) ≤ M) :
    Finite (ConnectedComponents (⋂ n, U n)) ∧ Nat.card (ConnectedComponents (⋂ n, U n)) ≤ M := by
  have hle := enatCard_connectedComponents_le_of_iInter hU_bdd hU_nest hcard
  have : Finite (ConnectedComponents (⋂ n, U n)) :=
    ENat.card_lt_top.mp (hle.trans_lt (ENat.natCast_lt_top M))
  exact ⟨this, by rwa [← Nat.cast_le (α := ℕ∞), ← ENat.card_eq_coe_natCard]⟩

/-- Lower bound on connected-component cardinality under an intersection: if every connected
component of `U n` meets `⋂ k, U k`, then `ENat.card (ConnectedComponents (U n))` is at most
`ENat.card (ConnectedComponents (⋂ k, U k))`. -/
theorem le_enatCard_connectedComponents_of_iInter {U : ℕ → Set ℂ} {n : ℕ} {M : ℕ∞}
    (hmeet : ∀ z ∈ U n, (connectedComponentIn (U n) z ∩ ⋂ k, U k).Nonempty)
    (hcard : M ≤ ENat.card (ConnectedComponents (U n))) :
    M ≤ ENat.card (ConnectedComponents (⋂ k, U k)) :=
  hcard.trans <| ENat.card_le_card_of_injective <| Function.injective_surjInv
    (f := (continuous_inclusion (iInter_subset U n)).connectedComponentsMap) fun c ↦ by
      obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨w, hw_comp, hw_K⟩ := hmeet z hz
      exact ⟨ConnectedComponents.mk ⟨w, hw_K⟩,
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (iInter_subset U n hw_K) hz).mpr (connectedComponentIn_eq hw_comp).symm⟩

/-- Exact `ENat.card` connected-component transfer when `ENat.card (ConnectedComponents (U n))` is
eventually constant and every component meets the intersection. -/
theorem enatCard_connectedComponents_eq_of_eventually_eq {U : ℕ → Set ℂ} {N : ℕ} {M : ℕ∞}
    (hU_bdd : ∀ n, IsBounded (U n)) (hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hmeet : ∀ n, ∀ z ∈ U n, (connectedComponentIn (U n) z ∩ ⋂ k, U k).Nonempty)
    (heq : ∀ n ≥ N, ENat.card (ConnectedComponents (U n)) = M) :
    ENat.card (ConnectedComponents (⋂ k, U k)) = M := by
  refine le_antisymm ?_ (le_enatCard_connectedComponents_of_iInter (hmeet N) (heq N le_rfl).ge)
  rw [Subset.antisymm (subset_iInter fun k ↦ iInter_subset U (k + N)) (subset_iInter fun k ↦
    (iInter_subset _ k).trans (antitone_of_closure_succ_subset hU_nest (Nat.le_add_right k N)))]
  exact enatCard_connectedComponents_le_of_iInter (fun k ↦ hU_bdd (k + N))
    (fun k ↦ by simpa only [Nat.succ_add] using hU_nest (k + N))
    fun k ↦ (heq (k + N) (Nat.le_add_left N k)).le

/-- Exact `Nat.card` connected-component transfer when the component count of `U n` is eventually
equal to a finite natural number `M` and every component meets the intersection. -/
theorem natCard_connectedComponents_eq_of_eventually_eq {U : ℕ → Set ℂ} {N M : ℕ}
    (hU_bdd : ∀ n, IsBounded (U n)) (hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n)
    (hmeet : ∀ n, ∀ z ∈ U n, (connectedComponentIn (U n) z ∩ ⋂ k, U k).Nonempty)
    (heq : ∀ n ≥ N, ENat.card (ConnectedComponents (U n)) = M) :
    Finite (ConnectedComponents (⋂ k, U k)) ∧ Nat.card (ConnectedComponents (⋂ k, U k)) = M := by
  have hE := enatCard_connectedComponents_eq_of_eventually_eq hU_bdd hU_nest hmeet heq
  have : Finite (ConnectedComponents (⋂ k, U k)) := ENat.card_lt_top.mp (hE ▸ ENat.natCast_lt_top M)
  exact ⟨this, Nat.cast_injective (by rwa [ENat.card_eq_coe_natCard] at hE)⟩

/-! ### Unicritical Polynomials and Riemann–Hurwitz Pullback Component Counting -/

/-- The unicritical polynomial $C(a) X^d + C(b) \in \mathbb{C}[X]$. -/
noncomputable def unicriticalPoly (d : ℕ) (a b : ℂ) : ℂ[X] :=
  Polynomial.C a * Polynomial.X ^ d + Polynomial.C b

/-- Definitional unfolding of `Complex.unicriticalPoly`. -/
theorem unicriticalPoly_def (d : ℕ) (a b : ℂ) :
    unicriticalPoly d a b = Polynomial.C a * Polynomial.X ^ d + Polynomial.C b := rfl

/-- The complex unicritical map $z \mapsto a z^d + b$. -/
def unicriticalMap (d : ℕ) (a b z : ℂ) : ℂ := a * z ^ d + b

/-- Definitional unfolding of `Complex.unicriticalMap`. -/
theorem unicriticalMap_def (d : ℕ) (a b z : ℂ) :
    unicriticalMap d a b z = a * z ^ d + b := rfl

/-- Evaluating `Complex.unicriticalMap` at the critical point $0$ yields $b$ when $d \ne 0$. -/
@[simp, grind =] theorem unicriticalMap_zero {d : ℕ} (hd : d ≠ 0) (a b : ℂ) :
    unicriticalMap d a b 0 = b := by simp [unicriticalMap_def, zero_pow hd]

/-- Evaluating `Complex.unicriticalPoly` at $z$ equals `Complex.unicriticalMap`. -/
@[simp, grind =] theorem eval_unicriticalPoly (d : ℕ) (a b z : ℂ) :
    (unicriticalPoly d a b).eval z = unicriticalMap d a b z := by
  simp [unicriticalPoly, unicriticalMap]

/-- Function-level bridge identifying `(unicriticalPoly d a b).eval` with `unicriticalMap`. -/
theorem eval_unicriticalPoly_eq_unicriticalMap (d : ℕ) (a b : ℂ) :
    (unicriticalPoly d a b).eval = unicriticalMap d a b := funext (eval_unicriticalPoly d a b)

/-- When $a \ne 0$, `Complex.unicriticalPoly d a b` has natural degree $d$. -/
theorem natDegree_unicriticalPoly {d : ℕ} {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (unicriticalPoly d a b).natDegree = d := by
  rw [unicriticalPoly_def, natDegree_add_C, natDegree_C_mul_X_pow d a ha]

/-- When $a \ne 0$ and $1 \le d$, `Complex.unicriticalPoly d a b` has leading coefficient $a$. -/
theorem leadingCoeff_unicriticalPoly {d : ℕ} (hd : 1 ≤ d) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (unicriticalPoly d a b).leadingCoeff = a := by
  rw [unicriticalPoly_def, Polynomial.leadingCoeff, natDegree_add_C, natDegree_C_mul_X_pow d a ha,
    coeff_add, coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_C,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero]

/-- `Complex.unicriticalMap d a b` has derivative $a d z^{d - 1}$ at every $z \in \mathbb{C}$. -/
theorem hasDerivAt_unicriticalMap (d : ℕ) (a b z : ℂ) :
    HasDerivAt (unicriticalMap d a b) (a * ((d : ℂ) * z ^ (d - 1))) z :=
  funext (unicriticalMap_def d a b) ▸ ((hasDerivAt_pow d z).const_mul a).add_const b

/-- The complex derivative of `Complex.unicriticalMap d a b` at $z$. -/
@[simp, grind =] theorem deriv_unicriticalMap (d : ℕ) (a b z : ℂ) :
    deriv (unicriticalMap d a b) z = a * ((d : ℂ) * z ^ (d - 1)) :=
  (hasDerivAt_unicriticalMap d a b z).deriv

/-- `Complex.unicriticalMap d a b` is entire on $\mathbb{C}$. -/
theorem differentiable_unicriticalMap (d : ℕ) (a b : ℂ) : Differentiable ℂ (unicriticalMap d a b) :=
  fun z ↦ (hasDerivAt_unicriticalMap d a b z).differentiableAt

/-- `Complex.unicriticalMap d a b` is continuous on $\mathbb{C}$. -/
theorem continuous_unicriticalMap (d : ℕ) (a b : ℂ) : Continuous (unicriticalMap d a b) :=
  (differentiable_unicriticalMap d a b).continuous

/-- **Unicritical Riemann–Hurwitz Case 1 ($b \in W$)**: for a bounded open connected planar domain
$W$ with connected complement containing the critical value $b$, the pullback
`unicriticalMap d a b ⁻¹' W` is open, bounded, connected, and has connected complement. -/
theorem preimage_unicriticalMap_of_mem {d : ℕ} (hd : 1 ≤ d) {a b : ℂ} (ha : a ≠ 0) {W : Set ℂ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_bdd : IsBounded W)
    (hW_compl : IsConnected Wᶜ) (hb : b ∈ W) :
    IsOpen (unicriticalMap d a b ⁻¹' W) ∧ IsBounded (unicriticalMap d a b ⁻¹' W) ∧
      IsConnected (unicriticalMap d a b ⁻¹' W) ∧ IsConnected (unicriticalMap d a b ⁻¹' W)ᶜ := by
  have hP : 0 < (unicriticalPoly d a b).natDegree := by rw [natDegree_unicriticalPoly ha b]; omega
  have hfn : unicriticalMap d a b = (unicriticalPoly d a b).eval :=
    (eval_unicriticalPoly_eq_unicriticalMap d a b).symm
  refine ⟨hW_open.preimage (continuous_unicriticalMap d a b),
    hfn ▸ Polynomial.isBounded_preimage_eval_of_isBounded hP hW_bdd, ?_,
    hfn ▸ Polynomial.isConnected_compl_preimage_of_isOpen_of_isBounded hP hW_open hW_bdd hW_compl⟩
  have hsub : unicriticalMap d a b ⁻¹' W = connectedComponentIn (unicriticalMap d a b ⁻¹' W) 0 :=
    Subset.antisymm (fun z hz ↦ by
      obtain ⟨x, hxV, hfx⟩ := (hfn ▸ Polynomial.image_connectedComponentIn_preimage_eval hP hW_open
        hW_conn hW_bdd (hfn ▸ hz)).symm.subset hb
      rw [unicriticalMap_def, add_eq_right] at hfx
      have hx0 : x = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfx).resolve_left ha)
      subst hx0; exact (connectedComponentIn_eq hxV).symm ▸ mem_connectedComponentIn hz)
      (connectedComponentIn_subset _ _)
  exact hsub ▸ isConnected_connectedComponentIn_iff.mpr (by
    rw [mem_preimage, unicriticalMap_zero (by omega)]; exact hb)

/-- **Unicritical Riemann–Hurwitz Case 2 ($b \notin W$)** (branch decomposition): on a bounded open
connected planar domain $W$ with connected complement avoiding $b$, there exist $d$ holomorphic
inverse branches $s_k : W \to \mathbb{C}$ whose images $V_k = s_k(W)$ are pairwise disjoint open,
bounded, connected sets with connected complements partitioning `unicriticalMap d a b ⁻¹' W`, each
mapped homeomorphically onto $W$. -/
theorem exists_components_preimage_unicriticalMap_of_notMem {d : ℕ} (hd : 1 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_bdd : IsBounded W)
    (hW_compl : IsConnected Wᶜ) (hb : b ∉ W) :
    ∃ (s : Fin d → ℂ → ℂ) (V : Fin d → Set ℂ),
      (∀ k, DifferentiableOn ℂ (s k) W) ∧ (∀ k, V k = s k '' W) ∧
      (∀ k, ∀ w ∈ W, unicriticalMap d a b (s k w) = w) ∧
      (∀ k, IsOpen (V k) ∧ IsBounded (V k) ∧ IsConnected (V k) ∧ IsConnected (V k)ᶜ) ∧
      (∀ k, Nonempty {e : ↥(V k) ≃ₜ ↥W // ∀ x, (e x : ℂ) = unicriticalMap d a b x.val}) ∧
      Pairwise (Disjoint on V) ∧ ⋃ k, V k = unicriticalMap d a b ⁻¹' W := by
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  have hP : 0 < (unicriticalPoly d a b).natDegree := by rw [natDegree_unicriticalPoly ha b]; omega
  have hfn : unicriticalMap d a b = (unicriticalPoly d a b).eval :=
    (eval_unicriticalPoly_eq_unicriticalMap d a b).symm
  have hg_nz : (0 : ℂ) ∉ (fun w : ℂ ↦ (w - b) / a) '' W := fun ⟨_, hwW, hw0⟩ ↦
    hb (sub_eq_zero.mp ((div_eq_zero_iff.mp hw0).resolve_right ha) ▸ hwW)
  obtain ⟨r, hr_diff, hr_pow⟩ :=
    TauCeti.Contour.exists_differentiableOn_pow_eq_of_filledHull_subset hW_open
      (filledHull_eq_self_of_isBounded_of_isConnected_compl hW_bdd hW_compl).le
      (show DifferentiableOn ℂ (fun w : ℂ ↦ (w - b) / a) W from fun _ _ ↦
        ((differentiableAt_id.sub (differentiableAt_const b)).div_const a).differentiableWithinAt)
      hg_nz hd0
  have hr_ne : ∀ w ∈ W, r w ≠ 0 := fun w hw hr0 ↦ hg_nz ⟨w, hw, by
    have hpow := hr_pow hw; dsimp only at hpow; rw [hr0, zero_pow hd0] at hpow; exact hpow.symm⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd0
  let s : Fin d → ℂ → ℂ := fun k w ↦ ζ ^ (k : ℕ) * r w
  let V : Fin d → Set ℂ := fun k ↦ s k '' W
  have hs_diff : ∀ k, DifferentiableOn ℂ (s k) W := fun k ↦
    (differentiableOn_const (ζ ^ (k : ℕ))).mul hr_diff
  have hs_rinv : ∀ k, ∀ w ∈ W, unicriticalMap d a b (s k w) = w := fun k w hw ↦ by
    have hζk : (ζ ^ (k : ℕ)) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hpow : r w ^ d = (w - b) / a := hr_pow hw
    rw [unicriticalMap_def, show s k w = ζ ^ (k : ℕ) * r w from rfl, mul_pow, hζk, one_mul, hpow,
      mul_div_cancel₀ _ ha, sub_add_cancel]
  have hV_open : ∀ k, IsOpen (V k) := fun k ↦
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hW_open (hs_diff k) fun w₁ hw₁ w₂ hw₂ h ↦ by
      have := congrArg (unicriticalMap d a b) h; rwa [hs_rinv k w₁ hw₁, hs_rinv k w₂ hw₂] at this
  have hV_conn : ∀ k, IsConnected (V k) := fun k ↦ hW_conn.image (s k) (hs_diff k).continuousOn
  have hV_disj : Pairwise (Disjoint on V) := fun j k hjk ↦ disjoint_left.mpr fun _ ⟨w₁, hw₁, h1⟩
      ⟨w₂, hw₂, h2⟩ ↦ by
    have hzw : s k w₂ = s j w₁ := h2.trans h1.symm
    have hw12 : w₂ = w₁ := by
      have := congrArg (unicriticalMap d a b) hzw; rwa [hs_rinv k w₂ hw₂, hs_rinv j w₁ hw₁] at this
    exact hjk (Fin.ext (hζ.pow_inj k.isLt j.isLt (mul_right_cancel₀ (hr_ne w₂ hw₂)
        (hw12 ▸ hzw))).symm)
  have hV_cov : ⋃ k, V k = unicriticalMap d a b ⁻¹' W :=
    Subset.antisymm (iUnion_subset fun k _ ⟨w, hw, h⟩ ↦ by
      rw [← h, mem_preimage, hs_rinv k w hw]; exact hw) fun z hz ↦ by
      set w := unicriticalMap d a b z
      have hzd : z ^ d = r w ^ d := (eq_div_of_mul_eq ha <| by
        rw [mul_comm, eq_sub_iff_add_eq]; rfl).trans (hr_pow hz).symm
      obtain ⟨i, hi, hζi⟩ := hζ.eq_pow_of_pow_eq_one
        (by rw [div_pow, hzd, div_self (pow_ne_zero d (hr_ne w hz))] : (z / r w) ^ d = 1)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, w, hz, by dsimp [s]; rw [hζi, div_mul_cancel₀ _ (hr_ne w hz)]⟩
  refine ⟨s, V, hs_diff, fun _ ↦ rfl, hs_rinv, fun k ↦ ?_, fun k ↦ ⟨⟨⟨⟨
    fun x ↦ ⟨unicriticalMap d a b x.val, (hV_cov ▸ subset_iUnion V k) x.property⟩,
    fun y ↦ ⟨s k y.val, ⟨y.val, y.property, rfl⟩⟩,
    fun ⟨_, ⟨w, hw, rfl⟩⟩ ↦ Subtype.ext (by dsimp only; rw [hs_rinv k w hw]),
    fun ⟨w, hw⟩ ↦ Subtype.ext (hs_rinv k w hw)⟩,
    ((continuous_unicriticalMap d a b).comp continuous_subtypeVal).subtype_mk
      fun x ↦ (hV_cov ▸ subset_iUnion V k) x.property,
    (continuousOn_iff_continuous_domRestrict.mp (hs_diff k).continuousOn).subtype_mk
      fun y ↦ ⟨y.val, y.property, rfl⟩⟩,
    fun _ ↦ rfl⟩⟩, hV_disj, hV_cov⟩
  obtain ⟨z, hz⟩ := (hV_conn k).nonempty
  refine ⟨hV_open k, (hfn ▸ Polynomial.isBounded_preimage_eval_of_isBounded hP hW_bdd).subset
    (hV_cov ▸ subset_iUnion V k), hV_conn k, ?_⟩
  rw [← connectedComponentIn_eq_of_pairwiseDisjoint_open_cover hV_open hV_conn hV_disj hV_cov hz,
    hfn]
  exact Polynomial.isConnected_compl_connectedComponentIn_preimage hP hW_open hW_bdd hW_compl z

/-- **Unicritical Riemann–Hurwitz Case 2 ($b \notin W$)** (`ENat.card`): the preimage of a bounded
open connected planar domain $W$ with connected complement avoiding $b$ has exactly $d$ connected
components. -/
theorem enatCard_connectedComponents_preimage_unicriticalMap_of_notMem_domain {d : ℕ} (hd : 1 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (hW_bdd : IsBounded W) (hW_compl : IsConnected Wᶜ) (hb : b ∉ W) :
    ENat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' W)) = d := by
  classical
  obtain ⟨s, V, hs_diff, hV_eq, _, hV_props, _, hV_disj, hV_cov⟩ :=
    exists_components_preimage_unicriticalMap_of_notMem hd ha hW_open hW_conn hW_bdd hW_compl hb
  let U : Fin d → Set (unicriticalMap d a b ⁻¹' W) := fun k ↦ ((↑) : _ → ℂ) ⁻¹' V k
  have hU_disj : Pairwise (Disjoint on U) := fun _ _ h ↦ (hV_disj h).preimage _
  have hU_cov : ⋃ k, U k = univ := eq_univ_of_forall fun ⟨_, hz⟩ ↦ by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hV_cov.symm ▸ hz); exact mem_iUnion.mpr ⟨k, hk⟩
  have hU_conn : ∀ k, IsConnected (U k) := fun k ↦ by
    have : ConnectedSpace W := isConnected_iff_connectedSpace.mp hW_conn
    exact (by ext ⟨_, _⟩; simp [U, hV_eq k] : U k = range fun w : W ↦ (⟨s k w.val,
      (hV_cov ▸ subset_iUnion V k) (hV_eq k ▸ mem_image_of_mem (s k) w.property)⟩ :
      unicriticalMap d a b ⁻¹' W)) ▸ isConnected_range
      ((continuousOn_iff_continuous_domRestrict.mp (hs_diff k).continuousOn).subtype_mk _)
  have _ : ∀ k, Unique (ConnectedComponents (U k)) := fun k ↦
    have := isPreconnected_iff_preconnectedSpace.mp (hU_conn k).isPreconnected
    have := (hU_conn k).nonempty.to_subtype
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary _))
  rw [ENat.card_congr ((ConnectedComponents.equivOfIsClopen
    (isClopen_of_pairwiseDisjoint_isOpen_iUnion (fun k ↦ (hV_props k).1.preimage
      continuous_subtypeVal) hU_disj hU_cov) hU_disj hU_cov).trans
    (Equiv.sigmaUnique (Fin d) _)), ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- **Unicritical Riemann–Hurwitz Case 2 ($b \notin W$)** (`Nat.card`). -/
theorem natCard_connectedComponents_preimage_unicriticalMap_of_notMem_domain {d : ℕ} (hd : 1 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (hW_bdd : IsBounded W) (hW_compl : IsConnected Wᶜ) (hb : b ∉ W) :
    Nat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' W)) = d := by
  have hE := enatCard_connectedComponents_preimage_unicriticalMap_of_notMem_domain hd ha hW_open
    hW_conn hW_bdd hW_compl hb
  have : Finite (ConnectedComponents (unicriticalMap d a b ⁻¹' W)) :=
    ENat.card_lt_top.mp (hE ▸ ENat.natCast_lt_top d)
  exact Nat.cast_injective (by rwa [ENat.card_eq_coe_natCard] at hE)

/-- Every connected component of `unicriticalMap d a b ⁻¹' W` (when $b \notin W$) is mapped
homeomorphically onto $W$ by `unicriticalMap d a b`, and is open, bounded, and has connected
complement. -/
theorem nonempty_homeomorph_connectedComponentIn_preimage_unicriticalMap_of_notMem {d : ℕ}
    (hd : 1 ≤ d) {a b : ℂ} (ha : a ≠ 0) {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (hW_bdd : IsBounded W) (hW_compl : IsConnected Wᶜ) (hb : b ∉ W) {z : ℂ}
    (hz : z ∈ unicriticalMap d a b ⁻¹' W) :
    IsOpen (connectedComponentIn (unicriticalMap d a b ⁻¹' W) z) ∧
      IsBounded (connectedComponentIn (unicriticalMap d a b ⁻¹' W) z) ∧
      IsConnected (connectedComponentIn (unicriticalMap d a b ⁻¹' W) z)ᶜ ∧
      Nonempty {e : ↥(connectedComponentIn (unicriticalMap d a b ⁻¹' W) z) ≃ₜ ↥W //
        ∀ x, (e x : ℂ) = unicriticalMap d a b x.val} := by
  obtain ⟨_, V, _, _, _, hV_props, hV_hom, hV_disj, hV_cov⟩ :=
    exists_components_preimage_unicriticalMap_of_notMem hd ha hW_open hW_conn hW_bdd hW_compl hb
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hV_cov.symm ▸ hz)
  rw [connectedComponentIn_eq_of_pairwiseDisjoint_open_cover (fun j ↦ (hV_props j).1)
    (fun j ↦ (hV_props j).2.2.1) hV_disj hV_cov hk]
  exact ⟨(hV_props k).1, (hV_props k).2.1, (hV_props k).2.2.2, hV_hom k⟩

/-- For a bounded open set $U \subseteq \mathbb{C}$ whose connected components all have connected
complement, every connected component $V$ of `unicriticalMap d a b ⁻¹' U` is open, bounded, has
connected complement, equals a component of the preimage of a single component $W$ of $U$, and maps
surjectively onto $W$. -/
theorem connectedComponentIn_preimage_unicriticalMap_props {d : ℕ} (hd : 1 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) {U : Set ℂ} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (hU_compl : ∀ w ∈ U, IsConnected (connectedComponentIn U w)ᶜ) {z : ℂ}
    (hz : z ∈ unicriticalMap d a b ⁻¹' U) :
    let W := connectedComponentIn U (unicriticalMap d a b z)
    connectedComponentIn (unicriticalMap d a b ⁻¹' U) z =
      connectedComponentIn (unicriticalMap d a b ⁻¹' W) z ∧
      IsOpen (connectedComponentIn (unicriticalMap d a b ⁻¹' U) z) ∧
      IsBounded (connectedComponentIn (unicriticalMap d a b ⁻¹' U) z) ∧
      IsConnected (connectedComponentIn (unicriticalMap d a b ⁻¹' U) z)ᶜ ∧
      unicriticalMap d a b '' connectedComponentIn (unicriticalMap d a b ⁻¹' U) z = W := by
  intro W
  have hP : 0 < (unicriticalPoly d a b).natDegree := by rw [natDegree_unicriticalPoly ha b]; omega
  have hfn : unicriticalMap d a b = (unicriticalPoly d a b).eval :=
    (eval_unicriticalPoly_eq_unicriticalMap d a b).symm
  have hV_eq : connectedComponentIn (unicriticalMap d a b ⁻¹' U) z =
      connectedComponentIn (unicriticalMap d a b ⁻¹' W) z :=
    Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) fun x hx ↦ (isPreconnected_connectedComponentIn.image _
        (continuous_unicriticalMap d a b).continuousOn).subset_connectedComponentIn
        ⟨z, mem_connectedComponentIn hz, rfl⟩
        (image_subset_iff.mpr (connectedComponentIn_subset _ _)) ⟨x, hx, rfl⟩)
      (connectedComponentIn_mono z (preimage_mono (connectedComponentIn_subset U _)))
  refine ⟨hV_eq, (hU_open.preimage (continuous_unicriticalMap d a b)).connectedComponentIn,
    (hfn ▸ Polynomial.isBounded_preimage_eval_of_isBounded hP hU_bdd).subset
      (connectedComponentIn_subset _ _),
    hV_eq.symm ▸ hfn ▸ Polynomial.isConnected_compl_connectedComponentIn_preimage hP
      hU_open.connectedComponentIn (hU_bdd.subset (connectedComponentIn_subset U _))
      (hU_compl _ hz) z,
    hV_eq.symm ▸ hfn ▸ Polynomial.image_connectedComponentIn_preimage_eval hP
      hU_open.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hz)
      (hU_bdd.subset (connectedComponentIn_subset U _)) (hfn ▸ mem_connectedComponentIn hz)⟩

private lemma nonempty_equiv_fin_preimage_comp {d : ℕ} (hd : 1 ≤ d) {a b : ℂ} (ha : a ≠ 0)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (hU_compl : ∀ w ∈ U, IsConnected (connectedComponentIn U w)ᶜ) (c : ConnectedComponents U)
    (hb : b ∉ connectedComponentIn U (Quotient.out c).val) :
    Nonempty (ConnectedComponents (unicriticalMap d a b ⁻¹'
      connectedComponentIn U (Quotient.out c).val) ≃ Fin d) := by
  classical
  have hE := enatCard_connectedComponents_preimage_unicriticalMap_of_notMem_domain hd ha
    hU_open.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr
        (Quotient.out c).property)
    (hU_bdd.subset (connectedComponentIn_subset U _)) (hU_compl _ (Quotient.out c).property) hb
  have : Finite (ConnectedComponents (unicriticalMap d a b ⁻¹'
      connectedComponentIn U (Quotient.out c).val)) :=
    ENat.card_lt_top.mp (hE ▸ ENat.natCast_lt_top d)
  let _ : Fintype (ConnectedComponents (unicriticalMap d a b ⁻¹'
      connectedComponentIn U (Quotient.out c).val)) := Fintype.ofFinite _
  exact ⟨Fintype.equivFinOfCardEq
    (Nat.cast_injective (by rwa [ENat.card_eq_coe_fintype_card] at hE))⟩

private noncomputable def connectedComponentsPreimageEquivSigma {d : ℕ} {a b : ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) :
    ConnectedComponents (unicriticalMap d a b ⁻¹' U) ≃
      Σ c : ConnectedComponents U,
        ConnectedComponents (unicriticalMap d a b ⁻¹'
          connectedComponentIn U (Quotient.out c).val) := by
  let f := unicriticalMap d a b
  let W : ConnectedComponents U → Set ℂ := fun c ↦ connectedComponentIn U (Quotient.out c).val
  let S : ConnectedComponents U → Set (f ⁻¹' U) := fun c ↦ ((↑) : (f ⁻¹' U) → ℂ) ⁻¹' (f ⁻¹' W c)
  have hS_disj : Pairwise (Disjoint on S) := fun c₁ c₂ hne ↦
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| (Quotient.out_eq' c₁).symm.trans <|
      ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (F :=
          U) (Quotient.out c₁).property
        (Quotient.out c₂).property).mpr ((connectedComponentIn_eq hx₁).trans
        (connectedComponentIn_eq hx₂).symm)).trans (Quotient.out_eq' c₂)
  have hS_cov : ⋃ c, S c = univ := eq_univ_of_forall fun x ↦
    let c : ConnectedComponents U := ConnectedComponents.mk ⟨f x.val, x.property⟩
    mem_iUnion.mpr ⟨c, show f x.val ∈ connectedComponentIn U (Quotient.out c).val from
      ((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (F := U)
        (Quotient.out c).property x.property).mp
            (Quotient.out_eq' c)).symm ▸ mem_connectedComponentIn x.property⟩
  let hhomeo : ∀ c, S c ≃ₜ (f ⁻¹' W c) := fun c ↦
    ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, connectedComponentIn_subset U _
        y.property⟩, y.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩
  exact (ConnectedComponents.equivOfIsClopen (isClopen_of_pairwiseDisjoint_isOpen_iUnion
    (fun _ ↦ (hU_open.connectedComponentIn.preimage (continuous_unicriticalMap d a b)).preimage
      continuous_subtypeVal) hS_disj hS_cov) hS_disj hS_cov).trans
    (Equiv.sigmaCongrRight fun c ↦
      ⟨(hhomeo c).continuous.connectedComponentsMap,
        (hhomeo c).symm.continuous.connectedComponentsMap,
        fun u ↦ let ⟨x, hx⟩ := ConnectedComponents.surjective_coe u
          hx ▸ congrArg ConnectedComponents.mk ((hhomeo c).left_inv x),
        fun u ↦ let ⟨x, hx⟩ := ConnectedComponents.surjective_coe u
          hx ▸ congrArg ConnectedComponents.mk ((hhomeo c).right_inv x)⟩)

/-- **Component-count recursion ($b \notin U$, `ENat.card`)**: if $U \subseteq \mathbb{C}$ is
bounded and open with every component having connected complement, and $b \notin U$, then
`ENat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
  d * ENat.card (ConnectedComponents U)`. -/
theorem enatCard_connectedComponents_preimage_unicriticalMap_of_notMem {d : ℕ} (hd : 1 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) {U : Set ℂ} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (hU_compl : ∀ w ∈ U, IsConnected (connectedComponentIn U w)ᶜ) (hb : b ∉ U) :
    ENat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
      d * ENat.card (ConnectedComponents U) := by
  have htotal : ConnectedComponents (unicriticalMap d a b ⁻¹' U) ≃
      ConnectedComponents U × Fin d :=
    (connectedComponentsPreimageEquivSigma hU_open).trans
      ((Equiv.sigmaCongrRight fun c ↦ Classical.choice
        (nonempty_equiv_fin_preimage_comp hd ha hU_open hU_bdd hU_compl c
          fun hbc ↦ hb (connectedComponentIn_subset U _ hbc))).trans (Equiv.sigmaEquivProd _ _))
  rw [ENat.card_congr htotal, ENat.card_prod, ENat.card_eq_coe_fintype_card (α := Fin d),
    Fintype.card_fin, mul_comm]

/-- **Component-count recursion ($b \notin U$, `Nat.card` and `Finite`)**. -/
theorem natCard_connectedComponents_preimage_unicriticalMap_of_notMem {d : ℕ} (hd : 1 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) {U : Set ℂ} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (hU_compl : ∀ w ∈ U, IsConnected (connectedComponentIn U w)ᶜ) (hb : b ∉ U) :
    (Finite (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) ↔
      Finite (ConnectedComponents U)) ∧
      Nat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
        d * Nat.card (ConnectedComponents U) := by
  have hE := enatCard_connectedComponents_preimage_unicriticalMap_of_notMem hd ha hU_open hU_bdd
    hU_compl hb
  have hfin_iff : Finite (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) ↔
      Finite (ConnectedComponents U) := by
    rw [← ENat.card_lt_top, ← ENat.card_lt_top, hE]
    cases ENat.card (ConnectedComponents U) with
    | top => simp [ENat.mul_top (Nat.cast_ne_zero.mpr (by omega) : (d : ℕ∞) ≠ 0)]
    | coe n =>
      rw [← Nat.cast_mul]; exact iff_of_true (ENat.natCast_lt_top _) (ENat.natCast_lt_top _)
  refine ⟨hfin_iff, ?_⟩
  by_cases hfin : Finite (ConnectedComponents U)
  · have := hfin_iff.mpr hfin
    exact Nat.cast_injective
      (by rwa [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← Nat.cast_mul] at hE)
  · have := not_finite_iff_infinite.mp hfin
    have := not_finite_iff_infinite.mp (mt hfin_iff.mp hfin)
    simp [Nat.card_eq_zero_of_infinite]

/-- **Component-count recursion ($b \in U$, `ENat.card`)**: when $b \in U$, the component containing
$b$ pulls back to $1$ component while every other component pulls back to $d$ components. -/
theorem enatCard_connectedComponents_preimage_unicriticalMap_of_mem {d : ℕ} (hd : 1 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) {U : Set ℂ} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (hU_compl : ∀ w ∈ U, IsConnected (connectedComponentIn U w)ᶜ) (hb : b ∈ U) :
    ENat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
      1 + d * ENat.card {c : ConnectedComponents U // c ≠ ConnectedComponents.mk ⟨b, hb⟩} := by
  classical
  let c₀ : ConnectedComponents U := ConnectedComponents.mk ⟨b, hb⟩
  have hconn := (preimage_unicriticalMap_of_mem hd ha hU_open.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr (Quotient.out c₀).property)
    (hU_bdd.subset (connectedComponentIn_subset U _)) (hU_compl _ (Quotient.out c₀).property)
    (((ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (Quotient.out c₀).property hb).mp
      (Quotient.out_eq' c₀)) ▸ mem_connectedComponentIn hb)).2.2.1
  have : PreconnectedSpace (unicriticalMap d a b ⁻¹' connectedComponentIn U
      (Quotient.out c₀).val) :=
    isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  let e₁ : ∀ c : {c : ConnectedComponents U // c ≠ c₀},
      ConnectedComponents (unicriticalMap d a b ⁻¹'
        connectedComponentIn U (Quotient.out c.val).val) ≃ Fin d := fun ⟨c, hc⟩ ↦
    Classical.choice <| nonempty_equiv_fin_preimage_comp hd ha hU_open hU_bdd hU_compl c
      fun hmem ↦ hc <| (Quotient.out_eq' c).symm.trans <|
        (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
          (Quotient.out c).property hb).mpr (connectedComponentIn_eq hmem)
  have htotal : ConnectedComponents (unicriticalMap d a b ⁻¹' U) ≃
      Unit ⊕ ({c : ConnectedComponents U // c ≠ c₀} × Fin d) :=
    (connectedComponentsPreimageEquivSigma hU_open).trans
      ⟨fun ⟨c, x⟩ ↦ if h : c = c₀ then Sum.inl () else Sum.inr ⟨⟨c, h⟩, e₁ ⟨c, h⟩ x⟩,
        Sum.elim (fun _ ↦ ⟨c₀, ConnectedComponents.mk
          (Classical.choice hconn.nonempty.to_subtype)⟩) fun ⟨c, k⟩ ↦ ⟨c.val, (e₁ c).symm k⟩,
        fun ⟨c, _⟩ ↦ by
          by_cases h : c = c₀
          · subst h; simp only [↓reduceDIte, Sum.elim_inl]
            exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
          · simp [h],
        fun s ↦ by
          rcases s with ⟨⟩ | ⟨⟨c, hc⟩, k⟩
          exacts [by simp, by
            dsimp only [Sum.elim_inr]
            split_ifs with h
            · exact absurd h hc
            · rw [(e₁ ⟨c, hc⟩).apply_symm_apply]]⟩
  rw [ENat.card_congr htotal, ENat.card_sum, ENat.card_prod,
    ENat.card_eq_coe_fintype_card (α := Unit), Fintype.card_unit, Nat.cast_one,
    ENat.card_eq_coe_fintype_card (α := Fin d), Fintype.card_fin, mul_comm]

/-- **Component-count recursion ($b \in U$, `Nat.card`)**: when $b \in U$ and $U$ has finitely many
connected components $N \ge 1$, the preimage `unicriticalMap d a b ⁻¹' U` has finitely many
connected components, equal to $d N - (d - 1) = 1 + d (N - 1)$. -/
theorem natCard_connectedComponents_preimage_unicriticalMap_of_mem {d : ℕ} (hd : 1 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) {U : Set ℂ} (hU_open : IsOpen U) (hU_bdd : IsBounded U)
    (hU_compl : ∀ w ∈ U, IsConnected (connectedComponentIn U w)ᶜ) (hb : b ∈ U)
    (hfin : Finite (ConnectedComponents U)) :
    Finite (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) ∧
      Nat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
        d * Nat.card (ConnectedComponents U) - (d - 1) ∧
      Nat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
        1 + d * (Nat.card (ConnectedComponents U) - 1) := by
  classical
  let _ : Fintype (ConnectedComponents U) := Fintype.ofFinite _
  have hE' : ENat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
      ((1 + d * (Nat.card (ConnectedComponents U) - 1) : ℕ) : ℕ∞) := by
    rw [enatCard_connectedComponents_preimage_unicriticalMap_of_mem hd ha hU_open hU_bdd
      hU_compl hb, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]; push_cast; rfl
  have hfin_pre : Finite (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) :=
    ENat.card_lt_top.mp (hE' ▸ ENat.natCast_lt_top _)
  have hnat : Nat.card (ConnectedComponents (unicriticalMap d a b ⁻¹' U)) =
      1 + d * (Nat.card (ConnectedComponents U) - 1) :=
    Nat.cast_injective (by rwa [ENat.card_eq_coe_natCard] at hE')
  have hN1 : 1 ≤ Nat.card (ConnectedComponents U) :=
    have : Nonempty (ConnectedComponents U) := ⟨ConnectedComponents.mk ⟨b, hb⟩⟩; Nat.card_pos
  refine ⟨hfin_pre, hnat.trans ?_, hnat⟩
  have hdN : d ≤ d * Nat.card (ConnectedComponents U) := Nat.le_mul_of_pos_right d hN1
  zify [hd, hN1, hdN, show d - 1 ≤ d * Nat.card (ConnectedComponents U) by omega]; ring

/-! ### Autonomous Unicritical Connected-versus-Cantor Dichotomy -/

private noncomputable def diskMobius (a z : ℂ) : ℂ := (z - a) / (1 - star a * z)

private noncomputable def pseudoHypDist (u v : ℂ) : ℝ := ‖diskMobius u v‖

private lemma one_sub_star_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - star a * z ≠ 0 := fun h ↦ by
  have h1 : ‖star a * z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, norm_star] at h1; nlinarith [norm_nonneg a, norm_nonneg z]

private lemma norm_one_sub_star_mul_sq_sub (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

private lemma norm_diskMobius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMobius a z‖ < 1 := by
  rw [diskMobius, norm_div, div_lt_one (norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha hz))]
  have hsq := norm_one_sub_star_mul_sq_sub a z
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

private lemma diskMobius_neg_diskMobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    diskMobius (-a) (diskMobius a z) = z := by
  have h1 : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha hz
  have h2 : 1 - star (-a) * diskMobius a z ≠ 0 :=
    one_sub_star_mul_ne_zero (by rwa [norm_neg]) (norm_diskMobius_lt_one ha hz)
  dsimp only [diskMobius] at h2 ⊢; rw [star_neg] at h2 ⊢; rw [div_eq_iff h2]
  apply mul_right_cancel₀ h1
  rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ h1, mul_assoc, neg_mul, sub_neg_eq_add, add_mul,
    one_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring

private lemma differentiableOn_diskMobius {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (diskMobius a) (ball 0 1) := fun _ hz ↦
  ((differentiableAt_id.sub (differentiableAt_const a)).div
    ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (star a)).mul differentiableAt_id))
    (one_sub_star_mul_ne_zero ha (mem_ball_zero_iff.mp hz))).differentiableWithinAt

private lemma pseudoHypDist_le_mul_of_mapsTo_closedBall {h : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hmaps : MapsTo h (ball 0 1) (closedBall 0 r)) {u v : ℂ} (hu : u ∈ ball 0 1)
    (hv : v ∈ ball 0 1) :
    pseudoHypDist (h u) (h v) ≤ (2 * r / (1 + r ^ 2)) * pseudoHypDist u v := by
  have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hhu : ‖h u‖ ≤ r := mem_closedBall_zero_iff.mp (hmaps hu)
  have hm : MapsTo (diskMobius (-u)) (ball 0 1) (ball 0 1) := fun _ hz ↦
    mem_ball_zero_iff.mpr (norm_diskMobius_lt_one (by rwa [norm_neg]) (mem_ball_zero_iff.mp hz))
  have hg_maps : MapsTo ((diskMobius (h u) ∘ h) ∘ diskMobius (-u)) (ball 0 1)
      (closedBall 0 (2 * r / (1 + r ^ 2))) := fun z hz ↦ by
    set a := h u; set b := h (diskMobius (-u) z)
    have hb : ‖b‖ ≤ r := mem_closedBall_zero_iff.mp (hmaps (hm hz))
    have hD : 0 < ‖1 - star a * b‖ :=
      norm_pos_iff.mpr (one_sub_star_mul_ne_zero (hhu.trans_lt hr1) (hb.trans_lt hr1))
    have hDle : ‖1 - star a * b‖ ≤ 1 + r ^ 2 := (norm_sub_le _ _).trans <| by
      rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg a, norm_nonneg b]
    have hsq := norm_one_sub_star_mul_sq_sub a b
    have h1 : (1 - r ^ 2) ^ 2 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
      nlinarith [show 1 - r ^ 2 ≤ 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a],
        show 1 - r ^ 2 ≤ 1 - ‖b‖ ^ 2 by nlinarith [norm_nonneg b],
        show (0 : ℝ) ≤ 1 - r ^ 2 by nlinarith]
    have hprod : ‖b - a‖ * (1 + r ^ 2) ≤ 2 * r * ‖1 - star a * b‖ := by
      have hsq_le : (‖b - a‖ * (1 + r ^ 2)) ^ 2 ≤ (2 * r * ‖1 - star a * b‖) ^ 2 := by
        nlinarith [show ‖1 - star a * b‖ ^ 2 ≤ (1 + r ^ 2) ^ 2 by nlinarith, sq_nonneg (1 - r ^ 2)]
      nlinarith [norm_nonneg (b - a), mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r) hD.le,
        show (0 : ℝ) < 1 + r ^ 2 by positivity]
    rw [mem_closedBall_zero_iff, Function.comp_apply, Function.comp_apply, diskMobius, norm_div,
      div_le_div_iff₀ hD (by positivity)]; linarith
  have h0 : ((diskMobius (h u) ∘ h) ∘ diskMobius (-u)) 0 = 0 := by simp [diskMobius]
  have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (((differentiableOn_diskMobius (hhu.trans_lt hr1)).comp hh
      (hmaps.mono_right (closedBall_subset_ball hr1))).comp
      (differentiableOn_diskMobius (by rwa [norm_neg])) hm)
    (by rwa [h0]) (mem_ball_zero_iff.mpr (norm_diskMobius_lt_one hu' (mem_ball_zero_iff.mp hv)))
  rw [h0] at hdist
  simpa only [Function.comp_apply, diskMobius_neg_diskMobius hu' (mem_ball_zero_iff.mp hv),
    pseudoHypDist, dist_zero_right, div_one] using hdist

private lemma norm_sub_le_two_mul_pseudoHypDist {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖v - u‖ ≤ 2 * pseudoHypDist u v := by
  have hden_le : ‖1 - star u * v‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg u, norm_nonneg v]
  rw [pseudoHypDist, diskMobius, norm_div, mul_div_assoc',
    le_div_iff₀ (norm_pos_iff.mpr (one_sub_star_mul_ne_zero hu hv))]
  linarith [mul_le_mul_of_nonneg_left hden_le (norm_nonneg (v - u))]

private lemma isConnected_compl_ball_zero {R : ℝ} (hR : 0 < R) :
    IsConnected (ball (0 : ℂ) R)ᶜ := by
  have hcb : IsConnected (closedBall (0 : ℂ) R)ᶜ := by
    simpa only [eval_X, preimage_id'] using
      Polynomial.isConnected_compl_preimage_closedBall (P := Polynomial.X) (by simp) R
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

private lemma unicritical_exhaustion_props {d : ℕ} (hd : 2 ≤ d) {a b : ℂ} (ha : a ≠ 0) :
    let P := unicriticalPoly d a b
    let U : ℕ → Set ℂ := fun n ↦ (P.eval^[n]) ⁻¹' ball (0 : ℂ) P.escapeRadius
    (∀ n, IsOpen (U n)) ∧ (∀ n, IsBounded (U n)) ∧
      (∀ n, ∀ w ∈ U n, IsConnected (connectedComponentIn (U n) w)ᶜ) ∧
      (∀ n, Finite (ConnectedComponents (U n))) ∧ (∀ n, closure (U (n + 1)) ⊆ U n) ∧
      (∀ n, U (n + 1) = unicriticalMap d a b ⁻¹' U n) ∧
      (⋂ n, U n) = P.filledJuliaSet ∧ (⋂ n, closure (U n)) = P.filledJuliaSet := by
  intro P U
  have hP2 : 2 ≤ P.natDegree := by rw [natDegree_unicriticalPoly ha]; exact hd
  have hP1 : 1 ≤ d := by omega
  have hfn : unicriticalMap d a b = P.eval := (eval_unicriticalPoly_eq_unicriticalMap d a b).symm
  have hstep : ∀ n, U (n + 1) = unicriticalMap d a b ⁻¹' U n := fun n ↦ by
    ext z; simp only [U, mem_preimage, hfn, Function.iterate_succ_apply]
  have hpre_sub : P.eval ⁻¹' closedBall (0 : ℂ) P.escapeRadius ⊆ ball (0 : ℂ) P.escapeRadius :=
    fun z hz ↦ by_contra fun hnot ↦ by
      have hge : P.escapeRadius ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
      linarith [P.two_mul_norm_le_norm_eval hP2 hge, mem_closedBall_zero_iff.mp hz,
        P.escapeRadius_pos]
  have hnest : ∀ n, closure (U (n + 1)) ⊆ U n := fun n ↦
    (closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage (P.continuous.iterate (n + 1)))).trans fun z hz ↦
      hpre_sub (by simpa only [U, mem_preimage, Function.iterate_succ_apply'] using hz)
  have hmain : ∀ n, IsOpen (U n) ∧ IsBounded (U n) ∧
      (∀ w ∈ U n, IsConnected (connectedComponentIn (U n) w)ᶜ) ∧
      Finite (ConnectedComponents (U n)) := fun n ↦ by
    induction n with
    | zero =>
      have hc0 : IsConnected (U 0) :=
        (convex_ball (0 : ℂ) P.escapeRadius).isConnected (nonempty_ball.mpr P.escapeRadius_pos)
      have : PreconnectedSpace (U 0) := isPreconnected_iff_preconnectedSpace.mp hc0.isPreconnected
      refine ⟨isOpen_ball, isBounded_ball, fun w hw ↦ ?_, Finite.of_subsingleton⟩
      rw [Subset.antisymm (connectedComponentIn_subset _ _)
        (hc0.isPreconnected.subset_connectedComponentIn hw .rfl)]
      exact isConnected_compl_ball_zero P.escapeRadius_pos
    | succ n ih =>
      rcases ih with ⟨ho, hb, hc, hfin⟩; rw [hstep n]
      refine ⟨ho.preimage (continuous_unicriticalMap d a b),
        hfn.symm ▸ Polynomial.isBounded_preimage_eval_of_isBounded (by omega) hb,
        fun _ hw ↦ (connectedComponentIn_preimage_unicriticalMap_props hP1 ha ho hb hc hw).2.2.2.1,
        ?_⟩
      by_cases hbm : b ∈ U n
      exacts [(natCard_connectedComponents_preimage_unicriticalMap_of_mem hP1 ha ho hb hc hbm
        hfin).1, (natCard_connectedComponents_preimage_unicriticalMap_of_notMem hP1 ha ho hb hc
        hbm).1.mpr hfin]
  have hinter : (⋂ n, U n) = P.filledJuliaSet := by
    ext z; rw [mem_iInter, P.mem_filledJuliaSet_iff_forall_norm_iterate_le hP2]
    exact ⟨fun h n ↦ (mem_ball_zero_iff.mp (h n)).le, fun h n ↦ hpre_sub <| by
      rw [mem_preimage, ← Function.iterate_succ_apply' P.eval n z, mem_closedBall_zero_iff]
      exact h (n + 1)⟩
  exact ⟨fun n ↦ (hmain n).1, fun n ↦ (hmain n).2.1, fun n ↦ (hmain n).2.2.1,
    fun n ↦ (hmain n).2.2.2, hnest, hstep, hinter,
    (iInter_eq_iInter_closure_of_nest hnest).symm.trans hinter⟩

/-- **Unicritical connectedness criterion**: if $0 \in K(P)$ for $P(z) = a z^d + b$ ($d \ge 2$,
$a \ne 0$), then $K(P)$ is connected. -/
theorem isConnected_filledJuliaSet_unicriticalPoly_of_zero_mem {d : ℕ} (hd : 2 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) (h0 : (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet) :
    IsConnected (unicriticalPoly d a b).filledJuliaSet := by
  set P := unicriticalPoly d a b
  set U : ℕ → Set ℂ := fun n ↦ (P.eval^[n]) ⁻¹' ball (0 : ℂ) P.escapeRadius
  obtain ⟨hU_open, hU_bdd, _, _, hU_nest, hU_step, hU_inter, hU_cl_inter⟩ :=
    unicritical_exhaustion_props hd ha
  change ∀ n, U (n + 1) = unicriticalMap d a b ⁻¹' U n at hU_step
  have hbU : ∀ n, b ∈ U n := fun n ↦ (mem_iInter.mp (hU_inter.symm ▸ (by
    have : 0 ∈ P.eval ⁻¹' P.filledJuliaSet := by rwa [P.preimage_filledJuliaSet]
    simpa [P, unicriticalMap_zero (by omega : d ≠ 0)] using this))) n
  have hU_conn : ∀ n, IsConnected (U n) ∧ IsConnected (U n)ᶜ := fun n ↦ by
    induction n with
    | zero => exact ⟨(convex_ball (0 : ℂ) P.escapeRadius).isConnected
        (nonempty_ball.mpr P.escapeRadius_pos), isConnected_compl_ball_zero P.escapeRadius_pos⟩
    | succ n ih =>
      have h := preimage_unicriticalMap_of_mem (Nat.le_of_succ_le hd) ha (hU_open n) ih.1
        (hU_bdd n) ih.2 (hbU n)
      exact hU_step n ▸ ⟨h.2.2.1, h.2.2.2⟩
  exact hU_cl_inter ▸ isConnected_iInter_of_isCompact_antitone
    (antitone_nat_of_succ_le fun n ↦ closure_mono (subset_closure.trans (hU_nest n)))
    (fun n ↦ (hU_bdd n).isCompact_closure) (fun n ↦ (hU_conn n).1.closure)

/-- Uniform Riemann-mapping coordinate system on the components of `U N` with a strict radial
contraction bound `r < 1` on `U (N + 1)`. -/
private lemma exists_riemann_coords_with_strict_radius {U : ℕ → Set ℂ} {N : ℕ}
    (hU_open : ∀ n, IsOpen (U n)) (hU_bdd : ∀ n, IsBounded (U n))
    (hU_compl : ∀ n, ∀ w ∈ U n, IsConnected (connectedComponentIn (U n) w)ᶜ)
    (hU_fin : Finite (ConnectedComponents (U N))) (hU_nest : closure (U (N + 1)) ⊆ U N)
    (hUN_ne : (U N).Nonempty) :
    let W : ConnectedComponents (U N) → Set ℂ :=
      fun c ↦ connectedComponentIn (U N) (Quotient.out c).val
    ∃ (φ ψ : ConnectedComponents (U N) → ℂ → ℂ) (r : ℝ),
      0 ≤ r ∧ r < 1 ∧ (∀ c, BijOn (φ c) (W c) (ball 0 1)) ∧
      (∀ c, DifferentiableOn ℂ (φ c) (W c)) ∧ (∀ c, DifferentiableOn ℂ (ψ c) (ball 0 1)) ∧
      (∀ c, LeftInvOn (ψ c) (φ c) (W c)) ∧ (∀ c, MapsTo (ψ c) (ball 0 1) (W c)) ∧
      (∀ c, ∀ z ∈ U (N + 1) ∩ W c, ‖φ c z‖ ≤ r) := by
  classical
  intro W
  choose φ hφ_bij hφ_diff hψ_diff hψφ _ using fun c : ConnectedComponents (U N) ↦
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn (hU_open N).connectedComponentIn
      (TauCeti.isSimplyConnected_of_filledHull_subset (hU_open N).connectedComponentIn
        (isConnected_connectedComponentIn_iff.mpr (Quotient.out c).property)
        (filledHull_eq_self_of_isBounded_of_isConnected_compl
          ((hU_bdd N).subset (connectedComponentIn_subset _ _))
          (hU_compl N _ (Quotient.out c).property)).le)
      (fun heq ↦ NormedSpace.unbounded_univ ℝ ℂ
        (heq ▸ (hU_bdd N).subset (connectedComponentIn_subset _ _)))
  have hrc : ∀ c : ConnectedComponents (U N),
      ∃ rc : ℝ, 0 ≤ rc ∧ rc < 1 ∧ ∀ z ∈ closure (U (N + 1)) ∩ W c, ‖φ c z‖ ≤ rc := fun c ↦ by
    have hKc_cpt : IsCompact (closure (U (N + 1)) ∩ W c) :=
      (hU_bdd (N + 1)).isCompact_closure.of_isClosed_subset
        ((by ext z; exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h'.2 h.2⟩,
            fun h ↦ ⟨h.1, by_contra fun h' ↦ h.2 ⟨hU_nest h.1, h'⟩⟩⟩ :
          closure (U (N + 1)) ∩ W c = closure (U (N + 1)) \ (U N \ W c)) ▸
          isClosed_closure.sdiff (isOpen_iff_mem_nhds.mpr fun z hz ↦ mem_nhds_iff.mpr
            ⟨connectedComponentIn (U N) z, fun w hw ↦ ⟨connectedComponentIn_subset _ _ hw,
              fun hwW ↦ hz.2 <| show z ∈ connectedComponentIn (U N) (Quotient.out c).val from
                ((connectedComponentIn_eq hwW).trans (connectedComponentIn_eq hw).symm).symm ▸
                  mem_connectedComponentIn hz.1⟩,
              (hU_open N).connectedComponentIn, mem_connectedComponentIn hz.1⟩)) inter_subset_left
    by_cases hne : (closure (U (N + 1)) ∩ W c).Nonempty
    · obtain ⟨z₀, hz₀, hmax⟩ := hKc_cpt.exists_isMaxOn hne
        ((hφ_diff c).continuousOn.mono inter_subset_right).norm
      exact ⟨‖φ c z₀‖, norm_nonneg _, mem_ball_zero_iff.mp ((hφ_bij c).mapsTo hz₀.2),
        fun _ hz ↦ hmax hz⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
  choose rc hrc0 hrc1 hrc_le using hrc
  let _ : Fintype (ConnectedComponents (U N)) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (ConnectedComponents (U N))).Nonempty :=
    ⟨ConnectedComponents.mk ⟨hUN_ne.choose, hUN_ne.choose_spec⟩, Finset.mem_univ _⟩
  exact ⟨φ, fun c ↦ Function.invFunOn (φ c) (W c), Finset.univ.sup' hne rc,
    (hrc0 hne.choose).trans (Finset.le_sup' rc hne.choose_spec),
    (Finset.sup'_lt_iff hne).mpr fun c _ ↦ hrc1 c,
    hφ_bij, hφ_diff, hψ_diff, hψφ, fun c _ hu ↦ (hφ_bij c).surjOn.mapsTo_invFunOn hu,
    fun c z hz ↦ (hrc_le c z ⟨subset_closure hz.1, hz.2⟩).trans
      (Finset.le_sup' rc (Finset.mem_univ c))⟩

/-- When $0 \notin K(P)$, the escape-disk exhaustion components around points of $K(P)$ shrink to
singletons via uniform exponential pseudo-hyperbolic contraction. -/
private lemma exists_shrinking_exhaustion_of_zero_notMem {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) (h0 : (0 : ℂ) ∉ (unicriticalPoly d a b).filledJuliaSet) :
    let P := unicriticalPoly d a b
    let U : ℕ → Set ℂ := fun n ↦ (P.eval^[n]) ⁻¹' ball (0 : ℂ) P.escapeRadius
    ∃ N : ℕ, ∀ z₀ ∈ P.filledJuliaSet, ∀ ε > 0,
      ∃ k : ℕ, connectedComponentIn (U (N + k)) z₀ ⊆ ball z₀ ε := by
  classical
  intro P U; set f := unicriticalMap d a b
  obtain ⟨hU_open, hU_bdd, hU_compl, hU_fin, hU_nest, hstep, hU_inter, _⟩ :=
    unicritical_exhaustion_props hd ha
  change ∀ n, U (n + 1) = f ⁻¹' U n at hstep
  have hP2 : 2 ≤ P.natDegree := by rw [natDegree_unicriticalPoly ha]; exact hd
  have hP1 : 1 ≤ d := by omega
  have hU_anti : Antitone U := antitone_of_closure_succ_subset hU_nest
  have hstep_mem : ∀ {n z}, z ∈ U (n + 1) → f z ∈ U n := fun {n _} hz ↦ by rwa [hstep n] at hz
  obtain ⟨N, hbN⟩ : ∃ N : ℕ, b ∉ U N := by
    obtain ⟨m, hm⟩ := not_forall.mp (by rwa [← mem_iInter, hU_inter] : ¬ ∀ m, (0 : ℂ) ∈ U m)
    cases m with
    | zero => exact absurd (mem_ball_zero_iff.mpr (by simpa using P.escapeRadius_pos)) hm
    | succ N => exact ⟨N, fun hb ↦ hm <| hstep N ▸ (by
        simpa [f, unicriticalMap_zero (by omega : d ≠ 0)] using hb)⟩
  obtain ⟨y₀, hy₀⟩ := P.filledJuliaSet_nonempty hP2
  obtain ⟨φ, ψ, r, hr0, hr1, hφ_bij, hφ_diff, hψ_diff, hψφ, hψ_maps, hr_bound⟩ :=
    exists_riemann_coords_with_strict_radius hU_open hU_bdd hU_compl (hU_fin N) (hU_nest N)
      ⟨y₀, (mem_iInter.mp (hU_inter.symm ▸ hy₀)) N⟩
  let W : ConnectedComponents (U N) → Set ℂ :=
    fun c ↦ connectedComponentIn (U N) (Quotient.out c).val
  let lam : ℝ := 2 * r / (1 + r ^ 2)
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; nlinarith
  let comp : ∀ {z}, z ∈ U N → ConnectedComponents (U N) := fun hz ↦ ConnectedComponents.mk ⟨_, hz⟩
  have hW_eq : ∀ {z} (hz : z ∈ U N), W (comp hz) = connectedComponentIn (U N) z := fun hz ↦
    (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (F := U N)
      (Quotient.out (comp hz)).property hz).mp (Quotient.out_eq' (comp hz))
  have hmem_W : ∀ {z} (hz : z ∈ U N), z ∈ W (comp hz) := fun hz ↦
    hW_eq hz ▸ mem_connectedComponentIn hz
  have hcontract : ∀ {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U (N + 1)), z₂ ∈ connectedComponentIn (U (N + 1)) z₁ →
      pseudoHypDist (φ (comp (hU_anti (Nat.le_succ N) hz₁)) z₁)
        (φ (comp (hU_anti (Nat.le_succ N) hz₁)) z₂) ≤
      lam * pseudoHypDist (φ (comp (hstep_mem hz₁)) (f z₁))
        (φ (comp (hstep_mem hz₁)) (f z₂)) := fun {z₁ z₂} hz₁ hz₂ ↦ by
    set c' := comp (hU_anti (Nat.le_succ N) hz₁); set c := comp (hstep_mem hz₁)
    have hV_eq : connectedComponentIn (U (N + 1)) z₁ = connectedComponentIn (f ⁻¹' W c) z₁ := by
      rw [hstep N, hW_eq (hstep_mem hz₁)]
      exact (connectedComponentIn_preimage_unicriticalMap_props hP1 ha (hU_open N) (hU_bdd N)
        (hU_compl N) (hstep_mem hz₁)).1
    obtain ⟨s, V, hs_diff, hV_im, hs_rinv, hV_props, _, hV_disj, hV_cov⟩ :=
      exists_components_preimage_unicriticalMap_of_notMem hP1 ha (hU_open N).connectedComponentIn
        (isConnected_connectedComponentIn_iff.mpr (Quotient.out c).property)
        ((hU_bdd N).subset (connectedComponentIn_subset _ _)) (hU_compl N _
            (Quotient.out c).property)
        (fun h ↦ hbN (connectedComponentIn_subset _ _ h))
    obtain ⟨k, hk⟩ := mem_iUnion.mp
      (hV_cov.symm ▸ show z₁ ∈ unicriticalMap d a b ⁻¹' W c from hmem_W (hstep_mem hz₁))
    have hVk : connectedComponentIn (f ⁻¹' W c) z₁ = V k :=
      connectedComponentIn_eq_of_pairwiseDisjoint_open_cover (fun j ↦ (hV_props j).1)
        (fun j ↦ (hV_props j).2.2.1) hV_disj hV_cov hk
    have hVk_Wc' : V k ⊆ W c' := hVk ▸ hV_eq ▸ (hW_eq (hU_anti (Nat.le_succ N) hz₁)).symm ▸
      connectedComponentIn_mono z₁ (hU_anti (Nat.le_succ N))
    have hs_maps : MapsTo (s k) (W c) (V k) := fun _ hw ↦ hV_im k ▸ mem_image_of_mem _ hw
    have hfg : ∀ z ∈ V k, φ c' (s k (ψ c (φ c (f z)))) = φ c' z := fun _ hz ↦ by
      obtain ⟨w, hw, rfl⟩ := hV_im k ▸ hz; dsimp [f]; rw [hs_rinv k w hw, hψφ c hw]
    rw [← hfg z₁ hk, ← hfg z₂ (hVk ▸ hV_eq ▸ hz₂)]
    exact pseudoHypDist_le_mul_of_mapsTo_closedBall hr0 hr1
      (((hφ_diff c').comp (hs_diff k) (hs_maps.mono_right hVk_Wc')).comp (hψ_diff c) (hψ_maps c))
      (fun u hu ↦ mem_closedBall_zero_iff.mpr (hr_bound c' _
        ⟨(hVk ▸ hV_eq ▸ connectedComponentIn_subset _ _) (hs_maps (hψ_maps c hu)),
          hVk_Wc' (hs_maps (hψ_maps c hu))⟩))
      ((hφ_bij c).mapsTo (hmem_W (hstep_mem hz₁)))
      ((hφ_bij c).mapsTo ((hV_cov ▸ subset_iUnion V k) (hVk ▸ hV_eq ▸ hz₂)))
  have hdiam : ∀ k : ℕ, ∀ {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U (N + k)),
      z₂ ∈ connectedComponentIn (U (N + k)) z₁ →
      pseudoHypDist (φ (comp (hU_anti (Nat.le_add_right N k) hz₁)) z₁)
        (φ (comp (hU_anti (Nat.le_add_right N k) hz₁)) z₂) ≤ lam ^ k := fun k ↦ by
    induction k with
    | zero => exact fun hz₁ hz₂ ↦ pow_zero lam ▸ (norm_diskMobius_lt_one
        (mem_ball_zero_iff.mp ((hφ_bij _).mapsTo (hmem_W hz₁)))
        (mem_ball_zero_iff.mp ((hφ_bij _).mapsTo (show _ ∈ W (comp hz₁) from
          hW_eq hz₁ ▸ hz₂)))).le
    | succ k ih =>
      intro z₁ z₂ hz₁ hz₂; rw [pow_succ']
      exact (hcontract (hU_anti (by omega) hz₁)
        (connectedComponentIn_mono z₁ (hU_anti (by omega)) hz₂)).trans
        (mul_le_mul_of_nonneg_left (ih (hstep_mem hz₁)
          ((isPreconnected_connectedComponentIn.image f
            (continuous_unicriticalMap d a b).continuousOn).subset_connectedComponentIn
            (mem_image_of_mem f (mem_connectedComponentIn hz₁))
            (by rintro _ ⟨w, hw, rfl⟩; exact hstep_mem (connectedComponentIn_subset _ _ hw))
            (mem_image_of_mem f hz₂))) hlam0)
  refine ⟨N, fun z₀ hz₀ ε hε ↦ ?_⟩
  have hz₀N : z₀ ∈ U N := (mem_iInter.mp (hU_inter.symm ▸ hz₀)) N
  set c := comp hz₀N; have hu₀ : φ c z₀ ∈ ball 0 1 := (hφ_bij c).mapsTo (hmem_W hz₀N)
  obtain ⟨δ, hδ, hδ_maps⟩ := Metric.continuousAt_iff.mp
    ((hψ_diff c).continuousOn.continuousAt (isOpen_ball.mem_nhds hu₀)) ε hε
  obtain ⟨k, hk⟩ := ((by simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).const_mul 2 :
      Tendsto (fun k : ℕ ↦ 2 * lam ^ k) atTop (𝓝 0)).eventually (gt_mem_nhds hδ)).exists
  refine ⟨k, fun z hz ↦ ?_⟩
  have hzW : z ∈ W c :=
    hW_eq hz₀N ▸ connectedComponentIn_mono z₀ (hU_anti (Nat.le_add_right N k)) hz
  have hdist_z := hδ_maps <| show dist (φ c z) (φ c z₀) < δ from Complex.dist_eq _ _ ▸
    (norm_sub_le_two_mul_pseudoHypDist (mem_ball_zero_iff.mp hu₀)
      (mem_ball_zero_iff.mp ((hφ_bij c).mapsTo hzW))).trans_lt
      ((mul_le_mul_of_nonneg_left (hdiam k ((mem_iInter.mp (hU_inter.symm ▸ hz₀)) (N + k)) hz)
        (by norm_num)).trans_lt hk)
  rwa [hψφ c hzW, hψφ c (hmem_W hz₀N)] at hdist_z

/-- **Unicritical Cantor dichotomy**: if $0 \notin K(P)$ for $P(z) = a z^d + b$ ($d \ge 2$,
$a \ne 0$), then $K(P)$ is a Cantor set in the sense of `Descriptive.IsCantorSet`. -/
theorem isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem {d : ℕ} (hd : 2 ≤ d)
    {a b : ℂ} (ha : a ≠ 0) (h0 : (0 : ℂ) ∉ (unicriticalPoly d a b).filledJuliaSet) :
    Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet := by
  set P := unicriticalPoly d a b
  set U : ℕ → Set ℂ := fun n ↦ (P.eval^[n]) ⁻¹' ball (0 : ℂ) P.escapeRadius
  obtain ⟨_, _, _, _, hU_nest, _, hU_inter, _⟩ := unicritical_exhaustion_props hd ha
  obtain ⟨N, hshrink⟩ := exists_shrinking_exhaustion_of_zero_notMem hd ha h0
  have hP2 : 2 ≤ P.natDegree := by rw [natDegree_unicriticalPoly ha]; exact hd
  refine ⟨P.filledJuliaSet_nonempty hP2, P.isCompact_filledJuliaSet hP2,
    ⟨P.isClosed_filledJuliaSet hP2, fun z₀ hz₀ ↦ accPt_iff_nhds.mpr fun T hT ↦ ?_⟩,
    fun S hSK hSconn z₁ hz₁ z₂ hz₂ ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨ε, hε, hball_T⟩ := Metric.mem_nhds_iff.mp hT
    obtain ⟨k, hk_sub⟩ := hshrink z₀ hz₀ ε hε; let m : ℕ := N + k + 1
    have hVm_sub : connectedComponentIn (U m) z₀ ⊆ ball z₀ ε := (connectedComponentIn_mono z₀
      (antitone_of_closure_succ_subset hU_nest (Nat.le_succ _))).trans hk_sub
    obtain ⟨y, hyK⟩ := P.filledJuliaSet_nonempty hP2
    have hyb : (y - b) / a ≠ 0 := div_ne_zero (sub_ne_zero.mpr fun h ↦ h0 <| by
      rw [← P.preimage_filledJuliaSet, mem_preimage]
      simpa [P, unicriticalMap_zero (by omega : d ≠ 0), h] using hyK) ha
    let u₁ : ℂ := exp (log ((y - b) / a) / d); let ζ : ℂ := exp (2 * Real.pi * I / d)
    have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (by omega)
    have hu_ne : u₁ ≠ ζ * u₁ := fun heq ↦ by
      have hζ1 : ζ = 1 := mul_right_cancel₀ (exp_ne_zero _) (by rw [one_mul]; exact heq.symm)
      have := Nat.le_of_dvd Nat.one_pos (hζ.dvd_of_pow_eq_one 1 (by simpa using hζ1)); omega
    have huK : ∀ c : ℂ, c ^ d = 1 → c * u₁ ∈ P.filledJuliaSet := fun c hc ↦ by
      have hu₁_pow : u₁ ^ d = (y - b) / a := by
        dsimp only [u₁]
        rw [← exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), exp_log hyb]
      rw [← P.preimage_filledJuliaSet, mem_preimage, eval_unicriticalPoly, unicriticalMap_def,
        mul_pow, hc, one_mul, hu₁_pow, mul_div_cancel₀ _ ha, sub_add_cancel]; exact hyK
    have hu₁_K : u₁ ∈ P.filledJuliaSet := by simpa using huK 1 (one_pow d)
    have hUm_eq : U m = (P.polyIterate m).eval ⁻¹' ball (0 : ℂ) P.escapeRadius := by
      simp only [U, funext (P.eval_polyIterate m)]
    have him_surj : (P.polyIterate m).eval '' connectedComponentIn (U m) z₀ =
        ball (0 : ℂ) P.escapeRadius :=
      hUm_eq ▸ Polynomial.image_connectedComponentIn_preimage_eval
        (by rw [P.natDegree_polyIterate m]; exact pow_pos (by omega) m) isOpen_ball
        ((convex_ball (0 : ℂ) P.escapeRadius).isConnected (nonempty_ball.mpr P.escapeRadius_pos))
        isBounded_ball (hUm_eq ▸ (mem_iInter.mp (hU_inter.symm ▸ hz₀)) m)
    obtain ⟨x₁, hx₁V, hx₁_eq⟩ := him_surj.symm ▸
      ((mem_iInter.mp (hU_inter.symm ▸ hu₁_K)) 0 : u₁ ∈ ball (0 : ℂ) P.escapeRadius)
    obtain ⟨x₂, hx₂V, hx₂_eq⟩ := him_surj.symm ▸
      ((mem_iInter.mp (hU_inter.symm ▸ huK ζ hζ.pow_eq_one)) 0 :
        ζ * u₁ ∈ ball (0 : ℂ) P.escapeRadius)
    simp only [Function.iterate_zero, id_eq] at hx₁_eq hx₂_eq
    have hK_iter : (P.polyIterate m).eval ⁻¹' P.filledJuliaSet = P.filledJuliaSet := by
      rw [← P.filledJuliaSet_polyIterate (m := m) (by omega), Polynomial.preimage_filledJuliaSet]
    by_cases hx₁_ne : x₁ = z₀
    · exact ⟨x₂, ⟨hball_T (hVm_sub hx₂V), hK_iter ▸ (show (P.polyIterate m).eval x₂ ∈ _ from
        hx₂_eq ▸ huK ζ hζ.pow_eq_one)⟩, fun h ↦
        hu_ne (hx₁_eq.symm.trans (by rw [hx₁_ne, ← h]; exact hx₂_eq))⟩
    · exact ⟨x₁, ⟨hball_T (hVm_sub hx₁V), hK_iter ▸ (show (P.polyIterate m).eval x₁ ∈ _ from
        hx₁_eq ▸ hu₁_K)⟩, hx₁_ne⟩
  · obtain ⟨k, hk⟩ := hshrink z₁ (hSK hz₁) (dist z₂ z₁) (dist_pos.mpr (Ne.symm hne))
    exact lt_irrefl (dist z₂ z₁) <| mem_ball.mp <| hk <| hSconn.subset_connectedComponentIn hz₁
      (fun w hw ↦ (mem_iInter.mp (hU_inter.symm ▸ hSK hw)) (N + k)) hz₂

/-- **Brouwer homeomorphism corollary**: when $0 \notin K(P)$ for $P(z) = a z^d + b$ ($d \ge 2$,
$a \ne 0$), $K(P)$ is homeomorphic to the Cantor space `ℕ → Bool`. -/
theorem nonempty_homeomorph_cantorSpace_filledJuliaSet_unicriticalPoly_of_zero_notMem
    {d : ℕ} (hd : 2 ≤ d) {a b : ℂ} (ha : a ≠ 0)
    (h0 : (0 : ℂ) ∉ (unicriticalPoly d a b).filledJuliaSet) :
    Nonempty ((unicriticalPoly d a b).filledJuliaSet ≃ₜ (ℕ → Bool)) :=
  Descriptive.IsCantorSet.nonempty_homeomorph_cantorSpace
    (isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem hd ha h0)

private lemma not_isConnected_of_isCantorSet {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : Descriptive.IsCantorSet C) : ¬ IsConnected C := fun hconn ↦ by
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨y, ⟨_, hyC⟩, hyx⟩ := accPt_iff_nhds.mp (hC.perfect.preperfect x hx) univ Filter.univ_mem
  exact hyx (hC.isTotallyDisconnected C Subset.rfl hconn.isPreconnected hyC hx)

/-- **Full unicritical connectedness equivalence**: $K(P)$ is connected iff $0 \in K(P)$. -/
theorem isConnected_filledJuliaSet_unicriticalPoly_iff {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) :
    IsConnected (unicriticalPoly d a b).filledJuliaSet ↔
      (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet :=
  ⟨fun hc ↦ by_contra fun h0 ↦ not_isConnected_of_isCantorSet
      (isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem hd ha h0) hc,
    isConnected_filledJuliaSet_unicriticalPoly_of_zero_mem hd ha⟩

/-- **Full unicritical Cantor equivalence**: $K(P)$ is a Cantor set iff $0 \notin K(P)$. -/
theorem isCantorSet_filledJuliaSet_unicriticalPoly_iff {d : ℕ} (hd : 2 ≤ d) {a b : ℂ}
    (ha : a ≠ 0) :
    Descriptive.IsCantorSet (unicriticalPoly d a b).filledJuliaSet ↔
      (0 : ℂ) ∉ (unicriticalPoly d a b).filledJuliaSet :=
  ⟨fun hc h0 ↦ not_isConnected_of_isCantorSet hc
      (isConnected_filledJuliaSet_unicriticalPoly_of_zero_mem hd ha h0),
    isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem hd ha⟩

/-- Positive `[Nontrivial]` witness: $P(z) = z^2$ has connected filled Julia set, not Cantor. -/
theorem isConnected_filledJuliaSet_unicriticalPoly_sq_zero :
    IsConnected (unicriticalPoly 2 1 0).filledJuliaSet ∧
      ¬ Descriptive.IsCantorSet (unicriticalPoly 2 1 0).filledJuliaSet := by
  have h0 : (0 : ℂ) ∈ (unicriticalPoly 2 1 0).filledJuliaSet :=
    Polynomial.mem_filledJuliaSet_iff.mpr <| (isBounded_singleton (x := (0 : ℂ))).subset <| by
      rintro _ ⟨n, rfl⟩
      exact mem_singleton_iff.mpr (Function.iterate_fixed (by simp [unicriticalMap_def]) n)
  exact ⟨isConnected_filledJuliaSet_unicriticalPoly_of_zero_mem (by norm_num) one_ne_zero h0,
    fun hc ↦ (isCantorSet_filledJuliaSet_unicriticalPoly_iff (by norm_num) one_ne_zero).mp hc h0⟩

/-- Negative `[Nontrivial]` witness: $P(z) = z^2 - 3$ has $0 \notin K(P)$, so $K(P)$ is a Cantor
set (homeomorphic to `ℕ → Bool`) and disconnected. -/
theorem isCantorSet_filledJuliaSet_unicriticalPoly_sq_sub_three :
    Descriptive.IsCantorSet (unicriticalPoly 2 1 (-3)).filledJuliaSet ∧
      Nonempty ((unicriticalPoly 2 1 (-3)).filledJuliaSet ≃ₜ (ℕ → Bool)) ∧
      ¬ IsConnected (unicriticalPoly 2 1 (-3)).filledJuliaSet := by
  set P := unicriticalPoly 2 1 (-3)
  have h0_not : (0 : ℂ) ∉ P.filledJuliaSet := fun h0 ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Polynomial.mem_filledJuliaSet_iff.mp h0)
    have hgrow : ∀ n : ℕ, 3 * (2 : ℝ) ^ n ≤ ‖P.eval^[n + 1] 0‖ := fun n ↦ by
      induction n with
      | zero => simp [P, unicriticalMap_def]
      | succ k ih =>
        rw [Function.iterate_succ_apply', pow_succ, eval_unicriticalPoly, unicriticalMap_def,
          one_mul, show _ ^ 2 + (-3 : ℂ) = _ ^ 2 - 3 from by ring]
        have htri := norm_sub_norm_le ((P.eval^[k + 1] 0) ^ 2) (3 : ℂ)
        rw [norm_pow, show ‖(3 : ℂ)‖ = 3 from by norm_num] at htri
        nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 3)) (C + 1)).exists
    linarith [hC (P.eval^[n + 1] 0) ⟨n + 1, rfl⟩, hgrow n]
  have hc :=
    isCantorSet_filledJuliaSet_unicriticalPoly_of_zero_notMem (by norm_num) one_ne_zero h0_not
  exact ⟨hc, hc.nonempty_homeomorph_cantorSpace, not_isConnected_of_isCantorSet hc⟩

end Complex
