module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Percolation.Sharpness

import PaperLib.Combinatorics.GraphMinor.PlanarAccessReduce
import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Combinatorics.VertexSpan.Basic
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.DisjointOccurrence
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PivotalRusso
import PaperLib.Probability.Percolation.SubcriticalDecay
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Duminil-Copin–Tassion Sharpness and Subcritical Exponential Decay on Quasi-Transitive Graphs

This module extends the Duminil-Copin–Tassion (2016) sharpness inequalities from $\mathbb{Z}^d$ to
arbitrary locally finite, connected, quasi-transitive simple graphs `G : SimpleGraph V` (the
Antunović–Veselić 2008 / Duminil-Copin–Tassion 2016 sharpness theorem):

1. **Box product quasi-transitivity** (`SimpleGraph.IsQuasiTransitive.boxProd`): the Cartesian box
   product `G □ H` of two quasi-transitive simple graphs is quasi-transitive.
2. **Graph-general oriented boundary and DCT functional** (`SimpleGraph.orientedBoundary`,
   `SimpleGraph.graphDctPhi`): oriented boundary $\Delta S$ and $\varphi_{G, p}(v, S)$ for any
   locally finite simple graph `G`, with nonnegativity, parameter monotonicity, singleton
   evaluation $\varphi_{G, p}(v, \{v\}) = \deg_G(v)\,p$, and graph isomorphism invariance.
3. **Uniform iterative 3-fold BK decay bound**
   (`SimpleGraph.bondMeasure_real_reachOutside_le_pow_of_forall_graphDctPhi_le`): uniform
   $\alpha^k$ tail bound at distance $\ge kL$ when $\varphi_{G, p}(v, S) \le \alpha$ holds
   inside the $L$-ball around every vertex $v$.
4. **General supercritical mean-field lower bound**
   (`SimpleGraph.sub_div_one_sub_le_bondTheta_of_forall_one_le_graphDctPhi`):
   $(p - p_0)/(1 - p_0) \le \theta_G^{\mathrm{bond}}(p, v_0)$ for $p_0 \le p$ ($p_0 < 1$) when
   $\varphi_{G, p_0}(v_0, S) \ge 1$ for every finite $S \ni v_0$.
5. **Subcritical exponential decay on quasi-transitive graphs**
   (`SimpleGraph.exists_subcritical_exp_decay_of_isQuasiTransitive`,
   `SimpleGraph.exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive`): uniform
   exponential decay for one-arm and two-point bond connectivities below $p_c^{\mathrm{bond}}$,
   with `[Nontrivial]` witnesses on `SimpleGraph.hasse ℤ`.

## Main declarations

- `SimpleGraph.IsQuasiTransitive.boxProd`
- `SimpleGraph.orientedBoundary`, `SimpleGraph.orientedBoundary_def`,
  `SimpleGraph.mem_orientedBoundary`, `SimpleGraph.graphDctPhi`, `SimpleGraph.graphDctPhi_def`,
  `SimpleGraph.graphDctPhi_nonneg`, `SimpleGraph.graphDctPhi_mono`,
  `SimpleGraph.graphDctPhi_singleton`, `SimpleGraph.Iso.graphDctPhi_eq`
- `SimpleGraph.bondMeasure_real_reachOutside_le_pow_of_forall_graphDctPhi_le`
- `SimpleGraph.sub_div_one_sub_le_bondTheta_of_forall_one_le_graphDctPhi`
- `SimpleGraph.exists_subcritical_exp_decay_of_isQuasiTransitive`,
  `SimpleGraph.exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive`,
  `SimpleGraph.exists_nontrivial_graphDctPhi_witness`,
  `SimpleGraph.exists_nontrivial_subcritical_exp_decay_witness`

## References

* A. Nascimento, R. Sanchis, D. Ungaretti, *Percolation with random one-dimensional
  reinforcements*, arXiv:2406.08614 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Box Product Quasi-Transitivity -/

section BoxProdQuasiTransitive

/-- The Cartesian box product `G □ H` of two quasi-transitive simple graphs is quasi-transitive. -/
theorem IsQuasiTransitive.boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsQuasiTransitive) (hH : H.IsQuasiTransitive) : (G □ H).IsQuasiTransitive := by
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hG
  have _ : Finite (MulAction.orbitRel.Quotient (H ≃g H) W) := hH
  rw [isQuasiTransitive_iff]
  let q : MulAction.orbitRel.Quotient (G ≃g G) V × MulAction.orbitRel.Quotient (H ≃g H) W →
      MulAction.orbitRel.Quotient ((G □ H) ≃g (G □ H)) (V × W) := fun p ↦
    Quotient.liftOn₂ p.1 p.2 (fun v w ↦ Quotient.mk _ (v, w)) fun _ _ _ _ hv hw ↦ by
      obtain ⟨e₁, he₁⟩ := hv; obtain ⟨e₂, he₂⟩ := hw
      exact Quotient.sound ⟨e₁.boxProdCongr e₂, Prod.ext he₁ he₂⟩
  exact Finite.of_surjective q
    (Quotient.ind fun vw ↦ ⟨(Quotient.mk _ vw.1, Quotient.mk _ vw.2), rfl⟩)

end BoxProdQuasiTransitive

/-! ### 2. Oriented Edge Boundary and General DCT Functional -/

section OrientedBoundaryAndDctPhi

private lemma bondInduceConnEvent_eq_preimage_induce {V : Type*} (G : SimpleGraph V) {S : Set V}
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.bondInduceConnEvent S u v =
      (fun ω : G.edgeSet → Bool ↦ fun e : (G.induce S).edgeSet ↦
        ω ((Embedding.induce S).mapEdgeSet e)) ⁻¹'
          (G.induce S).bondConnEvent ⟨u, hu⟩ ⟨v, hv⟩ := by
  ext ω; simp only [mem_bondInduceConnEvent, Set.mem_preimage, mem_bondConnEvent]
  constructor
  · rintro ⟨w, hwS⟩
    refine ⟨(w.induce S hwS).transfer ((G.induce S).bondOpenGraph _) fun e he ↦ ?_⟩
    refine Sym2.ind (fun a b hab ↦ ?_) e ((w.induce S hwS).edges_subset_edgeSet he)
    simp only [mem_edgeSet, induce_adj, bondOpenGraph_adj] at hab ⊢; exact ⟨hab.1, hab.2⟩
  · rintro ⟨w⟩; refine ⟨w.map ⟨Subtype.val, fun {a b} hab ↦ hab⟩, fun x hx ↦ ?_⟩
    rw [Walk.support_map] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.property

private lemma bondInduceConnEvent_eq_empty_of_notMem {V : Type*} (G : SimpleGraph V) {S : Set V}
    {u v : V} (h : u ∉ S ∨ v ∉ S) : G.bondInduceConnEvent S u v = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨w, hwS⟩ ↦
    h.elim (fun hu ↦ hu (hwS u w.start_mem_support)) (fun hv ↦ hv (hwS v w.end_mem_support))

private lemma measurableSet_bondInduceConnEvent_of_countable {V : Type*} (G : SimpleGraph V)
    {S : Set V} (hS : S.Countable) (u v : V) : MeasurableSet (G.bondInduceConnEvent S u v) := by
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · have _ : Countable S := hS.to_subtype
      rw [bondInduceConnEvent_eq_preimage_induce G hu hv]
      exact ((G.induce S).measurableSet_bondConnEvent ⟨u, hu⟩ ⟨v, hv⟩).preimage
        (Measurable.of_eval fun e ↦ measurable_pi_apply ((Embedding.induce S).mapEdgeSet e))
    · rw [bondInduceConnEvent_eq_empty_of_notMem G (Or.inr hv)]; exact .empty
  · rw [bondInduceConnEvent_eq_empty_of_notMem G (Or.inl hu)]; exact .empty

private lemma bondMeasure_real_bondInduceConnEvent_eq_induce {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) {S : Set V} (hS : S.Countable) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.bondMeasure p).real (G.bondInduceConnEvent S u v) =
      (G.induce S).bondTwoPoint p ⟨u, hu⟩ ⟨v, hv⟩ := by
  have _ : Countable S := hS.to_subtype
  let g : (G.induce S).edgeSet ↪ G.edgeSet := (Embedding.induce S).mapEdgeSet
  have hm : Measurable (fun ω : G.edgeSet → Bool ↦ fun e ↦ ω (g e)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply (g e)
  rw [bondTwoPoint_def]; nth_rw 2 [bondMeasure_def]
  rw [← map_precomp_bernoulliHomMeasure g.injective p,
    map_measureReal_apply hm ((G.induce S).measurableSet_bondConnEvent ⟨u, hu⟩ ⟨v, hv⟩),
    ← bondInduceConnEvent_eq_preimage_induce G hu hv, ← bondMeasure_def]

/-- Oriented edge boundary $\Delta S$ of a finite vertex set $S \subseteq V$ in a locally finite
simple graph `G`: all ordered adjacent pairs `(x, y)` with `x ∈ S` and `y ∉ S`. -/
noncomputable def orientedBoundary {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (S : Finset V) : Finset (V × V) :=
  @Finset.filter (V × V) (fun e ↦ e.2 ∉ S) (Classical.decPred _)
    (@Finset.biUnion V (V × V) (Classical.decEq _) S fun x ↦
      (G.neighborFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩)

/-- Definitional expansion of `SimpleGraph.orientedBoundary`. -/
theorem orientedBoundary_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    G.orientedBoundary S =
      @Finset.filter (V × V) (fun e ↦ e.2 ∉ S) (Classical.decPred _)
        (@Finset.biUnion V (V × V) (Classical.decEq _) S fun x ↦
          (G.neighborFinset x).map ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := rfl

/-- Membership characterization of `SimpleGraph.orientedBoundary`:
`(x, y) ∈ G.orientedBoundary S ↔ x ∈ S ∧ y ∉ S ∧ G.Adj x y`. -/
@[simp, grind =]
theorem mem_orientedBoundary {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {S : Finset V} {e : V × V} :
    e ∈ G.orientedBoundary S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2 := by
  classical rcases e with ⟨x, y⟩; rw [orientedBoundary_def]
  simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_map, mem_neighborFinset]
  exact ⟨fun ⟨⟨_, hx', _, hadj, heq⟩, hy⟩ ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hx', hy, hadj⟩,
    fun ⟨hx, hy, hadj⟩ ↦ ⟨⟨x, hx, y, hadj, rfl⟩, hy⟩⟩

/-- The graph-general Duminil-Copin–Tassion functional
$\varphi_{G, p}(v, S) = p \sum_{(x, y) \in \Delta S} \mathbb{P}_{G, p}^{\mathrm{bond}}
(v \xleftrightarrow{S} x)$. -/
noncomputable def graphDctPhi {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (p : unitInterval) (S : Finset V) : ℝ :=
  (p : ℝ) * ∑ e ∈ G.orientedBoundary S,
    (G.bondMeasure p).real (G.bondInduceConnEvent (S : Set V) v e.1)

/-- Definitional expansion of `SimpleGraph.graphDctPhi`. -/
theorem graphDctPhi_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (p : unitInterval) (S : Finset V) :
    G.graphDctPhi v p S =
      (p : ℝ) * ∑ e ∈ G.orientedBoundary S,
        (G.bondMeasure p).real (G.bondInduceConnEvent (S : Set V) v e.1) := rfl

/-- `SimpleGraph.graphDctPhi` is nonnegative for all `v`, `p`, and `S`. -/
theorem graphDctPhi_nonneg {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (p : unitInterval) (S : Finset V) : 0 ≤ G.graphDctPhi v p S :=
  mul_nonneg p.property.1 (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- `SimpleGraph.graphDctPhi` is monotone in the percolation parameter `p ∈ [0, 1]`. -/
theorem graphDctPhi_mono {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (S : Finset V) {p q : unitInterval} (hpq : p ≤ q) :
    G.graphDctPhi v p S ≤ G.graphDctPhi v q S := by
  rw [graphDctPhi_def, graphDctPhi_def]
  refine mul_le_mul hpq (Finset.sum_le_sum fun e _ ↦ ?_)
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) q.property.1
  by_cases hv : v ∈ (S : Set V)
  · by_cases he : e.1 ∈ (S : Set V)
    · rw [bondMeasure_real_bondInduceConnEvent_eq_induce G p S.finite_toSet.countable hv he,
        bondMeasure_real_bondInduceConnEvent_eq_induce G q S.finite_toSet.countable hv he]
      have _ : Countable (S : Set V) := S.finite_toSet.countable.to_subtype
      exact (G.induce (S : Set V)).bondTwoPoint_mono hpq ⟨v, hv⟩ ⟨e.1, he⟩
    · rw [bondInduceConnEvent_eq_empty_of_notMem G (Or.inr he)]; simp
  · rw [bondInduceConnEvent_eq_empty_of_notMem G (Or.inl hv)]; simp

/-- Singleton evaluation of `SimpleGraph.graphDctPhi`:
$\varphi_{G, p}(v, \{v\}) = \deg_G(v)\,p$. -/
@[simp]
theorem graphDctPhi_singleton {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (p : unitInterval) : G.graphDctPhi v p {v} = (G.degree v : ℝ) * (p : ℝ) := by
  rw [graphDctPhi_def]
  let emb : V ↪ V × V := ⟨fun y ↦ (v, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hbd : G.orientedBoundary {v} = (G.neighborFinset v).map emb := by
    ext ⟨x, y⟩
    simp only [mem_orientedBoundary, Finset.mem_singleton, Finset.mem_map, mem_neighborFinset]
    exact ⟨fun ⟨hx, _, hadj⟩ ↦ ⟨y, hx ▸ hadj, by rw [hx]; rfl⟩, fun ⟨y', hadj, heq⟩ ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨rfl, fun h0 ↦ G.loopless.irrefl v (h0 ▸ hadj), hadj⟩⟩
  rw [hbd, Finset.sum_map]
  have hterm : ∀ y : V,
      (G.bondMeasure p).real (G.bondInduceConnEvent (({v} : Finset V) : Set V) v (emb y).1) =
        1 := fun _ ↦ by
    change (G.bondMeasure p).real (G.bondInduceConnEvent (({v} : Finset V) : Set V) v v) = 1
    rw [Finset.coe_singleton, bondInduceConnEvent_self G (Set.mem_singleton v), probReal_univ]
  simp_rw [hterm]; simp [card_neighborFinset_eq_degree]; ring

/-- Graph isomorphisms preserve `SimpleGraph.graphDctPhi`. -/
theorem Iso.graphDctPhi_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (e : G ≃g H) (v : V) (p : unitInterval)
    (S : Finset V) :
    H.graphDctPhi (e v) p (S.map e.toEquiv.toEmbedding) = G.graphDctPhi v p S := by
  let embP : (V × V) ↪ (W × W) := ⟨fun a ↦ (e a.1, e a.2), fun _ _ h ↦
    Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)⟩
  have hbd : H.orientedBoundary (S.map e.toEquiv.toEmbedding) =
      (G.orientedBoundary S).map embP := by
    ext ⟨x', y'⟩
    simp only [mem_orientedBoundary, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨x, hx, hxe⟩, hy', hadj⟩
      have hxe' : e x = x' := hxe; subst hxe'
      refine ⟨(x, e.symm y'), ⟨hx, fun hmem ↦ hy' ⟨e.symm y', hmem, e.apply_symm_apply y'⟩, ?_⟩,
        Prod.ext rfl (e.apply_symm_apply y')⟩
      simpa using e.symm.map_rel_iff.mpr hadj
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hadj⟩, hxy⟩
      rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, hzeq⟩ ↦ hy (e.injective hzeq ▸ hz), e.map_rel_iff.mpr hadj⟩
  rw [graphDctPhi_def, graphDctPhi_def, hbd, Finset.sum_map]
  congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
  change (H.bondMeasure p).real
      (H.bondInduceConnEvent ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) (e v) (e a.1)) =
    (G.bondMeasure p).real (G.bondInduceConnEvent (S : Set V) v a.1)
  have ha1 : a.1 ∈ (S : Set V) := Finset.mem_coe.mpr (mem_orientedBoundary.mp ha).1
  by_cases hv : v ∈ (S : Set V)
  · have hev : e v ∈ ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by simpa using hv
    have hea : e a.1 ∈ ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by simpa using ha1
    let S' : Set W := (S.map e.toEquiv.toEmbedding : Finset W)
    have _ : Countable (S : Set V) := S.finite_toSet.countable.to_subtype
    have _ : Countable S' := (S.map e.toEquiv.toEmbedding).finite_toSet.countable.to_subtype
    rw [bondMeasure_real_bondInduceConnEvent_eq_induce H p
        (S.map e.toEquiv.toEmbedding).finite_toSet.countable hev hea,
      bondMeasure_real_bondInduceConnEvent_eq_induce G p S.finite_toSet.countable hv ha1]
    let eInd : G.induce (S : Set V) ≃g H.induce S' :=
      { toFun := fun z ↦ ⟨e z.val, by simp [S']⟩
        invFun := fun z ↦ ⟨e.symm z.val, by
          have hz' : ∃ y ∈ S, e y = z.val := by simpa [S'] using z.property
          obtain ⟨y, hy, hyz⟩ := hz'; rwa [← hyz, e.symm_apply_apply]⟩
        left_inv := fun z ↦ Subtype.ext (e.symm_apply_apply z.val)
        right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val)
        map_rel_iff' := e.map_rel_iff }
    exact eInd.bondTwoPoint_eq p ⟨v, hv⟩ ⟨a.1, ha1⟩
  · have hv' : e v ∉ ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by simpa using hv
    rw [bondInduceConnEvent_eq_empty_of_notMem H (Or.inl hv'),
      bondInduceConnEvent_eq_empty_of_notMem G (Or.inl hv)]; simp

end OrientedBoundaryAndDctPhi

/-! ### 3. Uniform Iterative 3-Fold BK Decay Bound -/

section SubcriticalDecayBound

private lemma exists_first_exit_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), u ∈ S → v ∉ S →
      ∃ (x : S) (y : (Sᶜ : Set V)) (hxy : G.Adj x.val y.val)
        (p₁ : G.Walk u x.val) (p₂ : G.Walk y.val v),
        (∀ z ∈ p₁.support, z ∈ S) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, hu, hv => False.elim (hv hu)
  | u, _, @Walk.cons _ _ _ w _ h q, hu, hv => by
    by_cases hw : w ∈ S
    · obtain ⟨x, y, hxy, q₁, p₂, hq₁S, rfl⟩ := exists_first_exit_walk q hw hv
      refine ⟨x, y, hxy, Walk.cons h q₁, p₂, fun z hz ↦ ?_, rfl⟩
      rcases List.mem_cons.mp (Walk.support_cons h q₁ ▸ hz) with rfl | hz'
      · exact hu
      · exact hq₁S z hz'
    · exact ⟨⟨u, hu⟩, ⟨w, hw⟩, h, Walk.nil, q, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu, rfl⟩

private lemma enat_add_one_le_of_lt {a : ℕ∞} {n : ℕ} (h : a < (n : ℕ∞)) : a + 1 ≤ (n : ℕ∞) := by
  lift a to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) h.le
  norm_cast at h ⊢

private lemma edist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V} {u v z : V}
    (w : G.Walk u v) (hz : z ∈ w.support) : G.edist u z ≤ (w.length : ℕ∞) := by
  classical
  exact (w.takeUntil z hz).edist_le.trans (Nat.cast_le.mpr (w.length_takeUntil_le_length hz))

private def graphBallEdgeSet {V : Type*} (G : SimpleGraph V) (v : V) (r : ℕ) : Set G.edgeSet :=
  {e | ∀ z ∈ e.val, z ∈ G.metricBall v r}

private lemma finite_graphBallEdgeSet {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) (r : ℕ) : (graphBallEdgeSet G v r).Finite := by
  let B : Set V := G.metricBall v r
  have himg : ((fun p : V × V ↦ s(p.1, p.2)) '' (B ×ˢ B)).Finite :=
    ((G.finite_metricBall v r).prod (G.finite_metricBall v r)).image _
  refine (himg.preimage Subtype.val_injective.injOn).subset fun ⟨e_val, _⟩ he ↦ ?_
  change e_val ∈ (fun p : V × V ↦ s(p.1, p.2)) '' (B ×ˢ B)
  have he' : ∀ z ∈ e_val, z ∈ B := he
  revert he'; refine Sym2.ind (fun x y hxy ↦ ?_) e_val
  exact ⟨(x, y), ⟨hxy x (Sym2.mem_mk_left x y), hxy y (Sym2.mem_mk_right x y)⟩, rfl⟩

private lemma walk_edges_subset_graphBallEdgeSet {V : Type*} {G : SimpleGraph V} {v y u : V}
    (w : G.Walk y u) {L R : ℕ} (hy : G.edist v y ≤ (L : ℕ∞)) (hw : w.length ≤ R)
    {e : G.edgeSet} (he : e.val ∈ w.edges) : e ∈ graphBallEdgeSet G v (R + L) := by
  intro z hz; rw [mem_metricBall_iff]
  have hyz : G.edist y z ≤ (R : ℕ∞) :=
    (edist_le_length_of_mem_support w (w.mem_support_of_mem_edges he hz)).trans
      (Nat.cast_le.mpr hw)
  calc G.edist v z ≤ G.edist v y + G.edist y z := G.edist_triangle
    _ ≤ (L : ℕ∞) + (R : ℕ∞) := add_le_add hy hyz
    _ = ((R + L : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private lemma map_domRestrict_bondMeasure_real {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (F : Set G.edgeSet) [Finite F] (A : Set (F → Bool)) :
    (bernoulliHomMeasure F p).real A = (G.bondMeasure p).real (F.domRestrict ⁻¹' A) := by
  have hres : Measurable (F.domRestrict : (G.edgeSet → Bool) → (F → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.val
  have hmap : (G.bondMeasure p).map F.domRestrict = bernoulliHomMeasure F p := by
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliHomMeasure_def,
      map_domRestrict_bernoulliProdMeasure]
  rw [← hmap, map_measureReal_apply hres (Set.Countable.measurableSet (Set.to_countable A))]

private lemma walk_transfer_bondOpenGraph {V : Type*} {G : SimpleGraph V}
    {ω₁ ω₂ : G.edgeSet → Bool} {u v : V} (w : (G.bondOpenGraph ω₁).Walk u v)
    (hagree : ∀ e ∈ w.edges, ∃ he : e ∈ G.edgeSet, ω₂ ⟨e, he⟩ = true) :
    ∃ w' : (G.bondOpenGraph ω₂).Walk u v, w'.length = w.length ∧ w'.support = w.support := by
  let wG : G.Walk u v := w.mapLe (G.bondOpenGraph_le ω₁)
  refine ⟨wG.transfer _ fun e he ↦ ?_, by simp [wG], by simp [wG]⟩
  rw [Walk.edges_mapLe_eq_edges] at he; rw [bondOpenGraph_edgeSet]; exact hagree e he

private noncomputable def liftEdgeConfig {V : Type*} {G : SimpleGraph V} (F : Set G.edgeSet)
    (η : F → Bool) (e : G.edgeSet) : Bool := by
  classical exact if he : e ∈ F then η ⟨e, he⟩ else false

private lemma liftEdgeConfig_of_mem {V : Type*} {G : SimpleGraph V} {F : Set G.edgeSet}
    (η : F → Bool) {e : G.edgeSet} (he : e ∈ F) :
    liftEdgeConfig F η e = η ⟨e, he⟩ := by classical simp [liftEdgeConfig, he]

private lemma liftEdgeConfig_mono {V : Type*} {G : SimpleGraph V} (F : Set G.edgeSet) :
    Monotone (liftEdgeConfig F) := fun _ _ hle e ↦ by
  classical by_cases he : e ∈ F
  · simp only [liftEdgeConfig, he, ↓reduceDIte]; exact hle ⟨e, he⟩
  · simp only [liftEdgeConfig, he, ↓reduceDIte, le_refl]

private lemma liftEdgeConfig_domRestrict_le {V : Type*} {G : SimpleGraph V} (F : Set G.edgeSet)
    (ω : G.edgeSet → Bool) : liftEdgeConfig F (F.domRestrict ω) ≤ ω := fun e ↦ by
  classical by_cases he : e ∈ F <;> simp [liftEdgeConfig, he]

private lemma measurable_liftEdgeConfig {V : Type*} {G : SimpleGraph V} (F : Set G.edgeSet) :
    Measurable (liftEdgeConfig F) := by
  refine Measurable.of_eval fun e ↦ ?_
  by_cases he : e ∈ F
  · exact (funext fun η ↦ liftEdgeConfig_of_mem η he :
      (fun η : F → Bool ↦ liftEdgeConfig F η e) = fun η ↦ η ⟨e, he⟩) ▸ measurable_pi_apply _
  · exact (funext fun _ ↦ by classical simp [liftEdgeConfig, he] :
      (fun η : F → Bool ↦ liftEdgeConfig F η e) = fun _ ↦ false) ▸ measurable_const

private def reachOutsideGraphEvent {V : Type*} (G : SimpleGraph V) (L k R : ℕ) (v : V) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ u : V, ((k * L : ℕ) : ℕ∞) ≤ G.edist v u ∧
    ∃ w : (G.bondOpenGraph ω).Walk v u, w.length ≤ R}

private lemma reachOutsideGraphEvent_succ_cover {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (L k R : ℕ) (v : V) (S : Finset V) (hvS : v ∈ S) (hSL : ∀ x ∈ S, G.edist v x < (L : ℕ∞)) :
    let F := graphBallEdgeSet G v (R + L)
    let A_F : V → Set (F → Bool) := fun x ↦
      {η | liftEdgeConfig F η ∈ G.bondInduceConnEvent (S : Set V) v x}
    let B_F : ∀ (x y : V), G.Adj x y → Set (F → Bool) := fun x y hxy ↦
      {η | liftEdgeConfig F η ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ = true}
    let C_F : V → Set (F → Bool) := fun y ↦
      {η | liftEdgeConfig F η ∈ reachOutsideGraphEvent G L k R y}
    {η : F → Bool | liftEdgeConfig F η ∈ reachOutsideGraphEvent G L (k + 1) R v} ⊆
      ⋃ e : G.orientedBoundary S,
        disjointOccur (disjointOccur (A_F e.val.1)
          (B_F e.val.1 e.val.2 (mem_orientedBoundary.mp e.property).2.2)) (C_F e.val.2) := by
  classical
  intro F A_F B_F C_F η ⟨u, hu_dist, w₀, hw₀_len⟩
  have hA_up : ∀ x, IsUpperSet (A_F x) := fun x _ _ hle hη ↦
    G.isUpperSet_bondInduceConnEvent (S : Set V) v x (liftEdgeConfig_mono F hle) hη
  have hB_up : ∀ x y hxy, IsUpperSet (B_F x y hxy) := fun _ _ _ _ _ hle hη ↦
    Bool.le_iff_imp.mp (liftEdgeConfig_mono F hle _) hη
  have hC_up : ∀ y, IsUpperSet (C_F y) := fun y _ _ hle ⟨u', hd, w', hl⟩ ↦
    ⟨u', hd, w'.mapLe (G.bondOpenGraph_mono (liftEdgeConfig_mono F hle)), by simpa using hl⟩
  let w : (G.bondOpenGraph (liftEdgeConfig F η)).Walk v u := w₀.bypass
  have hw_len : w.length ≤ R := (Walk.length_bypass_le_length w₀).trans hw₀_len
  have hL_pos : 0 < L := by
    have h0 := hSL v hvS; rw [edist_self] at h0
    cases L with | zero => simp at h0 | succ m => exact Nat.succ_pos m
  have hu_notS : u ∉ (S : Set V) := fun huS ↦
    not_lt_of_ge ((show (L : ℕ∞) ≤ ((k + 1) * L : ℕ∞) from by
      exact_mod_cast Nat.le_mul_of_pos_left L (Nat.succ_pos k)).trans hu_dist)
      (hSL u (Finset.mem_coe.mp huS))
  obtain ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hxy_open, p₁, p₂, hp₁S, hw_eq⟩ :=
    exists_first_exit_walk w (Finset.mem_coe.mpr hvS) hu_notS
  have hxy : G.Adj x y := hxy_open.1
  have hbd_mem : (x, y) ∈ G.orientedBoundary S :=
    mem_orientedBoundary.mpr ⟨Finset.mem_coe.mp hxS, by simpa using hyS, hxy⟩
  have hnodup : w.edges.Nodup := w₀.bypass_isPath.edges_nodup
  rw [hw_eq, Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnodup
  rcases hnodup with ⟨_, hcons_nd, hdisj₁⟩; rcases List.nodup_cons.mp hcons_nd with ⟨hnot₂, _⟩
  have h_edge_F : ∀ {a b : V} (q : (G.bondOpenGraph (liftEdgeConfig F η)).Walk a b),
      q.edges ⊆ w.edges → ∀ e ∈ q.edges,
        ∃ (heG : e ∈ G.edgeSet) (heF : ⟨e, heG⟩ ∈ F), η ⟨⟨e, heG⟩, heF⟩ = true := by
    intro a b q hqsub e he
    have hopen := w.edges_subset_edgeSet (hqsub he); rw [bondOpenGraph_edgeSet] at hopen
    by_cases heF : ⟨e, hopen.1⟩ ∈ F
    · exact ⟨hopen.1, heF, by simpa [liftEdgeConfig, heF] using hopen.2⟩
    · simp [liftEdgeConfig, heF] at hopen
  let e₀G : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
  have he₀_open := w.edges_subset_edgeSet (by
    rw [hw_eq, Walk.edges_append, Walk.edges_cons]
    exact List.mem_append_right _ List.mem_cons_self)
  rw [bondOpenGraph_edgeSet] at he₀_open
  have he₀F : e₀G ∈ F := by
    by_contra hnotF; have h2 := he₀_open.2; simp [liftEdgeConfig, e₀G, hnotF] at h2
  let e₀F : F := ⟨e₀G, he₀F⟩
  let K₁ : Set F := {e | e.val.val ∈ p₁.edges}; let K₂ : Set F := {e₀F}
  let K₃ : Set F := {e | e.val.val ∈ p₂.edges}
  have hp₁_sub : p₁.edges ⊆ w.edges := fun e he ↦ by
    rw [hw_eq, Walk.edges_append]; exact List.mem_append_left _ he
  have hp₂_sub : p₂.edges ⊆ w.edges := fun e he ↦ by
    rw [hw_eq, Walk.edges_append, Walk.edges_cons]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  have hK₁_η : K₁ ⊆ openCoords η := fun e he ↦ by
    obtain ⟨heG, heF, _⟩ := h_edge_F p₁ hp₁_sub e.val.val he
    rwa [mem_openCoords, show e = ⟨⟨e.val.val, heG⟩, heF⟩ from Subtype.ext (Subtype.ext rfl)]
  have hK₂_η : K₂ ⊆ openCoords η := fun e he ↦ by
    rw [Set.mem_singleton_iff.mp he, mem_openCoords]
    have h2 := he₀_open.2; simpa [liftEdgeConfig, e₀F, e₀G, he₀F] using h2
  have hK₃_η : K₃ ⊆ openCoords η := fun e he ↦ by
    obtain ⟨heG, heF, _⟩ := h_edge_F p₂ hp₂_sub e.val.val he
    rwa [mem_openCoords, show e = ⟨⟨e.val.val, heG⟩, heF⟩ from Subtype.ext (Subtype.ext rfl)]
  have hd₁₂ : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun e he₁ he₂ ↦
    hdisj₁ e.val.val he₁ s(x, y) List.mem_cons_self
      (congrArg (fun z : F ↦ z.val.val) (Set.mem_singleton_iff.mp he₂))
  have hd₁₃ : Disjoint K₁ K₃ := Set.disjoint_left.mpr fun e he₁ he₃ ↦
    hdisj₁ e.val.val he₁ e.val.val (List.mem_cons_of_mem _ he₃) rfl
  have hd₂₃ : Disjoint K₂ K₃ := Set.disjoint_left.mpr fun e he₂ he₃ ↦ by
    have heq : e.val.val = s(x, y) :=
        congrArg (fun z : F ↦ z.val.val) (Set.mem_singleton_iff.mp he₂)
    exact hnot₂ (heq ▸ he₃)
  have hmem₁ : indicatorConfig K₁ ∈ A_F x := by
    obtain ⟨p₁', _, hp₁'_supp⟩ :=
      walk_transfer_bondOpenGraph (ω₂ := liftEdgeConfig F (indicatorConfig K₁)) p₁ fun e he ↦ by
        obtain ⟨heG, heF, _⟩ := h_edge_F p₁ hp₁_sub e he
        exact ⟨heG, by rw [liftEdgeConfig_of_mem _ heF]; simp [K₁, he]⟩
    exact ⟨p₁', fun z hz ↦ hp₁S z (hp₁'_supp ▸ hz)⟩
  have hmem₂ : indicatorConfig K₂ ∈ B_F x y hxy := by
    change liftEdgeConfig F (indicatorConfig K₂) ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ = true
    simp [liftEdgeConfig, show e₀G ∈ F from he₀F, K₂, e₀F, e₀G]
  have hmem₃ : indicatorConfig K₃ ∈ C_F y := by
    have hy_edist : G.edist v y ≤ (L : ℕ∞) := by
      calc G.edist v y ≤ G.edist v x + G.edist x y := G.edist_triangle
        _ = G.edist v x + 1 := by rw [edist_eq_one_iff_adj.mpr hxy]
        _ ≤ (L : ℕ∞) := enat_add_one_le_of_lt (hSL x (Finset.mem_coe.mp hxS))
    have hdist_yu : ((k * L : ℕ) : ℕ∞) ≤ G.edist y u := by
      have hsum : (L : ℕ∞) + ((k * L : ℕ) : ℕ∞) ≤ (L : ℕ∞) + G.edist y u := by
        calc (L : ℕ∞) + ((k * L : ℕ) : ℕ∞) = (((k + 1) * L : ℕ) : ℕ∞) := by
              rw [Nat.add_mul, Nat.one_mul, add_comm, Nat.cast_add]
          _ ≤ G.edist v u := hu_dist
          _ ≤ G.edist v y + G.edist y u := G.edist_triangle
          _ ≤ (L : ℕ∞) + G.edist y u := add_le_add hy_edist le_rfl
      exact (WithTop.add_le_add_iff_left (ENat.natCast_ne_top L)).mp hsum
    have hp₂_len : p₂.length ≤ R := by
      have hlen_eq : w.length = p₁.length + (p₂.length + 1) := by
        rw [hw_eq, Walk.length_append, Walk.length_cons]
      omega
    obtain ⟨p₂', hp₂'_len, _⟩ :=
      walk_transfer_bondOpenGraph (ω₂ := liftEdgeConfig F (indicatorConfig K₃)) p₂ fun e he ↦ by
        obtain ⟨heG, heF, _⟩ := h_edge_F p₂ hp₂_sub e he
        exact ⟨heG, by rw [liftEdgeConfig_of_mem _ heF]; simp [K₃, he]⟩
    exact ⟨u, hdist_yu, p₂', hp₂'_len ▸ hp₂_len⟩
  refine Set.mem_iUnion.mpr ⟨⟨(x, y), hbd_mem⟩, ?_⟩
  exact (mem_disjointOccur_three_iff_of_isUpperSet (hA_up x) (hB_up x y hxy) (hC_up y)).mpr
    ⟨K₁, K₂, K₃, hK₁_η, hK₂_η, hK₃_η, hd₁₂, hd₁₃, hd₂₃, hmem₁, hmem₂, hmem₃⟩

private lemma bondMeasure_real_reachOutsideGraphEvent_succ_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (L k R : ℕ) (p : unitInterval) {α : ℝ}
    (ih : ∀ y : V, (G.bondMeasure p).real (reachOutsideGraphEvent G L k R y) ≤ α ^ k)
    (v : V) (S : Finset V) (hvS : v ∈ S) (hSL : ∀ x ∈ S, G.edist v x < (L : ℕ∞)) :
    (G.bondMeasure p).real (reachOutsideGraphEvent G L (k + 1) R v) ≤
      G.graphDctPhi v p S * α ^ k := by
  classical
  let F : Set G.edgeSet := graphBallEdgeSet G v (R + L)
  have _ : Finite F := finite_graphBallEdgeSet G v (R + L)
  let A_F : V → Set (F → Bool) := fun x ↦
    {η | liftEdgeConfig F η ∈ G.bondInduceConnEvent (S : Set V) v x}
  let B_F : ∀ (x y : V), G.Adj x y → Set (F → Bool) := fun x y hxy ↦
    {η | liftEdgeConfig F η ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ = true}
  let C_F : V → Set (F → Bool) := fun y ↦
    {η | liftEdgeConfig F η ∈ reachOutsideGraphEvent G L k R y}
  let E_F : Set (F → Bool) := {η | liftEdgeConfig F η ∈ reachOutsideGraphEvent G L (k + 1) R v}
  have hA_up : ∀ x, IsUpperSet (A_F x) := fun x _ _ hle hη ↦
    G.isUpperSet_bondInduceConnEvent (S : Set V) v x (liftEdgeConfig_mono F hle) hη
  have hB_up : ∀ x y hxy, IsUpperSet (B_F x y hxy) := fun _ _ _ _ _ hle hη ↦
    Bool.le_iff_imp.mp (liftEdgeConfig_mono F hle _) hη
  have hC_up : ∀ y, IsUpperSet (C_F y) := fun y _ _ hle ⟨u, hd, w, hl⟩ ↦
    ⟨u, hd, w.mapLe (G.bondOpenGraph_mono (liftEdgeConfig_mono F hle)), by simpa using hl⟩
  have hE_eq : reachOutsideGraphEvent G L (k + 1) R v = F.domRestrict ⁻¹' E_F := by
    ext ω; simp only [Set.mem_preimage, E_F, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hdist, w, hlen⟩ ↦ ?_, fun ⟨u, hdist, w, hlen⟩ ↦
      ⟨u, hdist, w.mapLe (G.bondOpenGraph_mono (liftEdgeConfig_domRestrict_le F ω)),
        by simpa using hlen⟩⟩
    obtain ⟨w', hl', _⟩ :=
      walk_transfer_bondOpenGraph (ω₂ := liftEdgeConfig F (F.domRestrict ω)) w fun e he ↦ by
        have heG : e ∈ G.edgeSet :=
          (w.mapLe (G.bondOpenGraph_le ω)).edges_subset_edgeSet (by simpa using he)
        have heF : ⟨e, heG⟩ ∈ F := walk_edges_subset_graphBallEdgeSet
          (w.mapLe (G.bondOpenGraph_le ω)) (by simp) (by simpa using hlen) (by simpa using he)
        have hopen := w.edges_subset_edgeSet he; rw [bondOpenGraph_edgeSet] at hopen
        exact ⟨heG, by rw [liftEdgeConfig_of_mem _ heF]; exact hopen.2⟩
    exact ⟨u, hdist, w', hl' ▸ hlen⟩
  have hprobA_le : ∀ x, (bernoulliHomMeasure F p).real (A_F x) ≤
      (G.bondMeasure p).real (G.bondInduceConnEvent (S : Set V) v x) := fun x ↦ by
    rw [map_domRestrict_bondMeasure_real]
    exact measureReal_mono (s₂ := G.bondInduceConnEvent (S : Set V) v x) fun ω hω ↦
      G.isUpperSet_bondInduceConnEvent (S : Set V) v x (liftEdgeConfig_domRestrict_le F ω) hω
  have hprobB_le : ∀ x y (hxy : G.Adj x y),
      (bernoulliHomMeasure F p).real (B_F x y hxy) ≤ (p : ℝ) := fun x y hxy ↦ by
    rw [map_domRestrict_bondMeasure_real]
    refine (measureReal_mono (s₂ := {ω : G.edgeSet → Bool |
      ω ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ = true}) fun ω hω ↦
      Bool.le_iff_imp.mp (liftEdgeConfig_domRestrict_le F ω _) hω).trans (le_of_eq ?_)
    rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
  have hprobC_le : ∀ y, (bernoulliHomMeasure F p).real (C_F y) ≤ α ^ k := fun y ↦ by
    rw [map_domRestrict_bondMeasure_real]
    exact (measureReal_mono (s₂ := reachOutsideGraphEvent G L k R y) fun ω hω ↦ by
      rcases hω with ⟨u, hdist, w, hlen⟩
      exact ⟨u, hdist, w.mapLe (G.bondOpenGraph_mono (liftEdgeConfig_domRestrict_le F ω)),
        by simpa using hlen⟩).trans (ih y)
  have hcov := reachOutsideGraphEvent_succ_cover G L k R v S hvS hSL
  rw [hE_eq, ← map_domRestrict_bondMeasure_real, graphDctPhi_def, mul_assoc, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_attach (G.orientedBoundary S)]
  refine (measureReal_mono hcov).trans ?_
  have hUnion := measureReal_biUnion_finset_le (μ := bernoulliHomMeasure F p)
    (Finset.univ : Finset (G.orientedBoundary S))
    fun e ↦ disjointOccur (disjointOccur (A_F e.val.1)
      (B_F e.val.1 e.val.2 (mem_orientedBoundary.mp e.property).2.2)) (C_F e.val.2)
  rw [show (⋃ e ∈ (Finset.univ : Finset (G.orientedBoundary S)), _) =
    ⋃ e : G.orientedBoundary S, disjointOccur (disjointOccur (A_F e.val.1)
      (B_F e.val.1 e.val.2 (mem_orientedBoundary.mp e.property).2.2)) (C_F e.val.2) by
    ext; simp] at hUnion
  refine hUnion.trans (Finset.sum_le_sum fun e _ ↦ ?_)
  have hxy := (mem_orientedBoundary.mp e.property).2.2
  have hbk := bernoulliHomMeasure_real_disjointOccur_three_le p
    (hA_up e.val.1) (hB_up e.val.1 e.val.2 hxy) (hC_up e.val.2)
  have hmul12 := mul_le_mul (hprobA_le e.val.1) (hprobB_le e.val.1 e.val.2 hxy)
    (measureReal_nonneg : 0 ≤ (bernoulliHomMeasure F p).real (B_F e.val.1 e.val.2 hxy))
    (measureReal_nonneg : 0 ≤ (G.bondMeasure p).real (G.bondInduceConnEvent (S : Set V) v e.val.1))
  have hmul123 := mul_le_mul hmul12 (hprobC_le e.val.2)
    (measureReal_nonneg : 0 ≤ (bernoulliHomMeasure F p).real (C_F e.val.2))
    (mul_nonneg measureReal_nonneg p.property.1)
  exact (hbk.trans hmul123).trans_eq (by ring)

private lemma bondMeasure_real_reachOutsideGraphEvent_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (p : unitInterval) (L : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hphi : ∀ v : V, ∃ S : Finset V, v ∈ S ∧ (∀ x ∈ S, G.edist v x < (L : ℕ∞)) ∧
      G.graphDctPhi v p S ≤ α) (k R : ℕ) (v : V) :
    (G.bondMeasure p).real (reachOutsideGraphEvent G L k R v) ≤ α ^ k := by
  induction k generalizing v with
  | zero =>
    have hz : reachOutsideGraphEvent G L 0 R v = Set.univ := by
      ext ω; simp only [reachOutsideGraphEvent, zero_mul, Nat.cast_zero, zero_le, true_and,
        Set.mem_univ, iff_true, Set.mem_ofPred_eq]
      exact ⟨v, Walk.nil, Nat.zero_le R⟩
    rw [hz, probReal_univ, pow_zero]
  | succ k ih =>
    obtain ⟨S, hvS, hSL, hSphi⟩ := hphi v
    calc (G.bondMeasure p).real (reachOutsideGraphEvent G L (k + 1) R v)
        ≤ G.graphDctPhi v p S * α ^ k :=
          bondMeasure_real_reachOutsideGraphEvent_succ_le G L k R p ih v S hvS hSL
      _ ≤ α * α ^ k := mul_le_mul_of_nonneg_right hSphi (pow_nonneg hα k)
      _ = α ^ (k + 1) := (pow_succ' α k).symm

/-- **Uniform Iterative 3-Fold BK Decay Bound** on arbitrary locally finite graphs: if every
vertex `v : V` admits a finite neighborhood `S` containing `v` strictly inside the `L`-ball around
`v` with `G.graphDctPhi v p S ≤ α`, then for every `v : V` and `k : ℕ`, the probability of
reaching distance at least `k * L` from `v` is at most `α ^ k`. -/
theorem bondMeasure_real_reachOutside_le_pow_of_forall_graphDctPhi_le {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (L : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hphi : ∀ v : V, ∃ S : Finset V, v ∈ S ∧ (∀ x ∈ S, G.edist v x < (L : ℕ∞)) ∧
      G.graphDctPhi v p S ≤ α)
    (v : V) (k : ℕ) :
    (G.bondMeasure p).real
        (G.bondReachSetEvent v {y : V | ((k * L : ℕ) : ℕ∞) ≤ G.edist v y}) ≤ α ^ k := by
  have hunion : G.bondReachSetEvent v {y : V | ((k * L : ℕ) : ℕ∞) ≤ G.edist v y} =
      ⋃ R : ℕ, reachOutsideGraphEvent G L k R v := by
    ext ω; simp only [mem_bondReachSetEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
      reachOutsideGraphEvent]
    exact ⟨fun ⟨u, hd, ⟨w⟩⟩ ↦ ⟨w.length, u, hd, w, le_rfl⟩, fun ⟨R, u, hd, w, _⟩ ↦ ⟨u, hd, ⟨w⟩⟩⟩
  have hmono : Monotone (fun R ↦ reachOutsideGraphEvent G L k R v) :=
    fun _ _ hR _ ⟨u, hd, w, hl⟩ ↦ ⟨u, hd, w, hl.trans hR⟩
  have htend : Filter.Tendsto
      (fun R : ℕ ↦ (G.bondMeasure p).real (reachOutsideGraphEvent G L k R v)) Filter.atTop
      (nhds ((G.bondMeasure p).real (⋃ R : ℕ, reachOutsideGraphEvent G L k R v))) := by
    simp only [measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (tendsto_measure_iUnion_atTop hmono)
  rw [hunion]
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun R ↦
    bondMeasure_real_reachOutsideGraphEvent_le G p L hα hphi k R v)

end SubcriticalDecayBound

/-! ### 4. Supercritical Mean-Field Lower Bound on Locally Finite Graphs -/

section SupercriticalMeanFieldBound

private def graphBallCrossEvent {V : Type*} (G : SimpleGraph V) (v₀ : V) (n : ℕ) :
    Set (G.edgeSet → Bool) :=
  {ω | ∃ u ∈ G.metricSphere v₀ n, ω ∈ G.bondInduceConnEvent (G.metricBall v₀ n) v₀ u}

private noncomputable def graphBallDisconnectedSet {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) (n : ℕ) (ω : G.edgeSet → Bool) : Finset V := by
  classical
  exact (G.finite_metricBall v₀ n).toFinset.filter fun x ↦
    ¬ ∃ u ∈ G.metricSphere v₀ n, ω ∈ G.bondInduceConnEvent (G.metricBall v₀ n) x u

private lemma mem_graphBallDisconnectedSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {v₀ : V} {n : ℕ} {ω : G.edgeSet → Bool} {x : V} :
    x ∈ graphBallDisconnectedSet G v₀ n ω ↔
      G.edist v₀ x ≤ (n : ℕ∞) ∧
      ¬ ∃ u ∈ G.metricSphere v₀ n, ω ∈ G.bondInduceConnEvent (G.metricBall v₀ n) x u := by
  classical simp [graphBallDisconnectedSet, mem_metricBall_iff]

private lemma graphBallDisconnectedSet_subset_ball {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) (n : ℕ) (ω : G.edgeSet → Bool) :
    graphBallDisconnectedSet G v₀ n ω ⊆ (G.finite_metricBall v₀ n).toFinset := by
  classical exact Finset.filter_subset _ _

private lemma edist_lt_of_mem_graphBallDisconnectedSet {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {v₀ : V} {n : ℕ} {ω : G.edgeSet → Bool} {x : V}
    (hx : x ∈ graphBallDisconnectedSet G v₀ n ω) : G.edist v₀ x < (n : ℕ∞) := by
  obtain ⟨hle, hnot⟩ := mem_graphBallDisconnectedSet.mp hx
  refine lt_of_le_of_ne hle fun heq ↦ hnot ⟨x, by simp [mem_metricSphere_iff, heq], Walk.nil,
    fun z hz ↦ by rw [List.mem_singleton.mp hz, mem_metricBall_iff]; exact hle⟩

private lemma measurableSet_graphBallCrossEvent {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v₀ : V) (n : ℕ) : MeasurableSet (graphBallCrossEvent G v₀ n) := by
  have heq : graphBallCrossEvent G v₀ n = ⋃ u : (G.finite_metricSphere v₀ n).toFinset,
      G.bondInduceConnEvent (G.metricBall v₀ n) v₀ u.val := by ext ω; simp [graphBallCrossEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦
    measurableSet_bondInduceConnEvent_of_countable G (G.finite_metricBall v₀ n).countable _ _

private lemma graphBallCrossEvent_of_walk_exit {V : Type*} {G : SimpleGraph V} {v₀ : V} {n : ℕ}
    {ω : G.edgeSet → Bool} {u : V} (w : (G.bondOpenGraph ω).Walk v₀ u) (hn : n ≠ 0)
    (hu : u ∉ G.metricBall v₀ (n - 1)) : ω ∈ graphBallCrossEvent G v₀ n := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, p₁, _, hp₁, _⟩ :=
    exists_first_exit_walk w (G.self_mem_metricBall v₀ (n - 1)) hu
  have hxn : G.edist v₀ x ≤ ((n - 1 : ℕ) : ℕ∞) := mem_metricBall_iff.mp hx
  have hyn : ((n - 1 : ℕ) : ℕ∞) < G.edist v₀ y :=
    lt_of_not_ge (by simpa [mem_metricBall_iff] using hy)
  have hle : G.edist v₀ y ≤ (n : ℕ∞) := by
    calc G.edist v₀ y ≤ G.edist v₀ x + G.edist x y := G.edist_triangle
      _ = G.edist v₀ x + 1 := by rw [edist_eq_one_iff_adj.mpr hxy.1]
      _ ≤ ((n - 1 : ℕ) : ℕ∞) + 1 := add_le_add hxn le_rfl
      _ = (n : ℕ∞) := by norm_cast; omega
  have hge : (n : ℕ∞) ≤ G.edist v₀ y := by
    have hne : G.edist v₀ y ≠ ⊤ := fun htop ↦
      ENat.natCast_ne_top n (top_unique (htop ▸ hle))
    rw [← ENat.natCast_toNat hne] at hyn ⊢
    rw [Nat.cast_lt] at hyn; rw [Nat.cast_le]; omega
  have hy_eq : G.edist v₀ y = (n : ℕ∞) := le_antisymm hle hge
  refine ⟨y, mem_metricSphere_iff.mpr hy_eq, p₁.append (Walk.cons hxy Walk.nil), fun z hz ↦ ?_⟩
  rw [mem_metricBall_iff]; rw [Walk.support_append] at hz
  rcases List.mem_append.mp hz with hz1 | hz2
  · exact (mem_metricBall_iff.mp (hp₁ z hz1)).trans (Nat.cast_le.mpr (Nat.sub_le n 1))
  · change z ∈ ([y] : List V) at hz2; rw [List.mem_singleton.mp hz2]; exact hy_eq.le

private lemma graphBallCrossEvent_anti {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    Antitone (graphBallCrossEvent G v₀) := by
  intro n m _ ω ⟨u, huS, w, _⟩
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨v₀, by simp, Walk.nil, fun z hz ↦ by
      rw [List.mem_singleton.mp hz]; exact G.self_mem_metricBall v₀ 0⟩
  · have hu_ed : G.edist v₀ u = (m : ℕ∞) := mem_metricSphere_iff.mp huS
    refine graphBallCrossEvent_of_walk_exit w hn0 fun hmem ↦ ?_
    rw [mem_metricBall_iff, hu_ed] at hmem; norm_cast at hmem; omega

private lemma iInter_graphBallCrossEvent_eq_bondInfClusterEvent {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) :
    (⋂ n : ℕ, graphBallCrossEvent G v₀ n) = G.bondInfClusterEvent v₀ := by
  classical
  ext ω; simp only [Set.mem_iInter, mem_bondInfClusterEvent]
  refine ⟨fun hAll hfin ↦ ?_, fun hinf n ↦ ?_⟩
  · let M : ℕ := hfin.toFinset.sup (G.dist v₀)
    obtain ⟨u, huS, w, _⟩ := hAll (M + 1)
    have hreach : G.Reachable v₀ u := (w.mapLe (G.bondOpenGraph_le ω)).reachable
    have hle : G.dist v₀ u ≤ M := Finset.le_sup (f := G.dist v₀) (hfin.mem_toFinset.mpr ⟨w⟩)
    have heq : (G.dist v₀ u : ℕ∞) = ((M + 1 : ℕ) : ℕ∞) :=
      hreach.coe_dist_eq_edist.trans (mem_metricSphere_iff.mp huS)
    norm_cast at heq; omega
  · by_cases hn0 : n = 0
    · subst hn0; exact ⟨v₀, by simp, Walk.nil, fun z hz ↦ by
        rw [List.mem_singleton.mp hz]; exact G.self_mem_metricBall v₀ 0⟩
    · obtain ⟨u, ⟨w⟩, huNot⟩ := Set.not_subset.mp fun hsub ↦
        hinf ((G.finite_metricBall v₀ (n - 1)).subset hsub)
      exact graphBallCrossEvent_of_walk_exit w hn0 huNot

private def internalEdges {V : Type*} (G : SimpleGraph V) (S : Finset V) : Set G.edgeSet :=
  {e | ∀ v ∈ e.val, v ∈ S}

private lemma walk_mem_induce_of_agree {V : Type*} {G : SimpleGraph V} {S : Set V}
    {U : Set G.edgeSet} (hSU : ∀ e : G.edgeSet, (∀ z ∈ e.val, z ∈ S) → e ∈ U)
    {ω₁ ω₂ : G.edgeSet → Bool} (hagree : ∀ e ∈ U, ω₁ e = ω₂ e)
    {u v : V} (w : (G.bondOpenGraph ω₁).Walk u v) (hwS : ∀ z ∈ w.support, z ∈ S) :
    ω₂ ∈ G.bondInduceConnEvent S u v := by
  let wG := w.mapLe (G.bondOpenGraph_le ω₁)
  refine ⟨wG.transfer (G.bondOpenGraph ω₂) fun e he ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Walk.edges_mapLe_eq_edges] at he
    have hopen := w.edges_subset_edgeSet he; rw [bondOpenGraph_edgeSet] at hopen ⊢
    exact ⟨hopen.1, (hagree ⟨e, hopen.1⟩ (hSU ⟨e, hopen.1⟩ fun z hz ↦
      hwS z (w.mem_support_of_mem_edges he hz))).symm.trans hopen.2⟩
  · rw [Walk.support_transfer, Walk.support_mapLe_eq_support] at hz; exact hwS z hz

private lemma measurableSet_comap_internalEdges_bondInduceConnEvent {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (u v : V) :
    MeasurableSet[MeasurableSpace.comap (internalEdges G S).domRestrict MeasurableSpace.pi]
      (G.bondInduceConnEvent (S : Set V) u v) := by
  have heq : G.bondInduceConnEvent (S : Set V) u v =
      (internalEdges G S).domRestrict ⁻¹'
        {η | liftEdgeConfig (internalEdges G S) η ∈ G.bondInduceConnEvent (S : Set V) u v} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hwS⟩ ↦ walk_mem_induce_of_agree (fun _ he ↦ he)
        (fun e he ↦ (liftEdgeConfig_of_mem ((internalEdges G S).domRestrict ω) he).symm) w hwS,
      fun ⟨w, hwS⟩ ↦ walk_mem_induce_of_agree (fun _ he ↦ he)
        (fun e he ↦ liftEdgeConfig_of_mem ((internalEdges G S).domRestrict ω) he) w hwS⟩
  rw [heq]
  exact ⟨_, (measurable_liftEdgeConfig (internalEdges G S))
    (measurableSet_bondInduceConnEvent_of_countable G S.finite_toSet.countable _ _), rfl⟩

private lemma graphBallDisconnectedSet_eq_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) (n : ℕ) (S : Finset V) (ω : G.edgeSet → Bool) :
    graphBallDisconnectedSet G v₀ n ω = S ↔
      (∀ x ∈ S, G.edist v₀ x < (n : ℕ∞)) ∧
      (∀ x ∈ (G.finite_metricBall v₀ n).toFinset \ S, ∃ u ∈ G.metricSphere v₀ n,
        ω ∈ G.bondInduceConnEvent
          (((G.finite_metricBall v₀ n).toFinset \ S : Finset V) : Set V) x u) ∧
      (∀ e ∈ G.orientedBoundary S, ∀ hxy : G.Adj e.1 e.2,
        ω ⟨s(e.1, e.2), G.mem_edgeSet.mpr hxy⟩ = false) := by
  constructor
  · rintro rfl
    refine ⟨fun x hx ↦ edist_lt_of_mem_graphBallDisconnectedSet hx, fun x hx ↦ ?_,
      fun e he hxy ↦ ?_⟩
    · rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxNot⟩
      have hxC : ∃ u ∈ G.metricSphere v₀ n,
          ω ∈ G.bondInduceConnEvent (G.metricBall v₀ n) x u := by
        by_contra hnot; exact hxNot (mem_graphBallDisconnectedSet.mpr
          ⟨mem_metricBall_iff.mp ((G.finite_metricBall v₀ n).mem_toFinset.mp hxB), hnot⟩)
      rcases hxC with ⟨u, huS, w, hwB⟩
      refine ⟨u, huS, w, fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_sdiff.mpr
        ⟨(G.finite_metricBall v₀ n).mem_toFinset.mpr (hwB z hz), fun hzD ↦ ?_⟩)⟩
      exact (mem_graphBallDisconnectedSet.mp hzD).2 ⟨u, huS, w.dropUntil z hz, fun a ha ↦
        hwB a (w.support_dropUntil_subset_support hz ha)⟩
    · rcases mem_orientedBoundary.mp he with ⟨he1, he2, _⟩
      cases hval : ω ⟨s(e.1, e.2), G.mem_edgeSet.mpr hxy⟩
      · rfl
      · exfalso
        have he2_le : G.edist v₀ e.2 ≤ (n : ℕ∞) := by
          calc G.edist v₀ e.2 ≤ G.edist v₀ e.1 + G.edist e.1 e.2 := G.edist_triangle
            _ = G.edist v₀ e.1 + 1 := by rw [edist_eq_one_iff_adj.mpr hxy]
            _ ≤ (n : ℕ∞) := enat_add_one_le_of_lt (edist_lt_of_mem_graphBallDisconnectedSet he1)
        have he2_conn : ∃ u ∈ G.metricSphere v₀ n,
            ω ∈ G.bondInduceConnEvent (G.metricBall v₀ n) e.2 u := by
          by_contra hnot; exact he2 (mem_graphBallDisconnectedSet.mpr ⟨he2_le, hnot⟩)
        rcases he2_conn with ⟨u, huS, w, hwB⟩
        refine (mem_graphBallDisconnectedSet.mp he1).2 ⟨u, huS, Walk.cons ⟨hxy, hval⟩ w,
          fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp (Walk.support_cons _ _ ▸ hz) with rfl | hz'
        · rw [mem_metricBall_iff]; exact (edist_lt_of_mem_graphBallDisconnectedSet he1).le
        · exact hwB z hz'
  · rintro ⟨hSlt, hOutside, hBdryClosed⟩; ext x; rw [mem_graphBallDisconnectedSet]
    constructor
    · rintro ⟨hxle, hnot⟩; by_contra hxNotS
      obtain ⟨u, huS, w, hw⟩ := hOutside x
        (Finset.mem_sdiff.mpr ⟨(G.finite_metricBall v₀ n).mem_toFinset.mpr hxle, hxNotS⟩)
      exact hnot ⟨u, huS, w, fun z hz ↦ (G.finite_metricBall v₀ n).mem_toFinset.mp
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hw z hz))).1⟩
    · intro hxS; refine ⟨(hSlt x hxS).le, fun ⟨u, huS, w, _⟩ ↦ ?_⟩
      have huNotS : u ∉ (S : Set V) := fun hu ↦
        not_lt_of_ge (mem_metricSphere_iff.mp huS).symm.le (hSlt u (Finset.mem_coe.mp hu))
      obtain ⟨⟨a, haS⟩, ⟨b, hbS⟩, hab_open, _, _, _, _⟩ :=
        exists_first_exit_walk w (Finset.mem_coe.mpr hxS) huNotS
      have hclosed := hBdryClosed (a, b) (mem_orientedBoundary.mpr
        ⟨Finset.mem_coe.mp haS, by simpa using hbS, hab_open.1⟩) hab_open.1
      have hopen := hab_open.2; simp [hclosed] at hopen

private lemma measurableSet_comap_compl_internalEdges_graphBallDisconnectedSet {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (v₀ : V) (n : ℕ) (S : Finset V) :
    MeasurableSet[MeasurableSpace.comap (internalEdges G S)ᶜ.domRestrict MeasurableSpace.pi]
      {ω : G.edgeSet → Bool | graphBallDisconnectedSet G v₀ n ω = S} := by
  classical
  let complE : Set G.edgeSet := (internalEdges G S)ᶜ
  let outFin : Finset V := (G.finite_metricBall v₀ n).toFinset \ S
  have hdisj_int : ∀ e ∈ internalEdges G outFin, e ∈ complE := by
    intro e he hint; rcases e with ⟨e_val, _⟩
    have h1 : ∀ v ∈ e_val, v ∈ outFin := he; have h2 : ∀ v ∈ e_val, v ∈ S := hint
    revert h1 h2; refine Sym2.ind (fun x y h1 h2 ↦ ?_) e_val
    exact (Finset.mem_sdiff.mp (h1 x (Sym2.mem_mk_left x y))).2 (h2 x (Sym2.mem_mk_left x y))
  have hbd_compl : ∀ (e : V × V) (_ : e ∈ G.orientedBoundary S) (hxy : G.Adj e.1 e.2),
      ⟨s(e.1, e.2), G.mem_edgeSet.mpr hxy⟩ ∈ complE := fun e he hxy hint ↦
    (mem_orientedBoundary.mp he).2.1 (hint e.2 (Sym2.mem_mk_right e.1 e.2))
  have hpre : {ω | graphBallDisconnectedSet G v₀ n ω = S} = complE.domRestrict ⁻¹'
      {η | graphBallDisconnectedSet G v₀ n (liftEdgeConfig complE η) = S} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, graphBallDisconnectedSet_eq_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · refine forall₂_congr fun x _ ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
        ⟨fun ⟨w, hw⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ hdisj_int e he)
            (fun e he ↦ (liftEdgeConfig_of_mem (complE.domRestrict ω) he).symm) w hw,
          fun ⟨w, hw⟩ ↦ walk_mem_induce_of_agree (fun e he ↦ hdisj_int e he)
            (fun e he ↦ liftEdgeConfig_of_mem (complE.domRestrict ω) he) w hw⟩
    · refine forall₂_congr fun e he ↦ forall_congr' fun hxy ↦ ?_
      rw [liftEdgeConfig_of_mem (complE.domRestrict ω) (hbd_compl e he hxy)]; rfl
  have hmeas_full : MeasurableSet {ω | graphBallDisconnectedSet G v₀ n ω = S} := by
    have heq : {ω | graphBallDisconnectedSet G v₀ n ω = S} =
        {ω | ∀ x ∈ S, G.edist v₀ x < (n : ℕ∞)} ∩
        (⋂ x : outFin, ⋃ u : (G.finite_metricSphere v₀ n).toFinset,
          G.bondInduceConnEvent (outFin : Set V) x.val u.val) ∩
        (⋂ e : G.orientedBoundary S, {ω : G.edgeSet → Bool |
          ω ⟨s(e.val.1, e.val.2), G.mem_edgeSet.mpr (mem_orientedBoundary.mp e.property).2.2⟩ =
              false}) := by
      ext ω; simp only [Set.mem_ofPred_eq, graphBallDisconnectedSet_eq_iff, Set.mem_inter_iff,
        Set.mem_iInter, Set.mem_iUnion, Subtype.forall, Subtype.exists, exists_prop]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun x hx ↦ let ⟨u, huS, hc⟩ := h2 x hx;
          ⟨u, (G.finite_metricSphere v₀ n).mem_toFinset.mpr huS, hc⟩⟩,
          fun e he ↦ h3 e he (mem_orientedBoundary.mp he).2.2⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun x hx ↦ let ⟨u, huS, hc⟩ := h2 x hx;
          ⟨u, (G.finite_metricSphere v₀ n).mem_toFinset.mp huS, hc⟩, fun e he _ ↦ h3 e he⟩⟩
    rw [heq]
    refine ((MeasurableSet.const _).inter (MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦
        measurableSet_bondInduceConnEvent_of_countable G outFin.finite_toSet.countable _ _)).inter
      (MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply _))
  rw [hpre]; exact ⟨_, (measurable_liftEdgeConfig complE) hmeas_full, rfl⟩

private lemma indepSet_graphBallDisconnectedSet_bondInduceConnEvent {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (v₀ : V) (n : ℕ) (p : unitInterval)
    (S : Finset V) (x : V) :
    IndepSet {ω | graphBallDisconnectedSet G v₀ n ω = S}
      (G.bondInduceConnEvent (S : Set V) v₀ x) (G.bondMeasure p) := by
  rw [bondMeasure_def, bernoulliHomMeasure_def]
  exact (indep_comap_domRestrict_bernoulliProdMeasure _
    (disjoint_compl_left : Disjoint (internalEdges G S)ᶜ (internalEdges G S)))
      |>.indepSet_of_measurableSet
        (measurableSet_comap_compl_internalEdges_graphBallDisconnectedSet G v₀ n S)
        (measurableSet_comap_internalEdges_bondInduceConnEvent G S v₀ x)

private lemma mem_pivotalSet_graphBallCrossEvent_and_false_iff {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] {v₀ : V} {n : ℕ} {ω : G.edgeSet → Bool} {e : G.edgeSet}
    (heB : e ∈ graphBallEdgeSet G v₀ n) :
    (ω ∈ pivotalSet (graphBallCrossEvent G v₀ n) e ∧ ω e = false) ↔
      v₀ ∈ graphBallDisconnectedSet G v₀ n ω ∧
      ∃ x y : V, (x, y) ∈ G.orientedBoundary (graphBallDisconnectedSet G v₀ n ω) ∧
        e.val = s(x, y) ∧
        ω ∈ G.bondInduceConnEvent (graphBallDisconnectedSet G v₀ n ω : Set V) v₀ x := by
  classical
  let S := graphBallDisconnectedSet G v₀ n ω
  have hS_eq : graphBallDisconnectedSet G v₀ n ω = S := rfl
  have hv₀_iff : v₀ ∈ S ↔ ω ∉ graphBallCrossEvent G v₀ n := by
    simp [S, mem_graphBallDisconnectedSet, graphBallCrossEvent]
  constructor
  · rintro ⟨⟨hopen, hclosed⟩, he_false⟩
    have hv₀S : v₀ ∈ S := hv₀_iff.mpr (by
      rwa [show setCoord ω e false = ω by rw [← he_false, setCoord_self]] at hclosed)
    refine ⟨hv₀S, ?_⟩
    rcases hopen with ⟨u, huS, w₀, _⟩
    have huNotS : u ∉ (S : Set V) := fun hu ↦ not_lt_of_ge
      (mem_metricSphere_iff.mp huS).symm.le
      (edist_lt_of_mem_graphBallDisconnectedSet (Finset.mem_coe.mp hu))
    obtain ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hxy_open, p₁, _, hp₁S, _⟩ :=
      exists_first_exit_walk w₀ (Finset.mem_coe.mpr hv₀S) huNotS
    have hxy : G.Adj x y := hxy_open.1
    have hbd : (x, y) ∈ G.orientedBoundary S :=
      mem_orientedBoundary.mpr ⟨Finset.mem_coe.mp hxS, by simpa using hyS, hxy⟩
    have hbd_closed := ((graphBallDisconnectedSet_eq_iff G v₀ n S ω).mp hS_eq).2.2 (x, y) hbd hxy
    have he_eq : e = ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ := by
      by_contra hne; have hval := hxy_open.2
      rw [setCoord_of_ne ω true (Ne.symm hne)] at hval; simp [hbd_closed] at hval
    refine ⟨x, y, hbd, congrArg Subtype.val he_eq, walk_mem_induce_of_agree
      (U := internalEdges G S) (fun _ he' ↦ he') (fun e' he' ↦ ?_) p₁ hp₁S⟩
    refine setCoord_of_ne ω true fun heq ↦ ?_
    rw [heq, he_eq] at he'; exact hyS (Finset.mem_coe.mpr (he' y (Sym2.mem_mk_right x y)))
  · rintro ⟨hv₀S, x, y, hbd, he_val, hconn⟩
    have hbd_mem := mem_orientedBoundary.mp hbd; have hxy : G.Adj x y := hbd_mem.2.2
    have he_eq : e = ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ := Subtype.ext he_val
    have he_false : ω e = false := by
      rw [he_eq]; exact ((graphBallDisconnectedSet_eq_iff G v₀ n S ω).mp hS_eq).2.2 (x, y) hbd hxy
    refine ⟨⟨?_, by rw [← he_false, setCoord_self]; exact hv₀_iff.mp hv₀S⟩, he_false⟩
    have hy_in_B : y ∈ (G.finite_metricBall v₀ n).toFinset :=
      (G.finite_metricBall v₀ n).mem_toFinset.mpr (heB y (he_val ▸ Sym2.mem_mk_right x y))
    obtain ⟨u, huS, w₂, hw₂⟩ := ((graphBallDisconnectedSet_eq_iff G v₀ n S ω).mp hS_eq).2.1 y
      (Finset.mem_sdiff.mpr ⟨hy_in_B, hbd_mem.2.1⟩)
    rcases hconn with ⟨w₁, hw₁S⟩
    let w₁' := w₁.mapLe (G.bondOpenGraph_mono (le_setCoord_true ω e))
    let w₂' := w₂.mapLe (G.bondOpenGraph_mono (le_setCoord_true ω e))
    refine ⟨u, huS, w₁'.append (Walk.cons ⟨hxy, by rw [← he_eq, setCoord_same]⟩ w₂'), fun z hz ↦ ?_⟩
    rw [Walk.support_append] at hz; rcases List.mem_append.mp hz with hz1 | hz2
    · rw [Walk.support_mapLe_eq_support] at hz1
      exact (G.finite_metricBall v₀ n).mem_toFinset.mp
        (graphBallDisconnectedSet_subset_ball G v₀ n ω (Finset.mem_coe.mp (hw₁S z hz1)))
    · change z ∈ w₂'.support at hz2; rw [Walk.support_mapLe_eq_support] at hz2
      exact (G.finite_metricBall v₀ n).mem_toFinset.mp
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp (hw₂ z hz2))).1

private lemma graphBallCrossEvent_eq_preimage_liftEdgeConfig {V : Type*} (G : SimpleGraph V)
    (v₀ : V) (n : ℕ) :
    graphBallCrossEvent G v₀ n = (graphBallEdgeSet G v₀ n).domRestrict ⁻¹'
      {η | liftEdgeConfig (graphBallEdgeSet G v₀ n) η ∈ graphBallCrossEvent G v₀ n} := by
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, graphBallCrossEvent]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦
    ⟨fun ⟨w, hwB⟩ ↦ walk_mem_induce_of_agree (U := graphBallEdgeSet G v₀ n) (fun _ he ↦ he)
        (fun e he ↦ (liftEdgeConfig_of_mem
          ((graphBallEdgeSet G v₀ n).domRestrict ω) he).symm) w hwB,
      fun ⟨w, hwB⟩ ↦ walk_mem_induce_of_agree (U := graphBallEdgeSet G v₀ n) (fun _ he ↦ he)
        (fun e he ↦ liftEdgeConfig_of_mem ((graphBallEdgeSet G v₀ n).domRestrict ω) he) w hwB⟩

private lemma graphBallDisconnectedSet_sum_pivotal_le {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (v₀ : V) (n : ℕ) (q : unitInterval)
    (hphi : ∀ S : Finset V, v₀ ∈ S → 1 ≤ G.graphDctPhi v₀ q S) :
    let F := graphBallEdgeSet G v₀ n
    let _ : Finite F := finite_graphBallEdgeSet G v₀ n
    let _ : Fintype F := Fintype.ofFinite F
    1 - (G.bondMeasure q).real (graphBallCrossEvent G v₀ n) ≤
      ∑ e : F, (G.bondMeasure q).real
        (pivotalSet (graphBallCrossEvent G v₀ n) e.val ∩ {ω | ω e.val = false}) := by
  classical
  intro F _ _
  let candidates : Finset (Finset V) :=
    (G.finite_metricBall v₀ n).toFinset.powerset.filter fun S ↦ v₀ ∈ S
  have hpart_compl : (graphBallCrossEvent G v₀ n)ᶜ =
      ⋃ S ∈ candidates, {ω | graphBallDisconnectedSet G v₀ n ω = S} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, candidates,
      Finset.mem_filter, Finset.mem_powerset]
    have hv₀_iff : v₀ ∈ graphBallDisconnectedSet G v₀ n ω ↔ ω ∉ graphBallCrossEvent G v₀ n := by
      simp [mem_graphBallDisconnectedSet, graphBallCrossEvent]
    exact ⟨fun hnot ↦ ⟨graphBallDisconnectedSet G v₀ n ω,
        ⟨graphBallDisconnectedSet_subset_ball G v₀ n ω, hv₀_iff.mpr hnot⟩, rfl⟩,
      fun ⟨_, ⟨_, hv₀S⟩, hEq⟩ ↦ hv₀_iff.mp (hEq.symm ▸ hv₀S)⟩
  have hdisj_S : Set.PairwiseDisjoint (candidates : Set (Finset V))
      (fun S ↦ {ω : G.edgeSet → Bool | graphBallDisconnectedSet G v₀ n ω = S}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_S : ∀ S : Finset V,
      MeasurableSet {ω : G.edgeSet → Bool | graphBallDisconnectedSet G v₀ n ω = S} := fun S ↦
    (Measurable.of_eval fun e : ((internalEdges G S)ᶜ : Set G.edgeSet) ↦
      measurable_pi_apply e.val).comap_le _
      (measurableSet_comap_compl_internalEdges_graphBallDisconnectedSet G v₀ n S)
  have h1_sub : 1 - (G.bondMeasure q).real (graphBallCrossEvent G v₀ n) =
      ∑ S ∈ candidates, (G.bondMeasure q).real {ω | graphBallDisconnectedSet G v₀ n ω = S} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_graphBallCrossEvent G v₀ n), hpart_compl,
      measureReal_biUnion_finset hdisj_S fun S _ ↦ hmeas_S S]
  have hterm_eq : ∀ e : F,
      (G.bondMeasure q).real (pivotalSet (graphBallCrossEvent G v₀ n) e.val ∩ {ω | ω e.val =
          false}) =
      ∑ S ∈ candidates, (G.bondMeasure q).real ({ω | graphBallDisconnectedSet G v₀ n ω = S} ∩
        {ω | ∃ x y : V, (x, y) ∈ G.orientedBoundary S ∧ e.val.val = s(x, y) ∧
          ω ∈ G.bondInduceConnEvent (S : Set V) v₀ x}) := fun e ↦ by
    have hsplit : pivotalSet (graphBallCrossEvent G v₀ n) e.val ∩ {ω | ω e.val = false} =
        ⋃ S ∈ candidates, ({ω | graphBallDisconnectedSet G v₀ n ω = S} ∩
          {ω | ∃ x y : V, (x, y) ∈ G.orientedBoundary S ∧ e.val.val = s(x, y) ∧
            ω ∈ G.bondInduceConnEvent (S : Set V) v₀ x}) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, candidates,
        Finset.mem_filter, Finset.mem_powerset]
      rw [mem_pivotalSet_graphBallCrossEvent_and_false_iff e.property]
      exact ⟨fun ⟨hv₀S, x, y, hbd, heq, hc⟩ ↦ ⟨graphBallDisconnectedSet G v₀ n ω,
          ⟨graphBallDisconnectedSet_subset_ball G v₀ n ω, hv₀S⟩, rfl, x, y, hbd, heq, hc⟩,
        fun ⟨_, ⟨_, hv₀S⟩, rfl, x, y, hbd, heq, hc⟩ ↦ ⟨hv₀S, x, y, hbd, heq, hc⟩⟩
    rw [hsplit]
    refine measureReal_biUnion_finset
      (fun _ h₁ _ h₂ hne ↦ (hdisj_S h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      fun S _ ↦ (hmeas_S S).inter ?_
    have hu : {ω : G.edgeSet → Bool | ∃ x y : V, (x, y) ∈ G.orientedBoundary S ∧
        e.val.val = s(x, y) ∧ ω ∈ G.bondInduceConnEvent (S : Set V) v₀ x} =
        ⋃ p : G.orientedBoundary S, ⋃ (_ : e.val.val = s(p.val.1, p.val.2)),
          G.bondInduceConnEvent (S : Set V) v₀ p.val.1 := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Prod.exists]
      exact ⟨fun ⟨x, y, hbd, heq, hc⟩ ↦ ⟨x, y, hbd, heq, hc⟩,
        fun ⟨x, y, hbd, heq, hc⟩ ↦ ⟨x, y, hbd, heq, hc⟩⟩
    rw [hu]; exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_bondInduceConnEvent_of_countable G S.finite_toSet.countable _ _
  simp_rw [hterm_eq]; rw [Finset.sum_comm, h1_sub]; refine Finset.sum_le_sum fun S hScand ↦ ?_
  have hv₀S : v₀ ∈ S := (Finset.mem_filter.mp hScand).2
  by_cases hS_lt : ∀ x ∈ S, G.edist v₀ x < (n : ℕ∞)
  · have hbd_in_F : ∀ (p : V × V) (hp : p ∈ G.orientedBoundary S),
        ⟨s(p.1, p.2), G.mem_edgeSet.mpr (mem_orientedBoundary.mp hp).2.2⟩ ∈ F := fun p hp ↦ by
      rcases mem_orientedBoundary.mp hp with ⟨hp1, _, hadj⟩
      intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl
      · rw [mem_metricBall_iff]; exact (hS_lt p.1 hp1).le
      · rw [mem_metricBall_iff]
        calc G.edist v₀ p.2 ≤ G.edist v₀ p.1 + G.edist p.1 p.2 := G.edist_triangle
          _ = G.edist v₀ p.1 + 1 := by rw [edist_eq_one_iff_adj.mpr hadj]
          _ ≤ (n : ℕ∞) := enat_add_one_le_of_lt (hS_lt p.1 hp1)
    let edgeOf : G.orientedBoundary S → F := fun p ↦
      ⟨⟨s(p.val.1, p.val.2), G.mem_edgeSet.mpr
          (mem_orientedBoundary.mp p.property).2.2⟩, hbd_in_F p.val p.property⟩
    have hedgeOf_inj : Function.Injective edgeOf := fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg (fun z : F ↦ z.val.val) heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim ((mem_orientedBoundary.mp h₁).2.1 (mem_orientedBoundary.mp h₂).1)
    let term : F → ℝ := fun e ↦ (G.bondMeasure q).real
      ({ω | graphBallDisconnectedSet G v₀ n ω = S} ∩ {ω | ∃ x y : V,
        (x, y) ∈ G.orientedBoundary S ∧ e.val.val = s(x, y) ∧
        ω ∈ G.bondInduceConnEvent (S : Set V) v₀ x})
    have hsum_bd : ∑ e : F, term e = ∑ p ∈ G.orientedBoundary S,
        (G.bondMeasure q).real {ω | graphBallDisconnectedSet G v₀ n ω = S} *
          (G.bondMeasure q).real (G.bondInduceConnEvent (S : Set V) v₀ p.1) := by
      have hsub_sum : ∑ p ∈ (Finset.univ : Finset (G.orientedBoundary S)),
          term (edgeOf p) = ∑ e : F, term e := by
        rw [← Finset.sum_image (f := term) (g := edgeOf) (fun _ _ _ _ h ↦ hedgeOf_inj h)]
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ heNot ↦ ?_
        have hempty_e : {ω : G.edgeSet → Bool | ∃ x y : V, (x, y) ∈ G.orientedBoundary S ∧
            e.val.val = s(x, y) ∧ ω ∈ G.bondInduceConnEvent (S : Set V) v₀ x} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ ⟨x, y, hbd, heq, _⟩ ↦ heNot <|
            Finset.mem_image.mpr
              ⟨⟨(x, y), hbd⟩, Finset.mem_univ _, Subtype.ext (Subtype.ext heq.symm)⟩
        simp only [term, hempty_e, Set.inter_empty, measureReal_empty]
      rw [← hsub_sum, ← Finset.sum_attach (G.orientedBoundary S),
        show (Finset.univ : Finset (G.orientedBoundary S)) =
          (G.orientedBoundary S).attach by ext x; simp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hset_eq : {ω : G.edgeSet → Bool | ∃ x y : V, (x, y) ∈ G.orientedBoundary S ∧
          (edgeOf p).val.val = s(x, y) ∧ ω ∈ G.bondInduceConnEvent (S : Set V) v₀ x} =
          G.bondInduceConnEvent (S : Set V) v₀ p.val.1 := by
        ext ω; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨x, y, hxy_bd, heq, hc⟩ ↦ ?_, fun hc ↦ ⟨p.val.1, p.val.2, p.property, rfl, hc⟩⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hc
        · exact False.elim ((mem_orientedBoundary.mp p.property).2.1
            (mem_orientedBoundary.mp hxy_bd).1)
      simp only [term, hset_eq]
      have hind := indepSet_graphBallDisconnectedSet_bondInduceConnEvent G v₀ n q S p.val.1
      rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    change _ ≤ ∑ e : F, term e; rw [hsum_bd, ← Finset.mul_sum]
    have hphi_S := hphi S hv₀S; rw [graphDctPhi_def] at hphi_S
    have hsum_ge : 1 ≤ ∑ p ∈ G.orientedBoundary S,
        (G.bondMeasure q).real (G.bondInduceConnEvent (S : Set V) v₀ p.1) := by
      have hq1 : (q : ℝ) ≤ 1 := q.property.2
      nlinarith [Finset.sum_nonneg (s := G.orientedBoundary S)
        (f := fun p ↦ (G.bondMeasure q).real (G.bondInduceConnEvent (S : Set V) v₀ p.1))
        (fun _ _ ↦ measureReal_nonneg)]
    have hnn : 0 ≤ (G.bondMeasure q).real {ω | graphBallDisconnectedSet G v₀ n ω = S} :=
      measureReal_nonneg
    nlinarith
  · have hempty : {ω : G.edgeSet → Bool | graphBallDisconnectedSet G v₀ n ω = S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hEq ↦ hS_lt fun x hx ↦
        edist_lt_of_mem_graphBallDisconnectedSet (hEq.symm ▸ hx)
    rw [hempty, measureReal_empty]; exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

private lemma one_sub_le_one_sub_mul_sum_pivotal_graph {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) (n : ℕ) (q : unitInterval)
    (hphi : ∀ S : Finset V, v₀ ∈ S → 1 ≤ G.graphDctPhi v₀ q S) :
    let F := graphBallEdgeSet G v₀ n; have _ : Finite F := finite_graphBallEdgeSet G v₀ n
    let _ : Fintype F := Fintype.ofFinite F
    let E_F : Set (F → Bool) := {η | liftEdgeConfig F η ∈ graphBallCrossEvent G v₀ n}
    1 - (bernoulliHomMeasure F q).real E_F ≤
      (1 - (q : ℝ)) * ∑ e : F, (bernoulliHomMeasure F q).real (pivotalSet E_F e) := by
  classical intro F _ _ E_F
  have hE_pre : graphBallCrossEvent G v₀ n = F.domRestrict ⁻¹' E_F :=
    graphBallCrossEvent_eq_preimage_liftEdgeConfig G v₀ n
  have hPiv_pre : ∀ e : F, pivotalSet (graphBallCrossEvent G v₀ n) e.val =
      F.domRestrict ⁻¹' (pivotalSet E_F e) := fun e ↦ by
    ext ω; simp only [Set.mem_preimage, mem_pivotalSet, hE_pre]
    have hcomm : ∀ b : Bool, F.domRestrict (setCoord ω e.val b) =
        setCoord (F.domRestrict ω) e b := by
      intro b; ext e'; by_cases hee : e' = e
      · subst hee; simp
      · simp [Set.domRestrict_apply, setCoord_of_ne _ _ hee,
          setCoord_of_ne _ _ (fun h ↦ hee (Subtype.ext h))]
    simp [hcomm]
  have hPiv_prob : ∀ e : F, (1 - (q : ℝ)) * (bernoulliHomMeasure F q).real (pivotalSet E_F e) =
      (G.bondMeasure q).real (pivotalSet (graphBallCrossEvent G v₀ n) e.val ∩ {ω | ω e.val =
          false}) :=
    fun e ↦ by
      have hpiv_eq : (bernoulliHomMeasure F q).real (pivotalSet E_F e) =
          (G.bondMeasure q).real (pivotalSet (graphBallCrossEvent G v₀ n) e.val) := by
        rw [map_domRestrict_bondMeasure_real, ← hPiv_pre e]
      have hm_compl : MeasurableSet[MeasurableSpace.comap ({e.val} : Set G.edgeSet).domRestrict
          MeasurableSpace.pi] {ω : G.edgeSet → Bool | ω e.val = false} :=
        ⟨(fun η : ({e.val} : Set G.edgeSet) → Bool ↦ η ⟨e.val, rfl⟩) ⁻¹' {false},
          (measurableSet_singleton false).preimage (measurable_pi_apply _), rfl⟩
      have hind : IndepSet (pivotalSet (graphBallCrossEvent G v₀ n) e.val) {ω | ω e.val = false}
          (G.bondMeasure q) := by
        rw [bondMeasure_def, bernoulliHomMeasure_def]
        exact (indep_comap_domRestrict_bernoulliProdMeasure (fun _ ↦ q)
          (disjoint_compl_left : Disjoint
              ({e.val}ᶜ : Set G.edgeSet) {e.val})).indepSet_of_measurableSet
          (measurableSet_comap_compl_pivotalSet (measurableSet_graphBallCrossEvent G v₀ n) e.val)
          hm_compl
      rw [hpiv_eq, measureReal_def (s := _ ∩ _), hind.measure_inter_eq_mul, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, bondMeasure_def, bernoulliHomMeasure_def,
        bernoulliProdMeasure_real_eval_false, mul_comm]
  rw [map_domRestrict_bondMeasure_real, ← hE_pre, Finset.mul_sum]; simp_rw [hPiv_prob]
  exact graphBallDisconnectedSet_sum_pivotal_le G v₀ n q hphi

private lemma sub_div_one_sub_le_graphBallCrossEvent {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (v₀ : V) {p₀ p : unitInterval} (hp : (p : ℝ) < 1) (hle : p₀ ≤ p)
    (hphi : ∀ S : Finset V, v₀ ∈ S → 1 ≤ G.graphDctPhi v₀ p₀ S) (n : ℕ) :
    ((p : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)) ≤
      (G.bondMeasure p).real (graphBallCrossEvent G v₀ n) := by
  classical
  let F : Set G.edgeSet := graphBallEdgeSet G v₀ n
  have _ : Finite F := finite_graphBallEdgeSet G v₀ n
  let _ : Fintype F := Fintype.ofFinite F
  let E_F : Set (F → Bool) := {η | liftEdgeConfig F η ∈ graphBallCrossEvent G v₀ n}
  have hE_up : IsUpperSet E_F := fun _ _ hle_η ⟨u, huS, w, hwB⟩ ↦
    ⟨u, huS, G.isUpperSet_bondInduceConnEvent _ v₀ u (liftEdgeConfig_mono F hle_η) ⟨w, hwB⟩⟩
  have hprob_eq : ∀ q : unitInterval, (G.bondMeasure q).real (graphBallCrossEvent G v₀ n) =
      multilinearExt E_F (fun _ ↦ (q : ℝ)) := fun q ↦ by
    rw [multilinearExt_const_coe_eq_bernoulliHomMeasure_real, map_domRestrict_bondMeasure_real,
      ← graphBallCrossEvent_eq_preimage_liftEdgeConfig G v₀ n]
  let θ : ℝ → ℝ := fun s ↦ multilinearExt E_F (fun _ ↦ s)
  let g : ℝ → ℝ := fun s ↦ (1 - θ s) / (1 - s)
  have hθ_cont : Continuous θ :=
    (ContDiff.comp (contDiff_multilinearExt E_F) (contDiff_pi.mpr fun _ ↦ contDiff_id)).continuous
  have hIcc_lt1 : ∀ s ∈ Set.Icc (p₀ : ℝ) (p : ℝ), s < 1 := fun _ hs ↦ lt_of_le_of_lt hs.2 hp
  have hIcc_ne1 : ∀ s ∈ Set.Icc (p₀ : ℝ) (p : ℝ), 1 - s ≠ 0 :=
    fun s hs ↦ sub_ne_zero.mpr (hIcc_lt1 s hs).ne'
  have hg_cont : ContinuousOn g (Set.Icc (p₀ : ℝ) (p : ℝ)) :=
    (continuousOn_const.sub hθ_cont.continuousOn).div
      (continuousOn_const.sub continuousOn_id) hIcc_ne1
  have hg_deriv : ∀ s ∈ Set.Icc (p₀ : ℝ) (p : ℝ), ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 :=
    fun s hs ↦ by
      let qs : unitInterval := ⟨s, p₀.property.1.trans hs.1, (hIcc_lt1 s hs).le⟩
      have hnum_hd := (hasDerivAt_const s (1 : ℝ)).sub
        (hasDerivAt_multilinearExt_const_of_isUpperSet hE_up qs)
      have hden_hd := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
      refine ⟨_, hnum_hd.div hden_hd (hIcc_ne1 s hs), ?_⟩
      have hineq := one_sub_le_one_sub_mul_sum_pivotal_graph G v₀ n qs fun S hv₀S ↦
        (hphi S hv₀S).trans (G.graphDctPhi_mono v₀ S hs.1)
      have hθ_qs : multilinearExt E_F (fun _ ↦ s) = (bernoulliHomMeasure F qs).real E_F :=
        multilinearExt_const_coe_eq_bernoulliHomMeasure_real qs E_F
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg (1 - s))
      change 1 - (bernoulliHomMeasure F qs).real E_F ≤
          (1 - (qs : ℝ)) * ∑ e : F, (bernoulliHomMeasure F qs).real (pivotalSet E_F e) at hineq
      change (0 - ∑ e : F, (bernoulliHomMeasure F qs).real (pivotalSet E_F e)) * (1 - s) -
          (1 - multilinearExt E_F (fun _ ↦ s)) * (0 - 1) ≤ 0
      rw [hθ_qs]; dsimp only [qs] at hineq; linarith
  have hg_anti : AntitoneOn g (Set.Icc (p₀ : ℝ) (p : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (p₀ : ℝ) (p : ℝ)) hg_cont
      (fun s hs ↦
        (hg_deriv s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by obtain ⟨g', hg', hle0⟩ := hg_deriv s (interior_subset hs); rwa [hg'.deriv])
  have hgp_le : g (p : ℝ) ≤ g (p₀ : ℝ) := hg_anti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  have h1p₀_pos : 0 < 1 - (p₀ : ℝ) := sub_pos.mpr (lt_of_le_of_lt hle hp)
  have hθp₀_nn : 0 ≤ θ (p₀ : ℝ) := by
    change 0 ≤ multilinearExt E_F (fun _ ↦ (p₀ : ℝ)); rw [← hprob_eq p₀]; exact measureReal_nonneg
  have hstep : (1 - θ (p : ℝ)) / (1 - (p : ℝ)) ≤ 1 / (1 - (p₀ : ℝ)) :=
    hgp_le.trans (div_le_div_of_nonneg_right (by linarith) h1p₀_pos.le)
  have hstep' : 1 - θ (p : ℝ) ≤ (1 - (p : ℝ)) / (1 - (p₀ : ℝ)) := by
    rw [div_le_iff₀ h1p_pos] at hstep; simpa [div_eq_mul_inv, mul_comm, mul_assoc] using hstep
  rw [hprob_eq p]
  have hident : ((p : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)) = 1 - (1 - (p : ℝ)) / (1 - (p₀ : ℝ)) := by
    field_simp [h1p₀_pos.ne']; ring
  change _ ≤ θ (p : ℝ); linarith

/-- **General Duminil-Copin–Tassion Supercritical Mean-Field Lower Bound**: on any locally finite
simple graph `G`, for any vertex `v₀` and `p₀ ≤ p` in `[0, 1]` with `p₀ < 1`, if
`1 ≤ G.graphDctPhi v₀ p₀ S` for every finite `S` containing `v₀`, then
`(p - p₀) / (1 - p₀) ≤ G.bondTheta p v₀`. -/
theorem sub_div_one_sub_le_bondTheta_of_forall_one_le_graphDctPhi {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (v₀ : V) {p₀ p : unitInterval}
    (hp₀ : (p₀ : ℝ) < 1) (hle : p₀ ≤ p)
    (hphi : ∀ S : Finset V, v₀ ∈ S → 1 ≤ G.graphDctPhi v₀ p₀ S) :
    ((p : ℝ) - (p₀ : ℝ)) / (1 - (p₀ : ℝ)) ≤ G.bondTheta p v₀ := by
  by_cases hp1 : (p : ℝ) = 1
  · have hp_eq : p = 1 := Subtype.ext hp1; subst hp_eq
    have hinf : (G.bondCluster (fun _ ↦ true) v₀).Infinite := by
      intro hfin; let S : Finset V := hfin.toFinset
      have hv₀S : v₀ ∈ S := hfin.mem_toFinset.mpr (G.self_mem_bondCluster _ v₀)
      have hbd_empty : G.orientedBoundary S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨x, y⟩ hxy
        rcases mem_orientedBoundary.mp hxy with ⟨hxS, hyS, hadj⟩
        have hxC : G.Reachable v₀ x := by
          simpa [bondCluster_def] using hfin.mem_toFinset.mp hxS
        exact hyS (hfin.mem_toFinset.mpr (by
          simpa [bondCluster_def] using hxC.trans hadj.reachable))
      have hphi0 : G.graphDctPhi v₀ p₀ S = 0 := by simp [graphDctPhi_def, hbd_empty]
      linarith [hphi S hv₀S]
    have hm_inf : MeasurableSet (G.bondInfClusterEvent v₀) := by
      rw [← iInter_graphBallCrossEvent_eq_bondInfClusterEvent G v₀]
      exact MeasurableSet.iInter fun n ↦ measurableSet_graphBallCrossEvent G v₀ n
    have htheta1 : G.bondTheta 1 v₀ = 1 := by
      rw [bondTheta_def, bondMeasure_def, bernoulliHomMeasure_one, measureReal_def,
        Measure.dirac_apply' _ hm_inf, Set.indicator_of_mem hinf, Pi.one_apply, ENNReal.toReal_one]
    rw [htheta1]; simp [div_self (sub_ne_zero.mpr hp₀.ne')]
  · have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 hp1
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ (G.bondMeasure p).real (graphBallCrossEvent G v₀ n)) Filter.atTop
        (nhds ((G.bondMeasure p).real (⋂ n : ℕ, graphBallCrossEvent G v₀ n))) := by
      simp only [measureReal_def]
      exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
        (tendsto_measure_iInter_atTop
          (fun n ↦ (measurableSet_graphBallCrossEvent G v₀ n).nullMeasurableSet)
          (graphBallCrossEvent_anti G v₀) ⟨0, measure_ne_top _ _⟩)
    rw [bondTheta_def, ← iInter_graphBallCrossEvent_eq_bondInfClusterEvent G v₀]
    exact ge_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
      sub_div_one_sub_le_graphBallCrossEvent G v₀ hp_lt hle hphi n)

end SupercriticalMeanFieldBound

/-! ### 5. Subcritical Exponential Decay on Quasi-Transitive Graphs and Witnesses -/

section SubcriticalExponentialDecay

private lemma bondReachSetEvent_pos_radius_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : unitInterval) {Δ : ℕ} (hdeg : ∀ x : V, G.degree x ≤ Δ) (x : V) {r : ℕ} (hr : 1 ≤ r)
    (hm : MeasurableSet (G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y})) :
    (G.bondMeasure p).real (G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y}) ≤
      1 - (1 - (p : ℝ)) ^ Δ := by
  classical
  let E_x : Finset G.edgeSet :=
    (G.neighborFinset x).attach.image fun z ↦
      ⟨s(x, z.val), G.mem_edgeSet.mpr ((G.mem_neighborFinset x z.val).mp z.property)⟩
  let E_set : Set G.edgeSet := (E_x : Set G.edgeSet)
  let rest : (G.edgeSet → Bool) → (E_set → Bool) := E_set.domRestrict
  have hE_card : E_x.card ≤ Δ := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach, card_neighborFinset_eq_degree]; exact hdeg x
  have hsub : rest ⁻¹' {(fun _ : E_set ↦ false)} ⊆
      (G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y})ᶜ := by
    intro ω hω ⟨y, hy, ⟨w⟩⟩
    have hne : x ≠ y := fun heq ↦ by subst heq; simp at hy; omega
    cases w with
    | nil => exact hne rfl
    | @cons _ z _ hadj _ =>
      have hzN : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hadj.1
      have he_mem : (⟨s(x, z), G.mem_edgeSet.mpr hadj.1⟩ : G.edgeSet) ∈ E_set :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨z, hzN⟩, Finset.mem_attach _ _, rfl⟩)
      have hfalse := congrFun (Set.mem_singleton_iff.mp hω)
        ⟨⟨s(x, z), G.mem_edgeSet.mpr hadj.1⟩, he_mem⟩
      simp only [rest, Set.domRestrict_apply] at hfalse
      have htrue := hadj.2; simp [hfalse] at htrue
  have hle_compl := measureReal_mono (μ := G.bondMeasure p) hsub
  rw [probReal_compl_eq_one_sub hm, show rest = E_set.domRestrict from rfl,
    ← map_domRestrict_bondMeasure_real, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_singleton] at hle_compl
  simp only [E_set, Bool.false_eq_true, ↓reduceIte, Finset.prod_const, Finset.card_univ]
    at hle_compl
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hle_compl
  have hpow_le : (1 - (p : ℝ)) ^ Δ ≤ (1 - (p : ℝ)) ^ E_x.card :=
    pow_le_pow_of_le_one (sub_nonneg.mpr p.property.2) (sub_le_self 1 p.property.1) hE_card
  linarith

/-- **Antunović–Veselić / Duminil-Copin–Tassion Subcritical Exponential Decay**: on any locally
finite, connected, quasi-transitive simple graph `G`, for every parameter `p < G.bondCritProb v₀`,
there exists `c > 0` such that uniformly over all vertices `x : V` and radii `r : ℕ`,
`(G.bondMeasure p).real (G.bondReachSetEvent x {y | r ≤ G.edist x y}) ≤ Real.exp (-c * r)`. -/
theorem exists_subcritical_exp_decay_of_isQuasiTransitive {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive)
    (v₀ : V) {p : unitInterval} (hp : (p : ℝ) < G.bondCritProb v₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : V) (r : ℕ),
      (G.bondMeasure p).real (G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y}) ≤
        Real.exp (-c * (r : ℝ)) := by
  classical
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hp_lt1 : (p : ℝ) < 1 := lt_of_lt_of_le hp (G.bondCritProb_mem_Icc v₀).2
  let p₁ : unitInterval := ⟨((p : ℝ) + G.bondCritProb v₀) / 2,
    by linarith [p.property.1], by linarith [(G.bondCritProb_mem_Icc v₀).2]⟩
  have hp_lt_p₁ : (p : ℝ) < (p₁ : ℝ) := by dsimp [p₁]; linarith
  have hp₁_lt_pc : (p₁ : ℝ) < G.bondCritProb v₀ := by dsimp [p₁]; linarith
  have h_exists_S : ∀ v : V, ∃ S : Finset V, v ∈ S ∧ G.graphDctPhi v p S < 1 := fun v ↦ by
    by_contra! hall
    have hmean := sub_div_one_sub_le_bondTheta_of_forall_one_le_graphDctPhi G v hp_lt1
      hp_lt_p₁.le hall
    have htheta0 := G.bondTheta_eq_zero_of_lt_bondCritProb hconn (p := p₁) hp₁_lt_pc v
    have hpos : 0 < ((p₁ : ℝ) - (p : ℝ)) / (1 - (p : ℝ)) :=
      div_pos (sub_pos.mpr hp_lt_p₁) (sub_pos.mpr hp_lt1)
    linarith
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  have _ : Finite Q := hqt; let finQ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨v_base⟩ := hconn.nonempty
  have hQ_ne : (Finset.univ : Finset Q).Nonempty := ⟨Quotient.mk _ v_base, Finset.mem_univ _⟩
  let S_of : Q → Finset V := fun q ↦ (h_exists_S q.out).choose
  let α₀ : ℝ := Finset.univ.sup' hQ_ne fun q : Q ↦ G.graphDctPhi q.out p (S_of q)
  have hα₀_lt1 : α₀ < 1 :=
    (Finset.sup'_lt_iff hQ_ne).mpr fun q _ ↦ (h_exists_S q.out).choose_spec.2
  let α : ℝ := max (1 / 2) α₀
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let rad_of : Q → ℕ := fun q ↦ (S_of q).sup (G.dist q.out)
  let L : ℕ := Finset.univ.sup rad_of + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have h_forall_phi : ∀ v : V, ∃ S : Finset V, v ∈ S ∧
      (∀ x ∈ S, G.edist v x < (L : ℕ∞)) ∧ G.graphDctPhi v p S ≤ α := fun v ↦ by
    let q : Q := Quotient.mk (MulAction.orbitRel (G ≃g G) V) v
    obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq q)
    have hinv : f.symm q.out = v := by change f v = q.out at hf; rw [← hf, RelIso.symm_apply_apply]
    refine ⟨(S_of q).map f.symm.toEquiv.toEmbedding,
      Finset.mem_map.mpr ⟨q.out, (h_exists_S q.out).choose_spec.1, hinv⟩, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      change G.edist v (f.symm y) < (L : ℕ∞)
      have heq_ed : G.edist v (f.symm y) = G.edist q.out y := by
        rw [← hinv]; exact f.symm.edist_eq q.out y
      rw [heq_ed, ← (hconn q.out y).coe_dist_eq_edist]
      have h1 : G.dist q.out y ≤ rad_of q := Finset.le_sup hy
      have h2 : rad_of q ≤ Finset.univ.sup rad_of := Finset.le_sup (Finset.mem_univ q)
      norm_cast; omega
    · calc G.graphDctPhi v p ((S_of q).map f.symm.toEquiv.toEmbedding)
          = G.graphDctPhi (f.symm q.out) p ((S_of q).map f.symm.toEquiv.toEmbedding) := by rw [hinv]
        _ = G.graphDctPhi q.out p (S_of q) := f.symm.graphDctPhi_eq q.out p (S_of q)
        _ ≤ α₀ := Finset.le_sup' (fun r : Q ↦ G.graphDctPhi r.out p (S_of r)) (Finset.mem_univ q)
        _ ≤ α := le_max_right _ _
  have hbk := bondMeasure_real_reachOutside_le_pow_of_forall_graphDctPhi_le G p L hα_pos.le
    h_forall_phi
  obtain ⟨Δ, hΔ⟩ := hqt.exists_degree_le
  let β : ℝ := max (1 / 2) (1 - (1 - (p : ℝ)) ^ Δ)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hβ_lt1 : β < 1 :=
    max_lt (by norm_num) (by have := pow_pos (sub_pos.mpr hp_lt1) Δ; linarith)
  have hL_real : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  let c : ℝ := min ((-Real.log β) / (L : ℝ)) ((-Real.log α) / (2 * (L : ℝ)))
  have hc_pos : 0 < c := lt_min (div_pos (neg_pos.mpr (Real.log_neg hβ_pos hβ_lt1)) hL_real)
    (div_pos (neg_pos.mpr (Real.log_neg hα_pos (max_lt (by norm_num) hα₀_lt1))) (by positivity))
  have hβ_exp : β ≤ Real.exp (-c * (L : ℝ)) := (Real.exp_log hβ_pos).symm.trans_le
    (Real.exp_le_exp.mpr <| by
      have hcle : c * (L : ℝ) ≤ -Real.log β := (le_div_iff₀ hL_real).mp (min_le_left _ _); linarith)
  have hα_exp : α ≤ Real.exp (-c * (2 * (L : ℝ))) := (Real.exp_log hα_pos).symm.trans_le
    (Real.exp_le_exp.mpr <| by
      have hcle : c * (2 * (L : ℝ)) ≤ -Real.log α :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _); linarith)
  refine ⟨c, hc_pos, fun x r ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp [measureReal_le_one]
  · by_cases hrL : r < L
    · have hm := G.measurableSet_bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y}
      calc (G.bondMeasure p).real (G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y})
          ≤ 1 - (1 - (p : ℝ)) ^ Δ := bondReachSetEvent_pos_radius_le G p hΔ x hr_pos hm
        _ ≤ β := le_max_right _ _
        _ ≤ Real.exp (-c * (L : ℝ)) := hβ_exp
        _ ≤ Real.exp (-c * (r : ℝ)) := Real.exp_le_exp.mpr <| by
          have hrL' : (r : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hrL.le; nlinarith
    · let k : ℕ := r / L
      have hk_pos : 1 ≤ k := Nat.div_pos (le_of_not_gt hrL) hL_pos
      have hkL_le : k * L ≤ r := Nat.div_mul_le_self r L
      have hr_le_two : r ≤ 2 * k * L := by
        have hlt : r < (k + 1) * L := by
          have hdiv : L * k + r % L = r := Nat.div_add_mod r L
          have := Nat.mod_lt r hL_pos; rw [Nat.add_mul, Nat.one_mul, mul_comm k L]; omega
        exact hlt.le.trans (Nat.mul_le_mul_right L (by omega : k + 1 ≤ 2 * k))
      have hsub_ev : G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y} ⊆
          G.bondReachSetEvent x {y : V | ((k * L : ℕ) : ℕ∞) ≤ G.edist x y} :=
        fun ω ⟨y, hy, hreach⟩ ↦ ⟨y, show ((k * L : ℕ) : ℕ∞) ≤ G.edist x y from
          le_trans (Nat.cast_le.mpr hkL_le) hy, hreach⟩
      calc (G.bondMeasure p).real (G.bondReachSetEvent x {y : V | (r : ℕ∞) ≤ G.edist x y})
          ≤ (G.bondMeasure p).real
              (G.bondReachSetEvent x {y : V | ((k * L : ℕ) : ℕ∞) ≤ G.edist x y}) :=
            measureReal_mono hsub_ev
        _ ≤ α ^ k := hbk x k
        _ ≤ (Real.exp (-c * (2 * (L : ℝ)))) ^ k := pow_le_pow_left₀ hα_pos.le hα_exp k
        _ = Real.exp ((k : ℝ) * (-c * (2 * (L : ℝ)))) := (Real.exp_natCast_mul k _).symm
        _ ≤ Real.exp (-c * (r : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hr_real : (r : ℝ) ≤ (k : ℝ) * (2 * (L : ℝ)) := by
            have h' := (Nat.cast_le (α := ℝ)).mpr hr_le_two; push_cast at h'; linarith
          nlinarith

/-- **Subcritical Exponential Decay of Two-Point Connectivity**: on any locally finite, connected,
quasi-transitive simple graph `G`, for `p < G.bondCritProb v₀`, there exists `c > 0` such that
`G.bondTwoPoint p x y ≤ Real.exp (-c * G.dist x y)` uniformly over all `x y : V`. -/
theorem exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive)
    (v₀ : V) {p : unitInterval} (hp : (p : ℝ) < G.bondCritProb v₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y : V,
      G.bondTwoPoint p x y ≤ Real.exp (-c * (G.dist x y : ℝ)) := by
  obtain ⟨c, hc_pos, hdecay⟩ :=
    exists_subcritical_exp_decay_of_isQuasiTransitive G hconn hqt v₀ hp
  refine ⟨c, hc_pos, fun x y ↦ ?_⟩
  have hsub : G.bondConnEvent x y ⊆
      G.bondReachSetEvent x {z : V | (G.dist x y : ℕ∞) ≤ G.edist x z} := fun _ hω ↦
    ⟨y, (hconn x y).coe_dist_eq_edist.le, hω⟩
  rw [bondTwoPoint_def]; exact (measureReal_mono hsub).trans (hdecay x (G.dist x y))

private lemma degree_hasse_int (x : ℤ) : (hasse ℤ).degree x = 2 := by
  have hset : (hasse ℤ).neighborFinset x = {x + 1, x - 1} := by
    ext b; simp only [mem_neighborFinset, hasse_int_adj_iff, Finset.mem_insert,
      Finset.mem_singleton]; omega
  rw [← (hasse ℤ).card_neighborFinset_eq_degree, hset, Finset.card_pair (by omega)]

/-- `[Nontrivial]` positive and subcritical witness for `SimpleGraph.graphDctPhi` on
`SimpleGraph.hasse ℤ` (and quasi-transitivity of `hasse ℤ □ hasse ℤ`):
at `p₁ = 1/2`, `(hasse ℤ).graphDctPhi 0 p₁ {0} = 1`, whereas at `p₂ = 1/3`,
`0 < (hasse ℤ).graphDctPhi 0 p₂ {0} = 2/3 < 1`. -/
theorem exists_nontrivial_graphDctPhi_witness :
    ∃ p₁ p₂ : unitInterval, (hasse ℤ).graphDctPhi 0 p₁ {0} = 1 ∧
      0 < (hasse ℤ).graphDctPhi 0 p₂ {0} ∧ (hasse ℤ).graphDctPhi 0 p₂ {0} < 1 ∧
      (hasse ℤ □ hasse ℤ).IsQuasiTransitive := by
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  refine ⟨p₁, p₂, ?_, ?_, ?_, isQuasiTransitive_hasse_int.boxProd isQuasiTransitive_hasse_int⟩ <;>
    · rw [graphDctPhi_singleton, degree_hasse_int]; norm_num [p₁, p₂]

/-- `[Nontrivial]` active subcritical exponential-decay witness on `SimpleGraph.hasse ℤ`:
`hasse ℤ` is connected, locally finite, and quasi-transitive with `(hasse ℤ).bondCritProb 0 = 1`,
and at `p = 1/2 < 1`, two-point connectivity is strictly positive at distance `1` and decays
uniformly exponentially across all pairs `x y : ℤ`. -/
theorem exists_nontrivial_subcritical_exp_decay_witness :
    ∃ p : unitInterval, (p : ℝ) < (hasse ℤ).bondCritProb 0 ∧ 0 < (hasse ℤ).bondTwoPoint p 0 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ,
        (hasse ℤ).bondTwoPoint p x y ≤ Real.exp (-c * ((hasse ℤ).dist x y : ℝ)) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpc_ge : (1 : ℝ) ≤ (hasse ℤ).bondCritProb 0 := by
    have h := one_div_sub_one_le_bondCritProb_of_locallyFinite (hasse ℤ) (Δ := 2)
      (fun x ↦ (degree_hasse_int x).le) le_rfl 0
    norm_num at h; exact h
  have hlt : (half : ℝ) < (hasse ℤ).bondCritProb 0 := lt_of_lt_of_le (by norm_num [half]) hpc_ge
  have hpos : 0 < (hasse ℤ).bondTwoPoint half 0 1 := by
    have hpow := (hasse ℤ).pow_dist_le_bondTwoPoint half (isTree_hasse_int.connected 0 1)
    rw [dist_hasse_int] at hpow; norm_num [half] at hpow; linarith
  exact ⟨half, hlt, hpos, exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive
    (hasse ℤ) isTree_hasse_int.connected isQuasiTransitive_hasse_int 0 hlt⟩

end SubcriticalExponentialDecay

end SimpleGraph
