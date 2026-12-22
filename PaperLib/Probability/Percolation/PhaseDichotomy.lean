module

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Probability.Percolation.CorrelationInequality
import TauCeti.Probability.ProductMeasure

/-!
# FKG Connectivity Bounds, Critical-Point Invariance, and Kolmogorov Phase Dichotomy

Building on `PaperLib.Probability.Percolation.GraphPercolation` and
`PaperLib.Probability.Percolation.CorrelationInequality`, this module establishes FKG
supermultiplicativity and shortest-walk bounds for two-point bond connectivity, vertex-independence
and the dual infimum characterization of `SimpleGraph.bondCritProb` on connected graphs, the
Kolmogorov zero–one laws for global infinite bond and locally finite site clusters, the subcritical
and supercritical phase dichotomy, and `[Nontrivial]` sharpness witnesses (including the infinite
star counterexample $K_{1, \infty}$ when local finiteness is dropped in site percolation).

## Main declarations

- `SimpleGraph.pow_dist_le_bondTwoPoint`, `SimpleGraph.bondTwoPoint_mul_le`,
  `SimpleGraph.pow_dist_mul_bondTheta_le`: shortest-walk lower bounds and FKG
  supermultiplicativity.
- `SimpleGraph.bondTheta_pos_iff`, `SimpleGraph.bondCritProb_eq`,
  `SimpleGraph.bondCritProb_eq_sInf`: vertex-independence and dual infimum formula for $p_c$.
- `SimpleGraph.bondMeasure_real_bondGlobalInfEvent_eq_zero_or_one`,
  `SimpleGraph.siteMeasure_real_siteGlobalInfEvent_eq_zero_or_one`,
  `SimpleGraph.bondMeasure_real_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb`,
  `SimpleGraph.bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondCritProb_lt`: Kolmogorov zero–one
  laws and subcritical/supercritical phase dichotomy.
- `SimpleGraph.exists_nontrivial_strict_fkg_bondTwoPoint_witness`,
  `SimpleGraph.exists_non_locallyFinite_siteGlobalInfEvent_eq_half`: positive strict-FKG
  witness on `Fin 3` and infinite-star sharpness counterexample on `Option ℕ`.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Graph-embedding comparisons and isomorphism invariance -/

section GraphEmbeddings

private lemma reachable_bondOpenGraph_precomp {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) (η : H.edgeSet → Bool) {u v : V}
    (hr : (G.bondOpenGraph (fun e ↦ η (f.mapEdgeSet e))).Reachable u v) :
    (H.bondOpenGraph η).Reachable (f u) (f v) :=
  Reachable.map (⟨f, fun ⟨h, hω⟩ ↦ ⟨f.map_adj h, hω⟩⟩ : G.bondOpenGraph _ →g _) hr

private lemma mem_siteCluster_precomp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (τ : W → Bool) {u v : V}
    (h : v ∈ G.siteCluster (fun x ↦ τ (f x)) u) : f v ∈ H.siteCluster τ (f u) := by
  rw [mem_siteCluster_iff_exists_walk] at h ⊢; obtain ⟨p, hp⟩ := h
  refine ⟨p.map f, fun w hw ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Walk.support_map f p ▸ hw); exact hp x hx

private lemma csSup_zero_set_le {θ₁ θ₂ : unitInterval → ℝ} (hle : ∀ q, θ₁ q ≤ θ₂ q)
    (hnonneg : ∀ q, 0 ≤ θ₁ q) (hne : {q : unitInterval | θ₂ q = 0}.Nonempty) :
    sSup ((Subtype.val : unitInterval → ℝ) '' {q | θ₂ q = 0}) ≤
      sSup ((Subtype.val : unitInterval → ℝ) '' {q | θ₁ q = 0}) :=
  csSup_le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) (hne.image _) (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, le_antisymm ((hle q).trans hq.le) (hnonneg q), rfl⟩)

section DomainCountable

variable {V W : Type*} [Countable V] {G : SimpleGraph V} {H : SimpleGraph W}

/-- An injective graph homomorphism increases `bondTwoPoint`. -/
theorem Hom.bondTwoPoint_le_of_injective (f : G →g H) (hf : Function.Injective f)
    (p : unitInterval) (u v : V) : G.bondTwoPoint p u v ≤ H.bondTwoPoint p (f u) (f v) :=
  precomp_bernoulliHomMeasure_real_le (Hom.mapEdgeSet.injective f hf) p
    (G.measurableSet_bondConnEvent u v) fun η ↦ reachable_bondOpenGraph_precomp f η

/-- An injective graph homomorphism increases `bondSusceptibility`. -/
theorem Hom.bondSusceptibility_le_of_injective (f : G →g H) (hf : Function.Injective f)
    (p : unitInterval) (v : V) : G.bondSusceptibility p v ≤ H.bondSusceptibility p (f v) :=
  (tsum_le_tsum fun u ↦ ENNReal.ofReal_le_ofReal (f.bondTwoPoint_le_of_injective hf p v u)).trans
    (tsum_comp_le_tsum_of_injective hf fun w ↦ ENNReal.ofReal (H.bondTwoPoint p (f v) w))

/-- An injective graph homomorphism increases `bondTheta`. -/
theorem Hom.bondTheta_le_of_injective (f : G →g H) (hf : Function.Injective f)
    (p : unitInterval) (v : V) : G.bondTheta p v ≤ H.bondTheta p (f v) :=
  precomp_bernoulliHomMeasure_real_le (Hom.mapEdgeSet.injective f hf) p
    (G.measurableSet_bondInfClusterEvent v) fun η hη ↦
      (hη.image hf.injOn).mono
        (by rintro _ ⟨u, hu, rfl⟩; exact reachable_bondOpenGraph_precomp f η hu)

/-- An injective graph homomorphism increases `siteTwoPoint`. -/
theorem Hom.siteTwoPoint_le_of_injective (f : G →g H) (hf : Function.Injective f)
    (p : unitInterval) (u v : V) : G.siteTwoPoint p u v ≤ H.siteTwoPoint p (f u) (f v) :=
  precomp_bernoulliHomMeasure_real_le hf p (G.measurableSet_siteConnEvent u v)
    fun τ ↦ mem_siteCluster_precomp f τ

/-- An injective graph homomorphism increases `siteSusceptibility`. -/
theorem Hom.siteSusceptibility_le_of_injective (f : G →g H) (hf : Function.Injective f)
    (p : unitInterval) (v : V) : G.siteSusceptibility p v ≤ H.siteSusceptibility p (f v) :=
  (tsum_le_tsum fun u ↦ ENNReal.ofReal_le_ofReal (f.siteTwoPoint_le_of_injective hf p v u)).trans
    (tsum_comp_le_tsum_of_injective hf fun w ↦ ENNReal.ofReal (H.siteTwoPoint p (f v) w))

/-- An injective graph homomorphism increases `siteTheta`. -/
theorem Hom.siteTheta_le_of_injective (f : G →g H) (hf : Function.Injective f)
    (p : unitInterval) (v : V) : G.siteTheta p v ≤ H.siteTheta p (f v) :=
  precomp_bernoulliHomMeasure_real_le hf p (G.measurableSet_siteInfClusterEvent v) fun τ hτ ↦
    (hτ.image hf.injOn).mono (by rintro _ ⟨u, hu, rfl⟩; exact mem_siteCluster_precomp f τ hu)

/-- An injective graph homomorphism reverses `siteCritProb`. -/
theorem Hom.siteCritProb_le_of_injective (f : G →g H) (hf : Function.Injective f) (v : V) :
    H.siteCritProb (f v) ≤ G.siteCritProb v :=
  csSup_zero_set_le (fun q ↦ f.siteTheta_le_of_injective hf q v) (fun _ ↦ measureReal_nonneg)
    (H.nonempty_siteTheta_eq_zero (f v))

/-- Graph embeddings increase `bondTwoPoint`. -/
theorem Embedding.bondTwoPoint_le (f : G ↪g H) (p : unitInterval) (u v : V) :
    G.bondTwoPoint p u v ≤ H.bondTwoPoint p (f u) (f v) :=
  f.toHom.bondTwoPoint_le_of_injective f.injective p u v

/-- Graph embeddings increase `bondSusceptibility`. -/
theorem Embedding.bondSusceptibility_le (f : G ↪g H) (p : unitInterval) (v : V) :
    G.bondSusceptibility p v ≤ H.bondSusceptibility p (f v) :=
  f.toHom.bondSusceptibility_le_of_injective f.injective p v

/-- Graph embeddings increase `bondTheta`. -/
theorem Embedding.bondTheta_le (f : G ↪g H) (p : unitInterval) (v : V) :
    G.bondTheta p v ≤ H.bondTheta p (f v) :=
  f.toHom.bondTheta_le_of_injective f.injective p v

/-- Graph embeddings increase `siteTwoPoint`. -/
theorem Embedding.siteTwoPoint_le (f : G ↪g H) (p : unitInterval) (u v : V) :
    G.siteTwoPoint p u v ≤ H.siteTwoPoint p (f u) (f v) :=
  f.toHom.siteTwoPoint_le_of_injective f.injective p u v

/-- Graph embeddings increase `siteSusceptibility`. -/
theorem Embedding.siteSusceptibility_le (f : G ↪g H) (p : unitInterval) (v : V) :
    G.siteSusceptibility p v ≤ H.siteSusceptibility p (f v) :=
  f.toHom.siteSusceptibility_le_of_injective f.injective p v

/-- Graph embeddings increase `siteTheta`. -/
theorem Embedding.siteTheta_le (f : G ↪g H) (p : unitInterval) (v : V) :
    G.siteTheta p v ≤ H.siteTheta p (f v) :=
  f.toHom.siteTheta_le_of_injective f.injective p v

/-- Graph embeddings reverse `siteCritProb`. -/
theorem Embedding.siteCritProb_le (f : G ↪g H) (v : V) :
    H.siteCritProb (f v) ≤ G.siteCritProb v :=
  f.toHom.siteCritProb_le_of_injective f.injective v

end DomainCountable

section BothCountable

variable {V W : Type*} [Countable V] [Countable W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- An injective graph homomorphism reverses `bondCritProb`. -/
theorem Hom.bondCritProb_le_of_injective (f : G →g H) (hf : Function.Injective f) (v : V) :
    H.bondCritProb (f v) ≤ G.bondCritProb v :=
  csSup_zero_set_le (fun q ↦ f.bondTheta_le_of_injective hf q v) (fun _ ↦ measureReal_nonneg)
    (H.nonempty_bondTheta_eq_zero (f v))

/-- Graph embeddings reverse `bondCritProb`. -/
theorem Embedding.bondCritProb_le (f : G ↪g H) (v : V) :
    H.bondCritProb (f v) ≤ G.bondCritProb v :=
  f.toHom.bondCritProb_le_of_injective f.injective v

/-- Graph isomorphisms (and automorphisms) preserve `bondTwoPoint`. -/
theorem Iso.bondTwoPoint_eq (e : G ≃g H) (p : unitInterval) (u v : V) :
    H.bondTwoPoint p (e u) (e v) = G.bondTwoPoint p u v :=
  (e.toHom.bondTwoPoint_le_of_injective e.injective p u v).antisymm'
    (by simpa using e.symm.toHom.bondTwoPoint_le_of_injective e.symm.injective p (e u) (e v))

/-- Graph isomorphisms (and automorphisms) preserve `bondSusceptibility`. -/
theorem Iso.bondSusceptibility_eq (e : G ≃g H) (p : unitInterval) (v : V) :
    H.bondSusceptibility p (e v) = G.bondSusceptibility p v :=
  (e.toHom.bondSusceptibility_le_of_injective e.injective p v).antisymm'
    (by simpa using e.symm.toHom.bondSusceptibility_le_of_injective e.symm.injective p (e v))

/-- Graph isomorphisms (and automorphisms) preserve `bondTheta`. -/
theorem Iso.bondTheta_eq (e : G ≃g H) (p : unitInterval) (v : V) :
    H.bondTheta p (e v) = G.bondTheta p v :=
  (e.toHom.bondTheta_le_of_injective e.injective p v).antisymm'
    (by simpa using e.symm.toHom.bondTheta_le_of_injective e.symm.injective p (e v))

/-- Graph isomorphisms (and automorphisms) preserve `bondCritProb`. -/
theorem Iso.bondCritProb_eq (e : G ≃g H) (v : V) :
    H.bondCritProb (e v) = G.bondCritProb v :=
  (e.toHom.bondCritProb_le_of_injective e.injective v).antisymm
    (by simpa using e.symm.toHom.bondCritProb_le_of_injective e.symm.injective (e v))

/-- Graph isomorphisms (and automorphisms) preserve `siteTwoPoint`. -/
theorem Iso.siteTwoPoint_eq (e : G ≃g H) (p : unitInterval) (u v : V) :
    H.siteTwoPoint p (e u) (e v) = G.siteTwoPoint p u v :=
  (e.toHom.siteTwoPoint_le_of_injective e.injective p u v).antisymm'
    (by simpa using e.symm.toHom.siteTwoPoint_le_of_injective e.symm.injective p (e u) (e v))

/-- Graph isomorphisms (and automorphisms) preserve `siteSusceptibility`. -/
theorem Iso.siteSusceptibility_eq (e : G ≃g H) (p : unitInterval) (v : V) :
    H.siteSusceptibility p (e v) = G.siteSusceptibility p v :=
  (e.toHom.siteSusceptibility_le_of_injective e.injective p v).antisymm'
    (by simpa using e.symm.toHom.siteSusceptibility_le_of_injective e.symm.injective p (e v))

/-- Graph isomorphisms (and automorphisms) preserve `siteTheta`. -/
theorem Iso.siteTheta_eq (e : G ≃g H) (p : unitInterval) (v : V) :
    H.siteTheta p (e v) = G.siteTheta p v :=
  (e.toHom.siteTheta_le_of_injective e.injective p v).antisymm'
    (by simpa using e.symm.toHom.siteTheta_le_of_injective e.symm.injective p (e v))

/-- Graph isomorphisms (and automorphisms) preserve `siteCritProb`. -/
theorem Iso.siteCritProb_eq (e : G ≃g H) (v : V) :
    H.siteCritProb (e v) = G.siteCritProb v :=
  (e.toHom.siteCritProb_le_of_injective e.injective v).antisymm
    (by simpa using e.symm.toHom.siteCritProb_le_of_injective e.symm.injective (e v))

end BothCountable

end GraphEmbeddings

/-! ### FKG connectivity bounds and vertex-independence of the critical point -/

section FKGConnectivityAndCritProb

/-- Shortest-walk bound $p^{\mathrm{dist}_G(u, v)} \le \tau_{G, p}^{\mathrm{bond}}(u, v)$ whenever
$u$ reaches $v$ in $G$. -/
theorem pow_dist_le_bondTwoPoint {V : Type*} (G : SimpleGraph V) (p : unitInterval) {u v : V}
    (h : G.Reachable u v) : (p : ℝ) ^ G.dist u v ≤ G.bondTwoPoint p u v := by
  obtain ⟨w, hw_path, hw_len⟩ := h.exists_path_of_dist
  let edgeAt : Fin w.edges.length → G.edgeSet :=
    fun j ↦ ⟨w.edges[j], w.edges_subset_edgeSet (List.getElem_mem _)⟩
  have hedge_inj : Function.Injective edgeAt := fun _ _ hij ↦
    Fin.ext (hw_path.edges_nodup.getElem_inj_iff.mp (congrArg Subtype.val hij))
  have hle := precomp_bernoulliHomMeasure_real_le hedge_inj p (B := G.bondConnEvent u v)
    (measurableSet_singleton (fun _ : Fin w.edges.length ↦ true))
    fun ω hω ↦ ⟨w.transfer (G.bondOpenGraph ω) fun e he ↦ by
      rw [G.bondOpenGraph_edgeSet]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      exact ⟨w.edges_subset_edgeSet he, congrFun hω ⟨j, hj⟩⟩⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton] at hle
  simpa [hw_len, ← bondMeasure_def, ← bondTwoPoint_def] using hle

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- **FKG supermultiplicativity of two-point bond connectivity**:
$\tau_{G, p}^{\mathrm{bond}}(u, v)\,\tau_{G, p}^{\mathrm{bond}}(v, w) \le
\tau_{G, p}^{\mathrm{bond}}(u, w)$. -/
theorem bondTwoPoint_mul_le (p : unitInterval) (u v w : V) :
    G.bondTwoPoint p u v * G.bondTwoPoint p v w ≤ G.bondTwoPoint p u w :=
  (bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
    (G.isUpperSet_bondConnEvent u v) (G.isUpperSet_bondConnEvent v w)
    (G.measurableSet_bondConnEvent u v) (G.measurableSet_bondConnEvent v w)).trans
    (measureReal_mono fun _ ⟨huv, hvw⟩ ↦ huv.trans hvw)

private lemma bondTwoPoint_mul_bondTheta_le (p : unitInterval) (u v : V) :
    G.bondTwoPoint p u v * G.bondTheta p v ≤ G.bondTheta p u :=
  (bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet _
    (G.isUpperSet_bondConnEvent u v) (G.isUpperSet_bondInfClusterEvent v)
    (G.measurableSet_bondConnEvent u v) (G.measurableSet_bondInfClusterEvent v)).trans
    (measureReal_mono fun _ ⟨huv, hinf⟩ ↦ hinf.mono fun _ hvw ↦ huv.trans hvw)

/-- **Graph-distance lower bound for local infinite-cluster probabilities**:
$p^{\mathrm{dist}_G(u, v)}\,\theta_G^{\mathrm{bond}}(p, v) \le \theta_G^{\mathrm{bond}}(p, u)$. -/
theorem pow_dist_mul_bondTheta_le (p : unitInterval) {u v : V} (h : G.Reachable u v) :
    (p : ℝ) ^ G.dist u v * G.bondTheta p v ≤ G.bondTheta p u :=
  (mul_le_mul_of_nonneg_right (G.pow_dist_le_bondTwoPoint p h) measureReal_nonneg).trans
    (G.bondTwoPoint_mul_bondTheta_le p u v)

/-- On a connected countable graph, positivity of `bondTheta` is independent of the vertex. -/
theorem bondTheta_pos_iff (hconn : G.Connected) (p : unitInterval) (u v : V) :
    0 < G.bondTheta p u ↔ 0 < G.bondTheta p v := by
  suffices ∀ a b : V, 0 < G.bondTheta p b → 0 < G.bondTheta p a from ⟨this v u, this u v⟩
  intro a b hb
  by_cases hp0 : p = 0
  · subst hp0; simp at hb
  · exact lt_of_lt_of_le
      (mul_pos (pow_pos (lt_of_le_of_ne p.property.1 fun h0 ↦ hp0 (Subtype.ext h0.symm)) _) hb)
      (G.pow_dist_mul_bondTheta_le p (hconn a b))

/-- **Vertex-independence of `bondCritProb`** on any connected countable graph $G$. -/
theorem bondCritProb_eq (hconn : G.Connected) (u v : V) :
    G.bondCritProb u = G.bondCritProb v := by
  rw [bondCritProb_def, bondCritProb_def]; congr 2; ext q
  have hpos := G.bondTheta_pos_iff hconn q u v
  exact ⟨fun hu ↦ le_antisymm (not_lt.mp fun hv ↦ (hpos.mpr hv).ne' hu) measureReal_nonneg,
    fun hv ↦ le_antisymm (not_lt.mp fun hu ↦ (hpos.mp hu).ne' hv) measureReal_nonneg⟩

/-- On an infinite connected countable graph, `{q | 0 < G.bondTheta q v}` is nonempty. -/
theorem nonempty_bondTheta_pos [Infinite V] (hconn : G.Connected) (v : V) :
    {q : unitInterval | 0 < G.bondTheta q v}.Nonempty := by
  refine ⟨1, ?_⟩
  simp only [Set.mem_ofPred_eq]
  rw [G.bondTheta_one_of_infinite (Set.infinite_univ.mono fun u _ ↦ hconn v u)]
  exact zero_lt_one

/-- **Dual infimum formula for `bondCritProb`** on an infinite connected countable graph. -/
theorem bondCritProb_eq_sInf [Infinite V] (hconn : G.Connected) (v : V) :
    G.bondCritProb v =
      sInf ((Subtype.val : unitInterval → ℝ) '' {q : unitInterval | 0 < G.bondTheta q v}) := by
  rw [bondCritProb_def]
  set A := (Subtype.val : unitInterval → ℝ) '' {q | G.bondTheta q v = 0}
  set B := (Subtype.val : unitInterval → ℝ) '' {q : unitInterval | 0 < G.bondTheta q v}
  have h1 : 0 < G.bondTheta 1 v :=
    (G.bondTheta_one_of_infinite (Set.infinite_univ.mono fun u _ ↦ hconn v u)).symm ▸ zero_lt_one
  refine le_antisymm (csSup_le ((G.nonempty_bondTheta_eq_zero v).image _) fun _ ⟨q₀, hq₀, ha⟩ ↦
    le_csInf ⟨(1 : ℝ), 1, h1, rfl⟩ fun _ ⟨q₁, hq₁, hb⟩ ↦ by
      subst ha hb; dsimp only [Set.mem_ofPred_eq] at hq₀ hq₁; by_contra! hlt
      linarith [G.bondTheta_mono (show q₁ ≤ q₀ from hlt.le) v, hq₀, hq₁]) ?_
  by_contra! hlt
  have h1' : sInf B ≤ 1 := csInf_le (G.bddBelow_image_bondTheta_pos v) ⟨1, h1, rfl⟩
  have h0' : 0 ≤ sSup A :=
    le_csSup (G.bddAbove_image_bondTheta_eq_zero v) ⟨0, G.bondTheta_zero v, rfl⟩
  set m : ℝ := (sSup A + sInf B) / 2 with hm_def
  let qm : unitInterval := ⟨m, ⟨by linarith [hm_def], by linarith [hm_def]⟩⟩
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ G.bondTheta qm v) with h0 | hpos
  · have := le_csSup (G.bddAbove_image_bondTheta_eq_zero v) ⟨qm, h0.symm, rfl⟩; linarith [hm_def]
  · have := csInf_le (G.bddBelow_image_bondTheta_pos v) ⟨qm, hpos, rfl⟩; linarith [hm_def]

end FKGConnectivityAndCritProb

/-! ### Kolmogorov zero–one laws and phase dichotomy -/

section ZeroOneAndPhaseDichotomy

private lemma setCoord_mem_iff_of_isUpperSet {ι : Type*} {A : Set (ι → Bool)} (hA : IsUpperSet A)
    (ω : ι → Bool) (i : ι) (b : Bool) (h10 : setCoord ω i true ∈ A → setCoord ω i false ∈ A) :
    setCoord ω i b ∈ A ↔ ω ∈ A := by
  have h_le_1 : setCoord ω i b ≤ setCoord ω i true := by
    simpa only [setCoord_idem] using le_setCoord_true (setCoord ω i b) i
  have h_0_le : setCoord ω i false ≤ setCoord ω i b := by
    simpa only [setCoord_idem] using setCoord_false_le (setCoord ω i b) i
  exact ⟨fun hb ↦ hA (setCoord_false_le ω i) (h10 (hA h_le_1 hb)),
    fun hω ↦ hA h_0_le (h10 (hA (le_setCoord_true ω i) hω))⟩

private lemma walk_bond_delete_edge_mem_union {V : Type*} {G : SimpleGraph V}
    (ω : G.edgeSet → Bool) {x y : V} (hxy : G.Adj x y) (v : V) :
    ∀ {z : V}, (G.bondOpenGraph (setCoord ω ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ true)).Walk z v →
      z ∈ G.bondCluster (setCoord ω ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ false) v ∪
        (G.bondCluster (setCoord ω ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ false) x ∪
          G.bondCluster (setCoord ω ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ false) y)
  | _, Walk.nil => Or.inl (G.self_mem_bondCluster _ v)
  | z, @Walk.cons _ _ _ w _ ⟨hzw, hω₁⟩ rest => by
    let e₀ : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩
    let e' : G.edgeSet := ⟨s(z, w), G.mem_edgeSet.mpr hzw⟩
    by_cases hee : e' = e₀
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hee) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [Or.inr (Or.inl (G.self_mem_bondCluster _ z)),
        Or.inr (Or.inr (G.self_mem_bondCluster _ z))]
    · have hω₀ : setCoord ω e₀ false e' = true := by
        rwa [setCoord_of_ne ω false hee, ← setCoord_of_ne ω true hee]
      have hstep := (show (G.bondOpenGraph (setCoord ω e₀ false)).Adj z w from ⟨hzw, hω₀⟩).symm
      rcases walk_bond_delete_edge_mem_union ω hxy v rest with hw | hw | hw
      exacts [Or.inl (hw.trans hstep.reachable), Or.inr (Or.inl (hw.trans hstep.reachable)),
        Or.inr (Or.inr (hw.trans hstep.reachable))]

private lemma walk_site_delete_vertex_mem_union {V : Type*} {G : SimpleGraph V}
    (σ : V → Bool) (x v : V) :
    ∀ {z : V}, (G.siteOpenGraph (setCoord σ x true)).Walk z v →
      setCoord σ x true z = true → z ≠ x →
      z ∈ G.siteCluster (setCoord σ x false) v ∪
        ⋃ u ∈ G.neighborSet x, G.siteCluster (setCoord σ x false) u
  | z, Walk.nil, hz_true, hzx =>
    Or.inl ⟨by rwa [setCoord_of_ne σ false hzx, ← setCoord_of_ne σ true hzx], Reachable.refl _⟩
  | z, @Walk.cons _ _ _ w _ hadj rest, _, hzx => by
    have hz₀ : setCoord σ x false z = true := by
      rw [setCoord_of_ne σ false hzx, ← setCoord_of_ne σ true hzx]; exact hadj.2.1
    by_cases hwx : w = x
    · subst hwx; exact Or.inr (Set.mem_biUnion hadj.1.symm ⟨hz₀, Reachable.refl _⟩)
    · have hw₀ : setCoord σ x false w = true := by
        rw [setCoord_of_ne σ false hwx, ← setCoord_of_ne σ true hwx]; exact hadj.2.2
      have hstep : (G.siteOpenGraph (setCoord σ x false)).Adj z w := ⟨hadj.1, hz₀, hw₀⟩
      refine (walk_site_delete_vertex_mem_union σ x v rest hadj.2.2 hwx).imp
        (fun hw ↦ ⟨hw.1, hw.2.trans hstep.symm.reachable⟩) fun hw ↦ ?_
      obtain ⟨u, huN, huC⟩ := Set.mem_iUnion₂.mp hw
      exact Set.mem_biUnion huN ⟨huC.1, huC.2.trans hstep.symm.reachable⟩

private lemma setCoord_mem_bondGlobalInfEvent {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (e : G.edgeSet) (b : Bool) :
    setCoord ω e b ∈ G.bondGlobalInfEvent ↔ ω ∈ G.bondGlobalInfEvent := by
  refine setCoord_mem_iff_of_isUpperSet G.isUpperSet_bondGlobalInfEvent ω e b ?_
  rcases e with ⟨e_val, he_mem⟩
  refine Sym2.ind (fun x y hxy ⟨v, hv_inf⟩ ↦ ?_) e_val he_mem
  have hxy' : G.Adj x y := G.mem_edgeSet.mp hxy
  by_contra hfin
  simp only [mem_bondGlobalInfEvent, not_exists, Set.not_infinite] at hfin
  exact hv_inf (((hfin v).union ((hfin x).union (hfin y))).subset
    fun z ⟨p⟩ ↦ walk_bond_delete_edge_mem_union ω hxy' v p.reverse)

private lemma setCoord_mem_siteGlobalInfEvent_of_finite_neighborSet {V : Type*}
    (G : SimpleGraph V) (σ : V → Bool) {x : V} (hx : (G.neighborSet x).Finite) (b : Bool) :
    setCoord σ x b ∈ G.siteGlobalInfEvent ↔ σ ∈ G.siteGlobalInfEvent := by
  refine setCoord_mem_iff_of_isUpperSet G.isUpperSet_siteGlobalInfEvent σ x b fun ⟨v, hv_inf⟩ ↦ ?_
  by_contra hfin
  simp only [mem_siteGlobalInfEvent, not_exists, Set.not_infinite] at hfin
  exact (hv_inf.sdiff (Set.finite_singleton x))
    (((hfin v).union (hx.biUnion fun u _ ↦ hfin u)).subset fun z ⟨hz, hzx⟩ ↦ by
      have hz_true := G.true_of_mem_siteCluster hz
      rcases hz with ⟨_, ⟨p⟩⟩
      exact walk_site_delete_vertex_mem_union σ x v p.reverse hz_true
        (Set.mem_singleton_iff.not.mp hzx))

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- **Kolmogorov zero–one law for bond percolation** (`ℝ≥0∞`-valued). -/
theorem bondMeasure_bondGlobalInfEvent_eq_zero_or_one (p : unitInterval) :
    G.bondMeasure p G.bondGlobalInfEvent = 0 ∨ G.bondMeasure p G.bondGlobalInfEvent = 1 :=
  bernoulliProdMeasure_eq_zero_or_one_of_setCoord_invariant _
    G.measurableSet_bondGlobalInfEvent G.setCoord_mem_bondGlobalInfEvent

/-- **Kolmogorov zero–one law for bond percolation** (`ℝ`-valued). -/
theorem bondMeasure_real_bondGlobalInfEvent_eq_zero_or_one (p : unitInterval) :
    (G.bondMeasure p).real G.bondGlobalInfEvent = 0 ∨
      (G.bondMeasure p).real G.bondGlobalInfEvent = 1 :=
  bernoulliProdMeasure_real_eq_zero_or_one_of_setCoord_invariant _
    G.measurableSet_bondGlobalInfEvent G.setCoord_mem_bondGlobalInfEvent

/-- **Kolmogorov zero–one law for site percolation** (`ℝ≥0∞`-valued) under finite
neighborhoods. -/
theorem siteMeasure_siteGlobalInfEvent_eq_zero_or_one
    (hloc : ∀ x : V, (G.neighborSet x).Finite) (p : unitInterval) :
    G.siteMeasure p G.siteGlobalInfEvent = 0 ∨ G.siteMeasure p G.siteGlobalInfEvent = 1 :=
  bernoulliProdMeasure_eq_zero_or_one_of_setCoord_invariant _ G.measurableSet_siteGlobalInfEvent
    fun σ x b ↦ G.setCoord_mem_siteGlobalInfEvent_of_finite_neighborSet σ (hloc x) b

/-- **Kolmogorov zero–one law for site percolation** (`ℝ`-valued) under finite neighborhoods. -/
theorem siteMeasure_real_siteGlobalInfEvent_eq_zero_or_one
    (hloc : ∀ x : V, (G.neighborSet x).Finite) (p : unitInterval) :
    (G.siteMeasure p).real G.siteGlobalInfEvent = 0 ∨
      (G.siteMeasure p).real G.siteGlobalInfEvent = 1 :=
  bernoulliProdMeasure_real_eq_zero_or_one_of_setCoord_invariant _
    G.measurableSet_siteGlobalInfEvent
    fun σ x b ↦ G.setCoord_mem_siteGlobalInfEvent_of_finite_neighborSet σ (hloc x) b

/-- `ℝ≥0∞`-valued site zero–one law under `[G.LocallyFinite]`. -/
theorem siteMeasure_siteGlobalInfEvent_eq_zero_or_one_of_locallyFinite [G.LocallyFinite]
    (p : unitInterval) :
    G.siteMeasure p G.siteGlobalInfEvent = 0 ∨ G.siteMeasure p G.siteGlobalInfEvent = 1 :=
  G.siteMeasure_siteGlobalInfEvent_eq_zero_or_one (fun _ ↦ Set.toFinite _) p

/-- `ℝ`-valued site zero–one law under `[G.LocallyFinite]`. -/
theorem siteMeasure_real_siteGlobalInfEvent_eq_zero_or_one_of_locallyFinite [G.LocallyFinite]
    (p : unitInterval) :
    (G.siteMeasure p).real G.siteGlobalInfEvent = 0 ∨
      (G.siteMeasure p).real G.siteGlobalInfEvent = 1 :=
  G.siteMeasure_real_siteGlobalInfEvent_eq_zero_or_one (fun _ ↦ Set.toFinite _) p

/-- **Subcritical bond regime (local)**: for $p < p_c$, `bondTheta` vanishes at every vertex. -/
theorem bondTheta_eq_zero_of_lt_bondCritProb (hconn : G.Connected) {v₀ : V} {p : unitInterval}
    (hp : (p : ℝ) < G.bondCritProb v₀) (v : V) : G.bondTheta p v = 0 := by
  obtain ⟨_, ⟨q, hq0, rfl⟩, hpq⟩ :=
    exists_lt_of_lt_csSup ((G.nonempty_bondTheta_eq_zero v₀).image _) hp
  have hv₀ : G.bondTheta p v₀ = 0 :=
    le_antisymm ((G.bondTheta_mono (Subtype.mk_le_mk.mpr hpq.le) v₀).trans hq0.le)
      measureReal_nonneg
  exact le_antisymm (not_lt.mp fun hv ↦ ((G.bondTheta_pos_iff hconn p v v₀).mp hv).ne' hv₀)
    measureReal_nonneg

/-- **Subcritical bond regime (global, `ℝ≥0∞`-valued)**. -/
theorem bondMeasure_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb (hconn : G.Connected) {v₀ : V}
    {p : unitInterval} (hp : (p : ℝ) < G.bondCritProb v₀) :
    G.bondMeasure p G.bondGlobalInfEvent = 0 := by
  rw [show G.bondGlobalInfEvent = ⋃ v : V, G.bondInfClusterEvent v by ext; simp]
  refine measure_iUnion_null fun v ↦ ?_
  have h0 := G.bondTheta_eq_zero_of_lt_bondCritProb hconn hp v
  rw [bondTheta_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top _ _)

/-- **Subcritical bond regime (global, `ℝ`-valued)**. -/
theorem bondMeasure_real_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb (hconn : G.Connected)
    {v₀ : V} {p : unitInterval} (hp : (p : ℝ) < G.bondCritProb v₀) :
    (G.bondMeasure p).real G.bondGlobalInfEvent = 0 := by
  simp [measureReal_def, G.bondMeasure_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb hconn hp]

/-- **Supercritical bond regime (local)**: for $p_c < p$, `bondTheta` is strictly positive. -/
theorem bondTheta_pos_of_bondCritProb_lt (hconn : G.Connected) {v₀ : V} {p : unitInterval}
    (hp : G.bondCritProb v₀ < (p : ℝ)) (v : V) : 0 < G.bondTheta p v :=
  (G.bondTheta_pos_iff hconn p v v₀).mpr <|
    lt_of_le_of_ne measureReal_nonneg fun h0 ↦
      hp.not_ge (le_csSup (G.bddAbove_image_bondTheta_eq_zero v₀) ⟨p, h0.symm, rfl⟩)

/-- **Supercritical bond regime (global, `ℝ`-valued)**. -/
theorem bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondCritProb_lt (hconn : G.Connected)
    {v₀ : V} {p : unitInterval} (hp : G.bondCritProb v₀ < (p : ℝ)) :
    (G.bondMeasure p).real G.bondGlobalInfEvent = 1 :=
  (G.bondMeasure_real_bondGlobalInfEvent_eq_zero_or_one p).resolve_left
    (lt_of_lt_of_le (G.bondTheta_pos_of_bondCritProb_lt hconn hp v₀)
      (measureReal_mono
        (show G.bondInfClusterEvent v₀ ⊆ G.bondGlobalInfEvent from fun _ hω ↦ ⟨v₀, hω⟩))).ne'

/-- **Supercritical bond regime (global, `ℝ≥0∞`-valued)**. -/
theorem bondMeasure_bondGlobalInfEvent_eq_one_of_bondCritProb_lt (hconn : G.Connected) {v₀ : V}
    {p : unitInterval} (hp : G.bondCritProb v₀ < (p : ℝ)) :
    G.bondMeasure p G.bondGlobalInfEvent = 1 := by
  have hreal := G.bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondCritProb_lt hconn hp
  exact (G.bondMeasure_bondGlobalInfEvent_eq_zero_or_one p).resolve_left fun h0 ↦ by
    simp [measureReal_def, h0] at hreal

end ZeroOneAndPhaseDichotomy

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- Positive witness on `⊤ : SimpleGraph (Fin 3)` at $p = 1/2$: strict FKG
supermultiplicativity. -/
theorem exists_nontrivial_strict_fkg_bondTwoPoint_witness :
    ∃ (G : SimpleGraph (Fin 3)) (p : unitInterval),
      G.Connected ∧ 0 < G.bondTwoPoint p 0 2 ∧ G.bondTwoPoint p 0 2 < 1 ∧
        G.bondTwoPoint p 0 1 * G.bondTwoPoint p 1 2 < G.bondTwoPoint p 0 2 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hconn : G.Connected := connected_top
  have hpos : 0 < G.bondTwoPoint half 0 2 := by
    have hle := G.pow_dist_le_bondTwoPoint half (hconn 0 2)
    rw [dist_top_of_ne (by decide), pow_one] at hle; norm_num [half] at hle; linarith
  have hlt1 : G.bondTwoPoint half 0 2 < 1 := by
    have hle := measureReal_mono (μ := G.bondMeasure half)
      (show G.bondConnEvent 0 2 ⊆ {(fun _ : G.edgeSet ↦ false)}ᶜ from
        fun _ hω hf ↦ (by simp : (fun _ : G.edgeSet ↦ false) ∉ G.bondConnEvent 0 2) (hf ▸ hω))
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _)] at hle
    have hsing_pos : 0 < (G.bondMeasure half).real {fun _ : G.edgeSet ↦ false} := by
      classical let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      rw [bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
      exact Finset.prod_pos fun _ _ ↦ by norm_num [half]
    linarith [G.bondTwoPoint_def half 0 2]
  let rot : G ≃g G := { toEquiv := Equiv.addRight 1, map_rel_iff' := by simp [G] }
  have hrot01 : G.bondTwoPoint half 1 2 = G.bondTwoPoint half 0 1 := rot.bondTwoPoint_eq half 0 1
  have hrot12 : G.bondTwoPoint half 2 0 = G.bondTwoPoint half 1 2 := rot.bondTwoPoint_eq half 1 2
  have hsym02 : G.bondTwoPoint half 0 2 = G.bondTwoPoint half 2 0 := by
    rw [bondTwoPoint_def, show G.bondConnEvent 0 2 = G.bondConnEvent 2 0 from
      Set.ext fun _ ↦ ⟨.symm, .symm⟩, ← bondTwoPoint_def]
  refine ⟨G, half, hconn, hpos, hlt1, ?_⟩
  rw [← hrot01, ← hrot12, ← hsym02]
  nlinarith

private def infiniteStarGraph : SimpleGraph (Option ℕ) :=
  ⟨fun a b ↦ (a = none ∧ b.isSome) ∨ (b = none ∧ a.isSome),
    ⟨fun _ _ h ↦ h.symm⟩, ⟨by rintro (_ | _) ⟨h, hs⟩ <;> simp_all⟩⟩

private lemma infiniteStarGraph_siteGlobalInfEvent_eq :
    infiniteStarGraph.siteGlobalInfEvent =
      {σ : Option ℕ → Bool | σ none = true ∧ {n : ℕ | σ (some n) = true}.Infinite} := by
  ext σ; simp only [mem_siteGlobalInfEvent, Set.mem_ofPred_eq]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨h0, hinf⟩ ↦ ⟨none, ?_⟩⟩
  · have h0 : σ none = true := by
      cases hnone : σ none
      · exfalso
        have hbot : infiniteStarGraph.siteOpenGraph σ = ⊥ := by
          ext a b; simp only [siteOpenGraph_adj, infiniteStarGraph, bot_adj, iff_false, not_and]
          rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp [hnone]
        exact hv ((Set.finite_singleton v).subset fun u ⟨_, hr⟩ ↦ by
          rw [hbot, reachable_bot] at hr; exact hr.symm)
      · rfl
    refine ⟨h0, fun hfin ↦ hv (((hfin.image Option.some).insert none).subset fun u hu ↦ ?_)⟩
    have hu_true := infiniteStarGraph.true_of_mem_siteCluster hu
    cases u
    · exact Set.mem_insert none _
    · exact Set.mem_insert_of_mem none ⟨_, hu_true, rfl⟩
  · refine (hinf.image (Option.some_injective ℕ).injOn).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨h0, (show (infiniteStarGraph.siteOpenGraph σ).Adj none (some n) from
      ⟨Or.inl ⟨rfl, rfl⟩, h0, hn⟩).reachable⟩

private lemma prob_infinite_true_nat_half :
    (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩).real
      {x : ℕ → Bool | {n : ℕ | x n = true}.Infinite} = 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Set (ℕ → Bool) := {x | {n : ℕ | x n = true}.Infinite}
  have hmB : MeasurableSet B := measurableSet_infinite_of_forall_mem fun n ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have hinv : ∀ x i b, setCoord x i b ∈ B ↔ x ∈ B := fun x i b ↦ by
    have hd : ∀ y : ℕ → Bool, ({n | y n = true} \ {i}).Infinite ↔ {n | y n = true}.Infinite :=
      fun _ ↦ ⟨fun h ↦ h.mono Set.sdiff_subset, fun h ↦ h.sdiff (Set.finite_singleton i)⟩
    simp only [B, Set.mem_ofPred_eq, ← hd (setCoord x i b), ← hd x]
    rw [show {n | setCoord x i b n = true} \ {i} = {n | x n = true} \ {i} from Set.ext fun _ ↦
      and_congr_left fun hni ↦ by simp only [Set.mem_ofPred_eq]; rw [setCoord_of_ne x b hni]]
  refine (bernoulliProdMeasure_real_eq_zero_or_one_of_setCoord_invariant (fun _ : ℕ ↦ half)
    hmB hinv).elim (fun h0 ↦ False.elim ?_) fun h1 ↦ by rwa [← bernoulliHomMeasure_def] at h1
  have hflip_map : (bernoulliHomMeasure ℕ half).map flipConfig = bernoulliHomMeasure ℕ half := by
    rw [map_flipConfig_bernoulliHomMeasure,
      show unitInterval.symm half = half by ext; simp [half]; norm_num]
  have hflip_prob : (bernoulliHomMeasure ℕ half).real (flipConfig ⁻¹' B) =
      (bernoulliHomMeasure ℕ half).real B := by
    rw [← map_measureReal_apply measurable_flipConfig hmB, hflip_map]
  have hcover : (Set.univ : Set (ℕ → Bool)) ⊆ B ∪ flipConfig ⁻¹' B := fun x _ ↦ by
    by_contra hnot
    have huniv : (Set.univ : Set ℕ) = {n | x n = true} ∪ {n | (!x n) = true} := by
      ext n; cases x n <;> simp
    exact Set.infinite_univ (huniv ▸ (Set.not_infinite.mp fun h ↦ hnot (Or.inl h)).union
      (Set.not_infinite.mp fun h ↦ hnot (Or.inr h)))
  have h1_le : (1 : ℝ) ≤ (bernoulliHomMeasure ℕ half).real (B ∪ flipConfig ⁻¹' B) := by
    simpa using measureReal_mono (μ := bernoulliHomMeasure ℕ half) hcover
  have hle_add := measureReal_union_le (μ := bernoulliHomMeasure ℕ half) B (flipConfig ⁻¹' B)
  rw [← bernoulliHomMeasure_def] at h0; linarith

/-- Negative sharpness witness on the countably infinite star graph $K_{1, \infty}$ (`Option
ℕ`) at
$p = 1/2$: dropping local finiteness makes the global site infinite-cluster event have probability
$1/2 \notin \{0, 1\}$. -/
theorem exists_non_locallyFinite_siteGlobalInfEvent_eq_half :
    ∃ (G : SimpleGraph (Option ℕ)) (p : unitInterval),
      G.Connected ∧ ¬(∀ x : Option ℕ, (G.neighborSet x).Finite) ∧
        (∀ n : ℕ, G.Adj none (some n)) ∧
        (G.siteMeasure p).real G.siteGlobalInfEvent = 1 / 2 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hadj_star : ∀ n : ℕ, infiniteStarGraph.Adj none (some n) := fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have hconn : infiniteStarGraph.Connected := Connected.mk fun a b ↦
    (by
      cases a with
      | none => exact Reachable.refl _
      | some n => exact (hadj_star n).symm.reachable :
        infiniteStarGraph.Reachable a none).trans
      (by cases b with | none => exact Reachable.refl _ | some n => exact (hadj_star n).reachable)
  refine ⟨infiniteStarGraph, half, hconn, fun hloc ↦ Set.infinite_range_of_injective
    (Option.some_injective ℕ) ((hloc none).subset (by rintro _ ⟨n, rfl⟩; exact hadj_star n)),
    hadj_star, ?_⟩
  let splitOpt : (Option ℕ → Bool) → Bool × (ℕ → Bool) := fun σ ↦ (σ none, fun n ↦ σ (some n))
  have hsplit_meas : Measurable splitOpt :=
    (measurable_pi_apply none).prodMk (Measurable.of_eval fun n ↦ measurable_pi_apply (some n))
  have hmap : (infiniteStarGraph.siteMeasure half).map splitOpt =
      (bernoulliMeasure true false half).prod (bernoulliHomMeasure ℕ half) := by
    rw [siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      TauCeti.MeasureTheory.Measure.infinitePi_map_none_some, ← bernoulliProdMeasure_def,
      ← bernoulliHomMeasure_def]
  have hmB : MeasurableSet {x : ℕ → Bool | {n : ℕ | x n = true}.Infinite} :=
    measurableSet_infinite_of_forall_mem fun n ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply n)
  rw [show infiniteStarGraph.siteGlobalInfEvent =
      splitOpt ⁻¹' (({true} : Set Bool) ×ˢ {x : ℕ → Bool | {n : ℕ | x n = true}.Infinite}) by
    rw [infiniteStarGraph_siteGlobalInfEvent_eq]; ext σ; simp [splitOpt],
    ← map_measureReal_apply hsplit_meas ((measurableSet_singleton true).prod hmB),
    hmap, measureReal_prod_prod, prob_infinite_true_nat_half, mul_one, measureReal_def,
    bernoulliMeasure_apply_of_mem_of_notMem half (measurableSet_singleton true) rfl (by simp)]
  norm_num [half]

end NonVacuityWitnesses

end SimpleGraph
