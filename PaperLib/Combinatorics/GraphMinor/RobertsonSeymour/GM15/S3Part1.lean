/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM15.Cited
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S6
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S12
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.DrawingOps
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.OArcCircuit
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialAccess
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM11.RadialChord
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.DiscSlope
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM14.S6c
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcTools
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.CutLift
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscUnion

/-!
# Graph Minors XV, Section 3: Rigidity

This file formalizes Section 3 ("Rigidity", pages 119–124) of N. Robertson and P. D. Seymour,
*Graph Minors. XV. Giant steps*, J. Combin. Theory Ser. B 68 (1996) 112–148:
- **Graph Minors XV, (3.1)** (`GM15Theorem31Statement`, page 119): characterization of dials in a
  rigid drawing with a tangle of order `≥ 3`.
- **Graph Minors XV, (3.2)** (`GM15Theorem32Statement`, page 119): gluing lemma for rigidity of a
  drawing in `Σ = Σ₁ ∪ Σ₂`.
- **Graph Minors XV, (3.3)** (`GM15Theorem33Statement`, page 120) and Claim (2) of its proof
  (`theorem_3_3_claim_2`, page 121): adding a crosscap in a region `Λ` of `H` using `φ` disjoint
  `η(H)`-paths whose ends are in order on `H ∩ bd(Λ)` and free with respect to `T`.
- **Graph Minors XV, (3.4)** (`GM15Theorem34Statement`, page 122): a drawing $H'$ that adds
  `k - 1` parallel paths across a region `Λ` of `H` has regions `r₁, r₂` with
  `d'(r₁, r₂) ≥ 2k - 6` and `d'({v_k}, {v_{2k}}) ≥ 2k - 8`. `GM15Theorem34DrawnStatement` is the
  same for paths of `G`, drawn first.
- **Graph Minors XV, (3.5)** (`GM15Theorem35Statement`, page 123): adding a handle between two
  distinct regions `Λ₁, Λ₂` of `H` using `φ` disjoint `η(H)`-paths.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM15

open Set Function Topology
open Graph SimpleGraph Hypergraph Surface GM06 GM09 GM10 GM11 GM14

universe u v w

/-- Statement of Graph Minors XV, (3.1) (page 119):
"Let $H$ be a rigid drawing in a surface $\Sigma$, and let $\mathscr{T}$ be a tangle in $H$ of
order $\ge 3$. Let $\Delta \subseteq \Sigma$ be a closed disc with $bd(\Delta) \cap U(H) \subseteq
V(H)$ and $|bd(\Delta) \cap V(H)| \le 2$. Then $(H \cap \Delta, H \cap \overline{\Sigma - \Delta})
\in \mathscr{T}$ if and only if $\Delta$ is a dial for $bd(\Delta)$." -/
def GM15Theorem31Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S]
    (H : Drawing S) (θ : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (Δ : Set S),
    IsClosedSurface S → ConnectedSpace S → IsRigid H → IsTangle H.toHypergraph θ T → 3 ≤ θ →
    IsClosedDisc Δ → subBd Δ ∩ H.U ⊆ H.V → (subBd Δ ∩ H.V).ncard ≤ 2 →
    (((H.interSet Δ).toHypergraph, (H.interSet (closure (univ \ Δ))).toHypergraph) ∈ T ↔
      IsDial H (subBd Δ) Δ)

/-- For a closed subset `K`, the vertex set of `H.interSet K` is `H.V ∩ K`. -/
theorem interSet_V_of_isClosed {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) {K : Set S} (hK : IsClosed K) :
    (H.interSet K).V = H.V ∩ K := by
  rw [Drawing.interSet, Drawing.span_V, Drawing.spanV]
  refine Subset.antisymm (union_subset inter_subset_left ?_)
    (fun x hx => Or.inl ⟨hx, hx.1⟩)
  refine iUnion₂_subset fun e he x hx => ⟨hx.2, ?_⟩
  exact hK.closure_subset_iff.mpr he.1.2 hx.1

/-- The edge set of `H.interSet K` is `{e ∈ H.E | e ⊆ K}`. -/
theorem interSet_E {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) (K : Set S) :
    (H.interSet K).E = {e ∈ H.E | e ⊆ K} := by
  rw [Drawing.interSet, Drawing.span_E]
  ext e
  exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

/-- In any drawing `Γ`, the ends of an edge `e ∈ Γ.E` in `Γ.toHypergraph` are `closure e ∩ Γ.V`. -/
theorem toHypergraph_ends_eq {S : Type w} [TopologicalSpace S] (Γ : Drawing S)
    {e : Set S} (he : e ∈ Γ.E) :
    Γ.toHypergraph.ends e = closure e ∩ Γ.V := by
  ext v
  simp only [Hypergraph.ends, mem_ofPred_eq, Drawing.toHypergraph, mem_inter_iff]
  exact ⟨fun ⟨_, hv, hve⟩ => ⟨hve, hv⟩, fun ⟨hve, hv⟩ => ⟨he, hv, hve⟩⟩

/-- Any subdrawing `Γ₁` of `Γ₂` induces a subhypergraph `Γ₁.toHypergraph ≤ Γ₂.toHypergraph`. -/
theorem toHypergraph_le_of_isSubdrawing {S : Type w} [TopologicalSpace S]
    {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) :
    Γ₁.toHypergraph ≤ Γ₂.toHypergraph := by
  refine ⟨h.1, h.2, fun e he => ?_⟩
  have he₁ : e ∈ Γ₁.E := he
  rw [toHypergraph_ends_eq Γ₂ (h.2 he₁), toHypergraph_ends_eq Γ₁ he₁, h.closure_inter_V he₁]

/-- For a closed subset `K`, `(H.interSet K).toHypergraph` is a subhypergraph of
`H.toHypergraph`. -/
theorem interSet_toHypergraph_le_of_isClosed {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) {K : Set S} (_hK : IsClosed K) :
    (H.interSet K).toHypergraph ≤ H.toHypergraph :=
  toHypergraph_le_of_isSubdrawing (Drawing.span_isSubdrawing H _ _)

/-- Monotonicity of `(H.interSet K).toHypergraph` with respect to closed sets `K₁ ⊆ K₂`. -/
theorem interSet_toHypergraph_mono_of_isClosed {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) {K₁ K₂ : Set S} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hsub : K₁ ⊆ K₂) :
    (H.interSet K₁).toHypergraph ≤ (H.interSet K₂).toHypergraph := by
  have hsubD : (H.interSet K₁).IsSubdrawing (H.interSet K₂) := by
    refine ⟨?_, ?_⟩
    · rw [interSet_V_of_isClosed H hK₁, interSet_V_of_isClosed H hK₂]
      exact inter_subset_inter_right _ hsub
    · rw [interSet_E, interSet_E]
      exact fun _ h => ⟨h.1, h.2.trans hsub⟩
  exact toHypergraph_le_of_isSubdrawing hsubD

private lemma isAcyclic_of_leaf {α : Type*} {K₁ K₂ : SimpleGraph α} {a w : α}
    (hleaf : ∀ x, K₂.Adj a x → x = w)
    (hsub : ∀ x y, x ≠ a → y ≠ a → K₂.Adj x y → K₁.Adj x y)
    (hAcyc : K₁.IsAcyclic) :
    K₂.IsAcyclic := by
  classical
  intro u c hc
  have ha_not : a ∉ c.support := by
    intro ha
    let p := c.rotate a ha
    have hp : p.IsCycle := hc.rotate ha
    have h1 : p.snd = w := hleaf _ (p.adj_snd hp.not_nil)
    have h2 : p.penultimate = w := hleaf _ (p.adj_penultimate hp.not_nil).symm
    exact hp.snd_ne_penultimate (h1.trans h2.symm)
  have hed : ∀ e ∈ c.edges, e ∈ K₁.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ≠ a := fun h => ha_not (h ▸ c.fst_mem_support_of_mem_edges he)
      have hy : y ≠ a := fun h => ha_not (h ▸ c.snd_mem_support_of_mem_edges he)
      exact hsub x y hx hy (c.adj_of_mem_edges he)
  exact hAcyc (c.transfer K₁ hed) (hc.transfer hed)

private lemma not_hasCircuit_of_edgeSet_empty {α β : Type*} {G : Hypergraph α β}
    (hE : G.edgeSet = ∅) :
    ¬ GM10.HasCircuit G := by
  rintro (⟨e, he, _⟩ | ⟨e₁, he₁, _⟩ | hacyc)
  · exact absurd he (hE ▸ notMem_empty e)
  · exact absurd he₁ (hE ▸ notMem_empty e₁)
  · apply hacyc
    have hbot : G.skeleton = ⊥ := by
      ext x y
      simp only [SimpleGraph.bot_adj, iff_false]
      rintro ⟨_, e, hx, _⟩
      exact notMem_empty e (hE ▸ G.edge_mem_of_inc hx)
    rw [hbot]
    exact SimpleGraph.isAcyclic_bot

private lemma not_hasCircuit_walkDrawing {S : Type w} [TopologicalSpace S] [T1Space S]
    (P : Drawing S) {u v : S} {W : GraphWalk P.toGraph u v} (hW : W.IsSimple) :
    ¬ GM10.HasCircuit (walkDrawing P W).toHypergraph := by
  induction W with
  | nil hu =>
    apply not_hasCircuit_of_edgeSet_empty
    change (walkDrawing P (GraphWalk.nil hu)).E = ∅
    rw [walkDrawing_E]
    simp
  | @cons a w _ e h r ih =>
    have hnd := List.nodup_cons.mp hW
    have ha_not : a ∉ r.support := hnd.1
    have ih' : ¬ GM10.HasCircuit (walkDrawing P r).toHypergraph := ih hnd.2
    have haw : a ≠ w := fun heq => ha_not (heq ▸ r.start_mem_support)
    set H₁ := (walkDrawing P r).toHypergraph
    set H₂ := (walkDrawing P (GraphWalk.cons h r)).toHypergraph
    have hle₁ : H₁ ≤ P.toHypergraph := toHypergraph_le_of_isSubdrawing
        (walkDrawing_isSubdrawing P r)
    have hle₂ : H₂ ≤ P.toHypergraph :=
      toHypergraph_le_of_isSubdrawing (walkDrawing_isSubdrawing P (GraphWalk.cons h r))
    have hE₁ : H₁.edgeSet = {f | f ∈ r.edges} := walkDrawing_E P r
    have hE₂ : H₂.edgeSet = {f | f ∈ e :: r.edges} := walkDrawing_E P (GraphWalk.cons h r)
    have hends_r : ∀ f ∈ r.edges, H₁.ends f = closure f ∩ P.V ∧ H₂.ends f = closure f ∩ P.V ∧
        closure f ∩ P.V ⊆ {x | x ∈ r.support} ∧ a ∉ closure f ∩ P.V := by
      intro f hf
      have hf₁ : f ∈ H₁.edgeSet := by rw [hE₁]; exact hf
      have hf₂ : f ∈ H₂.edgeSet := by rw [hE₂]; exact List.mem_cons_of_mem e hf
      have hfP : f ∈ P.E := hle₁.edgeSet_subset hf₁
      obtain ⟨x, y, hxy⟩ := (P.toGraph.edge_mem_iff_exists_isLink f).mp hfP
      have hsub : closure f ∩ P.V ⊆ {z | z ∈ r.support} := by
        rw [hxy.2.2.2]
        rintro z (rfl | hz)
        · exact r.left_mem_support_of_mem_edges hf hxy
        · rw [mem_singleton_iff.mp hz]
          exact r.left_mem_support_of_mem_edges hf hxy.symm
      refine ⟨(hle₁.ends_eq f hf₁).symm.trans (toHypergraph_ends_eq P hfP),
        (hle₂.ends_eq f hf₂).symm.trans (toHypergraph_ends_eq P hfP),
        hsub, fun ha => ha_not (hsub ha)⟩
    have he₂ : e ∈ H₂.edgeSet := by rw [hE₂]; exact List.mem_cons_self
    have hends_e : H₂.ends e = {a, w} := by
      rw [← hle₂.ends_eq e he₂, toHypergraph_ends_eq P h.1, h.2.2.2]
    rintro (⟨f, hf, hcard⟩ | ⟨f₁, hf₁, f₂, hf₂, hne, hcard⟩ | hacyc)
    · rw [hE₂, mem_ofPred_eq, List.mem_cons] at hf
      rcases hf with rfl | hf
      · rw [hends_e, Set.ncard_pair haw] at hcard
        omega
      · obtain ⟨he₁, he₂', _, _⟩ := hends_r f hf
        exact ih' (Or.inl ⟨f, by rw [hE₁]; exact hf, by rwa [he₁, ← he₂']⟩)
    · have hf₁' : f₁ = e ∨ f₁ ∈ r.edges := by rwa [hE₂, mem_ofPred_eq, List.mem_cons] at hf₁
      have hf₂' : f₂ = e ∨ f₂ ∈ r.edges := by rwa [hE₂, mem_ofPred_eq, List.mem_cons] at hf₂
      rcases hf₁' with rfl | hf₁' <;> rcases hf₂' with rfl | hf₂'
      · exact hne rfl
      · obtain ⟨_, he₂', _, ha_not_f⟩ := hends_r f₂ hf₂'
        have hsub : H₂.ends f₁ ∩ H₂.ends f₂ ⊆ {w} := by
          rw [hends_e, he₂']
          rintro z ⟨rfl | hzw, hzf⟩
          · exact (ha_not_f hzf).elim
          · exact hzw
        have hle := Set.ncard_le_ncard hsub (Set.finite_singleton w)
        rw [Set.ncard_singleton] at hle
        omega
      · obtain ⟨_, he₁', _, ha_not_f⟩ := hends_r f₁ hf₁'
        have hsub : H₂.ends f₁ ∩ H₂.ends f₂ ⊆ {w} := by
          rw [hends_e, he₁']
          rintro z ⟨hzf, rfl | hzw⟩
          · exact (ha_not_f hzf).elim
          · exact hzw
        have hle := Set.ncard_le_ncard hsub (Set.finite_singleton w)
        rw [Set.ncard_singleton] at hle
        omega
      · obtain ⟨he₁₁, he₁₂, _, _⟩ := hends_r f₁ hf₁'
        obtain ⟨he₂₁, he₂₂, _, _⟩ := hends_r f₂ hf₂'
        refine ih' (Or.inr (Or.inl ⟨f₁, by rw [hE₁]; exact hf₁', f₂, by rw [hE₁]; exact hf₂',
          hne, ?_⟩))
        rwa [he₁₁, he₂₁, ← he₁₂, ← he₂₂]
    · apply hacyc
      have hAcyc₁ : H₁.skeleton.IsAcyclic := by
        by_contra hnot
        exact ih' (Or.inr (Or.inr hnot))
      refine isAcyclic_of_leaf (K₁ := H₁.skeleton) (a := a) (w := w) ?_ ?_ hAcyc₁
      · intro x ⟨hax, f, hfa, hfx⟩
        have hf : f ∈ H₂.edgeSet := H₂.edge_mem_of_inc hfa
        rw [hE₂, mem_ofPred_eq, List.mem_cons] at hf
        rcases hf with rfl | hf
        · have hx : x ∈ H₂.ends f := hfx
          rw [hends_e] at hx
          rcases hx with rfl | hxw
          · exact (hax rfl).elim
          · exact mem_singleton_iff.mp hxw
        · obtain ⟨_, he₂', _, ha_not_f⟩ := hends_r f hf
          have ha' : a ∈ H₂.ends f := hfa
          rw [he₂'] at ha'
          exact (ha_not_f ha').elim
      · intro x y hx hy ⟨hxy, f, hfx, hfy⟩
        have hf : f ∈ H₂.edgeSet := H₂.edge_mem_of_inc hfx
        rw [hE₂, mem_ofPred_eq, List.mem_cons] at hf
        rcases hf with rfl | hf
        · have hx' : x ∈ H₂.ends f := hfx
          have hy' : y ∈ H₂.ends f := hfy
          rw [hends_e] at hx' hy'
          have hxw : x = w := mem_singleton_iff.mp (hx'.resolve_left hx)
          have hyw : y = w := mem_singleton_iff.mp (hy'.resolve_left hy)
          exact (hxy (hxw.trans hyw.symm)).elim
        · obtain ⟨he₁', he₂', _, _⟩ := hends_r f hf
          have hx' : x ∈ H₁.ends f := by
            have : x ∈ H₂.ends f := hfx
            rwa [he₁', ← he₂']
          have hy' : y ∈ H₁.ends f := by
            have : y ∈ H₂.ends f := hfy
            rwa [he₁', ← he₂']
          exact ⟨hxy, f, hx', hy'⟩

/-- A path drawing `P` (`P.IsPathBetween u v`) has no circuit in `P.toHypergraph`. -/
theorem not_hasCircuit_of_isPathBetween {S : Type w} [TopologicalSpace S] [T1Space S]
    {P : Drawing S} {u v : S} (hP : P.IsPathBetween u v) :
    ¬ GM10.HasCircuit P.toHypergraph := by
  obtain ⟨W, hW, hV, hE⟩ := hP
  have hEq : P = walkDrawing P W :=
    Drawing.ext_of_V_E (hV.trans (walkDrawing_V P W).symm) (hE.trans (walkDrawing_E P W).symm)
  rw [hEq]
  exact not_hasCircuit_walkDrawing P hW

/-- For any dial `Δ` for `F, H` with `F ∩ H.U ⊆ H.V`, `H ∩ Δ` has no circuit. -/
theorem not_hasCircuit_of_isDial {S : Type w} [TopologicalSpace S] [T1Space S]
    {H : Drawing S} {F Δ : Set S} (hU : F ∩ H.U ⊆ H.V) (hDial : IsDial H F Δ) :
    ¬ GM10.HasCircuit (H.interSet Δ).toHypergraph := by
  rcases hDial.2.2 with hsub | ⟨u, v, _, _, hPath⟩
  · apply not_hasCircuit_of_edgeSet_empty
    change (H.interSet Δ).E = ∅
    rw [interSet_E]
    ext e
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro he heΔ
    obtain ⟨_, hdV, heU, ⟨x, hxe⟩⟩ := GM14.PaintingOrDrawing.edge_props (Γ := .drawing H) he
    exact Set.disjoint_left.mp hdV hxe (hU ⟨hsub ⟨heΔ hxe, heU hxe⟩, heU hxe⟩)
  · exact not_hasCircuit_of_isPathBetween hPath

/-- For a closed subset `K` with `subBd K ∩ H.U ⊆ H.V`, `H ∩ K` and `H ∩ closure(Σ - K)` form a
separation of `H` of order `|subBd K ∩ H.V|`. -/
theorem isSeparation_interSet_of_isClosed {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) {K : Set S} (hK : IsClosed K) (hU : subBd K ∩ H.U ⊆ H.V) :
    H.toHypergraph.IsSeparation (H.interSet K).toHypergraph
      (H.interSet (closure (univ \ K))).toHypergraph ∧
    separationOrder (H.interSet K).toHypergraph
      (H.interSet (closure (univ \ K))).toHypergraph = (subBd K ∩ H.V).ncard := by
  have hK' : IsClosed (closure (univ \ K)) := isClosed_closure
  have hle₁ := interSet_toHypergraph_le_of_isClosed H hK
  have hle₂ := interSet_toHypergraph_le_of_isClosed H hK'
  have hedge : ∀ e ∈ H.E, (e ⊆ K ∨ e ⊆ closure (univ \ K)) ∧ ¬ (e ⊆ K ∧ e ⊆ closure (univ \ K)) :=
      by
    intro e he
    obtain ⟨hp, hdV, heU, hne⟩ := GM14.PaintingOrDrawing.edge_props (Γ := .drawing H) he
    have hdfr : Disjoint e (frontier K) := by
      rw [← subBd_eq_frontier, Set.disjoint_left]
      intro x hxe hxbd
      exact Set.disjoint_left.mp hdV hxe (hU ⟨hxbd, heU hxe⟩)
    constructor
    · rcases GM14.subset_or_disjoint_of_frontier hK hp hdfr with hsub | hdisj
      · exact Or.inl hsub
      · refine Or.inr (Subset.trans ?_ subset_closure)
        intro x hxe
        exact ⟨mem_univ x, Set.disjoint_left.mp hdisj hxe⟩
    · rintro ⟨hsub₁, hsub₂⟩
      obtain ⟨x, hxe⟩ := hne
      have hxbd : x ∈ subBd K := ⟨subset_closure (hsub₁ hxe), hsub₂ hxe⟩
      exact Set.disjoint_left.mp hdV hxe (hU ⟨hxbd, heU hxe⟩)
  refine ⟨?_, ?_⟩
  · rw [isSeparation_iff_of_le hle₁ hle₂]
    refine ⟨?_, ?_, ?_⟩
    · ext v
      simp only [mem_union, Drawing.toHypergraph, interSet_V_of_isClosed H hK,
        interSet_V_of_isClosed H hK', mem_inter_iff]
      refine ⟨fun h => h.elim And.left And.left, fun hv => ?_⟩
      by_cases hvK : v ∈ K
      · exact Or.inl ⟨hv, hvK⟩
      · exact Or.inr ⟨hv, subset_closure ⟨mem_univ v, hvK⟩⟩
    · ext e
      simp only [mem_union, Drawing.toHypergraph, interSet_E, mem_ofPred_eq]
      exact ⟨fun h => h.elim And.left And.left,
        fun he => (hedge e he).1.elim (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩)⟩
    · ext e
      simp only [mem_inter_iff, Drawing.toHypergraph, interSet_E, mem_ofPred_eq,
        mem_empty_iff_false, iff_false, not_and]
      intro h₁ _ h₂
      exact (hedge e h₁.1).2 ⟨h₁.2, h₂⟩
  · have hinter : ((H.interSet K).toHypergraph ∩
        (H.interSet (closure (univ \ K))).toHypergraph).vertexSet = subBd K ∩ H.V := by
      ext v
      simp only [inter_vertexSet, mem_inter_iff, Drawing.toHypergraph,
        interSet_V_of_isClosed H hK, interSet_V_of_isClosed H hK', subBd, hK.closure_eq]
      tauto
    rw [separationOrder, hinter]

/-- **Graph Minors XV, (3.1)** (page 119):
In a rigid drawing `H` in a connected closed surface `Σ` with a tangle `T` of order `≥ 3`, for any
closed disc `Δ ⊆ Σ` with `bd(Δ) ∩ U(H) ⊆ V(H)` and `|bd(Δ) ∩ V(H)| ≤ 2`,
`(H ∩ Δ, H ∩ closure(Σ - Δ)) ∈ T` if and only if `Δ` is a dial for `bd(Δ)`. -/
theorem theorem_3_1_proof : GM15Theorem31Statement.{w} := by
  intro S _ _ H θ T Δ hS hConn hRigid hT hθ hΔ hU hV
  obtain ⟨hsep, hord⟩ := isSeparation_interSet_of_isClosed H hΔ.isClosed hU
  constructor
  · intro hAB
    have hbd_eq : subBd Δ = discBd Δ := IsClosedDisc.subBd_eq_discBd hS hΔ
    have hOArc : IsOArc (subBd Δ) := hbd_eq ▸ hΔ.isOArc_discBd
    obtain ⟨Δ', hDial'⟩ := hRigid (subBd Δ) hOArc hU hV
    by_cases hEq : Δ = Δ'
    · subst hEq
      exact hDial'
    · exfalso
      have hΔ' : IsClosedDisc Δ' := hDial'.1
      have hbd' : subBd Δ' = subBd Δ := hDial'.2.1
      have hdiscBd_eq : discBd Δ = discBd Δ' := by
        rw [← hbd_eq, ← hbd', IsClosedDisc.subBd_eq_discBd hS hΔ']
      have hcov : Δ ∪ Δ' = univ := GM14.cover_of_discBd_eq hS hΔ hΔ' hdiscBd_eq hEq
      have hsub : closure (univ \ Δ) ⊆ Δ' := by
        refine hΔ'.isClosed.closure_subset_iff.mpr (fun x hx => ?_)
        have hx' : x ∈ Δ ∪ Δ' := hcov ▸ mem_univ x
        exact hx'.resolve_left hx.2
      have hle : (H.interSet (closure (univ \ Δ))).toHypergraph ≤ (H.interSet Δ').toHypergraph :=
        interSet_toHypergraph_mono_of_isClosed H isClosed_closure hΔ'.isClosed hsub
      have hcircB : GM10.HasCircuit (H.interSet (closure (univ \ Δ))).toHypergraph :=
        GM10.theorem_2_10_proof hT hθ hAB
      exact not_hasCircuit_of_isDial hU hDial' (hcircB.mono hle)
  · intro hDial
    have hord' : separationOrder (H.interSet (closure (univ \ Δ))).toHypergraph
        (H.interSet Δ).toHypergraph < θ := by
      rw [separationOrder_comm, hord]
      omega
    rcases hT.axiom1 hsep.symm hord' with hBA | hAB
    · exfalso
      exact not_hasCircuit_of_isDial hU hDial (GM10.theorem_2_10_proof hT hθ hBA)
    · exact hAB

/-- Statement of Graph Minors XV, (3.2) (pages 119–120):
"Let $\Sigma$ be a surface with $bd(\Sigma) = \emptyset$, and let $\Sigma_1, \Sigma_2 \subseteq
\Sigma$ be surfaces with $\Sigma_1 \cup \Sigma_2 = \Sigma$ and $\Sigma_1 \cap \Sigma_2 =
bd(\Sigma_1) = bd(\Sigma_2)$. Let $H$ be a drawing in $\Sigma$ with $\Sigma_1 \cap \Sigma_2
\subseteq U(H)$, and let $X \subseteq V(H) \cap \Sigma_1 \cap \Sigma_2$. Let $\hat{\Sigma}_1$ be a
surface with $\Sigma_1 \subseteq \hat{\Sigma}_1$ and $bd(\hat{\Sigma}_1) = \emptyset$, such that
each O-arc in $bd(\Sigma_1)$ bounds an open disc in $\hat{\Sigma}_1$ disjoint from $\Sigma_1$
(thus, $\hat{\Sigma}_1$ is obtained from $\Sigma_1$ by “pasting” a disc onto each O-arc in
$bd(\Sigma_1)$). Suppose that ...
(i) if $r$ is a region of $H$ in $\Sigma$ and $r \subseteq \Sigma_1$, there is at most one
component $F$ of $\Sigma_1 \cap \Sigma_2$ with $\bar{r} \cap F \ne \emptyset$
(ii) for every $O$-arc $F \subseteq \hat{\Sigma}_1$, with $F \cap U(H) \subseteq V(H)$ and $|F
\cap V(H)| \le 2$, there is a dial $\Delta \subseteq \hat{\Sigma}_1$ for $F, H \cap \Sigma_1$ with
$|X \cap \Delta| \le |F \cap V(H)|$
(iii) for every $O$-arc $F \subseteq \Sigma_2$ with $F \cap U(H) \subseteq V(H)$ and $|F \cap
V(H)| \le 2$, there is a dial $\Delta \subseteq \Sigma_2$ for $F, H$
(iv) if $F \subseteq \Sigma_2$ is a line with ends $u, v \in \Sigma_1 \cap \Sigma_2 \cap V(H)$ and
is otherwise disjoint from $U(H)$, and $P$ is a path of $H \cap \Sigma_1 \cap \Sigma_2$ with ends
$u, v$ and with $|V(P) \cap X| \le 2$, then the $O$-arc $U(P) \cup F$ bounds an open disc in
$\Sigma_2$ disjoint from $U(H)$.
Then $H$ is rigid in $\Sigma$." -/
def GM15Theorem32Statement : Prop :=
  ∀ {S : Type w} [TopologicalSpace S] [T2Space S]
    {S_hat : Type w} [TopologicalSpace S_hat] [T2Space S_hat]
    {t : ℕ} (C : Fin t → Set S) (P₁ P₂ : Set S) (ι : P₁ → S_hat) (D : Fin t → Set S_hat)
    (H : Drawing S) (H₁ : Drawing S_hat) (X : Set S),
    GM12.IsCappedSplit C P₁ P₂ ι D →
    GM12.IsCappedDrawing ι H H₁ →
    P₁ ∩ P₂ ⊆ H.U →
    X ⊆ H.V ∩ (P₁ ∩ P₂) →
    (∀ r ∈ H.R, r ⊆ P₁ → ∀ i j : Fin t,
      (closure r ∩ C i).Nonempty → (closure r ∩ C j).Nonempty → i = j) →
    (∀ F : Set S_hat, IsOArc F → F ∩ H₁.U ⊆ H₁.V → (F ∩ H₁.V).ncard ≤ 2 →
      ∃ Δ : Set S_hat, IsDial H₁ F Δ ∧ ((ι '' ((↑) ⁻¹' X)) ∩ Δ).ncard ≤ (F ∩ H₁.V).ncard) →
    (∀ F : Set S, F ⊆ P₂ → IsOArc F → F ∩ H.U ⊆ H.V → (F ∩ H.V).ncard ≤ 2 →
      ∃ Δ : Set S, Δ ⊆ P₂ ∧ IsDial H F Δ) →
    (∀ (F : Set S) (u v : S) (P : Drawing S),
      F ⊆ P₂ → u ∈ (P₁ ∩ P₂) ∩ H.V → v ∈ (P₁ ∩ P₂) ∩ H.V →
      IsLineWithEnds F u v → F ∩ H.U ⊆ {u, v} →
      P.IsSubdrawing (H.interSet (P₁ ∩ P₂)) → P.IsPathBetween u v →
      (P.V ∩ X).ncard ≤ 2 →
      ∃ U₀ : Set S, IsOpenDisc U₀ ∧ IsClosedDisc (closure U₀) ∧ U₀ ⊆ P₂ ∧
        subBd U₀ = P.U ∪ F ∧ Disjoint U₀ H.U) →
    IsRigid H

/-- Monotonicity of `H.interSet K` as a subdrawing with respect to closed sets `K₁ ⊆ K₂`. -/
theorem interSet_isSubdrawing_of_isClosed {S : Type w} [TopologicalSpace S] [T1Space S]
    (H : Drawing S) {K₁ K₂ : Set S} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hsub : K₁ ⊆ K₂) :
    (H.interSet K₁).IsSubdrawing (H.interSet K₂) := by
  refine ⟨?_, ?_⟩
  · rw [interSet_V_of_isClosed H hK₁, interSet_V_of_isClosed H hK₂]
    exact inter_subset_inter_right _ hsub
  · rw [interSet_E, interSet_E]
    exact fun _ h => ⟨h.1, h.2.trans hsub⟩

lemma isPathBetween_symm {S : Type*} [TopologicalSpace S] {P : Drawing S} {a b : S}
    (hP : P.IsPathBetween a b) : P.IsPathBetween b a := by
  obtain ⟨W, hW, hV, hE⟩ := hP
  refine ⟨W.reverse, hW.reverse, ?_, ?_⟩
  · rw [hV]; ext x; simp [GraphWalk.support_reverse]
  · rw [hE]; ext e; simp [GraphWalk.edges_reverse]

lemma ends_mem_of_isLineWithEnds {S : Type*} [TopologicalSpace S]
    {B : Set S} {u v : S} (hB : IsLineWithEnds B u v) : u ∈ B ∧ v ∈ B := by
  obtain ⟨ψ, hψ0, hψ1⟩ := hB
  exact ⟨hψ0 ▸ (ψ 0).property, hψ1 ▸ (ψ 1).property⟩

lemma isPreconnected_of_isLineWithEnds {S : Type*} [TopologicalSpace S]
    {B : Set S} {u v : S} (hB : IsLineWithEnds B u v) : IsPreconnected B := by
  obtain ⟨ψ, _, _⟩ := hB
  have hEq : B = range (fun s : unitInterval => (ψ s).val) := by
    ext x
    exact ⟨fun hx => ⟨ψ.symm ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (ψ s).property⟩
  rw [hEq]
  exact isPreconnected_range (continuous_subtypeVal.comp ψ.continuous)

lemma isCompact_of_isLineWithEnds {S : Type*} [TopologicalSpace S]
    {B : Set S} {u v : S} (hB : IsLineWithEnds B u v) : IsCompact B := by
  obtain ⟨ψ, _, _⟩ := hB
  have hEq : B = range (fun s : unitInterval => (ψ s).val) := by
    ext x
    exact ⟨fun hx => ⟨ψ.symm ⟨x, hx⟩, by simp⟩, fun ⟨s, hs⟩ => hs ▸ (ψ s).property⟩
  rw [hEq]
  exact isCompact_range (continuous_subtypeVal.comp ψ.continuous)

lemma isLineWithEnds_image_of_leftInvOn {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {B : Set S} {u v : S} (hB : IsLineWithEnds B u v) {f : S → T} {f' : T → S}
    (hf : ContinuousOn f B) (hf' : ContinuousOn f' (f '' B)) (hl : LeftInvOn f' f B) :
    IsLineWithEnds (f '' B) (f u) (f v) := by
  obtain ⟨e, he⟩ := exists_homeomorph_image hf hf' hl
  obtain ⟨ψ, hψ0, hψ1⟩ := hB
  exact ⟨ψ.trans e, (he (ψ 0)).trans (congr_arg f hψ0), (he (ψ 1)).trans (congr_arg f hψ1)⟩

lemma eq_of_isLineWithEnds_subset {S : Type*} [TopologicalSpace S] {B L : Set S} {u v : S}
    (hB : IsLineWithEnds B u v) (hL : IsLineWithEnds L u v) (hsub : B ⊆ L) :
    B = L := by
  refine Subset.antisymm hsub (fun x hx => ?_)
  obtain ⟨ψ, hψ0, hψ1⟩ := hB
  obtain ⟨φ, hφ0, hφ1⟩ := hL
  let α : unitInterval → unitInterval := fun s => φ.symm ⟨(ψ s).val, hsub (ψ s).property⟩
  have hα : Continuous α :=
    φ.symm.continuous.comp ((continuous_subtypeVal.comp ψ.continuous).subtype_mk _)
  have hα0 : α 0 = 0 := by
    apply φ.injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hψ0.trans hφ0.symm)
  have hα1 : α 1 = 1 := by
    apply φ.injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (hψ1.trans hφ1.symm)
  have hmem0 : (0 : unitInterval) ∈ range α := ⟨0, hα0⟩
  have hmem1 : (1 : unitInterval) ∈ range α := ⟨1, hα1⟩
  have ht : φ.symm ⟨x, hx⟩ ∈ Icc (0 : unitInterval) 1 :=
    ⟨(φ.symm ⟨x, hx⟩).property.1, (φ.symm ⟨x, hx⟩).property.2⟩
  obtain ⟨s, hs⟩ := (isPreconnected_range hα).ordConnected.out hmem0 hmem1 ht
  have hφs : φ (α s) = ⟨x, hx⟩ := by rw [hs, Homeomorph.apply_symm_apply]
  have hψs : (ψ s).val = x := by
    have h1 : (φ (α s)).val = (ψ s).val := by
      simp only [α, Homeomorph.apply_symm_apply]
    exact h1.symm.trans (congr_arg Subtype.val hφs)
  exact hψs ▸ (ψ s).property

lemma not_isOArc_subset_isLineWithEnds {S : Type*} [TopologicalSpace S]
    {J L : Set S} {u v : S} (hJ : IsOArc J) (hL : IsLineWithEnds L u v) (hsub : J ⊆ L) :
    False := by
  obtain ⟨φ, _, _⟩ := hL
  obtain ⟨γ⟩ := hJ
  let g : Circle → ℝ := fun z => (φ.symm ⟨(γ z).val, hsub (γ z).property⟩).val
  have hg : Continuous g :=
    continuous_subtypeVal.comp (φ.symm.continuous.comp
      ((continuous_subtypeVal.comp γ.continuous).subtype_mk _))
  refine GM11.not_injective_circle_real hg fun z₁ z₂ h => ?_
  have h1 := congr_arg Subtype.val (congr_arg φ (Subtype.ext h))
  simp only [Homeomorph.apply_symm_apply] at h1
  exact γ.injective (Subtype.ext h1)

open Classical in
/-- The map `S → S_hat` that sends a point `x ∈ P₁` to `ι x` and every other point to `ι p₀`. -/
noncomputable def cappedFwd {S S_hat : Type*} (P₁ : Set S) (ι : P₁ → S_hat) (p₀ : P₁)
    (x : S) : S_hat :=
  if hx : x ∈ P₁ then ι ⟨x, hx⟩ else ι p₀

open Classical in
/-- An inverse of the embedding `ι` on its range: it sends `ι x` to the point `x` of `S`, and every
point outside the range of `ι` to `p₀`. -/
noncomputable def cappedInv {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    (P₁ : Set S) (ι : P₁ → S_hat) (hEmb : IsEmbedding ι) (p₀ : P₁) (y : S_hat) : S :=
  if hy : y ∈ range ι then (hEmb.toHomeomorph.symm ⟨y, hy⟩).val else p₀.val

private lemma cappedFwd_apply_of_mem {S S_hat : Type*} {P₁ : Set S} {ι : P₁ → S_hat} {p₀ : P₁}
    {x : S} (hx : x ∈ P₁) : cappedFwd P₁ ι p₀ x = ι ⟨x, hx⟩ := by
  unfold cappedFwd
  split_ifs
  rfl

private lemma cappedInv_apply_of_mem {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    {P₁ : Set S} {ι : P₁ → S_hat} {hEmb : IsEmbedding ι} {p₀ : P₁}
    {y : S_hat} (hy : y ∈ range ι) :
    cappedInv P₁ ι hEmb p₀ y = (hEmb.toHomeomorph.symm ⟨y, hy⟩).val := by
  unfold cappedInv
  split_ifs
  rfl

lemma mapsTo_cappedFwd {S S_hat : Type*} {P₁ : Set S} {ι : P₁ → S_hat} {p₀ : P₁} :
    MapsTo (cappedFwd P₁ ι p₀) P₁ (range ι) :=
  fun x hx => by rw [cappedFwd_apply_of_mem hx]; exact mem_range_self (⟨x, hx⟩ : P₁)

lemma mapsTo_cappedInv {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    {P₁ : Set S} {ι : P₁ → S_hat} {hEmb : IsEmbedding ι} {p₀ : P₁} :
    MapsTo (cappedInv P₁ ι hEmb p₀) (range ι) P₁ :=
  fun y hy => by rw [cappedInv_apply_of_mem hy]; exact (hEmb.toHomeomorph.symm ⟨y, hy⟩).property

lemma leftInvOn_cappedInv {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    {P₁ : Set S} {ι : P₁ → S_hat} {hEmb : IsEmbedding ι} {p₀ : P₁} :
    LeftInvOn (cappedInv P₁ ι hEmb p₀) (cappedFwd P₁ ι p₀) P₁ := by
  intro x hx
  have hfx : cappedFwd P₁ ι p₀ x ∈ range ι := mapsTo_cappedFwd hx
  rw [cappedInv_apply_of_mem hfx]
  have hsub : (⟨cappedFwd P₁ ι p₀ x, hfx⟩ : range ι) = hEmb.toHomeomorph ⟨x, hx⟩ := by
    ext; exact cappedFwd_apply_of_mem hx
  rw [hsub, Homeomorph.symm_apply_apply]

lemma leftInvOn_cappedFwd {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    {P₁ : Set S} {ι : P₁ → S_hat} {hEmb : IsEmbedding ι} {p₀ : P₁} :
    LeftInvOn (cappedFwd P₁ ι p₀) (cappedInv P₁ ι hEmb p₀) (range ι) := by
  intro y hy
  have hgy : cappedInv P₁ ι hEmb p₀ y ∈ P₁ := mapsTo_cappedInv hy
  rw [cappedFwd_apply_of_mem hgy]
  have hsub : (⟨cappedInv P₁ ι hEmb p₀ y, hgy⟩ : P₁) = hEmb.toHomeomorph.symm ⟨y, hy⟩ := by
    ext; exact cappedInv_apply_of_mem hy
  exact congr_arg Subtype.val
    ((congr_arg hEmb.toHomeomorph hsub).trans (Homeomorph.apply_symm_apply _ _))

lemma continuousOn_cappedFwd {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    {P₁ : Set S} {ι : P₁ → S_hat} (hEmb : IsEmbedding ι) (p₀ : P₁) :
    ContinuousOn (cappedFwd P₁ ι p₀) P₁ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : P₁.domRestrict (cappedFwd P₁ ι p₀) = ι := by
    ext x; exact cappedFwd_apply_of_mem x.property
  rw [hEq]
  exact hEmb.continuous

lemma continuousOn_cappedInv {S S_hat : Type*} [TopologicalSpace S] [TopologicalSpace S_hat]
    {P₁ : Set S} {ι : P₁ → S_hat} (hEmb : IsEmbedding ι) (p₀ : P₁) :
    ContinuousOn (cappedInv P₁ ι hEmb p₀) (range ι) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (range ι).domRestrict (cappedInv P₁ ι hEmb p₀) =
      Subtype.val ∘ hEmb.toHomeomorph.symm := by
    ext y; exact cappedInv_apply_of_mem y.property
  rw [hEq]
  exact continuous_subtypeVal.comp hEmb.toHomeomorph.symm.continuous

lemma cappedFwd_image_eq_of_subset {S S_hat : Type*} {P₁ : Set S} {ι : P₁ → S_hat}
    {p₀ : P₁} {A : Set S} (hA : A ⊆ P₁) :
    cappedFwd P₁ ι p₀ '' A = ι '' ((↑) ⁻¹' A) := by
  ext y
  constructor
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨⟨x, hA hxA⟩, hxA, (cappedFwd_apply_of_mem (hA hxA)).symm⟩
  · rintro ⟨⟨x, hxP⟩, hxA, rfl⟩
    exact ⟨x, hxA, cappedFwd_apply_of_mem hxP⟩

lemma cappedFwd_image_inter_P₁ {S S_hat : Type*} {P₁ : Set S} {ι : P₁ → S_hat}
    {p₀ : P₁} (A : Set S) :
    cappedFwd P₁ ι p₀ '' (A ∩ P₁) = ι '' ((↑) ⁻¹' A) := by
  rw [cappedFwd_image_eq_of_subset inter_subset_right]
  ext y
  simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
  exact ⟨fun ⟨x, hxP, ⟨hxA, _⟩, hy⟩ => ⟨x, hxP, hxA, hy⟩,
    fun ⟨x, hxP, hxA, hy⟩ => ⟨x, hxP, ⟨hxA, hxP⟩, hy⟩⟩

private lemma walk_transfer_of_image {S S_hat : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace S_hat] [T2Space S_hat]
    {K : Set S_hat} (hK : IsCompact K)
    {f : S → S_hat} {g : S_hat → S}
    (hg : ContinuousOn g K) (hf : ContinuousOn f (g '' K))
    (hl : LeftInvOn f g K)
    {Q_hat : Drawing S_hat} {Q : Drawing S}
    (hU_sub : Q_hat.U ⊆ K) (hU : Q.U = g '' Q_hat.U) (hV : Q.V = g '' Q_hat.V) :
    Q.E = image g '' Q_hat.E ∧
    ∀ {u_hat v_hat : S_hat} (W_hat : GraphWalk Q_hat.toGraph u_hat v_hat),
      ∃ W : GraphWalk Q.toGraph (g u_hat) (g v_hat),
        W.support = W_hat.support.map g ∧
        W.edges = W_hat.edges.map (image g) := by
  have hinj : InjOn g K := hl.injOn
  have hUV : Q.U \ Q.V = g '' (Q_hat.U \ Q_hat.V) := by
    rw [hU, hV]
    ext x
    constructor
    · rintro ⟨⟨y, hyU, rfl⟩, hyV⟩
      exact ⟨y, ⟨hyU, fun h => hyV ⟨y, h, rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hyU, hyV⟩, rfl⟩
      refine ⟨⟨y, hyU, rfl⟩, ?_⟩
      rintro ⟨z, hzV, hzy⟩
      exact hyV (hinj (Q_hat.V_subset_U.trans hU_sub hzV) (hU_sub hyU) hzy ▸ hzV)
  have hUV_sub : Q_hat.U \ Q_hat.V ⊆ K := sdiff_subset.trans hU_sub
  have hE : Q.E = image g '' Q_hat.E := by
    change arcComponentsIn (Q.U \ Q.V) = image g '' arcComponentsIn (Q_hat.U \ Q_hat.V)
    rw [hUV]
    exact GM11.arcComponentsIn_image (hg.mono hUV_sub)
      (hf.mono (image_mono hUV_sub)) (hl.mono hUV_sub)
  refine ⟨hE, ?_⟩
  have hLink : ∀ {e_hat : Set S_hat} {x_hat y_hat : S_hat},
      Q_hat.toGraph.IsLink e_hat x_hat y_hat →
      Q.toGraph.IsLink (g '' e_hat) (g x_hat) (g y_hat) := by
    rintro e_hat x_hat y_hat ⟨he_hat, hx_hat, hy_hat, hcl_hat⟩
    have he_sub : e_hat ⊆ K :=
      (GM14.PaintingOrDrawing.edge_props (Γ := .drawing Q_hat) he_hat).2.2.1.trans hU_sub
    have hcl_sub : closure e_hat ⊆ K := hK.isClosed.closure_subset_iff.mpr he_sub
    have hcl_comp : IsCompact (closure e_hat) := hK.of_isClosed_subset isClosed_closure hcl_sub
    have hcl_img : g '' closure e_hat = closure (g '' e_hat) :=
      image_closure_of_isCompact hcl_comp (hg.mono hcl_sub)
    refine ⟨hE ▸ mem_image_of_mem (image g) he_hat,
      hV ▸ mem_image_of_mem g hx_hat, hV ▸ mem_image_of_mem g hy_hat, ?_⟩
    rw [← hcl_img, hV, ← hinj.image_inter hcl_sub (Q_hat.V_subset_U.trans hU_sub), hcl_hat]
    simp [image_insert_eq]
  intro u_hat v_hat W_hat
  induction W_hat with
  | @nil v₀ hu =>
    have hgu : g v₀ ∈ V(Q.toGraph) := by
      change g v₀ ∈ Q.V
      rw [hV]
      exact mem_image_of_mem g hu
    exact ⟨GraphWalk.nil hgu, rfl, rfl⟩
  | @cons a w _ e h r ih =>
    obtain ⟨W', hs', he'⟩ := ih
    refine ⟨GraphWalk.cons (hLink h) W', ?_, ?_⟩
    · simp [GraphWalk.support_cons, hs']
    · simp [GraphWalk.edges, he']

lemma isPathBetween_of_image {S S_hat : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace S_hat] [T2Space S_hat]
    {K : Set S_hat} (hK : IsCompact K)
    {f : S → S_hat} {g : S_hat → S}
    (hg : ContinuousOn g K) (hf : ContinuousOn f (g '' K))
    (hl : LeftInvOn f g K)
    {Q_hat : Drawing S_hat} {Q : Drawing S} {u_hat v_hat : S_hat}
    (hU_sub : Q_hat.U ⊆ K) (hU : Q.U = g '' Q_hat.U) (hV : Q.V = g '' Q_hat.V)
    (hPath : Q_hat.IsPathBetween u_hat v_hat) :
    Q.IsPathBetween (g u_hat) (g v_hat) := by
  obtain ⟨hE, hWalk⟩ := walk_transfer_of_image hK hg hf hl hU_sub hU hV
  obtain ⟨W_hat, hW_hat, hV_hat, hE_hat⟩ := hPath
  obtain ⟨W, hs, he⟩ := hWalk W_hat
  have hinj : InjOn g K := hl.injOn
  have hsupp_sub : ∀ x ∈ W_hat.support, x ∈ K := by
    intro x hx
    have hxV : x ∈ Q_hat.V := by rw [hV_hat]; exact hx
    exact hU_sub (Q_hat.V_subset_U hxV)
  refine ⟨W, ?_, ?_, ?_⟩
  · unfold GraphWalk.IsSimple
    rw [hs]
    exact hW_hat.map_on fun x hx y hy hxy => hinj (hsupp_sub x hx) (hsupp_sub y hy) hxy
  · rw [hV, hV_hat, hs]
    ext x
    simp [List.mem_map]
  · rw [hE, hE_hat, he]
    ext e
    simp [List.mem_map]

private lemma halfEdges_nonempty_of_isOArc {S : Type*} [TopologicalSpace S] [T2Space S]
    {Γ : Drawing S} {γ : Set S → unitInterval → S} (hγ : GM11.EdgePar Γ γ)
    {J : Set S} (hJ : IsOArc J) (hJU : J ⊆ Γ.U) {x : S} (hxJ : x ∈ J) (hxV : x ∈ Γ.V) :
    (GM11.halfEdges Γ γ x).Nonempty := by
  by_contra hne
  have hno : ∀ g ∈ Γ.E, x ∉ closure g := by
    intro g hg hxg
    obtain ⟨b, hb⟩ := GM11.exists_end_eq hγ hg hxV hxg
    exact hne ⟨(g, b), hg, hb⟩
  have hcl : IsClosed (Γ.U \ {x}) := by
    have heq : Γ.U \ {x} = (Γ.V \ {x}) ∪ ⋃ g ∈ Γ.E, closure g := by
      ext y
      rw [Γ.U_eq]
      constructor
      · rintro ⟨hy | hy, hyx⟩
        · exact Or.inl ⟨hy, hyx⟩
        · exact Or.inr hy
      · rintro (⟨hy, hyx⟩ | hy)
        · exact ⟨Or.inl hy, hyx⟩
        · refine ⟨Or.inr hy, fun h => ?_⟩
          obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.mp hy
          exact hno g hg (mem_singleton_iff.mp h ▸ hyg)
    rw [heq]
    exact (Γ.finite_V.subset sdiff_subset).isClosed.union
      (Γ.finite_edges.isClosed_biUnion fun _ _ => isClosed_closure)
  have hJx_sub : J \ {x} ⊆ Γ.U \ {x} := sdiff_subset_sdiff hJU Subset.rfl
  have hcl_sub : closure (J \ {x}) ⊆ Γ.U \ {x} := hcl.closure_subset_iff.mpr hJx_sub
  have hx_not_cl : x ∉ closure (J \ {x}) := fun hxcl => (hcl_sub hxcl).2 rfl
  have hJ_conn : IsPreconnected J := by
    obtain ⟨φ⟩ := hJ
    have hEq : J = range (fun z : Circle => (φ z).val) := by
      ext y
      exact ⟨fun hy => ⟨φ.symm ⟨y, hy⟩, by simp⟩, fun ⟨z, hz⟩ => hz ▸ (φ z).property⟩
    rw [hEq]
    exact isPreconnected_range (continuous_subtypeVal.comp φ.continuous)
  have hJ_cov : J ⊆ (closure (J \ {x}))ᶜ ∪ ({x} : Set S)ᶜ := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx; exact Or.inl hx_not_cl
    · exact Or.inr hyx
  obtain ⟨w, hwJ, hw_not⟩ :=
    ((GM11.infinite_of_isOArc hJ).sdiff (finite_singleton x)).nonempty
  obtain ⟨y, hyJ, hy_not_cl, hy_ne⟩ :=
    hJ_conn (closure (J \ {x}))ᶜ ({x} : Set S)ᶜ
      isClosed_closure.isOpen_compl isClosed_singleton.isOpen_compl hJ_cov
      ⟨x, hxJ, hx_not_cl⟩ ⟨w, hwJ, hw_not⟩
  exact hy_not_cl (subset_closure ⟨hyJ, hy_ne⟩)

lemma exists_chord_in_cappingDisc {S_hat : Type*} [TopologicalSpace S_hat] [T2Space S_hat]
    (hS_hat : IsClosedSurface S_hat) {H₁ : Drawing S_hat} {D_i : Set S_hat}
    (hOpen : IsOpenDisc D_i) (hDisj : Disjoint D_i H₁.U)
    (hOArc : IsOArc (subBd D_i)) (hBdU : subBd D_i ⊆ H₁.U)
    {u' v' : S_hat} (hu' : u' ∈ subBd D_i ∩ H₁.V) (hv' : v' ∈ subBd D_i ∩ H₁.V)
    (huv' : u' ≠ v') :
    ∃ L_D : Set S_hat, IsLineWithEnds L_D u' v' ∧ L_D \ {u', v'} ⊆ D_i := by
  have : LocallyConnectedSpace S_hat := IsClosedSurface.locallyConnectedSpace hS_hat
  have hConn : IsPreconnected D_i := hOpen.isPathConnected.isConnected.isPreconnected
  obtain ⟨x₀, hx₀⟩ : D_i.Nonempty := by
    obtain ⟨φ⟩ := hOpen.2
    exact ⟨(φ ⟨0, by simp [OpenUnitDisc]⟩).val, (φ _).property⟩
  have : Nonempty S_hat := ⟨x₀⟩
  obtain ⟨r, hr, hx₀r⟩ := GM11.exists_region_of_notMem (Γ := H₁) (disjoint_left.mp hDisj hx₀)
  have hDr : D_i ⊆ r := GM11.subset_region hr hConn hDisj hx₀ hx₀r
  obtain ⟨_, hclD⟩ := isOpen_disjoint_subBd_and_closure_eq hOpen.1
  have hrD : r ⊆ D_i := by
    have hdis_fr : Disjoint r (frontier (closure D_i)) := by
      refine disjoint_left.mpr fun y hyr hyfr => ?_
      exact GM11.region_subset hr hyr (hBdU (subBd_eq_frontier D_i ▸ frontier_closure_subset hyfr))
    have hr_cl : r ⊆ closure D_i :=
      GM14.subset_of_disjoint_frontier (GM11.region_isPreconnected hr) isClosed_closure
        hdis_fr hx₀r (subset_closure hx₀)
    intro y hyr
    rcases hclD ▸ hr_cl hyr with hyD | hyBd
    · exact hyD
    · exact (GM11.region_subset hr hyr (hBdU hyBd)).elim
  have hR : D_i ∈ H₁.R := Subset.antisymm hDr hrD ▸ hr
  obtain ⟨γ, hγ⟩ := GM11.exists_edgePar H₁
  have hne_u : (GM11.halfEdges H₁ γ u').Nonempty :=
    halfEdges_nonempty_of_isOArc hγ hOArc hBdU hu'.1 hu'.2
  have hne_v : (GM11.halfEdges H₁ γ v').Nonempty :=
    halfEdges_nonempty_of_isOArc hγ hOArc hBdU hv'.1 hv'.2
  obtain ⟨g₁, hg₁, hg₁0, hg₁p⟩ :=
    GM11.exists_access hS_hat H₁ hγ hu'.2 hne_u hR hu'.1.1
  obtain ⟨g₂, hg₂, hg₂0, hg₂p⟩ :=
    GM11.exists_access hS_hat H₁ hγ hv'.2 hne_v hR hv'.1.1
  have hu'_not_D : u' ∉ D_i := fun h => disjoint_left.mp hDisj h (H₁.V_subset_U hu'.2)
  obtain ⟨a, ha_cont, ha_inj, ha0, ha1, hap, -⟩ :=
    GM11.exists_chord hOpen.isPathConnected huv' hu'_not_D hg₁ hg₂ hg₁0 hg₂0 hg₁p hg₂p
  refine ⟨range a, ha0 ▸ ha1 ▸ GM11.isLine_range ha_cont ha_inj, ?_⟩
  rintro z ⟨⟨t, rfl⟩, hzt⟩
  have ht0 : t ≠ 0 := fun h => hzt (Or.inl (by rw [← ha0, h]))
  have ht1 : t ≠ 1 := fun h => hzt (Or.inr (by rw [mem_singleton_iff, ← ha1, h]))
  exact hap t ht0 ht1

end PaperLib.GraphMinor.GM15
end
