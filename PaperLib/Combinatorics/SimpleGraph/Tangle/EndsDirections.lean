module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays

/-!
# Ends, Directions, Dominating Vertices, and Finite Edge Cuts

Under standard Lean axioms, infrastructure for infinite simple graphs connecting Mathlib's
inverse-limit directions
`SimpleGraph.end` with Halin--Diestel combinatorial graph ends `SimpleGraph.GraphEnd`, together
with dominating vertices of ends and the characterization of pairs of vertices separated by no
finite edge cut via infinitely many edge-disjoint paths.

## Main declarations

* Component and direction API:
  `SimpleGraph.ComponentCompl.connected_induce_supp`,
  `SimpleGraph.ComponentCompl.exists_walk_mem`,
  `SimpleGraph.ComponentCompl.exists_walk_avoiding`,
  `SimpleGraph.ComponentCompl.exists_path_mem`,
  `SimpleGraph.ComponentCompl.mem_of_reachable_induce`,
  `SimpleGraph.ComponentCompl.mem_of_walk_avoiding`,
  `SimpleGraph.ComponentCompl.eq_of_cofinite_supp`,
  `SimpleGraph.«end».component`, `SimpleGraph.«end».component_def`,
  `SimpleGraph.«end».hom_component`, `SimpleGraph.«end».component_subset_of_subset`,
  `SimpleGraph.«end».component_infinite`, `SimpleGraph.«end».apply_eq_of_cofinite_supp`,
  `SimpleGraph.«end».ext`, `SimpleGraph.«end».ext_iff`,
  `SimpleGraph.«end».component_eq_of_subset`, `SimpleGraph.«end».component_subset_of_disjoint`
* Diestel--Kühn direction theorem:
  `SimpleGraph.GraphEnd.toEnd`, `SimpleGraph.GraphEnd.toEnd_def`,
  `SimpleGraph.GraphEnd.toEnd_component`, `SimpleGraph.GraphEnd.toEnd_injective`,
  `SimpleGraph.GraphEnd.toEnd_surjective`, `SimpleGraph.graphEndEquivEnd`,
  `SimpleGraph.graphEndEquivEnd_apply`, `SimpleGraph.graphEndEquivEnd_symm_apply`,
  `SimpleGraph.toEnd_graphEndEquivEnd_symm`, `SimpleGraph.endComponent_graphEndEquivEnd_symm`
* Dominating vertices of an end:
  `SimpleGraph.GraphEnd.dominatingVertices`, `SimpleGraph.GraphEnd.dominatingVertices_def`,
  `SimpleGraph.GraphEnd.mem_dominatingVertices_iff`,
  `SimpleGraph.GraphEnd.exists_notMem_union_endComponent_of_notMem_dominatingVertices`,
  `SimpleGraph.GraphEnd.infinite_neighbors_in_endComponent_of_mem_dominatingVertices`,
  `SimpleGraph.GraphEnd.infinite_neighbors_of_mem_dominatingVertices`,
  `SimpleGraph.GraphEnd.dominatingVertices_eq_empty_of_locallyFinite`,
  `SimpleGraph.dominatingVertices_completeGraph_nat`,
  `SimpleGraph.notMem_dominatingVertices_hasseIntPosRay`
* Edge cuts and edge-disjoint paths:
  `SimpleGraph.cutEdgeSet`, `SimpleGraph.cutEdgeSet_def`, `SimpleGraph.mem_cutEdgeSet_iff`,
  `SimpleGraph.cutEdgeSet_comm`, `SimpleGraph.IsCut`, `SimpleGraph.isCut_def`,
  `SimpleGraph.isCut_iff`, `SimpleGraph.IsCut.symm`, `SimpleGraph.IsCut.mem_or_mem`,
  `SimpleGraph.IsCut.notMem_right_of_mem_left`, `SimpleGraph.IsCut.mem_right_iff_notMem_left`,
  `SimpleGraph.IsCut.exists_mem_of_walk`, `SimpleGraph.isCut_completeGraph_fin2`,
  `SimpleGraph.not_isCut_empty_completeGraph_fin2`,
  `SimpleGraph.exists_walk_avoiding_of_same_side_finite_cut`,
  `SimpleGraph.exists_edge_disjoint_paths_of_same_side_finite_cut`,
  `SimpleGraph.exists_edge_disjoint_paths_iff_same_side_finite_cut`

## References

* Violeta Mar, Gustavo Boska, *Describing ends and tangles (and their edge variants) through
  Boolean algebras and functors*, arXiv:2606.17201 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Complement-Component and Direction API -/

section ComponentComplAndEnd

variable {V : Type u} {G : SimpleGraph V}

/-- Every component of $G - K$ induces a connected subgraph of $G$. -/
theorem ComponentCompl.connected_induce_supp {K : Set V} (C : G.ComponentCompl K) :
    (G.induce (C : Set V)).Connected := by
  have hne : Nonempty (C : Set V) := let ⟨v, hv⟩ := C.nonempty; ⟨⟨v, hv⟩⟩
  refine (connected_iff _).mpr ⟨?_, hne⟩
  rintro ⟨u, hu⟩ ⟨w, hw⟩
  obtain ⟨huK, hcu⟩ := hu
  obtain ⟨hwK, hcw⟩ := hw
  obtain ⟨p⟩ := ConnectedComponent.exact (hcu.trans hcw.symm)
  suffices ∀ {a b : (Kᶜ : Set V)} (q : (G.induce Kᶜ).Walk a b) (ha : (a : V) ∈ C)
      (hb : (b : V) ∈ C), (G.induce (C : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
    this p ⟨huK, hcu⟩ ⟨hwK, hcw⟩
  intro a b q
  induction q with
  | nil => intro ha hb; exact Reachable.refl _
  | cons hadj q ih =>
    rename_i x y z
    intro hx hz
    have hy : (y : V) ∈ C := ComponentCompl.mem_of_adj x.val y.val hx y.property hadj
    exact (Adj.reachable (show (G.induce (C : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj)).trans
      (ih hy hz)

/-- Any two vertices in the same component $C$ of $G - K$ are joined by a walk whose vertices
all lie in $C$. -/
theorem ComponentCompl.exists_walk_mem {K : Set V} {C : G.ComponentCompl K} {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∈ C := by
  obtain ⟨q⟩ := C.connected_induce_supp ⟨u, hu⟩ ⟨v, hv⟩
  let ι : G.induce (C : Set V) →g G := { toFun := Subtype.val, map_rel' := id }
  refine ⟨q.map ι, fun x hx ↦ ?_⟩
  rw [Walk.support_map] at hx
  obtain ⟨⟨y, hy⟩, -, rfl⟩ := List.mem_map.mp hx
  exact hy

/-- Any two vertices in the same component $C$ of $G - K$ are joined by a walk avoiding $K$. -/
theorem ComponentCompl.exists_walk_avoiding {K : Set V} {C : G.ComponentCompl K} {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ K := by
  obtain ⟨p, hp⟩ := C.exists_walk_mem hu hv
  exact ⟨p, fun x hx ↦ C.notMem_of_mem (hp x hx)⟩

/-- Any two vertices in the same component $C$ of $G - K$ are joined by a simple path whose
vertices all lie in $C$. -/
theorem ComponentCompl.exists_path_mem {K : Set V} {C : G.ComponentCompl K} {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ C := by
  classical
  obtain ⟨p, hp⟩ := C.exists_walk_mem hu hv
  exact ⟨p.toPath, p.toPath.property, fun x hx ↦ hp x (Walk.support_toPath_subset_support p hx)⟩

/-- Reachability in `G.induce Kᶜ` preserves membership in a component of $G - K$. -/
theorem ComponentCompl.mem_of_reachable_induce {K : Set V} {C : G.ComponentCompl K} {u v : V}
    (huK : u ∉ K) (hvK : v ∉ K) (hu : u ∈ C)
    (h : (G.induce Kᶜ).Reachable ⟨u, huK⟩ ⟨v, hvK⟩) : v ∈ C :=
  ⟨hvK, (ConnectedComponent.eq.mpr h.symm).trans hu.choose_spec⟩

/-- A walk avoiding $K$ starting in a component $C$ of $G - K$ stays inside $C$. -/
theorem ComponentCompl.mem_of_walk_avoiding {K : Set V} {C : G.ComponentCompl K} {u v : V}
    (hu : u ∈ C) (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∉ K) : v ∈ C := by
  induction p with
  | nil => exact hu
  | cons hadj q ih =>
    rename_i a b c
    have hbK : b ∉ K := hp b (by simp)
    exact ih (ComponentCompl.mem_of_adj a b hu hbK hadj)
      (fun x hx ↦ hp x (by simp [hx]))

/-- If the complement of a component $C$ in $K^c$ is finite, then every infinite component of
$G - K$ equals $C$. -/
theorem ComponentCompl.eq_of_cofinite_supp {K : Set V} {C D : G.ComponentCompl K}
    (hC : (Kᶜ \ (C : Set V)).Finite) (hD : (D : Set V).Infinite) : D = C := by
  by_contra hne
  have hsub : (D : Set V) ⊆ Kᶜ \ (C : Set V) := fun v hv ↦
    ⟨D.notMem_of_mem hv, fun hvC ↦
      Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hne) hv hvC⟩
  exact hD (hC.subset hsub)

/-- The connected component of $G - X$ chosen by a direction `d : G.end` at a finite vertex
set $X$. -/
def «end».component (d : G.end) (X : Finset V) : G.ComponentCompl (X : Set V) :=
  d.val (.op X)

/-- Definitional expansion of `SimpleGraph.«end».component`. -/
lemma «end».component_def (d : G.end) (X : Finset V) :
    «end».component d X = d.val (.op X) := rfl

/-- Monotonicity of a direction under inclusion of finite vertex sets: the bonding map sends
`«end».component d Y` to `«end».component d X` whenever `X ⊆ Y`. -/
theorem «end».hom_component (d : G.end) {X Y : Finset V} (h : X ⊆ Y) :
    («end».component d Y).hom (Finset.coe_subset.mpr h) = «end».component d X :=
  d.property (CategoryTheory.opHomOfLE h)

/-- Inclusion of component supports chosen by a direction: if `X ⊆ Y`, then
`«end».component d Y ⊆ «end».component d X`. -/
theorem «end».component_subset_of_subset (d : G.end) {X Y : Finset V} (h : X ⊆ Y) :
    («end».component d Y : Set V) ⊆ («end».component d X : Set V) :=
  (ComponentCompl.hom_eq_iff_le _ _ _).mp («end».hom_component d h)

/-- Every component selected by a direction `d : G.end` is infinite. -/
theorem «end».component_infinite (d : G.end) (X : Finset V) :
    («end».component d X : Set V).Infinite :=
  («end».component d X).infinite_iff_in_all_ranges.mpr fun L h ↦
    ⟨«end».component d L, «end».hom_component d h⟩

/-- If $C$ is a cofinite component of $G - X$, then every direction selects $C$ at $X$. -/
theorem «end».apply_eq_of_cofinite_supp (d : G.end) (X : Finset V)
    {C : G.ComponentCompl (X : Set V)} (hC : ((X : Set V)ᶜ \ (C : Set V)).Finite) :
    «end».component d X = C :=
  ComponentCompl.eq_of_cofinite_supp hC («end».component_infinite d X)

/-- Two directions coincide iff they select the same component at every finite vertex set. -/
theorem «end».ext_iff {d₁ d₂ : G.end} :
    d₁ = d₂ ↔ ∀ X : Finset V, «end».component d₁ X = «end».component d₂ X := by
  refine ⟨fun h X ↦ h ▸ rfl, fun h ↦ Subtype.ext (funext fun K ↦ ?_)⟩
  exact h K.unop

/-- Extensionality for directions `SimpleGraph.end`. -/
@[ext] theorem «end».ext {d₁ d₂ : G.end}
    (h : ∀ X : Finset V, «end».component d₁ X = «end».component d₂ X) : d₁ = d₂ :=
  «end».ext_iff.mpr h

/-- If a direction's component at $Y$ is contained in a component $C$ of $G - X$, then the
direction selects $C$ at $X$. -/
theorem «end».component_eq_of_subset (d : G.end) {X Y : Finset V}
    {C : G.ComponentCompl (X : Set V)} (h : («end».component d Y : Set V) ⊆ (C : Set V)) :
    «end».component d X = C := by
  classical
  obtain ⟨v, hv⟩ := («end».component d (X ∪ Y)).nonempty
  have hvX : v ∈ «end».component d X :=
    «end».component_subset_of_subset d Finset.subset_union_left hv
  have hvY : v ∈ «end».component d Y :=
    «end».component_subset_of_subset d Finset.subset_union_right hv
  exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨v, hvX, h hvY⟩)

/-- If a direction's component at $Y$ is disjoint from a finite set $X$, then it is contained in
the direction's component at $X$. -/
theorem «end».component_subset_of_disjoint (d : G.end) {X Y : Finset V}
    (hdisj : Disjoint («end».component d Y : Set V) (X : Set V)) :
    («end».component d Y : Set V) ⊆ («end».component d X : Set V) := by
  obtain ⟨v, hv⟩ := («end».component d Y).nonempty
  have hvX : v ∉ (X : Set V) := Set.disjoint_left.mp hdisj hv
  have hsub : («end».component d Y : Set V) ⊆ (G.componentComplMk hvX : Set V) := by
    intro w hw
    obtain ⟨p, hp⟩ := («end».component d Y).exists_walk_mem hv hw
    exact ComponentCompl.mem_of_walk_avoiding (G.componentComplMk_mem hvX) p
      (fun x hx ↦ Set.disjoint_left.mp hdisj (hp x hx))
  rw [«end».component_eq_of_subset d hsub]
  exact hsub

end ComponentComplAndEnd

/-! ### 2. Diestel--Kühn Direction Theorem -/

section DiestelKuhn

variable {V : Type u} {G : SimpleGraph V}

/-- The canonical map from combinatorial graph ends `G.GraphEnd` to inverse-limit directions
`G.end`. -/
noncomputable def GraphEnd.toEnd (ω : G.GraphEnd) : G.end :=
  ⟨fun K ↦ ω.endComponent K.unop.finite_toSet, by
    intro L K f
    have hKL : K.unop ⊆ L.unop := CategoryTheory.le_of_op_hom f
    induction ω using GraphEnd.ind with
    | h r =>
      change (r.endComponent L.unop.finite_toSet).hom (Finset.coe_subset.mpr hKL) =
        r.endComponent K.unop.finite_toSet
      rw [ComponentCompl.hom_eq_iff_not_disjoint, Set.not_disjoint_iff]
      obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent L.unop.finite_toSet
      obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent K.unop.finite_toSet
      exact ⟨r.val (max N₁ N₂), hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩⟩

/-- Definitional expansion of `SimpleGraph.GraphEnd.toEnd`. -/
lemma GraphEnd.toEnd_def (ω : G.GraphEnd) (K : (Finset V)ᵒᵖ) :
    ω.toEnd.val K = ω.endComponent K.unop.finite_toSet := rfl

@[simp, grind =] lemma GraphEnd.toEnd_component (ω : G.GraphEnd) (X : Finset V) :
    «end».component ω.toEnd X = ω.endComponent X.finite_toSet := rfl

/-- Distinct combinatorial graph ends induce distinct directions. -/
theorem GraphEnd.toEnd_injective : Function.Injective (GraphEnd.toEnd (G := G)) := by
  intro ω₁ ω₂ h
  rw [GraphEnd.eq_iff_endComponent_eq]
  intro K hK
  have hX : «end».component ω₁.toEnd hK.toFinset = «end».component ω₂.toEnd hK.toFinset :=
    congrArg (fun d : G.end ↦ «end».component d hK.toFinset) h
  have hcoe : (hK.toFinset : Set V) = K := hK.coe_toFinset
  revert hX
  generalize hK.toFinset = X at hcoe ⊢
  subst hcoe
  exact id

/-- Vertices that cannot be separated from a direction `d : G.end` by any finite vertex set. -/
private def directionDominating (d : G.end) : Set V :=
  {v : V | ∀ X : Finset V, v ∈ (X : Set V) ∪ («end».component d X : Set V)}

/-- Extract a ray from an extending chain of simple paths starting at a common basepoint whose
lengths grow at least linearly. -/
private lemma exists_ray_of_pathChain {w : ℕ → V} (Q : ∀ n, G.Walk (w 0) (w n))
    (hpath : ∀ n, (Q n).IsPath) (hlen : ∀ n, n ≤ (Q n).length)
    (hext : ∀ n i, i ≤ (Q n).length → (Q (n + 1)).getVert i = (Q n).getVert i) :
    ∃ r : G.Ray,
      (∀ n i, i ≤ (Q n).length → r.val i = (Q n).getVert i) ∧
      (∀ n, r.val (Q n).length = w n) := by
  have hlen_le : ∀ k, (Q k).length ≤ (Q (k + 1)).length := by
    intro k
    by_contra hlt
    push Not at hlt
    have h1 := hext k (Q (k + 1)).length (le_of_lt hlt)
    have h2 := hext k ((Q (k + 1)).length + 1) hlt
    rw [Walk.getVert_length] at h1
    rw [Walk.getVert_of_length_le _ (Nat.le_succ _)] at h2
    have heq := h1.symm.trans h2
    rw [Walk.getVert_eq_support_getElem _ (le_of_lt hlt),
      Walk.getVert_eq_support_getElem _ hlt] at heq
    have := (List.Nodup.getElem_inj_iff (hpath k).support_nodup).mp heq
    omega
  have hmono : ∀ a b, a ≤ b → (Q a).length ≤ (Q b).length := by
    intro a b hab
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction t with
    | zero => exact le_rfl
    | succ t iht => exact iht.trans (hlen_le (a + t))
  have hext_le : ∀ {m n i}, m ≤ n → i ≤ (Q m).length →
      (Q n).getVert i = (Q m).getVert i := by
    intro m n i hmn hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction d with
    | zero => rfl
    | succ d ih =>
      exact (hext (m + d) i (hi.trans (hmono m (m + d) (Nat.le_add_right m d)))).trans ih
  let f : ℕ → V := fun i ↦ (Q i).getVert i
  have hf_eq : ∀ n i, i ≤ (Q n).length → f i = (Q n).getVert i := by
    intro n i hi
    rcases le_total i n with hin | hni
    · exact (hext_le hin (hlen i)).symm
    · exact hext_le hni hi
  have hinj : Function.Injective f := by
    intro i j hij
    let m := max i j
    have hi : i ≤ (Q m).length := (le_max_left i j).trans (hlen m)
    have hj : j ≤ (Q m).length := (le_max_right i j).trans (hlen m)
    rw [hf_eq m i hi, hf_eq m j hj,
      Walk.getVert_eq_support_getElem _ hi, Walk.getVert_eq_support_getElem _ hj] at hij
    exact (List.Nodup.getElem_inj_iff (hpath m).support_nodup).mp hij
  have hadj : ∀ i, G.Adj (f i) (f (i + 1)) := by
    intro i
    have hi : i < (Q (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hlen (i + 1))
    rw [hf_eq (i + 1) i (le_of_lt hi), hf_eq (i + 1) (i + 1) (hlen (i + 1))]
    exact Walk.adj_getVert_succ (Q (i + 1)) hi
  refine ⟨⟨f, isRay_iff.mpr ⟨hinj, hadj⟩⟩, hf_eq, fun n ↦ ?_⟩
  change f (Q n).length = w n
  rw [hf_eq n (Q n).length le_rfl, Walk.getVert_length]

/-- Truncate a simple path ending in a set `T` at its first vertex belonging to `T`. -/
private lemma exists_prefix_first_mem {u z : V} (P : G.Walk u z) (hP : P.IsPath)
    {T : Set V} (hz : z ∈ T) :
    ∃ (x : V) (P' : G.Walk u x),
      P'.IsPath ∧ x ∈ T ∧
      (∀ y ∈ P'.support, y ∈ P.support) ∧
      (∀ y ∈ P'.support, y ∈ T → y = x) := by
  classical
  induction P with
  | nil =>
    rename_i u₀
    exact ⟨u₀, .nil, .nil, hz, fun _ hy ↦ hy, fun y hy _ ↦ by simpa using hy⟩
  | cons hadj q ih =>
    rename_i a b c
    by_cases ha : a ∈ T
    · exact ⟨a, .nil, .nil, ha, fun y hy ↦ by simp_all, fun y hy _ ↦ by simpa using hy⟩
    · have hq : q.IsPath := hP.of_cons
      obtain ⟨x, q', hq', hxT, hsub, hfirst⟩ := ih hq hz
      have ha_notMem_q : a ∉ q.support := by
        have hnodup := hP.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      have ha_notMem_q' : a ∉ q'.support := fun h ↦ ha_notMem_q (hsub a h)
      refine ⟨x, q'.cons hadj, ?_, hxT, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨ha_notMem_q', hq'.support_nodup⟩
      · intro y hy
        rw [Walk.support_cons, List.mem_cons] at hy ⊢
        exact hy.imp_right (hsub y)
      · intro y hy hyT
        rw [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact absurd hyT ha
        · exact hfirst y hy' hyT

/-- Appending two simple paths whose intersection consists solely of their shared junction vertex
yields a simple path. -/
private lemma isPath_append_of_inter_eq_end {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun x hxp y hyq hxy ↦ ?_⟩
  subst hxy
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hyq
  have hxv : x = v := hinter x hxp hxq_mem
  subst hxv
  cases q with
  | nil => simp at hyq
  | cons _ q' =>
    have hnodup := hq.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 hyq

/-- Case 1 of the Diestel--Kühn theorem: if infinitely many vertices dominate `d : G.end`,
then `d` is induced by a ray. -/
private lemma toEnd_surjective_of_infinite_dominating (d : G.end)
    (hinf : (directionDominating d).Infinite) :
    ∃ r : G.Ray, r.toEnd.toEnd = d := by
  classical
  let w0 : V := hinf.nonempty.choose
  have hw0 : w0 ∈ directionDominating d := hinf.nonempty.choose_spec
  let State := { s : Σ v : V, G.Walk w0 v //
    s.1 ∈ directionDominating d ∧ s.2.IsPath }
  have hstep : ∀ s : State, ∃ s' : State,
      s.val.2.length + 1 ≤ s'.val.2.length ∧
      ∀ i, i ≤ s.val.2.length → s'.val.2.getVert i = s.val.2.getVert i := by
    rintro ⟨⟨v, Q⟩, hv, hQ⟩
    let S : Finset V := Q.support.toFinset
    obtain ⟨v', hv', hv'S⟩ := (hinf.sdiff S.finite_toSet).nonempty
    let A : Finset V := S.erase v
    have hv_mem : v ∈ «end».component d A := by
      rcases hv A with hvA | hvc
      · exact absurd (Finset.mem_coe.mp hvA) (Finset.notMem_erase v S)
      · exact hvc
    have hv'_mem : v' ∈ «end».component d A := by
      rcases hv' A with hv'A | hvc
      · exact absurd (Finset.mem_of_mem_erase (Finset.mem_coe.mp hv'A)) hv'S
      · exact hvc
    obtain ⟨P, hP_path, hP_mem⟩ := («end».component d A).exists_path_mem hv_mem hv'_mem
    have hQ' : (Q.append P).IsPath := by
      refine isPath_append_of_inter_eq_end hQ hP_path fun x hxQ hxP ↦ ?_
      by_contra hxv
      have hxA : x ∈ (A : Set V) := Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨hxv, List.mem_toFinset.mpr hxQ⟩)
      exact («end».component d A).notMem_of_mem (hP_mem x hxP) hxA
    have hne : v ≠ v' := fun heq ↦ hv'S (heq ▸ List.mem_toFinset.mpr Q.end_mem_support)
    have hpos : 1 ≤ P.length := by
      by_contra h0
      exact hne (Walk.eq_of_length_eq_zero (by omega : P.length = 0))
    refine ⟨⟨⟨v', Q.append P⟩, hv', hQ'⟩, ?_, fun i hi ↦ ?_⟩
    · change Q.length + 1 ≤ (Q.append P).length
      rw [Walk.length_append]
      omega
    · change (Q.append P).getVert i = Q.getVert i
      rw [Walk.getVert_append']
      simp [hi]
  let seq : ℕ → State := Nat.rec ⟨⟨w0, .nil⟩, hw0, .nil⟩ (fun _ s ↦ (hstep s).choose)
  have hlen : ∀ n, n ≤ (seq n).val.2.length := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (Nat.add_le_add_right ih 1).trans (hstep (seq n)).choose_spec.1
  have hext : ∀ n i, i ≤ (seq n).val.2.length →
      (seq (n + 1)).val.2.getVert i = (seq n).val.2.getVert i :=
    fun n i hi ↦ (hstep (seq n)).choose_spec.2 i hi
  obtain ⟨r, -, hr_end⟩ := exists_ray_of_pathChain (w := fun n ↦ (seq n).val.1)
    (fun n ↦ (seq n).val.2) (fun n ↦ (seq n).property.2) hlen hext
  refine ⟨r, «end».ext fun K ↦ ?_⟩
  rw [GraphEnd.toEnd_component, GraphEnd.endComponent_toEnd]
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent K.finite_toSet
  have hmem1 : (seq N).val.1 ∈ r.endComponent K.finite_toSet := by
    rw [← hr_end N]
    exact hN _ (hlen N)
  have hnotK : (seq N).val.1 ∉ (K : Set V) :=
    (r.endComponent K.finite_toSet).notMem_of_mem hmem1
  have hmem2 : (seq N).val.1 ∈ «end».component d K := by
    rcases (seq N).property.1 K with hK | hC
    · exact absurd hK hnotK
    · exact hC
  exact ComponentCompl.pairwise_disjoint.eq (Set.not_disjoint_iff.mpr ⟨_, hmem1, hmem2⟩)

/-- Cofinal separating sequence for a direction with finitely many dominating vertices: there is a
monotone sequence `X : ℕ → Finset V` with `v₀ ∈ «end».component d (X 0)` whose components have
empty intersection and are cofinal among all finite vertex sets. -/
private lemma exists_cofinal_seq_of_finite_dominating (d : G.end)
    (hfin : (directionDominating d).Finite) :
    ∃ X : ℕ → Finset V, Monotone X ∧
      (∀ w : V, ∃ n : ℕ, w ∉ «end».component d (X n)) ∧
      (∀ K : Finset V, ∃ N : ℕ,
        («end».component d (X N) : Set V) ⊆ («end».component d K : Set V)) := by
  classical
  let X₀ : Finset V := hfin.toFinset
  have hsep : ∀ u : V, u ∉ directionDominating d →
      ∃ S : Finset V, u ∉ (S : Set V) ∧ u ∉ («end».component d S : Set V) := by
    intro u hu
    simpa only [directionDominating, Set.mem_ofPred_eq, not_forall, Set.mem_union, not_or] using hu
  let sepSet : V → Finset V := fun u ↦
    if h : u ∉ directionDominating d then (hsep u h).choose else ∅
  have hsep_notMem : ∀ u, u ∉ directionDominating d →
      u ∉ (sepSet u : Set V) ∧ u ∉ («end».component d (sepSet u) : Set V) := by
    intro u hu
    have hsep_eq : sepSet u = (hsep u hu).choose := by dsimp only [sepSet]; split_ifs; rfl
    rw [hsep_eq]
    exact (hsep u hu).choose_spec
  obtain ⟨v₀, hv₀⟩ := («end».component d X₀).nonempty
  let Xseq : ℕ → Finset V := Nat.rec X₀ fun k acc ↦
    match k with | 0 => insert v₀ X₀ | _ + 1 => acc ∪ (acc \ X₀).biUnion sepSet
  have hXseq_mono : Monotone Xseq := monotone_nat_of_le_succ fun n ↦ by
    cases n with
    | zero => exact Finset.subset_insert v₀ X₀
    | succ _ => exact Finset.subset_union_left
  have hcomp_anti : ∀ {m n}, m ≤ n →
      («end».component d (Xseq n) : Set V) ⊆ («end».component d (Xseq m) : Set V) :=
    fun hmn ↦ «end».component_subset_of_subset d (hXseq_mono hmn)
  have hno_adj : ∀ n {u w : V}, u ∈ Xseq (n + 1) \ X₀ →
      w ∈ «end».component d (Xseq (n + 2)) → ¬ G.Adj u w := by
    intro n u w hu hw hadj
    have hu_notDom : u ∉ directionDominating d :=
      fun hdom ↦ (Finset.mem_sdiff.mp hu).2 (hfin.mem_toFinset.mpr hdom)
    have hsub : sepSet u ⊆ Xseq (n + 2) :=
      (Finset.subset_biUnion_of_mem sepSet hu).trans Finset.subset_union_right
    have hu_sep := hsep_notMem u hu_notDom
    exact hu_sep.2 (ComponentCompl.mem_of_adj w u
      («end».component_subset_of_subset d hsub hw) hu_sep.1 hadj.symm)
  have hinter_empty : ∀ w : V, ∃ n : ℕ, w ∉ «end».component d (Xseq n) := by
    intro w; by_contra hall; push Not at hall
    obtain ⟨p, hp⟩ := («end».component d X₀).exists_walk_mem hv₀ (hall 0)
    let I : Set V := ⋂ n : ℕ, («end».component d (Xseq n) : Set V)
    have hv₀_notI : v₀ ∉ I := fun hvI ↦ («end».component d (Xseq 1)).notMem_of_mem
      (Set.mem_iInter.mp hvI 1) (Finset.mem_coe.mpr (Finset.mem_insert_self v₀ X₀))
    obtain ⟨e, he_darts, he_fst, he_snd⟩ :=
      p.exists_boundary_dart Iᶜ hv₀_notI (not_not.mpr (Set.mem_iInter.mpr hall))
    have he_sndI : e.snd ∈ I := not_not.mp he_snd
    obtain ⟨n, hn⟩ := not_forall.mp (Set.mem_iInter.not.mp he_fst)
    have he_fst_mem_Xn : e.fst ∈ Xseq n := Classical.byContradiction fun hnot ↦
      hn (ComponentCompl.mem_of_adj e.snd e.fst (Set.mem_iInter.mp he_sndI n)
        (Finset.mem_coe.not.mpr hnot) e.adj.symm)
    have he_fst_notX₀ : e.fst ∉ X₀ := Finset.mem_coe.not.mp ((«end».component d X₀).notMem_of_mem
      (hp e.fst (p.dart_fst_mem_support_of_mem_darts he_darts)))
    cases n with
    | zero => exact he_fst_notX₀ he_fst_mem_Xn
    | succ m =>
      exact hno_adj m (Finset.mem_sdiff.mpr ⟨he_fst_mem_Xn, he_fst_notX₀⟩)
        (Set.mem_iInter.mp he_sndI (m + 2)) e.adj
  refine ⟨Xseq, hXseq_mono, hinter_empty, fun K ↦ ?_⟩
  refine ⟨K.sup fun x ↦ (hinter_empty x).choose, «end».component_subset_of_disjoint d ?_⟩
  rw [Set.disjoint_left]
  exact fun x hx hxK ↦ (hinter_empty x).choose_spec
    (hcomp_anti (Finset.le_sup (f := fun y ↦ (hinter_empty y).choose) (Finset.mem_coe.mp hxK)) hx)

/-- Case 2 of the Diestel--Kühn theorem: if only finitely many vertices dominate `d : G.end`,
then `d` is induced by a ray. -/
private lemma toEnd_surjective_of_finite_dominating (d : G.end)
    (hfin : (directionDominating d).Finite) :
    ∃ r : G.Ray, r.toEnd.toEnd = d := by
  classical
  obtain ⟨Xseq, hXseq_mono, hinter_empty, hcofinal⟩ :=
    exists_cofinal_seq_of_finite_dominating d hfin
  have hcomp_anti : ∀ {m n}, m ≤ n →
      («end».component d (Xseq n) : Set V) ⊆ («end».component d (Xseq m) : Set V) :=
    fun hmn ↦ «end».component_subset_of_subset d (hXseq_mono hmn)
  obtain ⟨x₀, hv₀⟩ := («end».component d (Xseq 0)).nonempty
  let State := { s : Σ (m : ℕ) (x : V), G.Walk x₀ x //
    s.2.1 ∈ «end».component d (Xseq s.1) ∧ s.2.2.IsPath ∧
    (∀ y ∈ s.2.2.support, y ∈ «end».component d (Xseq s.1) → y = s.2.1) }
  have hstep : ∀ s : State, ∃ s' : State, s.val.1 < s'.val.1 ∧
      s.val.2.2.length + 1 ≤ s'.val.2.2.length ∧
      (∀ i, i ≤ s.val.2.2.length → s'.val.2.2.getVert i = s.val.2.2.getVert i) ∧
      (∀ i, s.val.2.2.length ≤ i → i ≤ s'.val.2.2.length →
        s'.val.2.2.getVert i ∈ «end».component d (Xseq s.val.1)) := by
    rintro ⟨⟨m, x, Q⟩, hx, hQ, hinter⟩
    let m' : ℕ := max (m + 1) (hinter_empty x).choose
    have hm_lt : m < m' := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
    have hx_not : x ∉ «end».component d (Xseq m') := fun hmem ↦
      (hinter_empty x).choose_spec (hcomp_anti (le_max_right _ _) hmem)
    obtain ⟨z, hz'⟩ := («end».component d (Xseq m')).nonempty
    obtain ⟨P0, hP0_path, hP0_mem⟩ :=
      («end».component d (Xseq m)).exists_path_mem hx (hcomp_anti (le_of_lt hm_lt) hz')
    obtain ⟨x', P, hP_path, hx'_mem, hP_sub0, hP_first⟩ :=
      exists_prefix_first_mem P0 hP0_path hz'
    have hP_sub : ∀ y ∈ P.support, y ∈ «end».component d (Xseq m) :=
      fun y hy ↦ hP0_mem y (hP_sub0 y hy)
    have hQ'_path : (Q.append P).IsPath :=
      isPath_append_of_inter_eq_end hQ hP_path fun y hyQ hyP ↦ hinter y hyQ (hP_sub y hyP)
    have hQ'_inter : ∀ y ∈ (Q.append P).support, y ∈ «end».component d (Xseq m') → y = x' := by
      intro y hy hy'
      rcases List.mem_append.mp (Walk.support_append Q P ▸ hy) with hyQ | hyP
      · have hyx : y = x := hinter y hyQ (hcomp_anti (le_of_lt hm_lt) hy')
        exact absurd (hyx ▸ hy') hx_not
      · exact hP_first y (List.mem_of_mem_tail hyP) hy'
    have hne : x ≠ x' := fun heq ↦ hx_not (heq ▸ hx'_mem)
    have hpos : 1 ≤ P.length := by
      by_contra h0; exact hne (Walk.eq_of_length_eq_zero (by omega : P.length = 0))
    refine ⟨⟨⟨m', x', Q.append P⟩, hx'_mem, hQ'_path, hQ'_inter⟩, hm_lt, ?_, ?_, ?_⟩
    · change Q.length + 1 ≤ (Q.append P).length; rw [Walk.length_append]; omega
    · intro i hi; change (Q.append P).getVert i = Q.getVert i; rw [Walk.getVert_append']; simp [hi]
    · intro i hiQ _
      change (Q.append P).getVert i ∈ «end».component d (Xseq m)
      rw [Walk.getVert_append']
      split_ifs with hle
      · rw [le_antisymm hle hiQ, Walk.getVert_length]; exact hx
      · exact hP_sub _ (Walk.getVert_mem_support P (i - Q.length))
  let seq : ℕ → State := Nat.rec ⟨⟨0, x₀, .nil⟩, hv₀, .nil, fun _ hy _ ↦ by simpa using hy⟩
    (fun _ s ↦ (hstep s).choose)
  have hm_mono : ∀ n, (seq n).val.1 < (seq (n + 1)).val.1 := fun n ↦ (hstep (seq n)).choose_spec.1
  have hm_ge : ∀ n, n ≤ (seq n).val.1 := Nat.rec le_rfl
    fun n ih ↦ Nat.succ_le_of_lt (lt_of_le_of_lt ih (hm_mono n))
  have hm_le : ∀ {a b}, a ≤ b → (seq a).val.1 ≤ (seq b).val.1 := fun {a b} hab ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact ih.trans (le_of_lt (hm_mono (a + t)))
  have hlen : ∀ n, n ≤ (seq n).val.2.2.length := Nat.rec le_rfl
    fun n ih ↦ (Nat.add_le_add_right ih 1).trans (hstep (seq n)).choose_spec.2.1
  have hext : ∀ n i, i ≤ (seq n).val.2.2.length →
      (seq (n + 1)).val.2.2.getVert i = (seq n).val.2.2.getVert i :=
    fun n i hi ↦ (hstep (seq n)).choose_spec.2.2.1 i hi
  have htail : ∀ k n i, k ≤ n → (seq k).val.2.2.length ≤ i → i ≤ (seq n).val.2.2.length →
      (seq n).val.2.2.getVert i ∈ «end».component d (Xseq (seq k).val.1) := by
    intro k n i hkn; obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkn; clear hkn
    induction t generalizing i with
    | zero =>
      intro hle hge
      have hi_eq : i = (seq k).val.2.2.length := le_antisymm hge hle; subst hi_eq
      change (seq k).val.2.2.getVert (seq k).val.2.2.length ∈ «end».component d (Xseq (seq k).val.1)
      rw [Walk.getVert_length]; exact (seq k).property.1
    | succ t ih =>
      intro hle hge; rw [← Nat.add_assoc] at hge ⊢
      by_cases hi_prev : i ≤ (seq (k + t)).val.2.2.length
      · rw [hext (k + t) i hi_prev]; exact ih i hle hi_prev
      · push Not at hi_prev
        exact hcomp_anti (hm_le (Nat.le_add_right k t))
          ((hstep (seq (k + t))).choose_spec.2.2.2 i (le_of_lt hi_prev) hge)
  obtain ⟨r, hr_eq, -⟩ := exists_ray_of_pathChain (w := fun n ↦ (seq n).val.2.1)
    (fun n ↦ (seq n).val.2.2) (fun n ↦ (seq n).property.2.1) hlen hext
  refine ⟨r, «end».ext fun K ↦ ?_⟩
  rw [GraphEnd.toEnd_component, GraphEnd.endComponent_toEnd, Ray.endComponent_eq_iff]
  obtain ⟨N, hN⟩ := hcofinal K
  refine ⟨(seq N).val.2.2.length, fun i hi ↦ ?_⟩
  have hin : i ≤ (seq (max N i)).val.2.2.length := (le_max_right N i).trans (hlen (max N i))
  rw [hr_eq (max N i) i hin]
  exact hN (hcomp_anti (hm_ge N) (htail N (max N i) i (le_max_left N i) hi hin))

/-- **Diestel--Kühn Direction Theorem**: every direction `d : G.end` of an arbitrary simple graph
is induced by a combinatorial graph end `ω : G.GraphEnd`. -/
theorem GraphEnd.toEnd_surjective : Function.Surjective (GraphEnd.toEnd (G := G)) := by
  intro d
  by_cases h : (directionDominating d).Infinite
  · obtain ⟨r, hr⟩ := toEnd_surjective_of_infinite_dominating d h
    exact ⟨r.toEnd, hr⟩
  · obtain ⟨r, hr⟩ := toEnd_surjective_of_finite_dominating d (Set.not_infinite.mp h)
    exact ⟨r.toEnd, hr⟩

/-- The canonical Diestel--Kühn bijection between Halin--Diestel combinatorial graph ends
`G.GraphEnd` and inverse-limit directions `G.end`. -/
noncomputable def graphEndEquivEnd (G : SimpleGraph V) : G.GraphEnd ≃ G.end :=
  Equiv.ofBijective GraphEnd.toEnd ⟨GraphEnd.toEnd_injective, GraphEnd.toEnd_surjective⟩

@[simp, grind =] lemma graphEndEquivEnd_apply (G : SimpleGraph V) (ω : G.GraphEnd) :
    G.graphEndEquivEnd ω = ω.toEnd := rfl

@[simp, grind =] lemma graphEndEquivEnd_symm_apply (G : SimpleGraph V) (ω : G.GraphEnd) :
    G.graphEndEquivEnd.symm ω.toEnd = ω :=
  G.graphEndEquivEnd.symm_apply_apply ω

@[simp, grind =] lemma toEnd_graphEndEquivEnd_symm (G : SimpleGraph V) (d : G.end) :
    (G.graphEndEquivEnd.symm d).toEnd = d :=
  G.graphEndEquivEnd.apply_symm_apply d

@[simp, grind =] lemma endComponent_graphEndEquivEnd_symm (G : SimpleGraph V) (d : G.end)
    (X : Finset V) :
    (G.graphEndEquivEnd.symm d).endComponent X.finite_toSet = «end».component d X := by
  rw [← GraphEnd.toEnd_component, toEnd_graphEndEquivEnd_symm]

end DiestelKuhn

/-! ### 3. Dominating Vertices of a Graph End -/

section DominatingVertices

variable {V : Type u} {G : SimpleGraph V}

/-- The set $\Delta \omega$ of vertices dominating a graph end $\omega$: vertices that cannot be
separated from $\omega$ by any finite vertex set. -/
def GraphEnd.dominatingVertices (ω : G.GraphEnd) : Set V :=
  {v : V | ∀ X : Finset V, v ∈ (X : Set V) ∪ (ω.endComponent X.finite_toSet : Set V)}

/-- Definitional expansion of `SimpleGraph.GraphEnd.dominatingVertices`. -/
lemma GraphEnd.dominatingVertices_def (ω : G.GraphEnd) :
    ω.dominatingVertices =
      {v : V | ∀ X : Finset V, v ∈ (X : Set V) ∪ (ω.endComponent X.finite_toSet : Set V)} := rfl

@[simp, grind =] lemma GraphEnd.mem_dominatingVertices_iff {ω : G.GraphEnd} {v : V} :
    v ∈ ω.dominatingVertices ↔
      ∀ X : Finset V, v ∈ (X : Set V) ∪ (ω.endComponent X.finite_toSet : Set V) := Iff.rfl

/-- Any vertex not dominating $\omega$ can be separated from $\omega$ by a finite vertex set
excluding it. -/
theorem GraphEnd.exists_notMem_union_endComponent_of_notMem_dominatingVertices
    {ω : G.GraphEnd} {v : V} (hv : v ∉ ω.dominatingVertices) :
    ∃ X : Finset V, v ∉ (X : Set V) ∧ v ∉ ω.endComponent X.finite_toSet := by
  simpa only [mem_dominatingVertices_iff, not_forall, Set.mem_union, not_or, SetLike.mem_coe] using
    hv

/-- Every vertex dominating an end $\omega$ has infinitely many neighbors inside
`ω.endComponent X` for every finite vertex set $X$. -/
theorem GraphEnd.infinite_neighbors_in_endComponent_of_mem_dominatingVertices
    {ω : G.GraphEnd} {v : V} (hv : v ∈ ω.dominatingVertices) (X : Finset V) :
    (G.neighborSet v ∩ (ω.endComponent X.finite_toSet : Set V)).Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let C : G.ComponentCompl (X : Set V) := ω.endComponent X.finite_toSet
  let Z : Finset V := X.erase v ∪ hfin.toFinset
  have hvZ : v ∉ (Z : Set V) := by
    intro hmem
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with h1 | h2
    · exact Finset.notMem_erase v X h1
    · exact G.loopless.irrefl v (hfin.mem_toFinset.mp h2).1
  have hv_compZ : v ∈ ω.endComponent Z.finite_toSet := by
    rcases hv Z with hZ | hC
    · exact absurd hZ hvZ
    · exact hC
  have hinfXZ : (ω.endComponent (X ∪ Z).finite_toSet : Set V).Infinite :=
    «end».component_infinite ω.toEnd (X ∪ Z)
  obtain ⟨w, hwXZ, hne⟩ := (hinfXZ.sdiff (Set.finite_singleton v)).nonempty
  have hwC : w ∈ C := «end».component_subset_of_subset ω.toEnd Finset.subset_union_left hwXZ
  have hwZ : w ∈ ω.endComponent Z.finite_toSet :=
    «end».component_subset_of_subset ω.toEnd Finset.subset_union_right hwXZ
  obtain ⟨p, hp⟩ := (ω.endComponent Z.finite_toSet).exists_walk_mem hv_compZ hwZ
  have hp_avoidZ : ∀ x ∈ p.support, x ∉ (Z : Set V) :=
    fun x hx ↦ (ω.endComponent Z.finite_toSet).notMem_of_mem (hp x hx)
  by_cases hvX : v ∈ X
  · have hv_notC : v ∉ C := fun h ↦ C.notMem_of_mem h (Finset.mem_coe.mpr hvX)
    obtain ⟨e, he_darts, he_fst, he_snd⟩ :=
      p.exists_boundary_dart (C : Set V)ᶜ hv_notC (not_not.mpr hwC)
    have he_sndC : e.snd ∈ C := not_not.mp he_snd
    have he_fstX : e.fst ∈ X := by
      by_contra hnot
      exact he_fst (ComponentCompl.mem_of_adj e.snd e.fst he_sndC (Finset.mem_coe.not.mpr hnot)
        e.adj.symm)
    have he_fst_notZ : e.fst ∉ (Z : Set V) :=
      hp_avoidZ e.fst (p.dart_fst_mem_support_of_mem_darts he_darts)
    have he_fst_eq : e.fst = v := by
      by_contra hne'
      exact he_fst_notZ (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', he_fstX⟩)))
    have he_snd_mem : e.snd ∈ G.neighborSet v ∩ (C : Set V) :=
      ⟨he_fst_eq ▸ e.adj, he_sndC⟩
    have he_sndZ : e.snd ∈ (Z : Set V) := Finset.mem_coe.mpr
      (Finset.mem_union_right _ (hfin.mem_toFinset.mpr he_snd_mem))
    exact hp_avoidZ e.snd (p.dart_snd_mem_support_of_mem_darts he_darts) he_sndZ
  · have hXZ : X ⊆ Z := by
      rw [← Finset.erase_eq_of_notMem hvX]
      exact Finset.subset_union_left
    cases p with
    | nil => exact hne rfl
    | cons hadj q =>
      rename_i u
      have huZ : u ∈ ω.endComponent Z.finite_toSet := hp u (by simp)
      have huC : u ∈ C := «end».component_subset_of_subset ω.toEnd hXZ huZ
      have hu_mem : u ∈ G.neighborSet v ∩ (C : Set V) := ⟨hadj, huC⟩
      have hu_inZ : u ∈ (Z : Set V) := Finset.mem_coe.mpr
        (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hu_mem))
      exact (ω.endComponent Z.finite_toSet).notMem_of_mem huZ hu_inZ

/-- Every vertex dominating an end $\omega$ has infinite degree in $G$. -/
theorem GraphEnd.infinite_neighbors_of_mem_dominatingVertices {ω : G.GraphEnd} {v : V}
    (hv : v ∈ ω.dominatingVertices) : (G.neighborSet v).Infinite :=
  (ω.infinite_neighbors_in_endComponent_of_mem_dominatingVertices hv ∅).mono Set.inter_subset_left

/-- No vertex dominates any end of a locally finite graph. -/
theorem GraphEnd.dominatingVertices_eq_empty_of_locallyFinite [LocallyFinite G]
    (ω : G.GraphEnd) : ω.dominatingVertices = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hv
  exact ω.infinite_neighbors_of_mem_dominatingVertices hv (G.neighborSet v).toFinite

/-- Positive nontrivial witness for `dominatingVertices`: every vertex of $K_{\mathbb{N}}$
dominates every end of $K_{\mathbb{N}}$. -/
theorem dominatingVertices_completeGraph_nat (ω : (completeGraph ℕ).GraphEnd) :
    ω.dominatingVertices = Set.univ := by
  ext v
  simp only [GraphEnd.mem_dominatingVertices_iff, Set.mem_univ, iff_true]
  intro X
  by_cases hvX : v ∈ (X : Set ℕ)
  · exact Or.inl hvX
  · right
    obtain ⟨w, hw⟩ := (ω.endComponent X.finite_toSet).nonempty
    rcases eq_or_ne w v with rfl | hne
    · exact hw
    · exact ComponentCompl.mem_of_adj w v hw hvX hne

/-- Negative nontrivial witness for `dominatingVertices`: no integer vertex dominates the
positive end of `SimpleGraph.hasse ℤ`. -/
theorem notMem_dominatingVertices_hasseIntPosRay (v : ℤ) :
    v ∉ hasseIntPosRay.toEnd.dominatingVertices := by
  intro hv
  have hinf := hasseIntPosRay.toEnd.infinite_neighbors_of_mem_dominatingVertices hv
  have hsub : (hasse ℤ).neighborSet v ⊆ {v - 1, v + 1} := by
    intro w hw
    rcases adj_hasse_int_iff.mp hw with h | h <;> simp <;> omega
  exact hinf ((Set.finite_singleton (v + 1)).insert (v - 1) |>.subset hsub)

end DominatingVertices

/-! ### 4. Graph Cuts and Edge-Disjoint Paths -/

section CutsAndEdgeDisjointPaths

variable {V : Type u} (G : SimpleGraph V)

/-- The set of edges of $G$ having one endpoint in $V_1$ and the other in $V_2$. -/
def cutEdgeSet (V₁ V₂ : Set V) : Set G.edgeSet :=
  {e : G.edgeSet | ∃ u ∈ V₁, ∃ v ∈ V₂, e.val = s(u, v)}

/-- Definitional expansion of `SimpleGraph.cutEdgeSet`. -/
lemma cutEdgeSet_def (V₁ V₂ : Set V) :
    G.cutEdgeSet V₁ V₂ = {e : G.edgeSet | ∃ u ∈ V₁, ∃ v ∈ V₂, e.val = s(u, v)} := rfl

@[simp, grind =] lemma mem_cutEdgeSet_iff {V₁ V₂ : Set V} {e : G.edgeSet} :
    e ∈ G.cutEdgeSet V₁ V₂ ↔ ∃ u ∈ V₁, ∃ v ∈ V₂, e.val = s(u, v) := Iff.rfl

/-- The cut edge set is symmetric in the two sides $V_1$ and $V_2$. -/
theorem cutEdgeSet_comm (V₁ V₂ : Set V) : G.cutEdgeSet V₁ V₂ = G.cutEdgeSet V₂ V₁ := by
  ext e
  simp only [mem_cutEdgeSet_iff]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.trans (Sym2.eq_swap)⟩,
    fun ⟨v, hv, u, hu, h⟩ ↦ ⟨u, hu, v, hv, h.trans (Sym2.eq_swap)⟩⟩

/-- An edge set $F \subseteq E(G)$ is a *cut* of $G$ with sides $V_1, V_2$ if $V_1, V_2$
bipartition $V$ and $F$ consists precisely of the edges of $G$ between $V_1$ and $V_2$. -/
def IsCut (F : Set G.edgeSet) (V₁ V₂ : Set V) : Prop :=
  V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧ F = G.cutEdgeSet V₁ V₂

/-- Definitional expansion of `SimpleGraph.IsCut`. -/
lemma isCut_def (F : Set G.edgeSet) (V₁ V₂ : Set V) :
    G.IsCut F V₁ V₂ ↔ V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧ F = G.cutEdgeSet V₁ V₂ := Iff.rfl

@[simp, grind =] lemma isCut_iff {F : Set G.edgeSet} {V₁ V₂ : Set V} :
    G.IsCut F V₁ V₂ ↔ V₁ ∪ V₂ = Set.univ ∧ Disjoint V₁ V₂ ∧ F = G.cutEdgeSet V₁ V₂ := Iff.rfl

variable {G}

/-- Swapping the two sides of a cut yields a cut with the same edge set. -/
theorem IsCut.symm {F : Set G.edgeSet} {V₁ V₂ : Set V} (h : G.IsCut F V₁ V₂) :
    G.IsCut F V₂ V₁ :=
  ⟨Set.union_comm V₁ V₂ ▸ h.1, h.2.1.symm, h.2.2.trans (G.cutEdgeSet_comm V₁ V₂)⟩

/-- Every vertex lies on one of the two sides of a cut. -/
theorem IsCut.mem_or_mem {F : Set G.edgeSet} {V₁ V₂ : Set V} (h : G.IsCut F V₁ V₂) (v : V) :
    v ∈ V₁ ∨ v ∈ V₂ := by
  have : v ∈ V₁ ∪ V₂ := h.1 ▸ Set.mem_univ v
  exact this

/-- A vertex on the left side of a cut does not lie on the right side. -/
theorem IsCut.notMem_right_of_mem_left {F : Set G.edgeSet} {V₁ V₂ : Set V}
    (h : G.IsCut F V₁ V₂) {v : V} (hv : v ∈ V₁) : v ∉ V₂ :=
  Set.disjoint_left.mp h.2.1 hv

/-- Membership in the right side of a cut is equivalent to non-membership in the left side. -/
theorem IsCut.mem_right_iff_notMem_left {F : Set G.edgeSet} {V₁ V₂ : Set V}
    (h : G.IsCut F V₁ V₂) (v : V) : v ∈ V₂ ↔ v ∉ V₁ :=
  ⟨fun hv2 hv1 ↦ h.notMem_right_of_mem_left hv1 hv2,
    fun hv1 ↦ (h.mem_or_mem v).resolve_left hv1⟩

/-- Every walk crossing from one side of a cut to the other uses at least one edge of the cut. -/
theorem IsCut.exists_mem_of_walk {F : Set G.edgeSet} {V₁ V₂ : Set V} (h : G.IsCut F V₁ V₂)
    {u v : V} (hu : u ∈ V₁) (hv : v ∈ V₂) (p : G.Walk u v) :
    ∃ e ∈ F, e.val ∈ p.edges := by
  obtain ⟨d, hd_darts, hd_fst, hd_snd⟩ :=
    p.exists_boundary_dart V₁ hu ((h.mem_right_iff_notMem_left v).mp hv)
  have hd_snd2 : d.snd ∈ V₂ := (h.mem_right_iff_notMem_left d.snd).mpr hd_snd
  refine ⟨⟨d.edge, d.edge_mem⟩, ?_, Walk.edge_mem_edges_of_mem_darts hd_darts⟩
  rw [h.2.2, mem_cutEdgeSet_iff]
  exact ⟨d.fst, hd_fst, d.snd, hd_snd2, rfl⟩

/-- Positive nontrivial witness for `SimpleGraph.IsCut`: the full edge set of $K_2$ is the cut
between $\{0\}$ and $\{1\}$. -/
theorem isCut_completeGraph_fin2 :
    (completeGraph (Fin 2)).IsCut Set.univ {(0 : Fin 2)} {(1 : Fin 2)} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    fin_cases x <;> simp
  · rw [Set.disjoint_singleton]
    decide
  · ext ⟨e, he⟩
    simp only [Set.mem_univ, mem_cutEdgeSet_iff, Set.mem_singleton_iff, exists_eq_left, true_iff]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := he
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab

/-- Negative nontrivial witness for `SimpleGraph.IsCut`: the empty edge set is not the cut
between $\{0\}$ and $\{1\}$ in $K_2$. -/
theorem not_isCut_empty_completeGraph_fin2 :
    ¬ (completeGraph (Fin 2)).IsCut ∅ {(0 : Fin 2)} {(1 : Fin 2)} := by
  intro h
  have hmem : (⟨s(0, 1), by decide⟩ : (completeGraph (Fin 2)).edgeSet) ∈
      (completeGraph (Fin 2)).cutEdgeSet {(0 : Fin 2)} {(1 : Fin 2)} :=
    ⟨0, rfl, 1, rfl, rfl⟩
  rw [← h.2.2] at hmem
  exact hmem

/-- If two vertices lie on the same side of every finite cut of $G$, then they are joined by a
walk avoiding any prescribed finite set of edges. -/
theorem exists_walk_avoiding_of_same_side_finite_cut {u v : V}
    (hcut : ∀ (F : Set G.edgeSet) (V₁ V₂ : Set V),
      G.IsCut F V₁ V₂ → F.Finite → (u ∈ V₁ ↔ v ∈ V₁))
    {E₀ : Set G.edgeSet} (hE₀ : E₀.Finite) :
    ∃ p : G.Walk u v, ∀ e ∈ E₀, e.val ∉ p.edges := by
  let S : Set (Sym2 V) := Subtype.val '' E₀
  let H : SimpleGraph V := G.deleteEdges S
  let V₁ : Set V := {w : V | H.Reachable u w}
  let V₂ : Set V := V₁ᶜ
  let F : Set G.edgeSet := G.cutEdgeSet V₁ V₂
  have hIsCut : G.IsCut F V₁ V₂ := ⟨Set.union_compl_self V₁, disjoint_compl_right, rfl⟩
  have hF_sub : F ⊆ E₀ := by
    intro e he
    obtain ⟨x, hx1, y, hy2, hxy⟩ := he
    have hadjG : G.Adj x y := by
      have he2 : s(x, y) ∈ G.edgeSet := hxy ▸ e.property
      simpa using he2
    by_contra he_not
    have hnotS : s(x, y) ∉ S := by
      rintro ⟨e', he', heq⟩
      have : e' = e := Subtype.ext (heq.trans hxy.symm)
      exact he_not (this ▸ he')
    have hadjH : H.Adj x y := deleteEdges_adj.mpr ⟨hadjG, hnotS⟩
    exact hy2 (hx1.trans hadjH.reachable)
  have hF_fin : F.Finite := hE₀.subset hF_sub
  have hv1 : v ∈ V₁ := (hcut F V₁ V₂ hIsCut hF_fin).mp (Reachable.refl u)
  obtain ⟨q⟩ := hv1
  refine ⟨q.map (Hom.ofLE (G.deleteEdges_le S)), fun e he hmem ↦ ?_⟩
  rw [Walk.edges_map, List.mem_map] at hmem
  obtain ⟨e', he'_mem, he'_eq⟩ := hmem
  have he'_eq' : e' = e.val := by simpa [Hom.ofLE] using he'_eq
  have he_edgeH : e.val ∈ H.edgeSet := he'_eq' ▸ Walk.edges_subset_edgeSet q he'_mem
  rw [edgeSet_deleteEdges] at he_edgeH
  exact he_edgeH.2 ⟨e, he, rfl⟩

/-- If two vertices lie on the same side of every finite cut of $G$, then they are connected by
infinitely many pairwise edge-disjoint simple paths. -/
theorem exists_edge_disjoint_paths_of_same_side_finite_cut {u v : V}
    (hcut : ∀ (F : Set G.edgeSet) (V₁ V₂ : Set V),
      G.IsCut F V₁ V₂ → F.Finite → (u ∈ V₁ ↔ v ∈ V₁)) :
    ∃ P : ℕ → G.Walk u v, (∀ n, (P n).IsPath) ∧
      ∀ i j, i ≠ j → Disjoint {e | e ∈ (P i).edges} {e | e ∈ (P j).edges} := by
  classical
  have hnext : ∀ S : Finset (Sym2 V),
      ∃ p : G.Walk u v, p.IsPath ∧ ∀ e ∈ p.edges, e ∉ S := by
    intro S
    let E₀ : Set G.edgeSet := {e : G.edgeSet | e.val ∈ S}
    have hE₀ : E₀.Finite :=
      S.finite_toSet.preimage Subtype.val_injective.injOn
    obtain ⟨q, hq⟩ := exists_walk_avoiding_of_same_side_finite_cut hcut hE₀
    refine ⟨q.toPath, q.toPath.property, fun e he heS ↦ ?_⟩
    have heq : e ∈ q.edges := Walk.edges_toPath_subset_edges q he
    have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet q heq
    exact hq ⟨e, heG⟩ heS heq
  let nextPath : Finset (Sym2 V) → G.Walk u v := fun S ↦ (hnext S).choose
  have hnext_path : ∀ S, (nextPath S).IsPath := fun S ↦ (hnext S).choose_spec.1
  have hnext_avoid : ∀ S e, e ∈ (nextPath S).edges → e ∉ S := fun S ↦ (hnext S).choose_spec.2
  let acc : ℕ → Finset (Sym2 V) :=
    Nat.rec ∅ fun _ S ↦ S ∪ (nextPath S).edges.toFinset
  have hacc_mono : Monotone acc :=
    monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left
  let P : ℕ → G.Walk u v := fun n ↦ nextPath (acc n)
  refine ⟨P, fun n ↦ hnext_path (acc n), fun i j hij ↦ ?_⟩
  have hdisj_lt : ∀ {a b : ℕ}, a < b →
      Disjoint {e | e ∈ (P a).edges} {e | e ∈ (P b).edges} := by
    intro a b hab
    rw [Set.disjoint_left]
    intro e hea heb
    have he_acc : e ∈ acc b := hacc_mono (Nat.succ_le_of_lt hab)
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hea))
    exact hnext_avoid (acc b) e heb he_acc
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hdisj_lt hlt
  · exact (hdisj_lt hgt).symm

/-- Two vertices of a simple graph are connected by infinitely many pairwise edge-disjoint
simple paths iff they lie on the same side of every finite cut of $G$. -/
theorem exists_edge_disjoint_paths_iff_same_side_finite_cut {u v : V} :
    (∃ P : ℕ → G.Walk u v, (∀ n, (P n).IsPath) ∧
      ∀ i j, i ≠ j → Disjoint {e | e ∈ (P i).edges} {e | e ∈ (P j).edges}) ↔
    (∀ (F : Set G.edgeSet) (V₁ V₂ : Set V),
      G.IsCut F V₁ V₂ → F.Finite → (u ∈ V₁ ↔ v ∈ V₁)) := by
  refine ⟨fun ⟨P, _, hdisj⟩ F V₁ V₂ hcut hF ↦ ?_,
    exists_edge_disjoint_paths_of_same_side_finite_cut⟩
  have hsep : ∀ {A B : Set V}, G.IsCut F A B → u ∈ A → v ∈ B → False := by
    intro A B hc huA hvB
    have hpick : ∀ n : ℕ, ∃ e : F, e.val.val ∈ (P n).edges := fun n ↦ by
      obtain ⟨e, heF, hep⟩ := hc.exists_mem_of_walk huA hvB (P n)
      exact ⟨⟨e, heF⟩, hep⟩
    let f : ℕ → F := fun n ↦ (hpick n).choose
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hi : (f i).val.val ∈ (P i).edges := (hpick i).choose_spec
      have hj : (f i).val.val ∈ (P j).edges := hij ▸ (hpick j).choose_spec
      exact Set.disjoint_left.mp (hdisj i j hne) hi hj
    have : Finite F := hF.to_subtype
    have : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  constructor
  · intro hu1
    by_contra hv1
    exact hsep hcut hu1 ((hcut.mem_right_iff_notMem_left v).mpr hv1)
  · intro hv1
    by_contra hu1
    exact hsep hcut.symm ((hcut.mem_right_iff_notMem_left u).mpr hu1) hv1

end CutsAndEdgeDisjointPaths

end SimpleGraph
