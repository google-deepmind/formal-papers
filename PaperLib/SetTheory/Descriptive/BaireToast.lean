module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension
public import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Combinatorial Graph Toasts, Borel Toasts, and the Generic Bounded-Degree Borel Toast Theorem

This module develops combinatorial and Borel $q$-toasts on simple graphs (`SimpleGraph.IsToast`,
`SimpleGraph.IsBorelToast`) and proves the stagewise generic Borel toast theorem off a
$G$-invariant meager Borel set for bounded-degree Borel graphs on Polish spaces
(`SimpleGraph.IsBorelGraph.exists_meagre_invariant_isBorelToast`).

## Main declarations

- `SimpleGraph.setBall`, `SimpleGraph.IsConnectedFinset`: closed path-metric neighborhoods
  $B_G(C, r)$ around vertex subsets $C \subseteq X$, finiteness and connectedness preservation on
  locally finite graphs, and nonempty finite induced-connected vertex sets.
- `SimpleGraph.IsToast`: combinatorial $q$-toast $\mathcal{C} \subseteq \mathrm{Finset}\,X$ on a
  graph $G$, monotonicity in $q$, overlap inclusion trichotomy, linear inclusion order of pieces
  containing a vertex, unique minimal pieces, and absorption of finite connected sets.
- `SimpleGraph.IsInvariantSet`, `SimpleGraph.IsBorelToast`: $G$-invariant vertex subsets, Borel
  $q$-toasts via `Descriptive.BorelFinset`, and the Borel minimal-piece selector
  `SimpleGraph.IsBorelToast.exists_measurable_minPiece` on standard Borel spaces.
- `SimpleGraph.IsBorelGraph.exists_meagre_invariant_isBorelToast`: every bounded-degree Borel graph
  on a Polish space admits a $G$-invariant meager Borel set $M \subseteq X$ and a Borel $q$-toast on
  $G \upharpoonright M^c$.
- `Descriptive.intStepGraphToast`, `Descriptive.isBorelToast_intStepGraphToast`,
  `Descriptive.isToast_completeGraph_fin_three`: domain-authentic Borel toast witnesses on
  $\mathbb{Z}$ and finite graphs.

## References

* Felix Weilacher, *Computable vs Descriptive Combinatorics of Local Problems on Trees*,
  arXiv:2208.06689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Descriptive Filter Function MeasureTheory Set TopologicalSpace

namespace SimpleGraph

section SetBallAndConnectedFinset

variable {X : Type*}

/-- Closed graph neighborhood $B_G(C, r) = \{y \in X \mid \exists x \in C,\; d_G(x, y) \le r\}$
of radius $r \in \mathbb{N}$ around `C : Set X` in `G : SimpleGraph X`. -/
def setBall (G : SimpleGraph X) (C : Set X) (r : ℕ) : Set X :=
  {y : X | ∃ x ∈ C, G.edist x y ≤ (r : ℕ)}

lemma setBall_def (G : SimpleGraph X) (C : Set X) (r : ℕ) :
    G.setBall C r = {y : X | ∃ x ∈ C, G.edist x y ≤ (r : ℕ)} := rfl

@[simp, grind =] lemma mem_setBall {G : SimpleGraph X} {C : Set X} {r : ℕ} {y : X} :
    y ∈ G.setBall C r ↔ ∃ x ∈ C, G.edist x y ≤ (r : ℕ) := Iff.rfl

lemma self_subset_setBall (G : SimpleGraph X) (C : Set X) (r : ℕ) :
    C ⊆ G.setBall C r := fun x hx ↦ ⟨x, hx, by simp⟩

@[simp, grind =] lemma setBall_zero (G : SimpleGraph X) (C : Set X) : G.setBall C 0 = C := by
  ext y; simp only [mem_setBall, Nat.cast_zero, nonpos_iff_eq_zero, G.edist_eq_zero_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩

@[simp, grind =] lemma setBall_empty (G : SimpleGraph X) (r : ℕ) : G.setBall ∅ r = ∅ := by
  ext; simp

lemma setBall_mono {G : SimpleGraph X} {C₁ C₂ : Set X} {r₁ r₂ : ℕ}
    (hC : C₁ ⊆ C₂) (hr : r₁ ≤ r₂) : G.setBall C₁ r₁ ⊆ G.setBall C₂ r₂ :=
  fun _ ⟨x, hx, hd⟩ ↦ ⟨x, hC hx, hd.trans (Nat.cast_le.mpr hr)⟩

lemma setBall_singleton (G : SimpleGraph X) (x : X) (r : ℕ) :
    G.setBall {x} r = {y : X | G.edist x y ≤ (r : ℕ)} := by ext; simp

/-- Iterated neighborhood inclusion: $B_G(B_G(C, r_1), r_2) \subseteq B_G(C, r_1 + r_2)$. -/
theorem setBall_setBall_subset (G : SimpleGraph X) (C : Set X) (r₁ r₂ : ℕ) :
    G.setBall (G.setBall C r₁) r₂ ⊆ G.setBall C (r₁ + r₂) := by
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  exact ⟨x, hx, G.edist_triangle.trans ((add_le_add hxy hyz).trans_eq (by norm_cast))⟩

/-- In a locally finite graph $G$, `G.setBall C r` is finite whenever $C$ is finite. -/
theorem finite_setBall_of_locallyFinite {G : SimpleGraph X}
    (hlf : ∀ x : X, (G.neighborSet x).Finite) {C : Set X} (hC : C.Finite) (r : ℕ) :
    (G.setBall C r).Finite := by
  have heq : G.setBall C r = ⋃ x ∈ C, {y : X | G.edist x y ≤ (r : ℕ)} := by ext; simp
  exact heq ▸ hC.biUnion fun x _ ↦ G.finite_edist_le_of_finite_neighborSet hlf r x

private lemma reachable_induce_of_walk_subset {G : SimpleGraph X} {S : Set X}
    {u v : X} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) :
    (G.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj q ih =>
    have hadj_ind : (G.induce S).Adj ⟨a, hp a (Walk.start_mem_support _)⟩
        ⟨b, hp b (List.mem_cons_of_mem a q.start_mem_support)⟩ := hadj
    exact hadj_ind.reachable.trans (ih fun z hz ↦ hp z (List.mem_cons_of_mem a hz))

private lemma walk_support_subset_setBall {G : SimpleGraph X} {x y : X} {r : ℕ}
    (p : G.Walk x y) (hp : p.length ≤ r) {C : Set X} (hx : x ∈ C) :
    ∀ z ∈ p.support, z ∈ G.setBall C r := by
  classical
  exact fun z hz ↦ ⟨x, hx,
    (p.takeUntil z hz).edist_le.trans
      (Nat.cast_le.mpr ((p.length_takeUntil_le_length hz).trans hp))⟩

/-- If `G.induce C` is connected, then `G.induce (G.setBall C r)` is connected for every `r`. -/
theorem connected_induce_setBall {G : SimpleGraph X} {C : Set X}
    (hC : (G.induce C).Connected) (r : ℕ) : (G.induce (G.setBall C r)).Connected := by
  obtain ⟨⟨c₀, hc₀⟩, hreachC⟩ := (G.induce C).connected_iff_exists_forall_reachable.mp hC
  refine (G.induce (G.setBall C r)).connected_iff_exists_forall_reachable.mpr
    ⟨⟨c₀, G.self_subset_setBall C r hc₀⟩, fun ⟨y, x, hxC, hxy⟩ ↦ ?_⟩
  obtain ⟨p, hp_len⟩ := G.exists_walk_of_edist_ne_top
    (ne_of_lt (lt_of_le_of_lt hxy (ENat.natCast_lt_top r)))
  have hp_le : p.length ≤ r := ENat.natCast_le_natCast.mp (hp_len.symm ▸ hxy)
  exact (Reachable.map (G.induceHomOfLE (G.self_subset_setBall C r)).toHom (hreachC ⟨x, hxC⟩)).trans
    (reachable_induce_of_walk_subset p (walk_support_subset_setBall p hp_le hxC))

/-- A finite vertex set `C : Finset X` is **connected in `G`** (`G.IsConnectedFinset C`) if the
induced subgraph `G.induce (C : Set X)` is connected (in particular `C.Nonempty`). -/
def IsConnectedFinset (G : SimpleGraph X) (C : Finset X) : Prop :=
  (G.induce (C : Set X)).Connected

lemma isConnectedFinset_def (G : SimpleGraph X) (C : Finset X) :
    G.IsConnectedFinset C = (G.induce (C : Set X)).Connected := rfl

@[grind =] theorem isConnectedFinset_iff {G : SimpleGraph X} {C : Finset X} :
    G.IsConnectedFinset C ↔ C.Nonempty ∧ (G.induce (C : Set X)).Preconnected := by
  rw [IsConnectedFinset, connected_iff, and_comm]
  exact and_congr_left' (Set.nonempty_coe_sort.trans Finset.coe_nonempty)

lemma IsConnectedFinset.nonempty {G : SimpleGraph X} {C : Finset X}
    (h : G.IsConnectedFinset C) : C.Nonempty := (isConnectedFinset_iff.mp h).1

@[simp, grind .] lemma not_isConnectedFinset_empty (G : SimpleGraph X) :
    ¬ G.IsConnectedFinset ∅ := by simp [isConnectedFinset_iff]

/-- Every singleton `{x}` is a connected finite vertex set in `G`. -/
@[simp, grind .] theorem isConnectedFinset_singleton (G : SimpleGraph X) (x : X) :
    G.IsConnectedFinset {x} := by
  rw [isConnectedFinset_iff]
  exact ⟨Finset.singleton_nonempty x, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv; subst hu hv; exact .refl _⟩

/-- If `C, D : Set X` induce connected subgraphs of `G` and some `x ∈ C`, `y ∈ D` satisfy
`G.edist x y ≤ 1`, then `C ∪ D` induces a connected subgraph of `G`. -/
theorem connected_induce_union_of_edist_le_one {G : SimpleGraph X} {C D : Set X}
    (hC : (G.induce C).Connected) (hD : (G.induce D).Connected)
    {x y : X} (hx : x ∈ C) (hy : y ∈ D) (hxy : G.edist x y ≤ 1) :
    (G.induce (C ∪ D)).Connected := by
  refine (G.induce (C ∪ D)).connected_iff_exists_forall_reachable.mpr ⟨⟨x, Or.inl hx⟩, ?_⟩
  have hbridge : (G.induce (C ∪ D)).Reachable ⟨x, Or.inl hx⟩ ⟨y, Or.inr hy⟩ := by
    rcases G.edist_le_one_iff_adj_or_eq.mp hxy with hadj | rfl
    · exact Adj.reachable hadj
    · exact Reachable.refl _
  rintro ⟨z, hzC | hzD⟩
  · exact Reachable.map (G.induceHomOfLE subset_union_left).toHom (hC.preconnected ⟨x, hx⟩ ⟨z, hzC⟩)
  · exact hbridge.trans
      (Reachable.map (G.induceHomOfLE subset_union_right).toHom (hD.preconnected ⟨y, hy⟩ ⟨z, hzD⟩))

/-- On a locally finite graph `G`, `setBall` of a connected `Finset X` is connected. -/
theorem IsConnectedFinset.setBall_toFinset {G : SimpleGraph X}
    (hlf : ∀ x : X, (G.neighborSet x).Finite) {C : Finset X} (hC : G.IsConnectedFinset C) (r : ℕ) :
    G.IsConnectedFinset (G.finite_setBall_of_locallyFinite hlf C.finite_toSet r).toFinset := by
  rw [IsConnectedFinset, Set.Finite.coe_toFinset]; exact G.connected_induce_setBall hC r

end SetBallAndConnectedFinset

section CombinatorialToast

variable {X : Type*}

/-- A collection `𝒞 : Set (Finset X)` is a **$q$-toast** (`G.IsToast q 𝒞`) on `G : SimpleGraph X`
if every `C ∈ 𝒞` is connected (`G.IsConnectedFinset C`), distinct `C, D ∈ 𝒞` satisfy
$B_G(C, q) \subseteq D$, $B_G(D, q) \subseteq C$, or $d_G(C, D) > q$, and every $G$-reachable pair
is jointly contained in some `C ∈ 𝒞`. -/
def IsToast (G : SimpleGraph X) (q : ℕ) (𝒞 : Set (Finset X)) : Prop :=
  (∀ C ∈ 𝒞, G.IsConnectedFinset C) ∧
    (∀ ⦃C D : Finset X⦄, C ∈ 𝒞 → D ∈ 𝒞 → C ≠ D →
      G.setBall (C : Set X) q ⊆ (D : Set X) ∨
        G.setBall (D : Set X) q ⊆ (C : Set X) ∨
        ∀ x ∈ C, ∀ y ∈ D, (q : ℕ∞) < G.edist x y) ∧
    (∀ ⦃x y : X⦄, G.Reachable x y → ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C)

lemma isToast_def (G : SimpleGraph X) (q : ℕ) (𝒞 : Set (Finset X)) :
    G.IsToast q 𝒞 =
      ((∀ C ∈ 𝒞, G.IsConnectedFinset C) ∧
        (∀ ⦃C D : Finset X⦄, C ∈ 𝒞 → D ∈ 𝒞 → C ≠ D →
          G.setBall (C : Set X) q ⊆ (D : Set X) ∨
            G.setBall (D : Set X) q ⊆ (C : Set X) ∨
            ∀ x ∈ C, ∀ y ∈ D, (q : ℕ∞) < G.edist x y) ∧
        (∀ ⦃x y : X⦄, G.Reachable x y → ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C)) := rfl

@[simp, grind =] lemma isToast_iff {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)} :
    G.IsToast q 𝒞 ↔
      (∀ C ∈ 𝒞, G.IsConnectedFinset C) ∧
        (∀ ⦃C D : Finset X⦄, C ∈ 𝒞 → D ∈ 𝒞 → C ≠ D →
          G.setBall (C : Set X) q ⊆ (D : Set X) ∨
            G.setBall (D : Set X) q ⊆ (C : Set X) ∨
            ∀ x ∈ C, ∀ y ∈ D, (q : ℕ∞) < G.edist x y) ∧
        (∀ ⦃x y : X⦄, G.Reachable x y → ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C) := Iff.rfl

lemma IsToast.isConnectedFinset {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) {C : Finset X} (hC : C ∈ 𝒞) : G.IsConnectedFinset C := hT.1 C hC

lemma IsToast.trichotomy {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) {C D : Finset X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞) (hne : C ≠ D) :
    G.setBall (C : Set X) q ⊆ (D : Set X) ∨
      G.setBall (D : Set X) q ⊆ (C : Set X) ∨
      ∀ x ∈ C, ∀ y ∈ D, (q : ℕ∞) < G.edist x y := hT.2.1 hC hD hne

lemma IsToast.exists_mem_of_reachable {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) {x y : X} (hxy : G.Reachable x y) : ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C :=
  hT.2.2 hxy

lemma IsToast.exists_mem_self {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) (x : X) : ∃ C ∈ 𝒞, x ∈ C :=
  let ⟨C, hC, hx, _⟩ := hT.exists_mem_of_reachable (Reachable.refl x); ⟨C, hC, hx⟩

/-- Monotonicity of toast parameter: every $q_2$-toast is a $q_1$-toast when $q_1 \le q_2$. -/
theorem IsToast.of_le {G : SimpleGraph X} {q₁ q₂ : ℕ} {𝒞 : Set (Finset X)}
    (hq : q₁ ≤ q₂) (hT : G.IsToast q₂ 𝒞) : G.IsToast q₁ 𝒞 := by
  refine ⟨hT.1, fun C D hC hD hne ↦ ?_, hT.2.2⟩
  rcases hT.trichotomy hC hD hne with hCD | hDC | hsep
  · exact Or.inl ((G.setBall_mono Subset.rfl hq).trans hCD)
  · exact Or.inr (Or.inl ((G.setBall_mono Subset.rfl hq).trans hDC))
  · exact Or.inr (Or.inr fun x hx y hy ↦ (Nat.cast_le.mpr hq).trans_lt (hsep x hx y hy))

/-- On an empty vertex type, `∅` is a $q$-toast for every $q \in \mathbb{N}$. -/
theorem isToast_empty_of_isEmpty [IsEmpty X] (G : SimpleGraph X) (q : ℕ) : G.IsToast q ∅ :=
  ⟨fun _ h ↦ False.elim h, fun _ _ h ↦ False.elim h, fun x ↦ isEmptyElim x⟩

/-- **Toast boundary trichotomy**: if distinct `C, D ∈ 𝒞` satisfy `G.edist x y ≤ q` for some
`x ∈ C`, `y ∈ D`, then $B_G(C, q) \subseteq D$ or $B_G(D, q) \subseteq C$. -/
theorem IsToast.setBall_subset_or_setBall_subset_of_edist_le {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsToast q 𝒞) {C D : Finset X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞)
    (hne : C ≠ D) {x y : X} (hx : x ∈ C) (hy : y ∈ D) (hd : G.edist x y ≤ q) :
    G.setBall (C : Set X) q ⊆ (D : Set X) ∨ G.setBall (D : Set X) q ⊆ (C : Set X) :=
  (hT.trichotomy hC hD hne).imp id fun h ↦
    h.resolve_right fun hsep ↦ not_lt_of_ge hd (hsep x hx y hy)

/-- **Toast overlap inclusion**: any two intersecting pieces `C, D ∈ 𝒞` satisfy `C ⊆ D ∨ D ⊆ C`. -/
theorem IsToast.subset_or_subset_of_inter_nonempty {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsToast q 𝒞) {C D : Finset X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞)
    (hinter : ((C : Set X) ∩ (D : Set X)).Nonempty) : C ⊆ D ∨ D ⊆ C := by
  rcases eq_or_ne C D with rfl | hne
  · exact Or.inl Finset.Subset.rfl
  · obtain ⟨x, hxC, hxD⟩ := hinter
    exact (hT.setBall_subset_or_setBall_subset_of_edist_le hC hD hne hxC hxD (by simp)).imp
      (fun h ↦ Finset.coe_subset.mp ((G.self_subset_setBall _ q).trans h))
      (fun h ↦ Finset.coe_subset.mp ((G.self_subset_setBall _ q).trans h))

/-- **Linear inclusion chain at a vertex**: if `x ∈ C` and `x ∈ D` for `C, D ∈ 𝒞`, then
`C ⊆ D ∨ D ⊆ C`. -/
theorem IsToast.subset_or_subset_of_mem {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) {C D : Finset X} (hC : C ∈ 𝒞) (hD : D ∈ 𝒞) {x : X}
    (hxC : x ∈ C) (hxD : x ∈ D) : C ⊆ D ∨ D ⊆ C :=
  hT.subset_or_subset_of_inter_nonempty hC hD ⟨x, hxC, hxD⟩

/-- Every nonempty subcollection `𝒮 ⊆ {C ∈ 𝒞 | x ∈ C}` has a unique `⊆`-minimum piece. -/
theorem IsToast.existsUnique_minimal_of_mem {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) (x : X) {𝒮 : Set (Finset X)}
    (h𝒮_sub : ∀ C ∈ 𝒮, C ∈ 𝒞 ∧ x ∈ C) (h𝒮_ne : 𝒮.Nonempty) :
    ∃! M : Finset X, M ∈ 𝒮 ∧ ∀ C ∈ 𝒮, M ⊆ C := by
  classical
  have hex_card : ∃ k : ℕ, ∃ M ∈ 𝒮, M.card = k := let ⟨C₀, hC₀⟩ := h𝒮_ne; ⟨C₀.card, C₀, hC₀, rfl⟩
  obtain ⟨M, hM𝒮, hMcard⟩ := Nat.find_spec hex_card
  have hmin : ∀ C ∈ 𝒮, M ⊆ C := fun C hC𝒮 ↦ by
    obtain ⟨hM𝒞, hxM⟩ := h𝒮_sub M hM𝒮; obtain ⟨hC𝒞, hxC⟩ := h𝒮_sub C hC𝒮
    rcases hT.subset_or_subset_of_mem hM𝒞 hC𝒞 hxM hxC with hMC | hCM
    · exact hMC
    · by_cases heq : C = M
      · exact heq ▸ Finset.Subset.rfl
      · exact False.elim (Nat.find_min hex_card
          (hMcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCM, heq⟩))
          ⟨C, hC𝒮, rfl⟩)
  exact ⟨M, ⟨hM𝒮, hmin⟩, fun M' ⟨hM'𝒮, hmin'⟩ ↦ Finset.Subset.antisymm (hmin' M hM𝒮) (hmin M' hM'𝒮)⟩

/-- For every vertex `x : X`, there is a unique `⊆`-minimal piece `M ∈ 𝒞` containing `x`. -/
theorem IsToast.existsUnique_minPiece {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsToast q 𝒞) (x : X) :
    ∃! M : Finset X, M ∈ 𝒞 ∧ x ∈ M ∧ ∀ C ∈ 𝒞, x ∈ C → M ⊆ C := by
  obtain ⟨C₀, hC₀, hx₀⟩ := hT.exists_mem_self x
  obtain ⟨M, ⟨⟨hM𝒞, hxM⟩, hmin⟩, hunique⟩ :=
    hT.existsUnique_minimal_of_mem (𝒮 := {C : Finset X | C ∈ 𝒞 ∧ x ∈ C}) x
      (fun _ h ↦ h) ⟨C₀, hC₀, hx₀⟩
  exact ⟨M, ⟨hM𝒞, hxM, fun C hC hxC ↦ hmin C ⟨hC, hxC⟩⟩,
    fun M' ⟨hM'𝒞, hxM', hmin'⟩ ↦ hunique M' ⟨⟨hM'𝒞, hxM'⟩, fun C ⟨hC, hxC⟩ ↦ hmin' C hC hxC⟩⟩

/-- Every nonempty `K : Finset X` inside one connected component of `G` is contained in some piece
`C ∈ 𝒞`. -/
theorem IsToast.exists_mem_subset_of_nonempty_reachable {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsToast q 𝒞) {K : Finset X} (hKne : K.Nonempty)
    (hreach : ∀ x ∈ K, ∀ y ∈ K, G.Reachable x y) : ∃ C ∈ 𝒞, K ⊆ C := by
  classical
  induction K using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hKne)
  | insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨C, hC, haC⟩ := hT.exists_mem_self a
      exact ⟨C, hC, Finset.singleton_subset_iff.mpr haC⟩
    · obtain ⟨C₁, hC₁, hSC₁⟩ := ih hSne fun x hx y hy ↦
        hreach x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      obtain ⟨b, hbS⟩ := hSne
      obtain ⟨C₂, hC₂, hbC₂, haC₂⟩ := hT.exists_mem_of_reachable
        (hreach b (Finset.mem_insert_of_mem hbS) a (Finset.mem_insert_self a S))
      rcases hT.subset_or_subset_of_mem hC₁ hC₂ (hSC₁ hbS) hbC₂ with h12 | h21
      · exact ⟨C₂, hC₂, Finset.insert_subset_iff.mpr ⟨haC₂, hSC₁.trans h12⟩⟩
      · exact ⟨C₁, hC₁, Finset.insert_subset_iff.mpr ⟨h21 haC₂, hSC₁⟩⟩

/-- **Finite connected set absorption**: every finite connected set `K : Finset X` is contained in
some piece `C ∈ 𝒞`. -/
theorem IsToast.exists_mem_subset_of_isConnectedFinset {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsToast q 𝒞) {K : Finset X} (hK : G.IsConnectedFinset K) :
    ∃ C ∈ 𝒞, K ⊆ C :=
  hT.exists_mem_subset_of_nonempty_reachable hK.nonempty fun x hx y hy ↦
    Reachable.map (Embedding.induce (K : Set X)).toHom (hK.preconnected ⟨x, hx⟩ ⟨y, hy⟩)

end CombinatorialToast

section InvariantSet

variable {X : Type*}

/-- A subset `M : Set X` is **$G$-invariant** (`G.IsInvariantSet M`) if every edge of `G` has both
endpoints in `M` or neither endpoint in `M`. -/
def IsInvariantSet (G : SimpleGraph X) (M : Set X) : Prop :=
  ∀ ⦃x y : X⦄, G.Adj x y → (x ∈ M ↔ y ∈ M)

lemma isInvariantSet_def (G : SimpleGraph X) (M : Set X) :
    G.IsInvariantSet M = (∀ ⦃x y : X⦄, G.Adj x y → (x ∈ M ↔ y ∈ M)) := rfl

@[grind =] lemma isInvariantSet_iff {G : SimpleGraph X} {M : Set X} :
    G.IsInvariantSet M ↔ ∀ ⦃x y : X⦄, G.Adj x y → (x ∈ M ↔ y ∈ M) := Iff.rfl

/-- Reachability invariance of `G.IsInvariantSet M`. -/
theorem IsInvariantSet.reachable_iff {G : SimpleGraph X} {M : Set X} (hM : G.IsInvariantSet M)
    {x y : X} (hxy : G.Reachable x y) : x ∈ M ↔ y ∈ M := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih => exact (hM hadj).trans ih

/-- Equivalence between `G.IsInvariantSet M` and `G.reachableSetoid.IsInvariantSet M`. -/
theorem isInvariantSet_iff_reachableSetoid {G : SimpleGraph X} {M : Set X} :
    G.IsInvariantSet M ↔ G.reachableSetoid.IsInvariantSet M :=
  ⟨fun hM _ _ hxy hx ↦ (hM.reachable_iff hxy).mp hx,
    fun hM _ _ hadj ↦ ⟨hM hadj.reachable, hM hadj.symm.reachable⟩⟩

/-- Complement closure of `SimpleGraph.IsInvariantSet`. -/
theorem IsInvariantSet.compl {G : SimpleGraph X} {M : Set X} (hM : G.IsInvariantSet M) :
    G.IsInvariantSet Mᶜ := fun _ _ hadj ↦ not_congr (hM hadj)

@[simp, grind =] lemma isInvariantSet_compl_iff {G : SimpleGraph X} {M : Set X} :
    G.IsInvariantSet Mᶜ ↔ G.IsInvariantSet M :=
  ⟨fun h ↦ compl_compl M ▸ h.compl, IsInvariantSet.compl⟩

@[simp, grind .] lemma isInvariantSet_empty (G : SimpleGraph X) : G.IsInvariantSet ∅ :=
  fun _ _ _ ↦ Iff.rfl

@[simp, grind .] lemma isInvariantSet_univ (G : SimpleGraph X) : G.IsInvariantSet univ :=
  fun _ _ _ ↦ Iff.rfl

/-- On a $G$-invariant subset `S : Set X`, induced graph distance equals ambient graph distance. -/
theorem IsInvariantSet.edist_induce_eq {G : SimpleGraph X} {S : Set X} (hS : G.IsInvariantSet S)
    (u v : S) : (G.induce S).edist u v = G.edist u.val v.val := by
  refine le_antisymm ?_ ((Embedding.induce S).toHom.edist_le u v)
  rcases eq_or_ne (G.edist u.val v.val) ⊤ with htop | hne
  · simp [htop]
  · obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    have hpS : ∀ z ∈ p.support, z ∈ S := fun z hz ↦ by
      classical exact (hS.reachable_iff (p.takeUntil z hz).reachable).mp u.property
    let p' : (G.induce S).Walk u v := p.induce S hpS
    have hlen : p'.length = p.length := by
      have hmap : p'.map (Embedding.induce S).toHom = p := by simp [p']
      exact (Walk.length_map _ _).symm.trans (congrArg Walk.length hmap)
    exact p'.edist_le.trans_eq ((congrArg Nat.cast hlen).trans hp)

/-- On a $G$-invariant subset `S : Set X`, reachability in `G.induce S` matches `G`. -/
theorem IsInvariantSet.reachable_induce_iff {G : SimpleGraph X} {S : Set X}
    (hS : G.IsInvariantSet S) (u v : S) : (G.induce S).Reachable u v ↔ G.Reachable u.val v.val := by
  rw [← edist_ne_top_iff_reachable, ← edist_ne_top_iff_reachable, hS.edist_induce_eq]

/-- Restricting a Borel graph `G` to any subset `S : Set X` yields a Borel graph on `S`. -/
theorem IsBorelGraph.induce [MeasurableSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    (S : Set X) : (G.induce S).IsBorelGraph :=
  (measurable_subtypeVal.prodMap measurable_subtypeVal) hG

/-- Restricting a bounded-degree graph `G` to any subset `S : Set X` preserves the degree bound. -/
theorem HasBoundedDegree.induce {G : SimpleGraph X} {d : ℕ} (hd : G.HasBoundedDegree d)
    (S : Set X) : (G.induce S).HasBoundedDegree d := fun u ↦ by
  have hsub : Subtype.val '' ((G.induce S).neighborSet u) ⊆ G.neighborSet u.val := by
    rintro _ ⟨v, hv, rfl⟩; exact hv
  rw [← Subtype.coe_injective.encard_image]
  exact (encard_le_encard hsub).trans (hd u.val)

end InvariantSet

end SimpleGraph

namespace Descriptive.BorelFinset

variable {X : Type*}

/-- Canonical constructor wrapping `s : Finset X` as `Descriptive.BorelFinset.ofFinset s`. -/
def ofFinset (s : Finset X) : BorelFinset X := ⟨s⟩

lemma ofFinset_def (s : Finset X) : ofFinset s = ⟨s⟩ := rfl

@[simp, grind =] lemma toFinset_ofFinset (s : Finset X) : (ofFinset s).toFinset = s := rfl

@[simp, grind =] lemma ofFinset_toFinset (B : BorelFinset X) : ofFinset B.toFinset = B := rfl

@[simp, grind =] lemma mem_ofFinset {s : Finset X} {x : X} : x ∈ ofFinset s ↔ x ∈ s := Iff.rfl

@[simp, grind =] lemma card_ofFinset (s : Finset X) : (ofFinset s).card = s.card := rfl

/-- Pushforward of a `BorelFinset Y` along an injective map `f : Y ↪ X`. -/
def mapEmbedding {Y : Type*} (f : Y ↪ X) (B : BorelFinset Y) : BorelFinset X := ⟨B.toFinset.map f⟩

lemma mapEmbedding_def {Y : Type*} (f : Y ↪ X) (B : BorelFinset Y) :
    mapEmbedding f B = ⟨B.toFinset.map f⟩ := rfl

@[simp, grind =] lemma toFinset_mapEmbedding {Y : Type*} (f : Y ↪ X) (B : BorelFinset Y) :
    (mapEmbedding f B).toFinset = B.toFinset.map f := rfl

@[simp, grind =] lemma card_mapEmbedding {Y : Type*} (f : Y ↪ X) (B : BorelFinset Y) :
    (mapEmbedding f B).card = B.card := Finset.card_map f

/-- `BorelFinset.mapEmbedding f` is measurable for measurable `f : Y ↪ X` between standard Borel
spaces. -/
theorem measurable_mapEmbedding {Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {f : Y ↪ X} (hf : Measurable f) :
    Measurable (mapEmbedding f) := by
  refine measurable_borelFinset_of_measurableSet_mem ?_ ?_
  · have hmem : {p : BorelFinset Y × X | p.2 ∈ mapEmbedding f p.1} =
        {p : BorelFinset Y × X | ∃ y ∈ p.1, (p, y) ∈ {q : (BorelFinset Y × X) × Y |
          f q.2 = q.1.2}} := by ext ⟨B, x⟩; simp [mapEmbedding, BorelFinset.mem_def]
    rw [hmem]
    exact measurable_fst.measurableSet_exists_mem_borelFinset
      ((hf.comp measurable_snd).measurableSet_eq_of_standardBorel
        (measurable_snd.comp measurable_fst))
  · simpa [card_mapEmbedding] using measurable_borelFinsetCard (α := Y)

end Descriptive.BorelFinset

namespace SimpleGraph

section BorelToast

variable {X : Type*} [MeasurableSpace X]

/-- A collection `𝒞 : Set (Finset X)` is a **Borel $q$-toast** (`G.IsBorelToast q 𝒞`) on a graph
`G : SimpleGraph X` if `G.IsToast q 𝒞` holds and `{B : BorelFinset X | B.toFinset ∈ 𝒞}` is
measurable in `Descriptive.BorelFinset X` when `X` is a standard Borel space. -/
def IsBorelToast [StandardBorelSpace X] (G : SimpleGraph X) (q : ℕ) (𝒞 : Set (Finset X)) : Prop :=
  G.IsToast q 𝒞 ∧ MeasurableSet {B : BorelFinset X | B.toFinset ∈ 𝒞}

lemma isBorelToast_def [StandardBorelSpace X] (G : SimpleGraph X) (q : ℕ) (𝒞 : Set (Finset X)) :
    G.IsBorelToast q 𝒞 = (G.IsToast q 𝒞 ∧ MeasurableSet {B : BorelFinset X | B.toFinset ∈ 𝒞}) := rfl

@[simp, grind =] lemma isBorelToast_iff [StandardBorelSpace X] {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} :
    G.IsBorelToast q 𝒞 ↔ G.IsToast q 𝒞 ∧ MeasurableSet {B : BorelFinset X | B.toFinset ∈ 𝒞} :=
  Iff.rfl

lemma IsBorelToast.isToast [StandardBorelSpace X] {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsBorelToast q 𝒞) : G.IsToast q 𝒞 := hT.1

lemma IsBorelToast.measurableSet [StandardBorelSpace X] {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsBorelToast q 𝒞) :
    MeasurableSet {B : BorelFinset X | B.toFinset ∈ 𝒞} := hT.2

/-- Monotonicity of Borel $q$-toasts in $q$. -/
theorem IsBorelToast.of_le [StandardBorelSpace X] {G : SimpleGraph X} {q₁ q₂ : ℕ}
    {𝒞 : Set (Finset X)} (hq : q₁ ≤ q₂) (hT : G.IsBorelToast q₂ 𝒞) : G.IsBorelToast q₁ 𝒞 :=
  ⟨hT.1.of_le hq, hT.2⟩

/-- On an empty standard Borel space, `∅` is a Borel $q$-toast for every $q \in \mathbb{N}$. -/
theorem isBorelToast_empty_of_isEmpty [StandardBorelSpace X] [IsEmpty X]
    (G : SimpleGraph X) (q : ℕ) : G.IsBorelToast q ∅ :=
  ⟨G.isToast_empty_of_isEmpty q, by simp⟩

private noncomputable def borelMaskSubset [StandardBorelSpace X] [Nonempty X]
    (k : ℕ) (m : Fin k → Bool) (B : BorelFinset X) : BorelFinset X := by
  classical
  exact ⟨(Finset.univ.filter fun i : Fin k ↦ m i = true).image fun i ↦ finsetBorelElem i.val B⟩

private lemma card_borelMaskSubset_eq [StandardBorelSpace X] [Nonempty X]
    {k : ℕ} (m : Fin k → Bool) {B : BorelFinset X} (hB : B.card = k) :
    (borelMaskSubset k m B).card = (Finset.univ.filter fun i : Fin k ↦ m i = true).card := by
  classical
  let _ : LinearOrder X := borelLinearOrder X
  refine Finset.card_image_of_injOn fun i _ j _ hij ↦ ?_
  have hi' : i.val < B.card := hB ▸ i.isLt; have hj' : j.val < B.card := hB ▸ j.isLt
  rw [finsetBorelElem_eq_orderEmbOfFin hi', finsetBorelElem_eq_orderEmbOfFin hj'] at hij
  exact Fin.ext (Fin.mk.inj_iff.mp ((B.toFinset.orderEmbOfFin rfl).injective hij))

private lemma measurable_borelMaskSubset_on_card [StandardBorelSpace X] [Nonempty X]
    (k : ℕ) (m : Fin k → Bool) :
    Measurable fun B : BorelFinset X ↦ if B.card = k then borelMaskSubset k m B else ∅ := by
  classical
  let g : BorelFinset X → BorelFinset X := fun B ↦ if B.card = k then borelMaskSubset k m B else ∅
  refine measurable_borelFinset_of_measurableSet_mem (g := g) ?_ ?_
  · have hmem : {p : BorelFinset X × X | p.2 ∈ g p.1} =
        {p : BorelFinset X × X | p.1.card = k} ∩
          ⋃ (i : Fin k) (_ : m i = true), {p : BorelFinset X × X | finsetBorelElem i.val p.1 =
              p.2} :=
      Set.ext fun ⟨B, x⟩ ↦ by by_cases hk : B.card = k <;> simp [g, hk, borelMaskSubset]
    rw [hmem]
    exact ((measurable_borelFinsetCard.comp measurable_fst) (measurableSet_singleton k)).inter
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
        ((measurable_finsetBorelElem i.val).comp measurable_fst).measurableSet_eq_of_standardBorel
          measurable_snd)
  · have hcard : (fun B : BorelFinset X ↦ (g B).card) = fun B ↦
        if B.card = k then (Finset.univ.filter fun i : Fin k ↦ m i = true).card else 0 :=
      funext fun B ↦ by
        dsimp only [g]; split_ifs with hk; exacts [card_borelMaskSubset_eq m hk, rfl]
    rw [hcard]
    exact Measurable.ite (measurable_borelFinsetCard (measurableSet_singleton k))
      measurable_const measurable_const

private lemma subset_toFinset_iff_exists_mask [StandardBorelSpace X] [Nonempty X]
    {B : BorelFinset X} {k : ℕ} (hk : B.card = k) {E : Finset X} :
    E ⊆ B.toFinset ↔ ∃ m : Fin k → Bool, (borelMaskSubset k m B).toFinset = E := by
  classical
  refine ⟨fun hEB ↦ ⟨fun i ↦ decide (finsetBorelElem i.val B ∈ E), Finset.ext fun x ↦ ?_⟩, ?_⟩
  · simp only [borelMaskSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq]
    refine ⟨fun ⟨_, hiE, hx⟩ ↦ hx ▸ hiE, fun hxE ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := mem_iff_exists_finsetBorelElem.mp (hEB hxE)
    exact ⟨⟨i, hk ▸ hi⟩, hxE, rfl⟩
  · rintro ⟨m, rfl⟩ x hx
    simp only [borelMaskSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨i, -, rfl⟩
    exact mem_iff_exists_finsetBorelElem.mpr ⟨i.val, hk ▸ i.isLt, rfl⟩

private lemma minPiece_rel_iff_mask [StandardBorelSpace X] [Nonempty X]
    {G : SimpleGraph X} {q : ℕ} {𝒞 : Set (Finset X)} (hT : G.IsToast q 𝒞)
    {x : X} {B : BorelFinset X} {k : ℕ} (hk : B.card = k) :
    (B.toFinset ∈ 𝒞 ∧ x ∈ B.toFinset ∧ ∀ C ∈ 𝒞, x ∈ C → B.toFinset ⊆ C) ↔
      B.toFinset ∈ 𝒞 ∧ x ∈ B ∧
        ∀ m : Fin k → Bool, m ≠ (fun _ ↦ true) →
          x ∈ borelMaskSubset k m B → (borelMaskSubset k m B).toFinset ∉ 𝒞 := by
  classical
  refine ⟨fun ⟨hB𝒞, hxB, hmin⟩ ↦ ⟨hB𝒞, hxB, fun m hm_ne hxm hm𝒞 ↦ ?_⟩,
    fun ⟨hB𝒞, hxB, hno_mask⟩ ↦ ⟨hB𝒞, hxB, fun C hC𝒞 hxC ↦ ?_⟩⟩
  · have hsub := hmin _ hm𝒞 hxm
    have hsub' := (subset_toFinset_iff_exists_mask hk).mpr ⟨m, rfl⟩
    have heq_card : (borelMaskSubset k m B).card = k := by
      rw [BorelFinset.card_def, Finset.Subset.antisymm hsub' hsub, ← BorelFinset.card_def, hk]
    rw [card_borelMaskSubset_eq m hk] at heq_card
    have huniv : (Finset.univ.filter fun i : Fin k ↦ m i = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [heq_card])
    refine hm_ne (funext fun i ↦ ?_)
    have hi : i ∈ Finset.univ.filter (fun j : Fin k ↦ m j = true) := by rw [huniv]; simp
    exact (Finset.mem_filter.mp hi).2
  · rcases hT.subset_or_subset_of_mem hB𝒞 hC𝒞 hxB hxC with hBC | hCB
    · exact hBC
    · obtain ⟨m, hmE⟩ := (subset_toFinset_iff_exists_mask hk).mp hCB
      by_cases hm_all : m = fun _ ↦ true
      · subst hm_all
        refine hmE ▸ fun y hy ↦ ?_
        obtain ⟨i, hi, rfl⟩ := mem_iff_exists_finsetBorelElem.mp hy
        simp only [borelMaskSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨i, hk ▸ hi⟩, rfl⟩
      · exact False.elim (hno_mask m hm_all (by simpa [BorelFinset.mem_def, hmE] using hxC)
          (hmE.symm ▸ hC𝒞))

/-- Canonical Borel minimal-piece map `hT.minPiece : X → Finset X` selecting the unique `⊆`-minimal
piece of `𝒞` containing `x`. -/
noncomputable def IsBorelToast.minPiece [StandardBorelSpace X] {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (_hT : G.IsBorelToast q 𝒞) (x : X) : Finset X :=
  (borelSectionSelector
    {p : X × BorelFinset X |
      p.2.toFinset ∈ 𝒞 ∧ p.1 ∈ p.2.toFinset ∧ ∀ C ∈ 𝒞, p.1 ∈ C → p.2.toFinset ⊆ C} x).toFinset

/-- Measurability of `x ↦ BorelFinset.ofFinset (hT.minPiece x)` for any Borel $q$-toast `hT`. -/
theorem IsBorelToast.measurable_ofFinset_minPiece [StandardBorelSpace X] {G : SimpleGraph X}
    {q : ℕ} {𝒞 : Set (Finset X)} (hT : G.IsBorelToast q 𝒞) :
    Measurable (fun x : X ↦ BorelFinset.ofFinset (hT.minPiece x)) := by
  let R : Set (X × BorelFinset X) :=
    {p : X × BorelFinset X |
      p.2.toFinset ∈ 𝒞 ∧ p.1 ∈ p.2.toFinset ∧ ∀ C ∈ 𝒞, p.1 ∈ C → p.2.toFinset ⊆ C}
  change Measurable (borelSectionSelector R)
  by_cases hne : Nonempty X
  · have hR_eq : R = ⋃ k : ℕ,
        ({p : X × BorelFinset X | p.2.card = k} ∩ {p : X × BorelFinset X | p.2.toFinset ∈ 𝒞} ∩
          {p : X × BorelFinset X | p.1 ∈ p.2} ∩
          ⋂ (m : Fin k → Bool) (_ : m ≠ fun _ ↦ true),
            ({p : X × BorelFinset X |
                p.1 ∈ (if p.2.card = k then borelMaskSubset k m p.2 else ∅)} ∩
              {p : X × BorelFinset X |
                (if p.2.card = k then borelMaskSubset k m p.2 else ∅).toFinset ∈ 𝒞})ᶜ) := by
      ext ⟨x, B⟩
      simp only [R, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, not_and]
      refine ⟨fun h ↦ ⟨B.card, ⟨⟨⟨rfl, ?_⟩, ?_⟩, fun m hm hxm ↦ ?_⟩⟩,
        fun ⟨k, ⟨⟨⟨hk, hB𝒞⟩, hxB⟩, hmask⟩⟩ ↦ ?_⟩
      · exact ((minPiece_rel_iff_mask hT.1 (hk := rfl)).mp h).1
      · exact ((minPiece_rel_iff_mask hT.1 (hk := rfl)).mp h).2.1
      · simp only [↓reduceIte] at hxm ⊢
        exact ((minPiece_rel_iff_mask hT.1 (hk := rfl)).mp h).2.2 m hm hxm
      · exact (minPiece_rel_iff_mask hT.1 hk).mpr
          ⟨hB𝒞, hxB, fun m hm hxm ↦ by simpa [hk, hxm] using hmask m hm⟩
    have hR_meas : MeasurableSet R := by
      rw [hR_eq]
      refine MeasurableSet.iUnion fun k ↦ ?_
      refine ((((measurable_borelFinsetCard.comp measurable_snd) (measurableSet_singleton k)).inter
        (measurable_snd hT.2)).inter
        (measurable_fst.measurableSet_mem_borelFinset measurable_snd)).inter ?_
      refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
      have hgm : Measurable fun p : X × BorelFinset X ↦
          if p.2.card = k then borelMaskSubset k m p.2 else ∅ :=
        (measurable_borelMaskSubset_on_card k m).comp measurable_snd
      exact ((measurable_fst.measurableSet_mem_borelFinset hgm).inter (hgm hT.2)).compl
    have hsec : ∀ x : X, (verticalSection R x).encard ≤ (1 : ℕ) := fun x ↦ by
      obtain ⟨M, _, hunique⟩ := hT.1.existsUnique_minPiece x
      exact (encard_le_encard fun B hB ↦
        mem_singleton_iff.mpr (BorelFinset.ext (hunique B.toFinset hB))).trans_eq (by simp)
    exact hR_meas.measurable_borelSectionSelector hsec
  · intro _ _; convert MeasurableSet.empty; ext x; exact False.elim (hne ⟨x⟩)

/-- Specification of `IsBorelToast.minPiece`: `hT.minPiece x` belongs to `𝒞`, contains `x`, and is
contained in every `C ∈ 𝒞` containing `x`. -/
theorem IsBorelToast.minPiece_spec [StandardBorelSpace X] {G : SimpleGraph X} {q : ℕ}
    {𝒞 : Set (Finset X)} (hT : G.IsBorelToast q 𝒞) (x : X) :
    hT.minPiece x ∈ 𝒞 ∧ x ∈ hT.minPiece x ∧ ∀ C ∈ 𝒞, x ∈ C → hT.minPiece x ⊆ C := by
  let R : Set (X × BorelFinset X) :=
    {p : X × BorelFinset X |
      p.2.toFinset ∈ 𝒞 ∧ p.1 ∈ p.2.toFinset ∧ ∀ C ∈ 𝒞, p.1 ∈ C → p.2.toFinset ⊆ C}
  obtain ⟨M, hM, _⟩ := hT.1.existsUnique_minPiece x
  have hsec : ∀ z : X, (verticalSection R z).encard ≤ (1 : ℕ) := fun z ↦ by
    obtain ⟨Mz, _, huniquez⟩ := hT.1.existsUnique_minPiece z
    exact (encard_le_encard fun B hB ↦
      mem_singleton_iff.mpr (BorelFinset.ext (huniquez B.toFinset hB))).trans_eq (by simp)
  exact mk_borelSectionSelector_mem hsec ⟨(x, BorelFinset.ofFinset M), hM, rfl⟩

/-- **Borel minimal-piece selector**: for any locally finite Borel graph `G` on a standard Borel
space `X` and any Borel $q$-toast `𝒞` on `G`, there exists `minPiece : X → Finset X` such that
`x ↦ BorelFinset.ofFinset (minPiece x)` is measurable and `minPiece x` is the unique `⊆`-minimal
piece of `𝒞` containing `x` for every `x : X`. -/
theorem IsBorelToast.exists_measurable_minPiece [StandardBorelSpace X] {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) {q : ℕ} {𝒞 : Set (Finset X)}
    (hT : G.IsBorelToast q 𝒞) :
    ∃ minPiece : X → Finset X,
      Measurable (fun x : X ↦ BorelFinset.ofFinset (minPiece x)) ∧
      (∀ x : X, (G.neighborSet x).Finite ∧ minPiece x ∈ 𝒞 ∧ x ∈ minPiece x ∧
        ∀ C ∈ 𝒞, x ∈ C → minPiece x ⊆ C) :=
  ⟨hT.minPiece, hT.measurable_ofFinset_minPiece,
    fun x ↦ ⟨hG.finite_neighborSet x, hT.minPiece_spec x⟩⟩

end BorelToast

section StagewiseBaireToast

private def toastBaseRad (q n : ℕ) : ℕ := (Nat.unpair n).2 + q + 1

private def toastGrow (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let g := toastGrow q n
      g + (2 * (q + g) + 2 * (toastBaseRad q n + g))

private def toastRad (q n : ℕ) : ℕ := q + toastGrow q n

private def toastDiam (q n : ℕ) : ℕ := 2 * (toastBaseRad q n + toastGrow q n)

private def toastSep (q n : ℕ) : ℕ := toastDiam q n + 3 * toastRad q n + 4 * q + 4

private lemma toastGrow_succ (q n : ℕ) :
    toastGrow q (n + 1) = toastGrow q n + (2 * toastRad q n + toastDiam q n) := rfl

private lemma q_le_toastRad (q n : ℕ) : q ≤ toastRad q n := Nat.le_add_right _ _

private noncomputable def openBasisEnum (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] (k : ℕ) : Set X := by
  classical
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  exact if _ : Nonempty (countableBasis X) then
    ((exists_surjective_nat (countableBasis X)).choose k : Set X)
  else ∅

private lemma isOpen_openBasisEnum {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (k : ℕ) : IsOpen (openBasisEnum X k) := by
  classical
  dsimp only [openBasisEnum]; split_ifs
  · exact isOpen_of_mem_countableBasis ((exists_surjective_nat
      (countableBasis X)).choose k).property
  · exact isOpen_empty

private lemma exists_openBasisEnum_eq {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {V : Set X} (hV : V ∈ countableBasis X) :
    ∃ k : ℕ, openBasisEnum X k = V := by
  classical
  have : Countable (countableBasis X) := (countable_countableBasis X).to_subtype
  have hne : Nonempty (countableBasis X) := ⟨⟨V, hV⟩⟩
  obtain ⟨k, hk⟩ := (exists_surjective_nat (countableBasis X)).choose_spec ⟨V, hV⟩
  exact ⟨k, by dsimp only [openBasisEnum]; rw [dite_eq_left_of_eq_true (eq_true hne), hk]⟩

private noncomputable def pickToastColorClass {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [StandardBorelSpace X]
    (G : SimpleGraph X) (Δ q n : ℕ) : Set X := by
  classical
  let d_n : ℕ := (Δ + 1) ^ toastSep q n
  let c : X → Fin (d_n + 1) := (G.powerGraph (toastSep q n)).kstColoring d_n
  let good : Finset (Fin (d_n + 1)) :=
    Finset.univ.filter fun a ↦ ¬ IsMeagre (openBasisEnum X (Nat.unpair n).1 ∩ c ⁻¹' {a})
  exact c ⁻¹' {if h : good.Nonempty then good.min' h else 0}

private lemma pickToastColorClass_spec {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q n : ℕ) :
    MeasurableSet (pickToastColorClass G Δ q n) ∧
      (∀ ⦃x y : X⦄, x ∈ pickToastColorClass G Δ q n → y ∈ pickToastColorClass G Δ q n →
        x ≠ y → (toastSep q n : ℕ∞) < G.edist x y) ∧
      ((openBasisEnum X (Nat.unpair n).1).Nonempty →
        ¬ IsMeagre (openBasisEnum X (Nat.unpair n).1 ∩ pickToastColorClass G Δ q n)) := by
  classical
  let s_n := toastSep q n; let d_n := (Δ + 1) ^ s_n
  let c : X → Fin (d_n + 1) := (G.powerGraph s_n).kstColoring d_n
  have hc : (G.powerGraph s_n).IsBorelProperColoring c :=
    (hG.powerGraph hΔ s_n).isBorelProperColoring_kstColoring (hΔ.powerGraph s_n)
  let U := openBasisEnum X (Nat.unpair n).1
  let good : Finset (Fin (d_n + 1)) := Finset.univ.filter fun a ↦ ¬ IsMeagre (U ∩ c ⁻¹' {a})
  let a₀ : Fin (d_n + 1) := if h : good.Nonempty then good.min' h else 0
  have heq : pickToastColorClass G Δ q n = c ⁻¹' {a₀} := rfl
  refine ⟨heq ▸ hc.measurableSet_preimage_singleton a₀, fun x y hx hy hne ↦ ?_, fun hUne ↦ ?_⟩
  · rw [heq, mem_preimage, mem_singleton_iff] at hx hy
    by_contra! hle
    exact hc.ne_of_adj (powerGraph_adj.mpr ⟨hne, hle⟩) (hx.trans hy.symm)
  · have hU_not_m : ¬ IsMeagre U := not_isMeagre_of_isOpen (isOpen_openBasisEnum _) hUne
    have hgood_ne : good.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hcov : U = ⋃ a : Fin (d_n + 1), (U ∩ c ⁻¹' {a}) := by ext; simp
      refine hU_not_m (hcov ▸ isMeagre_iUnion fun a ↦ ?_)
      by_contra hnm
      exact Finset.notMem_empty a (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnm⟩)
    have ha₀_mem : a₀ ∈ good := by
      dsimp only [a₀]; rw [dite_eq_left hgood_ne]; exact Finset.min'_mem _ hgood_ne
    exact heq ▸ (Finset.mem_filter.mp ha₀_mem).2

private def toastAnnexSet {X : Type*} (G : SimpleGraph X) (r : ℕ)
    (ℱ : Set (Set X)) (A : Set X) : Set X :=
  A ∪ ⋃ (D ∈ ℱ) (_ : ∃ a ∈ A, ∃ d ∈ D, G.edist a d ≤ (r : ℕ)), G.setBall D r

private lemma finite_toastAnnexSet {X : Type*} {G : SimpleGraph X}
    (hlf : ∀ x : X, (G.neighborSet x).Finite) (r : ℕ) {ℱ : Set (Set X)}
    (hℱ_fin : ∀ D ∈ ℱ, D.Finite) (hℱ_disj : ℱ.PairwiseDisjoint id)
    {A : Set X} (hA : A.Finite) : (toastAnnexSet G r ℱ A).Finite := by
  classical
  let hit : Set (Set X) := {D ∈ ℱ | ∃ a ∈ A, ∃ d ∈ D, G.edist a d ≤ (r : ℕ)}
  have hball_fin : (G.setBall A r).Finite := G.finite_setBall_of_locallyFinite hlf hA r
  have hhit_fin : hit.Finite := by
    choose f hf using fun D : hit ↦ show ∃ d : G.setBall A r, d.val ∈ D.val from
      let ⟨_, a, ha, d, hd, had⟩ := D.property; ⟨⟨d, a, ha, had⟩, hd⟩
    have hinj : Injective f := fun D₁ D₂ heq ↦ Subtype.ext <| by
      by_contra hne
      exact Set.disjoint_left.mp (hℱ_disj D₁.property.1 D₂.property.1 hne) (hf D₁) (heq ▸ hf D₂)
    have : Finite (G.setBall A r) := hball_fin.to_subtype
    exact Finite.of_injective f hinj
  have heq : toastAnnexSet G r ℱ A = A ∪ ⋃ D ∈ hit, G.setBall D r := by
    ext z; simp only [toastAnnexSet, hit, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact or_congr_right ⟨fun ⟨D, hD, hex, hz⟩ ↦ ⟨D, ⟨hD, hex⟩, hz⟩,
      fun ⟨D, ⟨hD, hex⟩, hz⟩ ↦ ⟨D, hD, hex, hz⟩⟩
  exact heq ▸ hA.union (hhit_fin.biUnion fun D hD ↦
    G.finite_setBall_of_locallyFinite hlf (hℱ_fin D hD.1) r)

private lemma connected_induce_toastAnnexSet {X : Type*} {G : SimpleGraph X} (r : ℕ)
    {ℱ : Set (Set X)} (hℱ_conn : ∀ D ∈ ℱ, (G.induce D).Connected)
    {A : Set X} (hA_conn : (G.induce A).Connected) :
    (G.induce (toastAnnexSet G r ℱ A)).Connected := by
  obtain ⟨⟨a₀, ha₀⟩, hreachA⟩ := (G.induce A).connected_iff_exists_forall_reachable.mp hA_conn
  let T := toastAnnexSet G r ℱ A
  have hAT : A ⊆ T := subset_union_left
  refine (G.induce T).connected_iff_exists_forall_reachable.mpr ⟨⟨a₀, hAT ha₀⟩, ?_⟩
  rintro ⟨z, hzA | hzU⟩
  · exact Reachable.map (G.induceHomOfLE hAT).toHom (hreachA ⟨z, hzA⟩)
  · simp only [mem_iUnion, exists_prop] at hzU
    obtain ⟨D, hDℱ, ⟨a, haA, d, hdD, had⟩, hzBall⟩ := hzU
    have hBall_sub : G.setBall D r ⊆ T := fun w hw ↦
      Or.inr (mem_iUnion₂.mpr ⟨D, hDℱ, mem_iUnion.mpr ⟨⟨a, haA, d, hdD, had⟩, hw⟩⟩)
    have hBall_conn := G.connected_induce_setBall (hℱ_conn D hDℱ) r
    have ha_in_Ball : a ∈ G.setBall D r := ⟨d, hdD, G.edist_comm.trans_le had⟩
    exact (Reachable.map (G.induceHomOfLE hAT).toHom (hreachA ⟨a, haA⟩)).trans
      (Reachable.map (G.induceHomOfLE hBall_sub).toHom
        (hBall_conn.preconnected ⟨a, ha_in_Ball⟩ ⟨z, hzBall⟩))

private lemma toastAnnexSet_subset_setBall {X : Type*} {G : SimpleGraph X} (r δ : ℕ)
    {ℱ : Set (Set X)} (hℱ_diam : ∀ D ∈ ℱ, ∀ x ∈ D, ∀ y ∈ D, G.edist x y ≤ (δ : ℕ)) (A : Set X) :
    toastAnnexSet G r ℱ A ⊆ G.setBall A (2 * r + δ) := by
  rintro z (hzA | hzU)
  · exact G.self_subset_setBall A _ hzA
  · simp only [mem_iUnion, exists_prop] at hzU
    obtain ⟨D, hDℱ, ⟨a, haA, d, hdD, had⟩, d', hd'D, hd'z⟩ := hzU
    refine ⟨a, haA, ?_⟩
    calc G.edist a z ≤ G.edist a d + G.edist d z := G.edist_triangle
      _ ≤ G.edist a d + (G.edist d d' + G.edist d' z) := add_le_add_right G.edist_triangle _
      _ ≤ (r : ℕ∞) + ((δ : ℕ∞) + (r : ℕ∞)) :=
          add_le_add had (add_le_add (hℱ_diam D hDℱ d hdD d' hd'D) hd'z)
      _ = ((2 * r + δ : ℕ) : ℕ∞) := by push_cast; ring

private def toastDownwardLoop {X : Type*} (G : SimpleGraph X) (q : ℕ)
    (fam : ℕ → Set (Set X)) : ℕ → Set X → Set X
  | 0, A => A
  | k + 1, A => toastDownwardLoop G q fam k (toastAnnexSet G (toastRad q k) (fam k) A)

private noncomputable def toastStagePieceRaw {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [StandardBorelSpace X]
    (G : SimpleGraph X) (Δ q : ℕ) : ℕ → X → Set X
  | n =>
      let prevFam : ℕ → Set (Set X) := fun i ↦
        if hi : i < n then
          have : i < n := hi
          toastStagePieceRaw G Δ q i '' pickToastColorClass G Δ q i
        else ∅
      fun s ↦ toastDownwardLoop G q prevFam n (G.setBall {s} (toastBaseRad q n))
termination_by n => n

private lemma toastDownwardLoop_congr {X : Type*} (G : SimpleGraph X) (q : ℕ)
    {fam₁ fam₂ : ℕ → Set (Set X)} {k : ℕ} (h : ∀ i < k, fam₁ i = fam₂ i) (A : Set X) :
    toastDownwardLoop G q fam₁ k A = toastDownwardLoop G q fam₂ k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    simp only [toastDownwardLoop, h k (Nat.lt_succ_self k)]
    exact ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)) _

private lemma toastStagePieceRaw_eq {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [StandardBorelSpace X]
    (G : SimpleGraph X) (Δ q n : ℕ) (s : X) :
    toastStagePieceRaw G Δ q n s =
      toastDownwardLoop G q
        (fun i ↦ if i < n then toastStagePieceRaw G Δ q i '' pickToastColorClass G Δ q i else ∅)
        n (G.setBall {s} (toastBaseRad q n)) := by
  rw [toastStagePieceRaw]; exact toastDownwardLoop_congr G q (fun i hi ↦ by simp [hi]) _

private lemma subset_toastDownwardLoop {X : Type*} (G : SimpleGraph X) (q : ℕ)
    (fam : ℕ → Set (Set X)) (k : ℕ) (A : Set X) : A ⊆ toastDownwardLoop G q fam k A := by
  induction k generalizing A with
  | zero => exact Subset.rfl
  | succ _ ih => exact subset_union_left.trans (ih _)

private lemma toastDownwardLoop_subset_setBall {X : Type*} {G : SimpleGraph X} (q : ℕ)
    {fam : ℕ → Set (Set X)} {k : ℕ}
    (hdiam : ∀ i < k, ∀ D ∈ fam i, ∀ x ∈ D, ∀ y ∈ D, G.edist x y ≤ (toastDiam q i : ℕ))
    (A : Set X) : toastDownwardLoop G q fam k A ⊆ G.setBall A (toastGrow q k) := by
  induction k generalizing A with
  | zero => simp [toastDownwardLoop, toastGrow]
  | succ k ih =>
    simp only [toastDownwardLoop]
    have h1 := ih (fun i hi ↦ hdiam i (Nat.lt_succ_of_lt hi))
      (toastAnnexSet G (toastRad q k) (fam k) A)
    have h2 : G.setBall (toastAnnexSet G (toastRad q k) (fam k) A) (toastGrow q k) ⊆
        G.setBall (G.setBall A (2 * toastRad q k + toastDiam q k)) (toastGrow q k) :=
      G.setBall_mono (toastAnnexSet_subset_setBall (toastRad q k) (toastDiam q k)
        (hdiam k (Nat.lt_succ_self k)) A) le_rfl
    exact h1.trans (h2.trans ((G.setBall_setBall_subset A _ _).trans
      (G.setBall_mono Subset.rfl (by rw [toastGrow_succ, add_comm]))))

private lemma toastStagePieceRaw_props {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q : ℕ) :
    ∀ n : ℕ,
      (∀ s : X, G.setBall {s} (toastBaseRad q n) ⊆ toastStagePieceRaw G Δ q n s) ∧
      (∀ s : X, toastStagePieceRaw G Δ q n s ⊆
        G.setBall {s} (toastBaseRad q n + toastGrow q n)) ∧
      (∀ s : X, (toastStagePieceRaw G Δ q n s).Finite) ∧
      (∀ s : X, (G.induce (toastStagePieceRaw G Δ q n s)).Connected) ∧
      (∀ s : X, ∀ x ∈ toastStagePieceRaw G Δ q n s, ∀ y ∈ toastStagePieceRaw G Δ q n s,
        G.edist x y ≤ (toastDiam q n : ℕ)) ∧
      (∀ ⦃s₁ s₂ : X⦄, s₁ ∈ pickToastColorClass G Δ q n → s₂ ∈ pickToastColorClass G Δ q n →
        s₁ ≠ s₂ → ∀ x ∈ toastStagePieceRaw G Δ q n s₁, ∀ y ∈ toastStagePieceRaw G Δ q n s₂,
          ((3 * toastRad q n + 4 * q + 4 : ℕ) : ℕ∞) < G.edist x y) ∧
      (∀ i < n, ∀ s ∈ pickToastColorClass G Δ q n, ∀ t ∈ pickToastColorClass G Δ q i,
        G.setBall (toastStagePieceRaw G Δ q i t) q ⊆ toastStagePieceRaw G Δ q n s ∨
          ∀ x ∈ toastStagePieceRaw G Δ q i t, ∀ y ∈ toastStagePieceRaw G Δ q n s,
            (q : ℕ∞) < G.edist x y) := by
  let fam : ℕ → Set (Set X) := fun i ↦ toastStagePieceRaw G Δ q i '' pickToastColorClass G Δ q i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hraw : ∀ s : X, toastStagePieceRaw G Δ q n s =
        toastDownwardLoop G q fam n (G.setBall {s} (toastBaseRad q n)) := fun s ↦ by
      rw [toastStagePieceRaw_eq]; exact toastDownwardLoop_congr G q (fun i hi ↦ by simp [hi, fam]) _
    have hfam_conn : ∀ i < n, ∀ D ∈ fam i, (G.induce D).Connected := by
      rintro i hi _ ⟨t, -, rfl⟩; exact (ih i hi).2.2.2.1 t
    have hfam_diam : ∀ i < n, ∀ D ∈ fam i, ∀ x ∈ D, ∀ y ∈ D, G.edist x y ≤ (toastDiam q i : ℕ) := by
      rintro i hi _ ⟨t, -, rfl⟩; exact (ih i hi).2.2.2.2.1 t
    have hbase_sub : ∀ s : X, G.setBall {s} (toastBaseRad q n) ⊆ toastStagePieceRaw G Δ q n s :=
      fun s ↦ (hraw s).symm ▸ subset_toastDownwardLoop G q fam n _
    have hball_sub : ∀ s : X, toastStagePieceRaw G Δ q n s ⊆
        G.setBall {s} (toastBaseRad q n + toastGrow q n) := fun s ↦ by
      rw [hraw s]
      exact (toastDownwardLoop_subset_setBall q hfam_diam _).trans
        (G.setBall_setBall_subset {s} _ _)
    have hfin : ∀ s : X, (toastStagePieceRaw G Δ q n s).Finite := fun s ↦
      (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet (finite_singleton s) _).subset
        (hball_sub s)
    have hconn_loop : ∀ k ≤ n, ∀ A : Set X, (G.induce A).Connected →
        (G.induce (toastDownwardLoop G q fam k A)).Connected := by
      intro k hk
      induction k with
      | zero => exact fun _ hA ↦ hA
      | succ k ihk =>
        exact fun _ hA ↦ ihk (Nat.le_of_succ_le hk) _
          (connected_induce_toastAnnexSet (toastRad q k) (hfam_conn k (Nat.lt_of_succ_le hk)) hA)
    have hconn : ∀ s : X, (G.induce (toastStagePieceRaw G Δ q n s)).Connected := fun s ↦ by
      rw [hraw s]
      exact hconn_loop n le_rfl _ (G.connected_induce_setBall (by simp) _)
    have hdiam : ∀ s : X, ∀ x ∈ toastStagePieceRaw G Δ q n s, ∀ y ∈ toastStagePieceRaw G Δ q n s,
        G.edist x y ≤ (toastDiam q n : ℕ) := fun s x hx y hy ↦ by
      have hsx : G.edist s x ≤ ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) := by
        simpa [setBall_singleton] using hball_sub s hx
      have hsy : G.edist s y ≤ ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) := by
        simpa [setBall_singleton] using hball_sub s hy
      calc G.edist x y ≤ G.edist x s + G.edist s y := G.edist_triangle
        _ = G.edist s x + G.edist s y := by rw [G.edist_comm (u := x)]
        _ ≤ ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) +
              ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) := add_le_add hsx hsy
        _ = ((toastDiam q n : ℕ) : ℕ∞) := by simp [toastDiam, two_mul]
    have hsep_same : ∀ ⦃s₁ s₂ : X⦄, s₁ ∈ pickToastColorClass G Δ q n →
        s₂ ∈ pickToastColorClass G Δ q n → s₁ ≠ s₂ →
        ∀ x ∈ toastStagePieceRaw G Δ q n s₁, ∀ y ∈ toastStagePieceRaw G Δ q n s₂,
          ((3 * toastRad q n + 4 * q + 4 : ℕ) : ℕ∞) < G.edist x y := by
      intro s₁ s₂ hs₁ hs₂ hne x hx y hy
      have hs_dist := (pickToastColorClass_spec hG hΔ q n).2.1 hs₁ hs₂ hne
      have hs₁x : G.edist s₁ x ≤ ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) := by
        simpa [setBall_singleton] using hball_sub s₁ hx
      have hs₂y : G.edist s₂ y ≤ ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) := by
        simpa [setBall_singleton] using hball_sub s₂ hy
      by_contra! hle
      have htri : G.edist s₁ s₂ ≤ G.edist s₁ x + (G.edist x y + G.edist y s₂) :=
        G.edist_triangle.trans (add_le_add_right G.edist_triangle _)
      rw [G.edist_comm (u := y) (v := s₂)] at htri
      have heq_sep : (toastBaseRad q n + toastGrow q n) +
          ((3 * toastRad q n + 4 * q + 4) + (toastBaseRad q n + toastGrow q n)) =
          toastSep q n := by simp only [toastSep, toastDiam]; omega
      have hle_sep : G.edist s₁ s₂ ≤ (toastSep q n : ℕ∞) := by
        calc G.edist s₁ s₂ ≤ _ := htri.trans (add_le_add hs₁x (add_le_add hle hs₂y))
          _ = ((toastSep q n : ℕ) : ℕ∞) := by rw [← heq_sep]; push_cast; ring
      exact (not_le_of_gt hs_dist) hle_sep
    have hloop_split : ∀ (k : ℕ) (hk : k ≤ n) (A : Set X) (i : ℕ) (hi : i < k)
        (t : X) (ht : t ∈ pickToastColorClass G Δ q i),
        G.setBall (toastStagePieceRaw G Δ q i t) q ⊆ toastDownwardLoop G q fam k A ∨
          ∀ x ∈ toastStagePieceRaw G Δ q i t, ∀ y ∈ toastDownwardLoop G q fam k A,
            (q : ℕ∞) < G.edist x y := by
      intro k hk A i hi t ht
      induction k generalizing A with
      | zero => omega
      | succ k ihk =>
        simp only [toastDownwardLoop]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hik_eq
        · exact ihk (Nat.le_of_succ_le hk) _ hik
        · subst hik_eq
          let D := toastStagePieceRaw G Δ q i t
          by_cases hhit : ∃ a ∈ A, ∃ d ∈ D, G.edist a d ≤ (toastRad q i : ℕ)
          · left
            refine ((G.setBall_mono Subset.rfl (q_le_toastRad q i)).trans ?_).trans
              (subset_toastDownwardLoop G q fam i _)
            exact fun z hz ↦ Or.inr (mem_iUnion₂.mpr ⟨D, ⟨t, ht, rfl⟩, mem_iUnion.mpr ⟨hhit, hz⟩⟩)
          · right; push Not at hhit; intro x hxD y hyLoop
            have hi_lt_n : i < n := Nat.lt_of_succ_le hk
            obtain ⟨z, hzAnnex, hzy⟩ := toastDownwardLoop_subset_setBall q
              (fun j hj ↦ hfam_diam j (hj.trans hi_lt_n))
              (toastAnnexSet G (toastRad q i) (fam i) A) hyLoop
            by_contra! hle_q
            have hxz : G.edist x z ≤ ((toastRad q i : ℕ) : ℕ∞) := by
              calc G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
                _ = G.edist x y + G.edist z y := by rw [G.edist_comm (u := y)]
                _ ≤ (q : ℕ∞) + (toastGrow q i : ℕ∞) := add_le_add hle_q hzy
                _ = ((toastRad q i : ℕ) : ℕ∞) := by norm_cast
            rcases hzAnnex with hzA | hzU
            · rw [G.edist_comm] at hxz; exact (not_le_of_gt (hhit z hzA x hxD)) hxz
            · simp only [mem_iUnion, exists_prop] at hzU
              obtain ⟨_, ⟨t', ht', rfl⟩, ⟨a, haA, d', hd'D', had'⟩, d'', hd''D', hd''z⟩ := hzU
              by_cases htt' : t = t'
              · subst htt'; exact (not_le_of_gt (hhit a haA d' hd'D')) had'
              · have hsep_i := (ih i hi_lt_n).2.2.2.2.2.1 ht ht' htt' x hxD d'' hd''D'
                have hxd'' : G.edist x d'' ≤ ((toastRad q i + toastRad q i : ℕ) : ℕ∞) := by
                  calc G.edist x d'' ≤ G.edist x z + G.edist z d'' := G.edist_triangle
                    _ = G.edist x z + G.edist d'' z := by rw [G.edist_comm (u := z)]
                    _ ≤ ((toastRad q i : ℕ) : ℕ∞) + ((toastRad q i : ℕ) : ℕ∞) :=
                        add_le_add hxz hd''z
                    _ = ((toastRad q i + toastRad q i : ℕ) : ℕ∞) := by norm_cast
                have hlt_b : ((toastRad q i + toastRad q i : ℕ) : ℕ∞) <
                    ((3 * toastRad q i + 4 * q + 4 : ℕ) : ℕ∞) :=
                  ENat.natCast_lt_natCast.mpr (by omega)
                exact (not_le_of_gt (hlt_b.trans hsep_i)) hxd''
    exact ⟨hbase_sub, hball_sub, hfin, hconn, hdiam, hsep_same,
      fun i hi s _ t ht ↦ hraw s ▸ hloop_split n le_rfl _ i hi t ht⟩

private lemma measurable_borelFinset_of_mem_graph {α β : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    {g : β → BorelFinset α} (hmem : MeasurableSet {p : β × α | p.2 ∈ g p.1}) :
    Measurable g := by
  let R : Set (β × α) := {p : β × α | p.2 ∈ g p.1}
  have hge : ∀ k : ℕ, MeasurableSet {b : β | k ≤ (g b).card} := fun k ↦ by
    have heq : {b : β | k ≤ (g b).card} = Prod.fst '' orderedSectionTupleSet R k := by
      ext b; rw [fst_image_orderedSectionTupleSet]
      have hsec : verticalSection R b = ((g b).toFinset : Set α) := rfl
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsec, Set.encard_coe_eq_coe_finsetCard,
        ← BorelFinset.card_def, ENat.natCast_le_natCast]
    rw [heq]
    have hcnt_tup : ∀ b : β,
        (verticalSection (orderedSectionTupleSet R k) b).Countable := fun b ↦ by
      have : Countable (verticalSection R b) := ((g b).toFinset.finite_toSet).countable.to_subtype
      let φ : (Fin k → verticalSection R b) → (Fin k → α) := fun f i ↦ (f i).val
      have hsub : verticalSection (orderedSectionTupleSet R k) b ⊆ Set.range φ :=
        fun t ht ↦ ⟨fun i ↦ ⟨t i, ht.1 i⟩, rfl⟩
      exact (Set.countable_range φ).mono hsub
    exact (hmem.orderedSectionTupleSet k).fst_image_of_countable_verticalSection hcnt_tup
  refine measurable_borelFinset_of_measurableSet_mem hmem (measurable_to_countable' fun k ↦ ?_)
  have heq : (fun b : β ↦ (g b).card) ⁻¹' {k} =
      {b : β | k ≤ (g b).card} \ {b : β | k + 1 ≤ (g b).card} := by
    ext b; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega
  exact heq ▸ (hge k).diff (hge (k + 1))

private lemma measurable_toastAnnexBorelFinset {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (r : ℕ)
    {ℱ : Set (Set X)} (hℱ_fin : ∀ D ∈ ℱ, D.Finite) (hℱ_disj : ℱ.PairwiseDisjoint id)
    (hℱ_meas : MeasurableSet {B : BorelFinset X | (B.toFinset : Set X) ∈ ℱ}) :
    Measurable fun B : BorelFinset X ↦
      BorelFinset.ofFinset
        (finite_toastAnnexSet hΔ.finite_neighborSet r hℱ_fin hℱ_disj
          B.toFinset.finite_toSet).toFinset := by
  let g : BorelFinset X → BorelFinset X := fun B ↦
    BorelFinset.ofFinset
      (finite_toastAnnexSet hΔ.finite_neighborSet r hℱ_fin hℱ_disj
        B.toFinset.finite_toSet).toFinset
  let Q : Set ((BorelFinset X × X) × BorelFinset X) :=
    {q : (BorelFinset X × X) × BorelFinset X |
      (q.2.toFinset : Set X) ∈ ℱ ∧
        (∃ a ∈ q.1.1, ∃ d ∈ q.2, G.edist a d ≤ (r : ℕ)) ∧
        ∃ d' ∈ q.2, G.edist d' q.1.2 ≤ (r : ℕ)}
  have hQ_meas : MeasurableSet Q :=
    (measurable_snd hℱ_meas).inter
      (((measurable_fst.comp measurable_fst).measurableSet_exists_mem_borelFinset
        ((measurable_snd.comp measurable_fst).measurableSet_exists_mem_borelFinset
          (((measurable_snd.comp measurable_fst).prodMk measurable_snd)
            (hG.measurableSet_edist_le hΔ.encard_neighborSet_le r)))).inter
        (measurable_snd.measurableSet_exists_mem_borelFinset
          ((measurable_snd.prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst)))
            (hG.measurableSet_edist_le hΔ.encard_neighborSet_le r))))
  have hQ_cnt : ∀ p : BorelFinset X × X, (verticalSection Q p).Countable := fun ⟨B, y⟩ ↦ by
    classical
    let hit : Set (Set X) :=
      {D ∈ ℱ | ∃ a ∈ (B.toFinset : Set X), ∃ d ∈ D, G.edist a d ≤ (r : ℕ)}
    have hball_fin : (G.setBall (B.toFinset : Set X) r).Finite :=
      G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet B.toFinset.finite_toSet r
    have hhit_fin : hit.Finite := by
      choose f hf using fun D : hit ↦ show ∃ d : G.setBall
          (B.toFinset : Set X) r, d.val ∈ D.val from
        let ⟨_, a, ha, d, hd, had⟩ := D.property; ⟨⟨d, a, ha, had⟩, hd⟩
      have hinj : Injective f := fun D₁ D₂ heq ↦ Subtype.ext <| by
        by_contra hne
        exact Set.disjoint_left.mp (hℱ_disj D₁.property.1 D₂.property.1 hne) (hf D₁) (heq ▸ hf D₂)
      have : Finite (G.setBall (B.toFinset : Set X) r) := hball_fin.to_subtype
      exact Finite.of_injective f hinj
    let φ : hit → BorelFinset X := fun D ↦ BorelFinset.ofFinset (hℱ_fin D.val D.property.1).toFinset
    have : Countable hit := hhit_fin.countable
    have hsub : verticalSection Q (B, y) ⊆ Set.range φ := by
      intro E ⟨hEℱ, hhitE, _⟩
      refine ⟨⟨(E.toFinset : Set X), hEℱ, hhitE⟩, ?_⟩
      ext z; simp [φ]
    exact (Set.countable_range φ).mono hsub
  refine measurable_borelFinset_of_mem_graph ?_
  have heq : {p : BorelFinset X × X | p.2 ∈ g p.1} =
      {p : BorelFinset X × X | p.2 ∈ p.1} ∪ Prod.fst '' Q := by
    ext ⟨B, y⟩
    change y ∈ (finite_toastAnnexSet hΔ.finite_neighborSet r hℱ_fin hℱ_disj
        B.toFinset.finite_toSet).toFinset ↔
      y ∈ B.toFinset ∨ (B, y) ∈ Prod.fst '' Q
    rw [Set.Finite.mem_toFinset]
    simp only [toastAnnexSet, mem_union, mem_iUnion, exists_prop, Finset.mem_coe, mem_image,
      Prod.exists, Q, BorelFinset.mem_def]
    refine or_congr_right ⟨fun ⟨D, hDℱ, hhit, hyBall⟩ ↦
        ⟨B, y, BorelFinset.ofFinset (hℱ_fin D hDℱ).toFinset,
          ⟨by simpa using hDℱ, by simpa using hhit, by simpa using hyBall⟩, rfl⟩,
      fun ⟨_, _, E, ⟨hEℱ, hhit, hyBall⟩, hpair⟩ ↦ by
        cases hpair; exact ⟨(E.toFinset : Set X), hEℱ, hhit, hyBall⟩⟩
  rw [heq]
  exact (measurable_snd.measurableSet_mem_borelFinset measurable_fst).union
    (hQ_meas.fst_image_of_countable_verticalSection hQ_cnt)

private noncomputable def toastStageBorelFinset {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q n : ℕ) (s : X) : BorelFinset X :=
  BorelFinset.ofFinset ((toastStagePieceRaw_props hG hΔ q n).2.2.1 s).toFinset

@[simp]
private lemma coe_toFinset_toastStageBorelFinset {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q n : ℕ) (s : X) :
    ((toastStageBorelFinset hG hΔ q n s).toFinset : Set X) = toastStagePieceRaw G Δ q n s :=
  Set.Finite.coe_toFinset _

private lemma measurable_toastStageBorelFinset {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q : ℕ) :
    ∀ n : ℕ, Measurable (toastStageBorelFinset hG hΔ q n) ∧
      MeasurableSet {B : BorelFinset X |
        (B.toFinset : Set X) ∈ toastStagePieceRaw G Δ q n '' pickToastColorClass G Δ q n} := by
  let fam : ℕ → Set (Set X) := fun i ↦ toastStagePieceRaw G Δ q i '' pickToastColorClass G Δ q i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hfam_fin : ∀ i < n, ∀ D ∈ fam i, D.Finite := by
      rintro i _ _ ⟨t, -, rfl⟩; exact (toastStagePieceRaw_props hG hΔ q i).2.2.1 t
    have hfam_disj : ∀ i < n, (fam i).PairwiseDisjoint id := by
      rintro i _ _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hgt := (toastStagePieceRaw_props hG hΔ q i).2.2.2.2.2.1 ht₁ ht₂
        (fun h ↦ hne (congrArg _ h)) x hx₁ x hx₂
      simp at hgt
    have hbase_meas : Measurable fun s : X ↦
        BorelFinset.ofFinset
          (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet (finite_singleton s)
            (toastBaseRad q n)).toFinset := by
      refine measurable_borelFinset_of_mem_graph ?_
      have heq : {p : X × X | p.2 ∈ BorelFinset.ofFinset
          (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet (finite_singleton p.1)
            (toastBaseRad q n)).toFinset} =
          {p : X × X | G.edist p.1 p.2 ≤ (toastBaseRad q n : ℕ)} := by
        ext ⟨s, y⟩; simp [BorelFinset.mem_def, setBall_singleton]
      exact heq ▸ hG.measurableSet_edist_le hΔ.encard_neighborSet_le _
    have hloop_meas : ∀ k ≤ n, ∀ f : X → BorelFinset X, Measurable f →
        ∃ g : X → BorelFinset X, Measurable g ∧
          ∀ s : X, ((g s).toFinset : Set X) =
            toastDownwardLoop G q fam k ((f s).toFinset : Set X) := by
      intro k hk
      induction k with
      | zero => exact fun f hf ↦ ⟨f, hf, fun _ ↦ rfl⟩
      | succ k ihk =>
        intro f hf
        have hk_lt : k < n := Nat.lt_of_succ_le hk
        let step : BorelFinset X → BorelFinset X := fun B ↦
          BorelFinset.ofFinset
            (finite_toastAnnexSet hΔ.finite_neighborSet (toastRad q k) (hfam_fin k hk_lt)
              (hfam_disj k hk_lt) B.toFinset.finite_toSet).toFinset
        have hstep_meas := measurable_toastAnnexBorelFinset hG hΔ (toastRad q k) (hfam_fin k hk_lt)
          (hfam_disj k hk_lt) (ih k hk_lt).2
        obtain ⟨g, hg_meas, hg_eq⟩ := ihk (Nat.le_of_succ_le hk) (step ∘ f) (hstep_meas.comp hf)
        exact ⟨g, hg_meas, fun s ↦ by rw [hg_eq s]; simp [step, toastDownwardLoop]⟩
    obtain ⟨g_n, hg_n_meas, hg_n_eq⟩ := hloop_meas n le_rfl _ hbase_meas
    have hgn_eq_stage : g_n = toastStageBorelFinset hG hΔ q n := by
      ext s x
      have hset : ((g_n s).toFinset : Set X) =
          ((toastStageBorelFinset hG hΔ q n s).toFinset : Set X) := by
        rw [hg_n_eq s, coe_toFinset_toastStageBorelFinset, BorelFinset.toFinset_ofFinset,
          Set.Finite.coe_toFinset, toastStagePieceRaw_eq]
        exact (toastDownwardLoop_congr G q (fun i hi ↦ by simp [hi, fam]) _).symm
      exact Finset.ext_iff.mp (Finset.coe_inj.mp hset) x
    have hstage_meas : Measurable (toastStageBorelFinset hG hΔ q n) := hgn_eq_stage ▸ hg_n_meas
    refine ⟨hstage_meas, ?_⟩
    have hinj : InjOn (toastStageBorelFinset hG hΔ q n) (pickToastColorClass G Δ q n) := by
      intro s₁ hs₁ s₂ hs₂ heq; by_contra hne
      have hs₁_mem := (toastStagePieceRaw_props hG hΔ q n).1 s₁ (G.self_subset_setBall {s₁} _ rfl)
      have hset_eq : toastStagePieceRaw G Δ q n s₁ = toastStagePieceRaw G Δ q n s₂ := by
        rw [← coe_toFinset_toastStageBorelFinset hG hΔ q n s₁,
          ← coe_toFinset_toastStageBorelFinset hG hΔ q n s₂, heq]
      have hgt := (toastStagePieceRaw_props hG hΔ q n).2.2.2.2.2.1 hs₁ hs₂ hne
        s₁ hs₁_mem s₁ (hset_eq ▸ hs₁_mem)
      simp at hgt
    have himg : {B : BorelFinset X | (B.toFinset : Set X) ∈ fam n} =
        toastStageBorelFinset hG hΔ q n '' pickToastColorClass G Δ q n := by
      ext B; simp only [fam, mem_ofPred_eq, mem_image]
      refine ⟨fun ⟨s, hs, hBs⟩ ↦ ⟨s, hs, ?_⟩,
        fun ⟨s, hs, hBs⟩ ↦ ⟨s, hs, hBs ▸ (coe_toFinset_toastStageBorelFinset hG hΔ q n s).symm⟩⟩
      ext x
      rw [← Finset.mem_coe, ← Finset.mem_coe, coe_toFinset_toastStageBorelFinset, hBs]
    exact himg ▸ (pickToastColorClass_spec hG hΔ q n).1.image_of_measurable_injOn hstage_meas hinj

private def toastGoodVertexSet {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [StandardBorelSpace X] (G : SimpleGraph X) (Δ q : ℕ) : Set X :=
  ⋂ R : ℕ, ⋃ n : ℕ, {x : X | ∃ s ∈ pickToastColorClass G Δ q n,
    G.setBall {x} R ⊆ toastStagePieceRaw G Δ q n s}

private lemma measurableSet_and_isMeagre_compl_toastGoodVertexSet {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q : ℕ) :
    MeasurableSet (toastGoodVertexSet G Δ q)ᶜ ∧ IsMeagre (toastGoodVertexSet G Δ q)ᶜ ∧
      G.IsInvariantSet (toastGoodVertexSet G Δ q)ᶜ := by
  let S := pickToastColorClass G Δ q
  let P := toastStagePieceRaw G Δ q
  let PB := toastStageBorelFinset hG hΔ q
  let A_cov : ℕ → Set X := fun R ↦ ⋃ n : ℕ, {x : X | ∃ s ∈ S n, G.setBall {x} R ⊆ P n s}
  have hA_meas : ∀ R : ℕ, MeasurableSet (A_cov R) := fun R ↦ by
    refine MeasurableSet.iUnion fun n ↦ ?_
    let Q_n : Set (X × X) := {p : X × X | p.2 ∈ S n ∧ G.setBall {p.1} R ⊆ P n p.2}
    have hball_single : Measurable fun x : X ↦
        BorelFinset.ofFinset
          (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet
            (finite_singleton x) R).toFinset := by
      refine measurable_borelFinset_of_mem_graph ?_
      have heq : {p : X × X | p.2 ∈ BorelFinset.ofFinset
          (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet
            (finite_singleton p.1) R).toFinset} =
          {p : X × X | G.edist p.1 p.2 ≤ (R : ℕ)} := by
        ext ⟨x, y⟩; simp [BorelFinset.mem_def, setBall_singleton]
      exact heq ▸ hG.measurableSet_edist_le hΔ.encard_neighborSet_le R
    have hball_meas : Measurable fun p : X × X ↦
        BorelFinset.ofFinset
          (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet
            (finite_singleton p.1) R).toFinset :=
      hball_single.comp measurable_fst
    have hQn_eq : Q_n = {p : X × X | p.2 ∈ S n} ∩
        {p : X × X | ∀ y ∈ BorelFinset.ofFinset
            (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet
              (finite_singleton p.1) R).toFinset,
          (p, y) ∈ {w : (X × X) × X | w.2 ∈ PB n w.1.2}} := by
      ext ⟨x, s⟩
      change (s ∈ S n ∧ ∀ y, y ∈ G.setBall {x} R → y ∈ P n s) ↔
        s ∈ S n ∧ ∀ y ∈ BorelFinset.ofFinset
          (G.finite_setBall_of_locallyFinite hΔ.finite_neighborSet
            (finite_singleton x) R).toFinset, y ∈ PB n s
      refine and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
      rw [BorelFinset.mem_def, BorelFinset.toFinset_ofFinset, Set.Finite.mem_toFinset,
        BorelFinset.mem_def, ← Finset.mem_coe, coe_toFinset_toastStageBorelFinset]
    have hQn_meas : MeasurableSet Q_n := hQn_eq ▸
      (measurable_snd (pickToastColorClass_spec hG hΔ q n).1).inter
        (hball_meas.measurableSet_forall_mem_borelFinset
          (measurable_snd.measurableSet_mem_borelFinset
            (((measurable_toastStageBorelFinset hG hΔ q n).1).comp
              (measurable_snd.comp measurable_fst))))
    have hQn_cnt : ∀ x : X, (verticalSection Q_n x).Countable := fun x ↦ by
      refine (hΔ.finite_edist_le_nat (toastBaseRad q n + toastGrow q n) x).countable.mono ?_
      intro s ⟨_, hsub_P⟩
      have hsx : G.edist s x ≤ ((toastBaseRad q n + toastGrow q n : ℕ) : ℕ∞) := by
        simpa [setBall_singleton] using
          (toastStagePieceRaw_props hG hΔ q n).2.1 s (hsub_P (G.self_subset_setBall {x} R rfl))
      simpa [G.edist_comm] using hsx
    have hproj : {x : X | ∃ s ∈ S n, G.setBall {x} R ⊆ P n s} = Prod.fst '' Q_n := by
      ext x; simp [Q_n, Prod.exists]
    exact hproj ▸ hQn_meas.fst_image_of_countable_verticalSection hQn_cnt
  refine ⟨(MeasurableSet.iInter hA_meas).compl, ?_, ?_⟩
  · rw [show (toastGoodVertexSet G Δ q)ᶜ = ⋃ R : ℕ, (A_cov R)ᶜ from compl_iInter A_cov]
    refine isMeagre_iUnion fun R ↦ ?_
    obtain ⟨U, hU_open, hU_eq⟩ := (hA_meas R).compl.baireMeasurableSet.residualEq_isOpen
    have hU_empty : U = ∅ := by
      by_contra hUne
      obtain ⟨x₀, hx₀U⟩ := ne_empty_iff_nonempty.mp hUne
      obtain ⟨V, hV_bas, hx₀V, hVU⟩ :=
        (isBasis_countableBasis X).exists_subset_of_mem_open hx₀U hU_open
      obtain ⟨k, hkV⟩ := exists_openBasisEnum_eq hV_bas
      let n := Nat.pair k R
      have hk_u : (Nat.unpair n).1 = k := by simp [n]
      have hR_u : (Nat.unpair n).2 = R := by simp [n]
      have hSn_sub : S n ⊆ A_cov R := fun s hs ↦ mem_iUnion.mpr ⟨n, s, hs,
        (G.setBall_mono Subset.rfl (by simp only [toastBaseRad, hR_u]; omega)).trans
          ((toastStagePieceRaw_props hG hΔ q n).1 s)⟩
      have hnot_m := (pickToastColorClass_spec hG hΔ q n).2.2 (by rw [hk_u, hkV]; exact ⟨x₀, hx₀V⟩)
      rw [hk_u, hkV] at hnot_m
      have hres : {x : X | x ∈ (A_cov R)ᶜ ↔ x ∈ U} ∈ residual X :=
        Filter.eventuallyEqSet_iff.mp hU_eq
      have hdiff_m : IsMeagre (U \ (A_cov R)ᶜ) :=
        Filter.mem_of_superset hres fun x hx ⟨hxU, hxnot⟩ ↦ hxnot (hx.mpr hxU)
      have hsub_diff : V ∩ S n ⊆ U \ (A_cov R)ᶜ := fun x ⟨hxV, hxSn⟩ ↦
        ⟨hVU hxV, not_not.mpr (hSn_sub hxSn)⟩
      exact hnot_m (hdiff_m.mono hsub_diff)
    rw [hU_empty] at hU_eq
    have hres : {x : X | x ∈ (A_cov R)ᶜ ↔ x ∈ (∅ : Set X)} ∈ residual X :=
      Filter.eventuallyEqSet_iff.mp hU_eq
    exact Filter.mem_of_superset hres fun x hx hxA ↦ by simpa using hx.mp hxA
  · refine IsInvariantSet.compl ?_
    have hstep : ∀ ⦃x y : X⦄, G.Adj x y → x ∈ toastGoodVertexSet G Δ q →
        y ∈ toastGoodVertexSet G Δ q := fun x y hadj hx ↦ by
      refine mem_iInter.mpr fun R ↦ ?_
      obtain ⟨n, s, hs, hball⟩ := mem_iUnion.mp (mem_iInter.mp hx (R + 1))
      refine mem_iUnion.mpr ⟨n, s, hs, fun z ⟨_, rfl, hyz⟩ ↦ hball ⟨x, rfl, ?_⟩⟩
      calc G.edist x z ≤ G.edist x y + G.edist y z := G.edist_triangle
        _ ≤ 1 + (R : ℕ∞) := add_le_add (G.edist_eq_one_iff_adj.mpr hadj).le hyz
        _ = ((R + 1 : ℕ) : ℕ∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]
    exact fun _ _ hadj ↦ ⟨hstep hadj, hstep hadj.symm⟩

private lemma connected_induce_of_image_val_eq {X : Type*} {G : SimpleGraph X} {S P : Set X}
    {C : Finset S} (hCP : Subtype.val '' (C : Set S) = P) (hconnP : (G.induce P).Connected) :
    ((G.induce S).induce (C : Set S)).Connected := by
  obtain ⟨⟨x₀, hx₀P⟩, hreachP⟩ := (G.induce P).connected_iff_exists_forall_reachable.mp hconnP
  obtain ⟨u₀, hu₀C, rfl⟩ : x₀ ∈ Subtype.val '' (C : Set S) := hCP.symm ▸ hx₀P
  refine ((G.induce S).induce (C : Set S)).connected_iff_exists_forall_reachable.mpr
    ⟨⟨u₀, hu₀C⟩, fun ⟨v, hvC⟩ ↦ ?_⟩
  have hvP : v.val ∈ P := hCP ▸ mem_image_of_mem Subtype.val hvC
  suffices ∀ a b : P, (G.induce P).Reachable a b →
      ∀ ua ub : (C : Set S), ua.val.val = a.val → ub.val.val = b.val →
        ((G.induce S).induce (C : Set S)).Reachable ua ub from
    this ⟨u₀.val, hCP ▸ mem_image_of_mem _ hu₀C⟩ ⟨v.val, hvP⟩ (hreachP ⟨v.val, hvP⟩)
      ⟨u₀, hu₀C⟩ ⟨v, hvC⟩ rfl rfl
  rintro a b ⟨p⟩
  induction p with
  | nil =>
    intro ua ub hua hub
    exact Subtype.ext (Subtype.ext (hua.trans hub.symm)) ▸ Reachable.refl _
  | @cons a₁ b₁ _ hadj _ ih =>
    intro ua uc hua huc
    obtain ⟨ub₀, hub₀C, hub₀_eq⟩ : b₁.val ∈ Subtype.val '' (C : Set S) := hCP.symm ▸ b₁.property
    have hadj' : ((G.induce S).induce (C : Set S)).Adj ua ⟨ub₀, hub₀C⟩ := by
      change G.Adj ua.val.val ub₀.val; rwa [hua, hub₀_eq]
    exact hadj'.reachable.trans (ih ⟨ub₀, hub₀C⟩ uc hub₀_eq huc)

/-- **Generic bounded-degree Borel toast theorem**: for every Borel graph `G : SimpleGraph X` of
bounded degree `Δ` on a Polish space `X` (with `[BorelSpace X]`) and every `q : ℕ`, there exist a
measurable, meager, $G$-invariant subset `M : Set X` and a Borel $q$-toast `𝒞 : Set (Finset ↥Mᶜ)`
for the induced graph `G.induce Mᶜ` (with `StandardBorelSpace ↥Mᶜ` inherited from `hM.compl`). -/
theorem IsBorelGraph.exists_meagre_invariant_isBorelToast {X : Type*} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (q : ℕ) :
    ∃ (M : Set X) (hM : MeasurableSet M) (𝒞 : Set (Finset (↥Mᶜ))),
      IsMeagre M ∧ G.IsInvariantSet M ∧
        @IsBorelToast (↥Mᶜ) _ (MeasurableEmbedding.subtypeVal hM.compl).standardBorel
          (G.induce Mᶜ) q 𝒞 := by
  let S := pickToastColorClass G Δ q
  let P := toastStagePieceRaw G Δ q
  let M : Set X := (toastGoodVertexSet G Δ q)ᶜ
  obtain ⟨hM_meas, hM_meagre, hM_inv⟩ :=
    measurableSet_and_isMeagre_compl_toastGoodVertexSet hG hΔ q
  have : StandardBorelSpace (↥Mᶜ) := (MeasurableEmbedding.subtypeVal hM_meas.compl).standardBorel
  let 𝒞 : Set (Finset (↥Mᶜ)) :=
    {C : Finset (↥Mᶜ) | ∃ n : ℕ, ∃ s ∈ S n, Subtype.val '' (C : Set (↥Mᶜ)) = P n s}
  refine ⟨M, hM_meas, 𝒞, hM_meagre, hM_inv, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rintro C ⟨n, s, -, hCP⟩
    exact connected_induce_of_image_val_eq hCP ((toastStagePieceRaw_props hG hΔ q n).2.2.2.1 s)
  · rintro C D ⟨n₁, s₁, hs₁, hCP₁⟩ ⟨n₂, s₂, hs₂, hDP₂⟩ hne
    have hCD_ne : P n₁ s₁ ≠ P n₂ s₂ := fun heq ↦
      hne (Finset.coe_inj.mp (Subtype.val_injective.image_injective (by rw [hCP₁, hDP₂, heq])))
    have hconv_sub : ∀ {E F : Finset (↥Mᶜ)} {ne nf : ℕ} {se sf : X},
        Subtype.val '' (E : Set (↥Mᶜ)) = P ne se → Subtype.val '' (F : Set (↥Mᶜ)) = P nf sf →
        G.setBall (P ne se) q ⊆ P nf sf →
        (G.induce Mᶜ).setBall (E : Set (↥Mᶜ)) q ⊆ (F : Set (↥Mᶜ)) := by
      intro E F ne nf se sf hEP hFP hsub u ⟨x, hxE, hxu⟩
      rw [hM_inv.compl.edist_induce_eq] at hxu
      have huP : u.val ∈ P nf sf := hsub ⟨x.val, hEP ▸ mem_image_of_mem Subtype.val hxE, hxu⟩
      rcases hFP.symm ▸ huP with ⟨u', hu'F, hu'_eq⟩
      rwa [Subtype.ext hu'_eq.symm]
    have hconv_sep : ∀ {E F : Finset (↥Mᶜ)} {ne nf : ℕ} {se sf : X},
        Subtype.val '' (E : Set (↥Mᶜ)) = P ne se → Subtype.val '' (F : Set (↥Mᶜ)) = P nf sf →
        (∀ x ∈ P ne se, ∀ y ∈ P nf sf, (q : ℕ∞) < G.edist x y) →
        ∀ x ∈ E, ∀ y ∈ F, (q : ℕ∞) < (G.induce Mᶜ).edist x y :=
      fun hEP hFP hsep x hxE y hyF ↦ hM_inv.compl.edist_induce_eq x y ▸
        hsep x.val (hEP ▸ mem_image_of_mem _ hxE) y.val (hFP ▸ mem_image_of_mem _ hyF)
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact ((toastStagePieceRaw_props hG hΔ q n₂).2.2.2.2.2.2 n₁ hlt s₂ hs₂ s₁ hs₁).imp
        (hconv_sub hCP₁ hDP₂) fun hsep ↦ Or.inr (hconv_sep hCP₁ hDP₂ hsep)
    · refine Or.inr (Or.inr (hconv_sep hCP₁ hDP₂ fun x hx y hy ↦ ?_))
      have hgt := (toastStagePieceRaw_props hG hΔ q n₁).2.2.2.2.2.1 hs₁ hs₂
        (fun h ↦ hCD_ne (congrArg (P n₁) h)) x hx y hy
      exact (ENat.natCast_le_natCast.mpr (by omega : q ≤ 3 * toastRad q n₁ + 4 * q + 4)).trans_lt
        hgt
    · rcases (toastStagePieceRaw_props hG hΔ q n₁).2.2.2.2.2.2 n₂ hgt s₁ hs₁ s₂ hs₂ with
        hsub | hsep
      · exact Or.inr (Or.inl (hconv_sub hDP₂ hCP₁ hsub))
      · exact Or.inr (Or.inr (hconv_sep hCP₁ hDP₂ fun x hx y hy ↦
          G.edist_comm ▸ hsep y hy x hx))
  · intro u v huv
    have huvG : G.Reachable u.val v.val := (hM_inv.compl.reachable_induce_iff u v).mp huv
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (G.edist_ne_top_iff_reachable.mpr huvG)
    have huΩ : u.val ∈ toastGoodVertexSet G Δ q := not_not.mp u.property
    obtain ⟨n, s, hs, hball⟩ := mem_iUnion.mp (mem_iInter.mp huΩ p.length)
    have hu_in_P : u.val ∈ P n s := hball (G.self_subset_setBall {u.val} p.length rfl)
    have hv_in_P : v.val ∈ P n s := hball ⟨u.val, rfl, hp ▸ p.edist_le⟩
    have hP_sub : P n s ⊆ Mᶜ := fun y hyP ↦ by
      have hconn := (toastStagePieceRaw_props hG hΔ q n).2.2.2.1 s
      exact (hM_inv.compl.reachable_iff (Reachable.map (Embedding.induce (P n s)).toHom
        (hconn.preconnected ⟨u.val, hu_in_P⟩ ⟨y, hyP⟩))).mp u.property
    have hpre_fin : ((Subtype.val : ↥Mᶜ → X) ⁻¹' P n s).Finite :=
      ((toastStagePieceRaw_props hG hΔ q n).2.2.1 s).preimage Subtype.coe_injective.injOn
    refine ⟨hpre_fin.toFinset, ⟨n, s, hs, ?_⟩, hpre_fin.mem_toFinset.mpr hu_in_P,
      hpre_fin.mem_toFinset.mpr hv_in_P⟩
    rw [Set.Finite.coe_toFinset, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hP_sub]
  · let emb : (↥Mᶜ) ↪ X := ⟨Subtype.val, Subtype.coe_injective⟩
    have hset_eq : {B : BorelFinset (↥Mᶜ) | B.toFinset ∈ 𝒞} =
        (BorelFinset.mapEmbedding emb) ⁻¹'
          (⋃ n : ℕ, {E : BorelFinset X | (E.toFinset : Set X) ∈ P n '' S n}) := by
      ext B
      simp only [mem_ofPred_eq, mem_preimage, mem_iUnion, BorelFinset.toFinset_mapEmbedding,
        Finset.coe_map, emb, Function.Embedding.coeFn_mk, 𝒞, mem_image]
      exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
    rw [hset_eq]
    exact (BorelFinset.measurable_mapEmbedding measurable_subtypeVal)
      (MeasurableSet.iUnion fun n ↦ (measurable_toastStageBorelFinset hG hΔ q n).2)

end StagewiseBaireToast

end SimpleGraph

namespace Descriptive

open SimpleGraph

section ToastWitnesses

/-- Stage-$n$ interval `[-3^n, 3^n] ⊆ ℤ` as a `Finset ℤ`. -/
def intTernaryInterval (n : ℕ) : Finset ℤ := Finset.Icc (-(3 ^ n : ℤ)) (3 ^ n : ℤ)

/-- Concentric $1$-toast on `Descriptive.intStepGraph`
(`[-3^{n+1}, 3^{n+1}]` for $n \in \mathbb{N}$). -/
def intStepGraphToast : Set (Finset ℤ) := Set.range fun n : ℕ ↦ intTernaryInterval (n + 1)

private lemma isConnectedFinset_Icc_intStepGraph {a b : ℤ} (hab : a ≤ b) :
    intStepGraph.IsConnectedFinset (Finset.Icc a b) := by
  rw [isConnectedFinset_iff]
  refine ⟨Finset.nonempty_Icc.mpr hab, ?_⟩
  suffices ∀ (d : ℕ) (z : ℤ) (ha : a ≤ z) (hb : z + d ≤ b),
      (intStepGraph.induce (Finset.Icc a b : Set ℤ)).Reachable
        ⟨z, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha, by omega⟩)⟩
        ⟨z + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hb⟩)⟩ by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hu hv
    rcases le_total u v with huv | hvu
    · have hv_eq : u + ((v - u).toNat : ℤ) = v := by omega
      convert this (v - u).toNat u hu.1 (by omega) using 1
      exact Subtype.ext hv_eq.symm
    · have hu_eq : v + ((u - v).toNat : ℤ) = u := by omega
      convert (this (u - v).toNat v hv.1 (by omega)).symm using 1
      exact Subtype.ext hu_eq.symm
  intro d
  induction d with
  | zero =>
    intro z ha hb
    convert Reachable.refl (⟨z, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha, by omega⟩)⟩ :
      (Finset.Icc a b : Set ℤ)) using 1
    exact Subtype.ext (by simp)
  | succ d ih =>
    intro z ha hb
    have hadj : (intStepGraph.induce (Finset.Icc a b : Set ℤ)).Adj
        ⟨z + d, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
        ⟨z + (d + 1 : ℕ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hb⟩)⟩ := by
      change intStepGraph.Adj (z + d) (z + (d + 1 : ℕ)); rw [intStepGraph_adj]; omega
    exact (ih z ha (by omega)).trans hadj.reachable

/-- `Descriptive.intStepGraphToast` is a Borel $1$-toast on `Descriptive.intStepGraph` over `ℤ`. -/
theorem isBorelToast_intStepGraphToast : intStepGraph.IsBorelToast 1 intStepGraphToast := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine isConnectedFinset_Icc_intStepGraph ?_
    have : (0 : ℤ) ≤ (3 : ℤ) ^ (n + 1) := by positivity
    linarith
  · rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩ hne
    have hnm_ne : n ≠ m := fun h ↦ hne (congrArg (fun k ↦ intTernaryInterval (k + 1)) h)
    have hsub_step : ∀ {k l : ℕ}, k < l →
        intStepGraph.setBall (intTernaryInterval (k + 1) : Set ℤ) 1 ⊆
          (intTernaryInterval (l + 1) : Set ℤ) := by
      intro k l hkl y ⟨x, hx, hxy⟩
      simp only [intTernaryInterval, Finset.coe_Icc, mem_Icc] at hx ⊢
      have hle1 : (x - y).natAbs ≤ 1 := by
        rcases intStepGraph.edist_le_one_iff_adj_or_eq.mp hxy with hadj | rfl
        · rw [intStepGraph_adj.mp hadj]
        · simp
      have hpow_le : (3 : ℤ) ^ (k + 1) * 3 ≤ (3 : ℤ) ^ (l + 1) :=
        (by ring : (3 : ℤ) ^ (k + 1) * 3 = (3 : ℤ) ^ (k + 2)).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have hpos : (1 : ℤ) ≤ (3 : ℤ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      omega
    exact (lt_or_gt_of_ne hnm_ne).imp hsub_step (fun h ↦ Or.inl (hsub_step h))
  · intro x y _
    let M : ℕ := max x.natAbs y.natAbs
    have hpow : M ≤ 3 ^ (M + 1) :=
      (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))
    refine ⟨intTernaryInterval (M + 1), ⟨M, rfl⟩, ?_, ?_⟩ <;>
      · simp only [intTernaryInterval, Finset.mem_Icc]
        have hM1 : x.natAbs ≤ M := le_max_left _ _; have hM2 : y.natAbs ≤ M := le_max_right _ _
        have hpowZ : (M : ℤ) ≤ (3 : ℤ) ^ (M + 1) := by exact_mod_cast hpow
        omega
  · have heq : {B : BorelFinset ℤ | B.toFinset ∈ intStepGraphToast} =
        ⋃ n : ℕ, {B : BorelFinset ℤ | B = BorelFinset.ofFinset (intTernaryInterval (n + 1))} := by
      ext B; simp only [intStepGraphToast, mem_ofPred_eq, mem_range, mem_iUnion]
      exact exists_congr fun _ ↦
        ⟨fun h ↦ BorelFinset.ext h.symm, fun h ↦ (congrArg BorelFinset.toFinset h).symm⟩
    rw [heq]
    exact MeasurableSet.iUnion fun _ ↦
      Measurable.measurableSet_eq_of_standardBorel measurable_id measurable_const

/-- Negative toast witness on `ℤ`: the singleton collection `{{0}}` is not a $0$-toast on
`Descriptive.intStepGraph` because `0` and `1` are adjacent (hence reachable) without a common
piece. -/
theorem not_isToast_singleton_zero_intStepGraph :
    ¬ intStepGraph.IsToast 0 {{0}} := by
  intro hT
  have hadj : intStepGraph.Adj 0 1 := by rw [intStepGraph_adj]; omega
  obtain ⟨C, hC, _, h1⟩ := hT.exists_mem_of_reachable hadj.reachable
  rw [mem_singleton_iff] at hC; subst hC; simp at h1

/-- Finite graph toast witness: `{Finset.univ}` is a $q$-toast on `completeGraph (Fin 3)` for every
$q \in \mathbb{N}$. -/
theorem isToast_completeGraph_fin_three (q : ℕ) :
    (completeGraph (Fin 3)).IsToast q {Finset.univ} := by
  refine ⟨?_, ?_, fun x y _ ↦ ⟨Finset.univ, rfl, Finset.mem_univ x, Finset.mem_univ y⟩⟩
  · rintro C rfl; rw [IsConnectedFinset, Finset.coe_univ]
    exact ((completeGraph (Fin 3)).induceUnivIso.symm.connected_iff).mp connected_top
  · rintro C D rfl rfl hne; exact False.elim (hne rfl)

end ToastWitnesses

end Descriptive
