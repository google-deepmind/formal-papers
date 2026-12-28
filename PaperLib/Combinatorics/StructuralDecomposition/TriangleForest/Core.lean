/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Defs
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.CircuitTuttePath
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.ConvexFaces
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Dual
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.DualColoring
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.DualDrawing
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.ThreeTerminalCycle
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity

/-!
# The 4-Connected Case of the Planar Triangle-Forest Theorem

Thomassen's dual argument (C. Thomassen, *Decomposing a planar graph into degenerate graphs*,
J. Combin. Theory Ser. B 65 (1995), 305--314, proof of Theorem 4.1) for maximal planar graphs on at
least five vertices without separating triangles: a Tutte path (two-colored precoloring) or a
Tutte cycle through the three faces next to the precolored triangle (one-colored precoloring) in
the dual graph defines the coloring.

The proof works in the dual graph `D*` of a convex drawing `D` in which the precolored triangle is
a face `v`. The three faces across the sides of `v` are the neighbours of `v`; they are pairwise
nonadjacent, and every 2-vertex cut of `D* - v` isolates one of them (both by the cut lemma of
`Dual.lean`, in the form `PortsCut`). A Tutte path of `D* - v` between two of them through the
third, closed through `v`, or a Tutte cycle of `D* - v` through all three, is a cycle of `D*` off
which no two faces are adjacent, and `exists_isTFColoring_of_dualCycle` turns it into the coloring.
-/

public section

namespace SimpleGraph

open PaperLib.PlanarHamiltonian PaperLib.PlanarTriangleForest

universe u

/-! ### Cubic graphs whose small cuts have a singleton shore -/

section Cubic

variable {F : Type*} {K : SimpleGraph F}

/-- Two disjoint sets of neighbours of a vertex of degree three cannot both have two elements. -/
private lemma subsingleton_of_disjoint_of_not_subsingleton [Finite F] {t : F}
    (ht : (K.neighborSet t).ncard = 3) {P Q : Set F} (hP : P ⊆ K.neighborSet t)
    (hQ : Q ⊆ K.neighborSet t) (hPQ : Disjoint P Q) (hP2 : ¬ P.Subsingleton) :
    Q.Subsingleton := by
  have h1 : 1 < P.ncard := Set.one_lt_ncard_iff_nontrivial.mpr (Set.not_subsingleton_iff.mp hP2)
  have h2 : (P ∪ Q).ncard ≤ 3 := ht ▸ Set.ncard_le_ncard (Set.union_subset hP hQ) (Set.toFinite _)
  rw [Set.ncard_union_eq hPQ] at h2
  exact Set.ncard_le_one_iff_subsingleton.mp (by omega)

/-- A vertex of degree three with two neighbours outside a set `Q` of neighbours has at most one
neighbour in `Q`. -/
private lemma subsingleton_of_two_notMem [Finite F] {t a b : F}
    (ht : (K.neighborSet t).ncard = 3) (ha : K.Adj t a) (hb : K.Adj t b) (hab : a ≠ b)
    {Q : Set F} (hQ : Q ⊆ K.neighborSet t) (haQ : a ∉ Q) (hbQ : b ∉ Q) : Q.Subsingleton := by
  refine subsingleton_of_disjoint_of_not_subsingleton ht (P := {a, b})
    (Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩) hQ ?_ ?_
  · refine Set.disjoint_left.mpr fun g hg hgQ ↦ ?_
    rcases hg with rfl | rfl
    · exact haQ hgQ
    · exact hbQ hgQ
  · exact fun h ↦ hab (h (Set.mem_insert a _) (Set.mem_insert_of_mem a rfl))

/-- A set of three elements contains, besides two distinct elements, exactly one more. -/
private lemma exists_third_of_ncard_eq_three [Finite F] {R : Set F} (hR : R.ncard = 3) {a b : F}
    (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    ∃ c ∈ R, a ≠ c ∧ b ≠ c ∧ ∀ t ∈ R, t = a ∨ t = b ∨ t = c := by
  have hsub : ({a, b} : Set F) ⊆ R :=
    Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩
  have h1 : (R \ {a, b}).ncard = 1 := by
    rw [Set.ncard_sdiff hsub, hR, Set.ncard_pair hab]
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  have hcR : c ∈ R \ {a, b} := by rw [hc]; exact Set.mem_singleton c
  refine ⟨c, hcR.1, fun h ↦ hcR.2 (Or.inl h.symm), fun h ↦ hcR.2 (Or.inr h.symm),
    fun t ht ↦ ?_⟩
  by_cases hta : t = a
  · exact Or.inl hta
  by_cases htb : t = b
  · exact Or.inr (Or.inl htb)
  have htR : t ∈ R \ {a, b} := ⟨ht, by rintro (h | h) <;> contradiction⟩
  rw [hc] at htR
  exact Or.inr (Or.inr htR)

/-- At most three elements. -/
private lemma ncard_triple_le (a b c : F) : ({a, b, c} : Set F).ncard ≤ 3 :=
  (Set.ncard_insert_le _ _).trans <| Nat.succ_le_succ <|
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-- A vertex of degree three on a cycle has at most one neighbour off the cycle. -/
private lemma subsingleton_adj_notMem_support [Finite F]
    (hcubic : ∀ f, (K.neighborSet f).ncard = 3) {f : F} {Z : K.Walk f f} (hZ : Z.IsCycle)
    {s : F} (hs : s ∈ Z.support) : {g | K.Adj s g ∧ g ∉ Z.support}.Subsingleton := by
  have h2 := hZ.ncard_neighborSet_toSubgraph_eq_two hs
  refine subsingleton_of_disjoint_of_not_subsingleton (hcubic s)
    (P := Z.toSubgraph.neighborSet s) (fun g hg ↦ Z.toSubgraph.adj_sub hg) (fun g hg ↦ hg.1)
    ?_ ?_
  · refine Set.disjoint_left.mpr fun g hg hg' ↦ hg'.2 ?_
    exact (Walk.mem_verts_toSubgraph Z).mp (Z.toSubgraph.edge_vert hg.symm)
  · intro h
    have := Set.ncard_le_one_iff_subsingleton.mpr h
    omega

/-- Closing a path through an outside vertex adjacent to both of its ends gives a cycle. -/
private lemma isCycle_cons_concat {x a b : F} (hxa : K.Adj x a) (hbx : K.Adj b x) (hab : a ≠ b)
    {P : K.Walk a b} (hP : P.IsPath) (hx : x ∉ P.support) :
    (Walk.cons hxa (P.concat hbx)).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, fun h ↦ by simpa using congrArg Walk.length h, ?_⟩
  · rw [Walk.isTrail_def]
    simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.nodup_cons,
      List.mem_append, List.mem_singleton, List.nodup_append]
    refine ⟨?_, hP.edges_nodup, ⟨List.not_mem_nil, List.nodup_nil⟩, fun e he1 e' he2 hEq ↦ ?_⟩
    · rintro (heq | hEq)
      · exact hx (P.fst_mem_support_of_mem_edges heq)
      · rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hbx.ne h1.symm
        · exact hab h2
    · subst hEq; subst he2
      exact hx (P.snd_mem_support_of_mem_edges he1)
  · simp only [Walk.support_cons, Walk.support_concat, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨hP.support_nodup, List.nodup_singleton x, fun c hc d hd hEq ↦ ?_⟩
    rw [List.mem_singleton] at hd
    exact hx (hd ▸ hEq ▸ hc)

/-- The ports form of the cut lemma: a nonempty set `X` of vertices missing at least two vertices
is a single vertex when all edges leaving it meet a set `T` of at most three vertices, each of
which is incident to at most one of these edges. -/
private def PortsCut (K : SimpleGraph F) : Prop :=
  ∀ X T : Set F, X.Nonempty → (∃ a b, a ∉ X ∧ b ∉ X ∧ a ≠ b) → T.ncard ≤ 3 →
    (∀ f g, K.Adj f g → f ∈ X → g ∉ X → f ∈ T ∨ g ∈ T) →
    (∀ t ∈ T, {u | K.Adj t u ∧ (t ∈ X ↔ u ∉ X)}.Subsingleton) → X.Subsingleton

/-- In a cubic graph with the ports property on at least five vertices, two neighbours of a vertex
are not adjacent. -/
private lemma not_adj_of_adj_of_adj [Finite F] (hcubic : ∀ f, (K.neighborSet f).ncard = 3)
    (hK : PortsCut K) (h5 : 5 ≤ Nat.card F) {v a b : F} (ha : K.Adj v a) (hb : K.Adj v b)
    (hab : a ≠ b) : ¬ K.Adj a b := by
  intro hab'
  have hout : ∃ p q, p ∉ ({v, a, b} : Set F) ∧ q ∉ ({v, a, b} : Set F) ∧ p ≠ q := by
    have h1 := ncard_triple_le v a b
    have h2 := Set.ncard_add_ncard_compl ({v, a, b} : Set F)
    exact (Set.one_lt_ncard_iff (s := ({v, a, b} : Set F)ᶜ) (Set.toFinite _)).mp (by omega)
  have hvX : v ∈ ({v, a, b} : Set F) := Set.mem_insert v _
  have haX : a ∈ ({v, a, b} : Set F) := Set.mem_insert_of_mem v (Set.mem_insert a _)
  have hbX : b ∈ ({v, a, b} : Set F) :=
    Set.mem_insert_of_mem v (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hX := hK {v, a, b} {v, a, b} ⟨v, hvX⟩ hout (ncard_triple_le v a b)
    (fun f _ _ hf _ ↦ Or.inl hf) ?_
  · exact ha.ne (hX hvX haX)
  intro t ht
  have hQ : ∀ g ∈ ({v, a, b} : Set F), g ∉ {u | K.Adj t u ∧ (t ∈ ({v, a, b} : Set F) ↔
      u ∉ ({v, a, b} : Set F))} := fun g hg h ↦ (h.2.mp ht) hg
  rcases ht with rfl | rfl | rfl
  · exact subsingleton_of_two_notMem (hcubic _) ha hb hab (fun u hu ↦ hu.1) (hQ a haX)
      (hQ b hbX)
  · exact subsingleton_of_two_notMem (hcubic _) ha.symm hab' hb.ne (fun u hu ↦ hu.1) (hQ v hvX)
      (hQ b hbX)
  · exact subsingleton_of_two_notMem (hcubic _) hb.symm hab'.symm ha.ne (fun u hu ↦ hu.1)
      (hQ v hvX) (hQ a haX)

/-- One half of the separation argument: a component `C₁` of `K - R` into which `t₁ ∈ R` sends two
edges, a second component into which `t₂ ∈ R` sends two edges, and a third vertex `t₃` of `R`
sending at most one edge into `C₁ ∪ {t₁}` contradict the ports property. -/
private lemma false_of_two_heavy [Finite F] (hcubic : ∀ f, (K.neighborSet f).ncard = 3)
    (hK : PortsCut K) {R : Set F} (hRc : R.ncard ≤ 3) {w₁ w₂ t₁ t₂ t₃ : F} (hw₁ : w₁ ∉ R)
    (h12 : w₂ ∉ compOf K R w₁) (ht₁ : t₁ ∈ R) (ht₂ : t₂ ∈ R) (ht₃ : t₃ ∈ R)
    (h12' : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) (hR : ∀ t ∈ R, t = t₁ ∨ t = t₂ ∨ t = t₃)
    (hh₁ : ¬ {g | K.Adj t₁ g ∧ g ∈ compOf K R w₁}.Subsingleton)
    (hh₂ : ¬ {g | K.Adj t₂ g ∧ g ∈ compOf K R w₂}.Subsingleton)
    (hl₃ : {g | K.Adj t₃ g ∧ (g ∈ compOf K R w₁ ∨ g = t₁)}.Subsingleton) : False := by
  have hCR : ∀ {w g : F}, g ∈ compOf K R w → g ∉ R := fun hg ↦ (notMem_of_mem_compOf hg).2
  have hdisj : ∀ g, g ∈ compOf K R w₁ → g ∉ compOf K R w₂ :=
    fun g h1 h2 ↦ h12 (mem_compOf_trans h1 (mem_compOf_symm h2))
  have hX := hK {g | g ∈ compOf K R w₁ ∨ g = t₁} R ⟨w₁, Or.inl (self_mem_compOf hw₁)⟩
    ⟨t₂, t₃, ?_, ?_, h23⟩ hRc ?_ ?_
  · exact hCR (hX (Or.inl (self_mem_compOf hw₁)) (Or.inr rfl) ▸ self_mem_compOf hw₁) ht₁
  · rintro (h | h)
    · exact hCR h ht₂
    · exact h12' h.symm
  · rintro (h | h)
    · exact hCR h ht₃
    · exact h13 h.symm
  · rintro f g hfg (hf | rfl) hg
    · by_contra hT
      push Not at hT
      exact hg (Or.inl (mem_compOf_of_adj hf hfg hT.2))
    · exact Or.inl ht₁
  · intro t ht
    rcases hR t ht with rfl | rfl | rfl
    · refine (subsingleton_of_disjoint_of_not_subsingleton (hcubic t)
        (P := {g | K.Adj t g ∧ g ∈ compOf K R w₁}) (Q := {g | K.Adj t g ∧ g ∉ compOf K R w₁})
        (fun g hg ↦ hg.1) (fun g hg ↦ hg.1)
        (Set.disjoint_left.mpr fun g hg hg' ↦ hg'.2 hg.2) hh₁).anti ?_
      rintro g ⟨hg, hiff⟩
      exact ⟨hg, fun h ↦ hiff.mp (Or.inr rfl) (Or.inl h)⟩
    · refine (subsingleton_of_disjoint_of_not_subsingleton (hcubic t)
        (P := {g | K.Adj t g ∧ g ∈ compOf K R w₂}) (Q := {g | K.Adj t g ∧ g ∉ compOf K R w₂})
        (fun g hg ↦ hg.1) (fun g hg ↦ hg.1)
        (Set.disjoint_left.mpr fun g hg hg' ↦ hg'.2 hg.2) hh₂).anti ?_
      rintro g ⟨hg, hiff⟩
      refine ⟨hg, fun hg2 ↦ ?_⟩
      have hgX : g ∈ {g | g ∈ compOf K R w₁ ∨ g = t₁} := by
        by_contra hgX
        exact (hiff.mpr hgX).elim (fun h ↦ hCR h ht) (fun h ↦ h12' h.symm)
      rcases hgX with h | rfl
      · exact hdisj g h hg2
      · exact hCR hg2 ht₁
    · refine hl₃.anti ?_
      rintro g ⟨hg, hiff⟩
      refine ⟨hg, ?_⟩
      by_contra hgX
      exact (hiff.mpr hgX).elim (fun h ↦ hCR h ht) (fun h ↦ h13 h.symm)

/-- In a cubic graph with the ports property, if deleting a set `R` of three vertices separates
`u₁` from `u₂`, then some vertex outside `R` has neighbourhood exactly `R`. -/
private lemma exists_neighborSet_eq_of_notMem_compOf [Finite F]
    (hcubic : ∀ f, (K.neighborSet f).ncard = 3) (hK : PortsCut K) {R : Set F}
    (hR : R.ncard = 3) {u₁ u₂ : F} (hu₁ : u₁ ∉ R) (hu₂ : u₂ ∉ R)
    (h12 : u₂ ∉ compOf K R u₁) : ∃ k, k ∉ R ∧ K.neighborSet k = R := by
  obtain ⟨r₁, r₂, r₃, hr12, hr13, -, hReq⟩ := Set.ncard_eq_three.mp hR
  have hr₁ : r₁ ∈ R := by rw [hReq]; exact Set.mem_insert _ _
  have hr₂ : r₂ ∈ R := by rw [hReq]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hCR : ∀ {w g : F}, g ∈ compOf K R w → g ∉ R := fun hg ↦ (notMem_of_mem_compOf hg).2
  have good : ∀ w, w ∉ R → (∀ t ∈ R, {g | K.Adj t g ∧ g ∈ compOf K R w}.Subsingleton) →
      ∃ k, k ∉ R ∧ K.neighborSet k = R := by
    intro w hw ht
    have hsub : (compOf K R w).Subsingleton := by
      refine hK _ R ⟨w, self_mem_compOf hw⟩ ⟨r₁, r₂, fun h ↦ hCR h hr₁, fun h ↦ hCR h hr₂, hr12⟩
        hR.le ?_ ?_
      · intro f g hfg hf hg
        by_contra hT
        push Not at hT
        exact hg (mem_compOf_of_adj hf hfg hT.2)
      · intro t htR
        refine (ht t htR).anti fun g hg ↦ ⟨hg.1, ?_⟩
        by_contra hgc
        exact hCR (hg.2.mpr hgc) htR
    refine ⟨w, hw, Set.eq_of_subset_of_ncard_le (fun g hg ↦ ?_) (by rw [hR, hcubic])
      (Set.toFinite _)⟩
    by_contra hgR
    exact hg.ne (hsub (self_mem_compOf hw) (mem_compOf_of_adj (self_mem_compOf hw) hg hgR))
  by_cases hg1 : ∀ t ∈ R, {g | K.Adj t g ∧ g ∈ compOf K R u₁}.Subsingleton
  · exact good u₁ hu₁ hg1
  by_cases hg2 : ∀ t ∈ R, {g | K.Adj t g ∧ g ∈ compOf K R u₂}.Subsingleton
  · exact good u₂ hu₂ hg2
  exfalso
  simp only [not_forall] at hg1 hg2
  obtain ⟨t₁, ht₁R, ht₁⟩ := hg1
  obtain ⟨t₂, ht₂R, ht₂⟩ := hg2
  have h21 : u₁ ∉ compOf K R u₂ := fun h ↦ h12 (mem_compOf_symm h)
  have hdisj : ∀ g, g ∈ compOf K R u₁ → g ∉ compOf K R u₂ :=
    fun g h1 h2 ↦ h12 (mem_compOf_trans h1 (mem_compOf_symm h2))
  have h12' : t₁ ≠ t₂ := by
    rintro rfl
    exact ht₂ (subsingleton_of_disjoint_of_not_subsingleton (hcubic t₁)
      (P := {g | K.Adj t₁ g ∧ g ∈ compOf K R u₁}) (fun g hg ↦ hg.1) (fun g hg ↦ hg.1)
      (Set.disjoint_left.mpr fun g hg hg' ↦ hdisj g hg.2 hg'.2) ht₁)
  obtain ⟨t₃, ht₃R, h13, h23, hR3⟩ := exists_third_of_ncard_eq_three hR ht₁R ht₂R h12'
  by_cases hl : {g | K.Adj t₃ g ∧ (g ∈ compOf K R u₁ ∨ g = t₁)}.Subsingleton
  · exact false_of_two_heavy hcubic hK hR.le hu₁ h12 ht₁R ht₂R ht₃R h12' h13 h23 hR3 ht₁ ht₂ hl
  · refine false_of_two_heavy hcubic hK hR.le hu₂ h21 ht₂R ht₁R ht₃R h12'.symm h23 h13
      (fun t ht ↦ by rcases hR3 t ht with h | h | h <;> simp [h]) ht₂ ht₁ ?_
    refine subsingleton_of_disjoint_of_not_subsingleton (hcubic t₃)
      (P := {g | K.Adj t₃ g ∧ (g ∈ compOf K R u₁ ∨ g = t₁)}) (fun g hg ↦ hg.1) (fun g hg ↦ hg.1)
      (Set.disjoint_left.mpr ?_) hl
    rintro g ⟨-, hg1 | rfl⟩ ⟨-, hg2 | rfl⟩
    · exact hdisj g hg1 hg2
    · exact hCR hg1 ht₂R
    · exact hCR hg2 ht₁R
    · exact h12' rfl

/-- In a cubic graph with the ports property, every 2-vertex cut of `K - v` isolates a neighbour of
`v` whose other two neighbours form the cut. -/
private lemma exists_neighborSet_eq_of_not_preconnected [Finite F]
    (hcubic : ∀ f, (K.neighborSet f).ncard = 3) (hK : PortsCut K) {v : F}
    {a b c : ↥({v}ᶜ : Set F)} (hN : ∀ g, K.Adj v g → g = a.val ∨ g = b.val ∨ g = c.val)
    (r s : ↥({v}ᶜ : Set F)) (hrs : r ≠ s)
    (hnc : ¬ ((K.induce ({v}ᶜ : Set F)).induce ({r, s}ᶜ : Set ↥({v}ᶜ : Set F))).Preconnected) :
    ∃ t : ↥({v}ᶜ : Set F), (t = a ∨ t = b ∨ t = c) ∧
      (K.induce ({v}ᶜ : Set F)).neighborSet t = {r, s} := by
  have hrv : r.val ≠ v := r.property
  have hsv : s.val ≠ v := s.property
  have hrs' : r.val ≠ s.val := fun h ↦ hrs (Subtype.ext h)
  have hR : ({v, r.val, s.val} : Set F).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨v, r.val, s.val, hrv.symm, hsv.symm, hrs', rfl⟩
  have hex : ∃ p q : ↥({r, s}ᶜ : Set ↥({v}ᶜ : Set F)),
      ¬ ((K.induce ({v}ᶜ : Set F)).induce ({r, s}ᶜ : Set ↥({v}ᶜ : Set F))).Reachable p q := by
    by_contra h
    push Not at h
    exact hnc h
  obtain ⟨p, q, hpq⟩ := hex
  have hmemR : ∀ t : ↥({r, s}ᶜ : Set ↥({v}ᶜ : Set F)), t.val.val ∉ ({v, r.val, s.val} : Set F) := by
    intro t ht
    rcases ht with h | h | h
    · exact t.val.property h
    · exact t.property (Or.inl (Subtype.ext h))
    · exact t.property (Or.inr (Subtype.ext h))
  have h12 : q.val.val ∉ compOf K {v, r.val, s.val} p.val.val := by
    intro hmem
    obtain ⟨w, hw⟩ := mem_compOf_iff.mp hmem
    have hw1 : ∀ x ∈ w.support, x ∈ ({v}ᶜ : Set F) := fun x hx hxv ↦ hw x hx (Or.inl hxv)
    have hw2 : ∀ x ∈ (w.induce _ hw1).support, x ∈ ({r, s}ᶜ : Set ↥({v}ᶜ : Set F)) := by
      intro x hx hxrs
      rw [Walk.support_induce, List.mem_attachWith] at hx
      rcases hxrs with h | h
      · exact hw x.val hx (Or.inr (Or.inl (congrArg Subtype.val h)))
      · exact hw x.val hx (Or.inr (Or.inr (congrArg Subtype.val h)))
    exact hpq ⟨(w.induce _ hw1).induce _ hw2⟩
  obtain ⟨k, hkR, hk⟩ :=
    exists_neighborSet_eq_of_notMem_compOf hcubic hK hR (hmemR p) (hmemR q) h12
  have hkv : k ≠ v := fun h ↦ hkR (Or.inl h)
  have hkN : ∀ g, K.Adj k g ↔ g = v ∨ g = r.val ∨ g = s.val := fun g ↦ by
    rw [← mem_neighborSet, hk]
    rfl
  refine ⟨⟨k, hkv⟩, ?_, ?_⟩
  · rcases hN k ((hkN v).mpr (Or.inl rfl)).symm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  · ext t
    simp only [mem_neighborSet, induce_adj, Set.mem_insert_iff, Set.mem_singleton_iff, hkN]
    constructor
    · rintro (h | h | h)
      · exact (t.property h).elim
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- Attachments of components of `K - S` agree in `K - v` when every neighbour of `v` lies in
`S`. -/
private lemma ncard_attachOf_eq_induce_compl {v : F} {S : Set F} (hNS : ∀ g, K.Adj v g → g ∈ S)
    {w : F} (hwv : w ≠ v) :
    (attachOf K S w).ncard =
      (attachOf (K.induce ({v}ᶜ : Set F)) (Subtype.val ⁻¹' S) ⟨w, hwv⟩).ncard :=
  ncard_attachOf_eq_induce (G := K) (D := ({v}ᶜ : Set F)) (w := ⟨w, hwv⟩)
    fun u _ huS g hug hgv ↦ huS (hNS u (by
      rw [Set.mem_singleton_iff.mp hgv] at hug
      exact hug.symm))

end Cubic

/-! ### Colorings -/

section Colorings

variable {V : Type*} {G : SimpleGraph V}

/-- Two distinct vertices of a triangle are adjacent. -/
private lemma adj_of_mem_triple {o p q a b : V} (hop : G.Adj o p) (hoq : G.Adj o q)
    (hpq : G.Adj p q) (ha : a ∈ ({o, p, q} : Set V)) (hb : b ∈ ({o, p, q} : Set V))
    (hab : a ≠ b) : G.Adj a b := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact absurd rfl hab | assumption | exact hop.symm | exact hoq.symm | exact hpq.symm

/-- Swapping the two colors preserves triangle-forest colorings. -/
private lemma isTFColoring_not {c : V → Bool} (hc : IsTFColoring G c) :
    IsTFColoring G fun u ↦ !c u := by
  rw [isTFColoring_iff] at hc ⊢
  intro b
  have hset : {u | (!c u) = b} = {u | c u = !b} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    cases c u <;> cases b <;> simp
  exact hset ▸ hc (!b)

/-- Swapping the two colors preserves the boundary condition. -/
private lemma tfBoundary_not {c : V → Bool} {x y z : V} (hc : TFBoundary G c x y z) :
    TFBoundary G (fun u ↦ !c u) x y z := by
  rw [tfBoundary_iff] at hc ⊢
  intro w a b hw ha hb hab haw hwb hca hcb
  exact hc w a b hw ha hb hab haw hwb (by simpa using hca) (by simpa using hcb)

/-- The boundary condition depends only on the set of the three vertices. -/
private lemma tfBoundary_of_eq {c : V → Bool} {x y z x' y' z' : V}
    (h : ({x, y, z} : Set V) = {x', y', z'}) (hc : TFBoundary G c x y z) :
    TFBoundary G c x' y' z' := by
  rw [tfBoundary_iff] at hc ⊢
  rw [← h]
  exact hc

end Colorings

namespace ConvexDrawing

variable {V : Type*} {G : SimpleGraph V}

/-! ### Faces of a triangulated drawing -/

/-- A face of a triangulated drawing has a dart between any two of its vertices. -/
private lemma faceDart_or_faceDart (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {f : D.DualVert} {u w : V} (hu : u ∈ D.faceVerts f) (hw : w ∈ D.faceVerts f)
    (huw : u ≠ w) : D.faceDart f u w ∨ D.faceDart f w u := by
  obtain ⟨a, b, c, hab, hbc, hac, h⟩ := hD.exists_faceDart_triangle f
  obtain ⟨u', hu'⟩ := (D.mem_faceVerts f u).mp hu
  obtain ⟨w', hw'⟩ := (D.mem_faceVerts f w).mp hw
  rw [h] at hu' hw'
  rw [h, h]
  rcases hu' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    rcases hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp_all

/-- Two different faces sharing two vertices are adjacent in the dual graph. -/
private lemma dualGraph_adj_of_mem (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {f g : D.DualVert} (hfg : f ≠ g) {a b : V} (hab : a ≠ b) (haf : a ∈ D.faceVerts f)
    (hbf : b ∈ D.faceVerts f) (hag : a ∈ D.faceVerts g) (hbg : b ∈ D.faceVerts g) :
    D.dualGraph.Adj f g := by
  refine (D.dualGraph_adj f g).mpr ⟨hfg, ?_⟩
  rcases D.faceDart_or_faceDart hD haf hbf hab with h1 | h1 <;>
    rcases D.faceDart_or_faceDart hD hag hbg hab with h2 | h2
  · exact absurd (D.eq_of_faceDart h1 h2) hfg
  · exact ⟨a, b, h1, h2⟩
  · exact ⟨b, a, h1, h2⟩
  · exact absurd (D.eq_of_faceDart h1 h2) hfg

/-- `g` is the face across the side `ab` of the face `v`: the two faces carry the two darts of
`ab`. -/
private def IsSide (D : ConvexDrawing G) (v g : D.DualVert) (a b : V) : Prop :=
  (D.faceDart v a b ∧ D.faceDart g b a) ∨ (D.faceDart v b a ∧ D.faceDart g a b)

/-- Across every side of a face there is an adjacent face. -/
private lemma exists_isSide (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {v : D.DualVert} {a b : V} (ha : a ∈ D.faceVerts v) (hb : b ∈ D.faceVerts v) (hab : a ≠ b) :
    ∃ g, D.dualGraph.Adj v g ∧ D.IsSide v g a b := by
  rcases D.faceDart_or_faceDart hD ha hb hab with h | h
  · obtain ⟨g, hg, -⟩ := D.existsUnique_faceDart (D.adj_of_faceDart h).symm
    have hvg : v ≠ g := by
      rintro rfl
      exact hD.faceDart_asymm h hg
    exact ⟨g, (D.dualGraph_adj v g).mpr ⟨hvg, a, b, h, hg⟩, Or.inl ⟨h, hg⟩⟩
  · obtain ⟨g, hg, -⟩ := D.existsUnique_faceDart (D.adj_of_faceDart h).symm
    have hvg : v ≠ g := by
      rintro rfl
      exact hD.faceDart_asymm h hg
    exact ⟨g, (D.dualGraph_adj v g).mpr ⟨hvg, b, a, h, hg⟩, Or.inr ⟨h, hg⟩⟩

/-- Along a dual cycle, the edge `ab` of a side of `v` changes color exactly when the cycle uses
the dual edge across `ab`. -/
private lemma exists_mem_edges_iff_of_isSide (D : ConvexDrawing G)
    {v g : D.DualVert} {a b : V} (hs : D.IsSide v g a b) {f : D.DualVert}
    (Z : D.dualGraph.Walk f f) :
    (∃ g₁ g₂, s(g₁, g₂) ∈ Z.edges ∧ D.faceDart g₁ a b ∧ D.faceDart g₂ b a) ↔
      s(v, g) ∈ Z.edges := by
  constructor
  · rintro ⟨g₁, g₂, hZ, h1, h2⟩
    rcases hs with ⟨hv, hg⟩ | ⟨hv, hg⟩
    · rwa [D.eq_of_faceDart h1 hv, D.eq_of_faceDart h2 hg] at hZ
    · rwa [D.eq_of_faceDart h1 hg, D.eq_of_faceDart h2 hv, Sym2.eq_swap] at hZ
  · intro hZ
    rcases hs with ⟨hv, hg⟩ | ⟨hv, hg⟩
    · exact ⟨v, g, hZ, hv, hg⟩
    · exact ⟨g, v, by rwa [Sym2.eq_swap], hg, hv⟩

/-- A face carrying the reverse of a dart of `v` along the side `ab` is the face across `ab`. -/
private lemma eq_of_isSide (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {v g h : D.DualVert} {a b u w : V} (hs : D.IsSide v g a b) (h1 : D.faceDart v u w)
    (h2 : D.faceDart h w u) (huw : (u = a ∧ w = b) ∨ (u = b ∧ w = a)) : h = g := by
  rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with ⟨hv, hg⟩ | ⟨hv, hg⟩
  · exact D.eq_of_faceDart h2 hg
  · exact (hD.faceDart_asymm h1 hv).elim
  · exact (hD.faceDart_asymm hv h1).elim
  · exact D.eq_of_faceDart h2 hg

/-- The three faces across the sides of a face `v` with vertices `o, p, q` are distinct and are
exactly the neighbours of `v` in the dual graph. -/
private lemma exists_sides [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) {v : D.DualVert} {o p q : V} (hv : D.faceVerts v = {o, p, q})
    (hop : G.Adj o p) (hoq : G.Adj o q) (hpq : G.Adj p q) :
    ∃ gop goq gpq : D.DualVert, D.IsSide v gop o p ∧ D.IsSide v goq o q ∧
      D.IsSide v gpq p q ∧ gop ≠ goq ∧ gop ≠ gpq ∧ goq ≠ gpq ∧
      ∀ g, D.dualGraph.Adj v g ↔ g = gop ∨ g = goq ∨ g = gpq := by
  have ho : o ∈ D.faceVerts v := by rw [hv]; exact Set.mem_insert _ _
  have hp : p ∈ D.faceVerts v := by rw [hv]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hq : q ∈ D.faceVerts v := by
    rw [hv]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨gop, hvop, hsop⟩ := D.exists_isSide hD ho hp hop.ne
  obtain ⟨goq, hvoq, hsoq⟩ := D.exists_isSide hD ho hq hoq.ne
  obtain ⟨gpq, hvpq, hspq⟩ := D.exists_isSide hD hp hq hpq.ne
  have hN : ∀ g, D.dualGraph.Adj v g → g = gop ∨ g = goq ∨ g = gpq := by
    intro g hg
    obtain ⟨-, u, w, h1, h2⟩ := (D.dualGraph_adj v g).mp hg
    have hu : u ∈ D.faceVerts v := (D.mem_faceVerts v u).mpr ⟨w, h1⟩
    have hw : w ∈ D.faceVerts v := D.mem_faceVerts_of_faceDart_right h1
    have huw : u ≠ w := (D.adj_of_faceDart h1).ne
    rw [hv] at hu hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl huw
      | exact Or.inl (D.eq_of_isSide hD hsop h1 h2 (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inl (D.eq_of_isSide hD hsop h1 h2 (Or.inr ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inl (D.eq_of_isSide hD hsoq h1 h2 (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inl (D.eq_of_isSide hD hsoq h1 h2 (Or.inr ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (D.eq_of_isSide hD hspq h1 h2 (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (D.eq_of_isSide hD hspq h1 h2 (Or.inr ⟨rfl, rfl⟩)))
  have h3v := D.ncard_neighborSet_dualGraph hD h3 v
  have hcard : 3 ≤ ({gop, goq, gpq} : Set D.DualVert).ncard :=
    h3v ▸ Set.ncard_le_ncard (fun g hg ↦ hN g hg) (Set.toFinite _)
  have hpair : ∀ a b : D.DualVert, ({a, b} : Set D.DualVert).ncard ≤ 2 := fun a b ↦
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  refine ⟨gop, goq, gpq, hsop, hsoq, hspq, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_,
    fun g ↦ ⟨hN g, ?_⟩⟩
  · rw [h, Set.insert_eq_of_mem (Set.mem_insert _ _)] at hcard
    have := hpair goq gpq
    omega
  · rw [h, Set.insert_eq_of_mem (Set.mem_insert_of_mem _ (Set.mem_singleton _))] at hcard
    have := hpair goq gpq
    omega
  · rw [h, Set.insert_eq_of_mem (Set.mem_singleton _)] at hcard
    have := hpair gop gpq
    omega
  · rintro (rfl | rfl | rfl)
    · exact hvop
    · exact hvoq
    · exact hvpq

/-- A triangulated convex drawing of a maximal planar graph on at least five vertices has at least
six faces: every dart lies in a face and every face has three darts. -/
private lemma six_le_natCard_dualVert [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (hG : G.IsMaximalPlanarGraph) (h5 : 5 ≤ Nat.card V) : 6 ≤ Nat.card D.DualVert := by
  classical
  have := Fintype.ofFinite V
  let fd : D.DualVert → Finset (V × V) := fun f ↦
    Finset.univ.filter fun d ↦ D.faceDart f d.1 d.2
  have hfd : ∀ f, (fd f).card ≤ 3 := by
    intro f
    obtain ⟨a, b, c, -, -, -, h⟩ := hD.exists_faceDart_triangle f
    refine (Finset.card_le_card fun d hd ↦ ?_).trans
      (Finset.card_le_three (a := (a, b)) (b := (b, c)) (c := (c, a)))
    simp only [fd, Finset.mem_filter, Finset.mem_univ, true_and, h] at hd
    obtain ⟨u, w⟩ := d
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact hd
  have hdart : (Finset.univ.filter fun d : V × V ↦ G.Adj d.1 d.2) ⊆ Finset.univ.biUnion fd := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨f, hf, -⟩ := D.existsUnique_faceDart hd
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, by simp [fd, hf]⟩
  have hcard : (Finset.univ.filter fun d : V × V ↦ G.Adj d.1 d.2).card =
      2 * G.edgeSet.ncard := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.dart_card_eq_twice_card_edges,
      ← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun d ↦ ⟨d.val, d.property⟩, fun d ↦ ⟨d.toProd, d.adj⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hle : 2 * G.edgeSet.ncard ≤ 3 * Fintype.card D.DualVert := by
    rw [← hcard]
    calc _ ≤ (Finset.univ.biUnion fd).card := Finset.card_le_card hdart
      _ ≤ ∑ f, (fd f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f : D.DualVert, 3 := Finset.sum_le_sum fun f _ ↦ hfd f
      _ = 3 * Fintype.card D.DualVert := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]
  obtain ⟨-, -, hE⟩ := isMaximalPlanarGraph_iff.mp hG
  rw [Nat.card_eq_fintype_card]
  omega

/-- The cut lemma of the dual graph in ports form. -/
private lemma portsCut_dualGraph [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c) :
    PortsCut D.dualGraph := by
  classical
  intro X T hX hXc hT hcross hport
  obtain ⟨a, b, ha, hb, hab⟩ := hXc
  let pt : D.DualVert → D.DualVert := fun t ↦
    if h : ∃ u, D.dualGraph.Adj t u ∧ (t ∈ X ↔ u ∉ X) then h.choose else t
  have hpt : ∀ t ∈ T, ∀ u, D.dualGraph.Adj t u → (t ∈ X ↔ u ∉ X) → pt t = u := by
    intro t ht u htu htX
    simp only [pt]
    split
    · rename_i hh
      exact hport t ht hh.choose_spec ⟨htu, htX⟩
    · rename_i hh
      exact absurd ⟨u, htu, htX⟩ hh
  have hsub : D.dualCut X ⊆ (fun t ↦ s(t, pt t)) '' T := by
    intro e he
    obtain ⟨f, g, rfl, hfg, hf, hg⟩ := (D.mem_dualCut X e).mp he
    rcases hcross f g hfg hf hg with hfT | hgT
    · refine ⟨f, hfT, ?_⟩
      change s(f, pt f) = s(f, g)
      rw [hpt f hfT g hfg (iff_of_true hf hg)]
    · refine ⟨g, hgT, ?_⟩
      change s(g, pt g) = s(f, g)
      rw [hpt g hgT f hfg.symm (iff_of_false hg fun h ↦ h hf), Sym2.eq_swap]
  have hle : (D.dualCut X).ncard ≤ 3 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans hT)
  obtain ⟨h3le, h3eq⟩ := D.three_le_ncard_dualCut hD h3 hnosep hX ⟨a, ha⟩
  rcases h3eq (le_antisymm hle h3le) with h | h
  · exact h
  · exact absurd (h ha hb) hab

/-! ### Cycles of the dual graph through the neighbours of a face -/

/-- No two faces off a dual cycle `Z` are adjacent, when `Z` passes through all neighbours of a
face `v` and every other face off `Z` has at most three attachments on `Z`. -/
private lemma not_adj_of_notMem_support [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {f : D.DualVert} {Z : D.dualGraph.Walk f f} (hZ : Z.IsCycle) {v : D.DualVert}
    (hNZ : ∀ g, D.dualGraph.Adj v g → g ∈ Z.support)
    (hS2 : ∃ a b, a ∈ Z.support ∧ b ∈ Z.support ∧ a ≠ b)
    (hatt : ∀ w, w ∉ Z.support → w ≠ v →
      (attachOf D.dualGraph {z | z ∈ Z.support} w).ncard ≤ 3)
    (g g' : D.DualVert) (hg : g ∉ Z.support) (hg' : g' ∉ Z.support) :
    ¬ D.dualGraph.Adj g g' := by
  intro hgg'
  have hgv : g ≠ v := by
    rintro rfl
    exact hg' (hNZ g' hgg')
  have hsub := D.compOf_subsingleton_of_attachOf hD h3 hnosep (S := {z | z ∈ Z.support})
    (fun s hs ↦ subsingleton_adj_notMem_support (D.ncard_neighborSet_dualGraph hD h3) hZ hs)
    hS2 hg (hatt g hg hgv)
  exact hgg'.ne (hsub (self_mem_compOf hg) (mem_compOf_of_adj (self_mem_compOf hg) hgg' hg'))

/-- The coloring defined by a dual cycle through all neighbours of a face `v` satisfies the
boundary condition at the vertices of `v`. -/
private lemma exists_coloring_of_cycle [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (hG : G.IsMaximalPlanarGraph) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {v : D.DualVert} {o p q : V} (hv : D.faceVerts v = {o, p, q})
    (hop : G.Adj o p) (hoq : G.Adj o q) (hpq : G.Adj p q)
    {f : D.DualVert} {Z : D.dualGraph.Walk f f} (hZ : Z.IsCycle)
    (hNZ : ∀ g, D.dualGraph.Adj v g → g ∈ Z.support)
    (hatt : ∀ w, w ∉ Z.support → w ≠ v →
      (attachOf D.dualGraph {z | z ∈ Z.support} w).ncard ≤ 3) :
    ∃ c : V → Bool,
      (∀ u w : V, G.Adj u w →
        (c u ≠ c w ↔ ∃ g g', s(g, g') ∈ Z.edges ∧ D.faceDart g u w ∧ D.faceDart g' w u)) ∧
      IsTFColoring G c ∧ TFBoundary G c o p q := by
  obtain ⟨gop, goq, _, -, -, -, h12, -, -, hN⟩ := D.exists_sides hD h3 hv hop hoq hpq
  have hS2 : ∃ a b, a ∈ Z.support ∧ b ∈ Z.support ∧ a ≠ b :=
    ⟨gop, goq, hNZ gop ((hN gop).mpr (Or.inl rfl)),
      hNZ goq ((hN goq).mpr (Or.inr (Or.inl rfl))), h12⟩
  obtain ⟨c, hce, hctf, hctri⟩ := D.exists_isTFColoring_of_dualCycle hD hG h3 hnosep Z hZ
    (D.not_adj_of_notMem_support hD h3 hnosep hZ hNZ hS2 hatt)
  refine ⟨c, hce, hctf, tfBoundary_iff.mpr fun w a b hw ha hb hab haw hwb hca hcb ↦ ?_⟩
  have hab' : G.Adj a b := adj_of_mem_triple hop hoq hpq ha hb hab
  obtain ⟨g, hgZ, hg⟩ := hctri a b w hab' hwb.symm haw (hca.trans hcb.symm) hcb
  have hag : a ∈ D.faceVerts g := by rw [hg]; exact Set.mem_insert _ _
  have hbg : b ∈ D.faceVerts g := by rw [hg]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hwg : w ∈ D.faceVerts g := by
    rw [hg]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hvg : v ≠ g := by
    rintro rfl
    rw [hv] at hwg
    exact hw hwg
  exact hgZ (hNZ g (D.dualGraph_adj_of_mem hD hvg hab (hv ▸ ha) (hv ▸ hb) hag hbg))

/-- **Two-colored precoloring.** A Tutte path of `D* - v` between the faces across `op` and `oq`
through the face across `pq`, closed through `v`, gives a coloring in which `p, q` share a color
and `o` has the other one. -/
private lemma exists_coloring_two [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (hG : G.IsMaximalPlanarGraph) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {v : D.DualVert} {o p q : V} (hv : D.faceVerts v = {o, p, q})
    (hop : G.Adj o p) (hoq : G.Adj o q) (hpq : G.Adj p q) :
    ∃ c : V → Bool, c p = c q ∧ c o ≠ c p ∧ IsTFColoring G c ∧ TFBoundary G c o p q := by
  obtain ⟨gop, goq, gpq, hsop, -, hspq, h12, h13, h23, hN⟩ :=
    D.exists_sides hD h3 hv hop hoq hpq
  have hvop : D.dualGraph.Adj v gop := (hN gop).mpr (Or.inl rfl)
  have hvoq : D.dualGraph.Adj v goq := (hN goq).mpr (Or.inr (Or.inl rfl))
  have hvpq : D.dualGraph.Adj v gpq := (hN gpq).mpr (Or.inr (Or.inr rfl))
  have hne : ∀ {g}, D.dualGraph.Adj v g → g ∈ ({v}ᶜ : Set D.DualVert) :=
    fun hg h ↦ hg.ne (Set.mem_singleton_iff.mp h).symm
  obtain ⟨ν, γ, C, hCG, hCv⟩ :=
    D.exists_isCircuitGraph_dualGraph_induce_compl hD h3 hnosep v
  obtain ⟨i, hi, hCi⟩ := List.getElem_of_mem (hCv ⟨gpq, hne hvpq⟩ hvpq)
  obtain ⟨P, hP, heP⟩ := exists_circuit_tuttePath hCG (hCv ⟨gop, hne hvop⟩ hvop)
    (hCv ⟨goq, hne hvoq⟩ hvoq) (fun h ↦ h12 (congrArg Subtype.val h))
    (e := s(C[i], C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ⟨i, hi, rfl⟩
  have hgpqP : (⟨gpq, hne hvpq⟩ : ↥({v}ᶜ : Set D.DualVert)) ∈ P.support :=
    hCi ▸ P.fst_mem_support_of_mem_edges heP
  let PK : D.dualGraph.Walk gop goq := P.map (Embedding.induce ({v}ᶜ : Set D.DualVert)).toHom
  have hPKs : PK.support = P.support.map Subtype.val := Walk.support_map _ _
  have hPKp : PK.IsPath := by
    rw [Walk.isPath_def, hPKs]
    exact hP.isPath.support_nodup.map Subtype.val_injective
  have hvPK : v ∉ PK.support := by
    rw [hPKs, List.mem_map]
    rintro ⟨t, -, ht⟩
    exact t.property (Set.mem_singleton_iff.mpr ht)
  have hmemPK : ∀ t : ↥({v}ᶜ : Set D.DualVert), t ∈ P.support → t.val ∈ PK.support :=
    fun t ht ↦ hPKs ▸ List.mem_map_of_mem ht
  let Z : D.dualGraph.Walk v v := Walk.cons hvop (PK.concat hvoq.symm)
  have hZ : Z.IsCycle := isCycle_cons_concat hvop hvoq.symm h12 hPKp hvPK
  have hZs : ∀ g, g ∈ Z.support ↔ g = v ∨ g ∈ PK.support := by
    intro g
    simp only [Z, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    tauto
  have hNZ : ∀ g, D.dualGraph.Adj v g → g ∈ Z.support := by
    intro g hg
    refine (hZs g).mpr (Or.inr ?_)
    rcases (hN g).mp hg with rfl | rfl | rfl
    · exact PK.start_mem_support
    · exact PK.end_mem_support
    · exact hmemPK _ hgpqP
  have hatt : ∀ w, w ∉ Z.support → w ≠ v →
      (attachOf D.dualGraph {z | z ∈ Z.support} w).ncard ≤ 3 := by
    intro w hw hwv
    rw [ncard_attachOf_eq_induce_compl (S := {z | z ∈ Z.support}) hNZ hwv]
    have hpre : (Subtype.val ⁻¹' {z | z ∈ Z.support} : Set ↥({v}ᶜ : Set D.DualVert)) =
        {t | t ∈ P.support} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hZs, hPKs, List.mem_map]
      constructor
      · rintro (h | ⟨t', ht', h⟩)
        · exact (t.property (Set.mem_singleton_iff.mpr h)).elim
        · rwa [← Subtype.ext h]
      · exact fun ht ↦ Or.inr ⟨t, ht, rfl⟩
    rw [hpre]
    exact hP.attach_le_three ⟨w, hwv⟩ fun h ↦ hw ((hZs w).mpr (Or.inr (hmemPK _ h)))
  obtain ⟨c, hce, hctf, hcb⟩ :=
    D.exists_coloring_of_cycle hD hG h3 hnosep hv hop hoq hpq hZ hNZ hatt
  have hZe : Z.edges = s(v, gop) :: (PK.edges ++ [s(goq, v)]) := by
    simp only [Z, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
  refine ⟨c, ?_, ?_, hctf, hcb⟩
  · by_contra hne'
    have hmem := (D.exists_mem_edges_iff_of_isSide hspq Z).mp ((hce p q hpq).mp hne')
    rw [hZe, List.mem_cons, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
      · exact h13 h.symm
      · exact hvop.ne h
    · exact hvPK (PK.fst_mem_support_of_mem_edges h)
    · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
      · exact hvoq.ne h
      · exact h23 h.symm
  · exact (hce o p hop).mpr ((D.exists_mem_edges_iff_of_isSide hsop Z).mpr
      (by rw [hZe]; exact List.mem_cons_self))

/-- **One-colored precoloring.** A Tutte cycle of `D* - v` through the three neighbours of `v`
gives a coloring in which `x, y, z` share a color. -/
private lemma exists_coloring_one [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (hG : G.IsMaximalPlanarGraph) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c) (h5 : 5 ≤ Nat.card V)
    {v : D.DualVert} {x y z : V} (hv : D.faceVerts v = {x, y, z})
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ∃ c : V → Bool, c x = c y ∧ c y = c z ∧ IsTFColoring G c ∧ TFBoundary G c x y z := by
  obtain ⟨gxy, gxz, gyz, hsxy, hsxz, -, h12, h13, h23, hN⟩ :=
    D.exists_sides hD h3 hv hxy hxz hyz
  have hvxy : D.dualGraph.Adj v gxy := (hN gxy).mpr (Or.inl rfl)
  have hvxz : D.dualGraph.Adj v gxz := (hN gxz).mpr (Or.inr (Or.inl rfl))
  have hvyz : D.dualGraph.Adj v gyz := (hN gyz).mpr (Or.inr (Or.inr rfl))
  have hne : ∀ {g}, D.dualGraph.Adj v g → g ∈ ({v}ᶜ : Set D.DualVert) :=
    fun hg h ↦ hg.ne (Set.mem_singleton_iff.mp h).symm
  have hcubic := D.ncard_neighborSet_dualGraph hD h3
  have hK := D.portsCut_dualGraph hD h3 hnosep
  have h6 := D.six_le_natCard_dualVert hD hG h5
  have hna : ∀ {g g'}, D.dualGraph.Adj v g → D.dualGraph.Adj v g' → g ≠ g' →
      ¬ D.dualGraph.Adj g g' :=
    fun hg hg' hgg' ↦ not_adj_of_adj_of_adj hcubic hK (by omega) hg hg' hgg'
  obtain ⟨ν, γ, C, hCG, hCv⟩ :=
    D.exists_isCircuitGraph_dualGraph_induce_compl hD h3 hnosep v
  let a' : ↥({v}ᶜ : Set D.DualVert) := ⟨gxy, hne hvxy⟩
  let b' : ↥({v}ᶜ : Set D.DualVert) := ⟨gxz, hne hvxz⟩
  let c' : ↥({v}ᶜ : Set D.DualVert) := ⟨gyz, hne hvyz⟩
  obtain ⟨ZH, hZH, hbZ, hcZ, hattH⟩ := exists_tutteCycle_of_three_outer hCG
    (a := a') (b := b') (c := c')
    (fun h ↦ h12 (congrArg Subtype.val h)) (fun h ↦ h23 (congrArg Subtype.val h))
    (fun h ↦ h13 (congrArg Subtype.val h)) (hCv a' hvxy) (hCv b' hvxz) (hCv c' hvyz)
    (fun h ↦ hna hvxy hvxz h12 (induce_adj.mp h)) (fun h ↦ hna hvxy hvyz h13 (induce_adj.mp h))
    (exists_neighborSet_eq_of_not_preconnected hcubic hK fun g hg ↦ (hN g).mp hg)
  let Z : D.dualGraph.Walk gxy gxy := ZH.map (Embedding.induce ({v}ᶜ : Set D.DualVert)).toHom
  have hZ : Z.IsCycle := hZH.map Subtype.val_injective
  have hZs : Z.support = ZH.support.map Subtype.val := Walk.support_map _ _
  have hmemZ : ∀ t, t ∈ ZH.support → t.val ∈ Z.support :=
    fun t ht ↦ hZs ▸ List.mem_map_of_mem ht
  have hvZ : v ∉ Z.support := by
    rw [hZs, List.mem_map]
    rintro ⟨t, -, ht⟩
    exact t.property (Set.mem_singleton_iff.mpr ht)
  have hNZ : ∀ g, D.dualGraph.Adj v g → g ∈ Z.support := by
    intro g hg
    rcases (hN g).mp hg with rfl | rfl | rfl
    · exact hmemZ a' ZH.start_mem_support
    · exact hmemZ b' hbZ
    · exact hmemZ c' hcZ
  have hatt : ∀ w, w ∉ Z.support → w ≠ v →
      (attachOf D.dualGraph {z | z ∈ Z.support} w).ncard ≤ 3 := by
    intro w hw hwv
    rw [ncard_attachOf_eq_induce_compl (S := {z | z ∈ Z.support}) hNZ hwv]
    have hpre : (Subtype.val ⁻¹' {z | z ∈ Z.support} : Set ↥({v}ᶜ : Set D.DualVert)) =
        {t | t ∈ ZH.support} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hZs, List.mem_map]
      constructor
      · rintro ⟨t', ht', h⟩
        rwa [← Subtype.ext h]
      · exact fun ht ↦ ⟨t, ht, rfl⟩
    rw [hpre]
    exact hattH ⟨w, hwv⟩ fun h ↦ hw (hmemZ _ h)
  obtain ⟨c, hce, hctf, hcb⟩ :=
    D.exists_coloring_of_cycle hD hG h3 hnosep hv hxy hxz hyz hZ hNZ hatt
  have hsame : ∀ {a b : V} {g : D.DualVert}, D.IsSide v g a b → G.Adj a b → c a = c b := by
    intro a b g hs hab
    by_contra hne'
    exact hvZ (Z.fst_mem_support_of_mem_edges
      ((D.exists_mem_edges_iff_of_isSide hs Z).mp ((hce a b hab).mp hne')))
  exact ⟨c, hsame hsxy hxy, (hsame hsxy hxy).symm.trans (hsame hsxz hxz), hctf, hcb⟩

end ConvexDrawing

end SimpleGraph

namespace PaperLib.PlanarTriangleForest

open SimpleGraph

universe u

/-- **The case without separating triangles.** Every precoloring of a triangle of a maximal planar
graph on at least five vertices without separating triangles extends to a triangle-forest coloring
satisfying the boundary condition at that triangle. -/
theorem tfExtends_of_forall_not_isSeparatingTriangle {W : Type u} [Fintype W]
    (T : SimpleGraph W) (x y z : W) (hT : T.IsMaximalPlanarGraph) (h5 : 5 ≤ Fintype.card W)
    (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : T.Adj x z)
    (hnosep : ∀ a b c : W, ¬ IsSeparatingTriangle T a b c) : TFExtends T x y z := by
  classical
  have h3 : T.IsVertexConnected 3 := hT.isVertexConnected_three (by omega)
  obtain ⟨-, hK, -⟩ := isMaximalPlanarGraph_iff.mp hT
  have hWag : T.IsWagnerPlanar := isWagnerPlanar_of_not_isTopologicalMinor
    ((isKuratowskiPlanar_iff T).mp hK).1 ((isKuratowskiPlanar_iff T).mp hK).2
  obtain ⟨D⟩ := exists_convexDrawing_of_isVertexConnected_three h3 hWag
  have hD := D.isTriangulated_of_isMaximalPlanarGraph hT h3
  have h5' : 5 ≤ Nat.card W := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨v, hv⟩ := D.exists_faceVerts_eq_of_triangle hD h3 hnosep hxy hyz hxz
  have hflip : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  have hkeep : ∀ a b c d : Bool, a ≠ b → c ≠ d → a = c → b = d := by decide
  have hflip2 : ∀ a b c d : Bool, a ≠ b → c ≠ d → a ≠ c → (!b) = d := by decide
  have hthird : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  -- The two-colored case, for any labelling `o, p, q` of the triangle with `o` the odd vertex.
  have two : ∀ o p q : W, ({o, p, q} : Set W) = {x, y, z} → T.Adj o p → T.Adj o q →
      T.Adj p q → ∀ φ : W → Bool, φ p = φ q → φ o ≠ φ p → ∃ c : W → Bool, c o = φ o ∧
        c p = φ p ∧ c q = φ q ∧ IsTFColoring T c ∧ TFBoundary T c x y z := by
    intro o p q hopq hop hoq hpq φ hφ1 hφ2
    obtain ⟨c, hc1, hc2, hc, hb⟩ :=
      D.exists_coloring_two hD hT h3 hnosep (hv.trans hopq.symm) hop hoq hpq
    have hb' := tfBoundary_of_eq hopq hb
    by_cases hco : c o = φ o
    · refine ⟨c, hco, hkeep _ _ _ _ hc2 hφ2 hco, ?_, hc, hb'⟩
      rw [← hc1, ← hφ1]
      exact hkeep _ _ _ _ hc2 hφ2 hco
    · refine ⟨fun u ↦ !c u, hflip _ _ hco, hflip2 _ _ _ _ hc2 hφ2 hco, ?_,
        isTFColoring_not hc, tfBoundary_not hb'⟩
      simp only [← hc1, ← hφ1]
      exact hflip2 _ _ _ _ hc2 hφ2 hco
  rw [tfExtends_iff]
  intro φ
  by_cases hm : φ x = φ y ∧ φ y = φ z
  · obtain ⟨c, h1, h2, hc, hb⟩ := D.exists_coloring_one hD hT h3 hnosep h5' hv hxy hxz hyz
    by_cases hcx : c x = φ x
    · exact ⟨c, hcx, by rw [← h1, hcx, hm.1], by rw [← h2, ← h1, hcx, hm.1, hm.2], hc, hb⟩
    · refine ⟨fun u ↦ !c u, hflip _ _ hcx, ?_, ?_, isTFColoring_not hc, tfBoundary_not hb⟩
      · simp only [← h1, ← hm.1]
        exact hflip _ _ hcx
      · simp only [← h2, ← h1, ← hm.2, ← hm.1]
        exact hflip _ _ hcx
  · by_cases hyz' : φ y = φ z
    · exact two x y z rfl hxy hxz hyz φ hyz' fun h ↦ hm ⟨h, hyz'⟩
    · by_cases hxy' : φ x = φ y
      · obtain ⟨c, h1, h2, h3', hc, hb⟩ := two z x y
          (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          hxz.symm hyz.symm hxy φ hxy' fun h ↦ hyz' (hxy'.symm.trans h.symm)
        exact ⟨c, h2, h3', h1, hc, hb⟩
      · obtain ⟨c, h1, h2, h3', hc, hb⟩ := two y x z
          (by ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          hxy.symm hyz hxz φ (hthird _ _ _ hxy' hyz') fun h ↦ hxy' h.symm
        exact ⟨c, h2, h1, h3', hc, hb⟩

end PaperLib.PlanarTriangleForest
