module

public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Tactic.Positivity

/-!
# Alon–Seymour–Thomas Separator Construction for $K_h$-Minor-Free Graphs

This module formalizes the parameterized Alon–Seymour–Thomas separator framework combined with an
abstract connected hitting-set dichotomy, producing a balanced separator of size at most
$\min\{n, (c + 5) h \sqrt{n}\}$ for any $n$-vertex $K_h$-minor-free graph ($h \ge 3$) satisfying a
connected hitting-set bound with parameter $c \ge 0$:

1. **Balanced separators and heavy components (`PaperLib.SimpleGraph.IsBalancedSeparator`)**:
   definition, `Fintype.card` bridge, monotonicity under supersets, `Set.univ`, and uniqueness of
   any component exceeding $2n/3$ vertices.
2. **Relative external neighborhood and walk-distance balls
   (`PaperLib.SimpleGraph.relExternalNeighborSet`, `PaperLib.SimpleGraph.relNeighborBall`)**:
   membership, monotonicity, subtype-to-ambient transport with `SimpleGraph.externalNeighborSet`,
   connectivity of $G[C \cup B_r(C)]$, and the shell identity
   $N_H(C \cup B_r(C)) = B_{r+1}(C) \setminus B_r(C)$.
3. **Branch-set minor models and separator triple invariants
   (`PaperLib.SimpleGraph.IsSeparatorTriple`)**: clique-minor construction from pairwise-adjacent
   connected branch families, initialization on a heavy component, and the size bound
   $|\mathcal{K}| < h$.
4. **Triple modifications (a)–(c), preservation, and availability**:
   preservation under modifications (a)–(c) for an arbitrary real neighborhood budget `B`,
   vertex-removal bookkeeping $|X| \le |V_{\mathrm{init}} \setminus U| / \ell$, and existence of an
   available modification when $B_0 + 2 h \ell \le B$.
5. **Stopping separator and main conditional bound
   (`PaperLib.SimpleGraph.exists_isBalancedSeparator_of_hitting`)**.

## Main declarations

- `PaperLib.SimpleGraph.IsBalancedSeparator`, `PaperLib.SimpleGraph.isBalancedSeparator_iff`,
  `PaperLib.SimpleGraph.isBalancedSeparator_iff_fintypeCard`,
  `PaperLib.SimpleGraph.isBalancedSeparator_univ`, `PaperLib.SimpleGraph.IsBalancedSeparator.mono`,
  `PaperLib.SimpleGraph.existsUnique_heavy_component_induce`,
  `PaperLib.SimpleGraph.existsUnique_heavy_component`.
- `PaperLib.SimpleGraph.relExternalNeighborSet`,
  `PaperLib.SimpleGraph.mem_relExternalNeighborSet_iff`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_subset_diff`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_mono_left`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_eq_image_externalNeighborSet_induce`,
  `PaperLib.SimpleGraph.ncard_relExternalNeighborSet_eq_induce`,
  `PaperLib.SimpleGraph.hitting_set_on_induce_to_ambient`.
- `PaperLib.SimpleGraph.relNeighborBall`, `PaperLib.SimpleGraph.mem_relNeighborBall_iff`,
  `PaperLib.SimpleGraph.relNeighborBall_subset`, `PaperLib.SimpleGraph.relNeighborBall_zero`,
  `PaperLib.SimpleGraph.relNeighborBall_mono`,
  `PaperLib.SimpleGraph.connected_induce_union_relNeighborBall`,
  `PaperLib.SimpleGraph.relExternalNeighborSet_union_relNeighborBall`.
- `PaperLib.SimpleGraph.isMinor_completeGraph_of_branch_family`,
  `PaperLib.SimpleGraph.isMinor_completeGraph_of_le`, `PaperLib.SimpleGraph.IsSeparatorTriple`,
  `PaperLib.SimpleGraph.isSeparatorTriple_iff`, `PaperLib.SimpleGraph.isSeparatorTriple_init`,
  `PaperLib.SimpleGraph.ncard_lt_of_isSeparatorTriple`,
  `PaperLib.SimpleGraph.ncard_le_sub_one_of_isSeparatorTriple`.
- `PaperLib.SimpleGraph.isSeparatorTriple_step_a`,
  `PaperLib.SimpleGraph.isSeparatorTriple_step_b`,
  `PaperLib.SimpleGraph.isSeparatorTriple_step_c`,
  `PaperLib.SimpleGraph.exists_modification_of_isSeparatorTriple`,
  `PaperLib.SimpleGraph.exists_isBalancedSeparator_of_hitting`.
-/

public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Balanced Separators and Heavy Components -/

section BalancedSeparator

variable {V : Type*}

/-- A vertex subset `S ⊆ V` is a *balanced separator* of a simple graph `G` if every connected
component of `G - S` (`G.induce Sᶜ`) has at most `2 * |V| / 3` vertices. -/
@[expose] def IsBalancedSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ C : (G.induce Sᶜ).ConnectedComponent,
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3

/-- Characterization of `PaperLib.SimpleGraph.IsBalancedSeparator`. -/
@[grind =]
lemma isBalancedSeparator_iff (G : SimpleGraph V) (S : Set V) :
    IsBalancedSeparator G S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBalancedSeparator` using `Fintype.card`. -/
theorem isBalancedSeparator_iff_fintypeCard [Fintype V] (G : SimpleGraph V) (S : Set V) :
    IsBalancedSeparator G S ↔
      ∀ C : (G.induce Sᶜ).ConnectedComponent,
        ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by
  simp only [isBalancedSeparator_iff, Nat.card_eq_fintype_card]

/-- The full vertex set `Set.univ` is always a balanced separator. -/
theorem isBalancedSeparator_univ (G : SimpleGraph V) :
    IsBalancedSeparator G Set.univ := fun C ↦ by
  obtain ⟨x, -⟩ := C.nonempty_supp
  exact absurd (Set.mem_univ x.val) x.property

private lemma ncard_le_natCard [Finite V] (S : Set V) : S.ncard ≤ Nat.card V := by
  simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)

private lemma walk_mem_supp {W : Type*} {H : SimpleGraph W} {C : H.ConnectedComponent}
    {a b : W} (p : H.Walk a b) (ha : a ∈ C.supp) :
    ∃ hb : b ∈ C.supp, (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact ⟨ha, .refl _⟩
  | @cons a a' _ hadj _ ih =>
    have ha' : a' ∈ C.supp := by
      rw [C.mem_supp_iff] at ha ⊢
      exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans ha
    obtain ⟨hb, hrb⟩ := ih ha'
    exact ⟨hb, (show (H.induce C.supp).Adj ⟨a, ha⟩ ⟨a', ha'⟩ from hadj).reachable.trans hrb⟩

private lemma connected_induce_supp {W : Type*} (H : SimpleGraph W) (C : H.ConnectedComponent) :
    (H.induce C.supp).Connected := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have : Nonempty C.supp := ⟨⟨x₀, hx₀⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((C.mem_supp_iff x).mp hx).trans ((C.mem_supp_iff y).mp hy).symm)
  exact (walk_mem_supp p hx).2

private lemma connected_induce_image_of_induce_connected {G : SimpleGraph V} {U : Set V}
    {T : Set U} (hconn : ((G.induce U).induce T).Connected) :
    (G.induce (Subtype.val '' T)).Connected := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
  have : Nonempty ↑(Subtype.val '' T) := ⟨⟨x₀.val, x₀, hx₀, rfl⟩⟩
  refine ⟨fun ⟨_, x, hx, hux⟩ ⟨_, y, hy, huy⟩ ↦ ?_⟩
  subst hux huy
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let f : ((G.induce U).induce T) →g (G.induce (Subtype.val '' T)) :=
    { toFun := fun z ↦ ⟨z.val.val, z.val, z.property, rfl⟩, map_rel' := fun h ↦ h }
  exact ⟨p.map f⟩

private lemma connected_induce_image_supp (G : SimpleGraph V) (R : Set V)
    (C : (G.induce R).ConnectedComponent) : (G.induce (Subtype.val '' C.supp)).Connected :=
  connected_induce_image_of_induce_connected (connected_induce_supp (G.induce R) C)

private lemma image_supp_subset (G : SimpleGraph V) (R : Set V)
    (C : (G.induce R).ConnectedComponent) : Subtype.val '' C.supp ⊆ R :=
  fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property

private lemma mem_image_supp_of_adj {G : SimpleGraph V} {R : Set V}
    {C : (G.induce R).ConnectedComponent} {u v : V}
    (hu : u ∈ Subtype.val '' C.supp) (hvR : v ∈ R) (hadj : G.Adj u v) :
    v ∈ Subtype.val '' C.supp := by
  rcases hu with ⟨x, hx, rfl⟩
  refine ⟨⟨v, hvR⟩, ?_, rfl⟩
  rw [C.mem_supp_iff] at hx ⊢
  exact (ConnectedComponent.eq.mpr ⟨(show (G.induce R).Adj x ⟨v, hvR⟩ from hadj).toWalk⟩).symm.trans
    hx

private lemma ncard_image_supp_le_of_subset_induce [Finite V] {G : SimpleGraph V}
    {R₁ R₂ : Set V} {C : (G.induce R₁).ConnectedComponent}
    (hsub : Subtype.val '' C.supp ⊆ R₂)
    (hR₂ : ∀ D : (G.induce R₂).ConnectedComponent,
      ((Subtype.val '' D.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3) :
    ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  let D : (G.induce R₂).ConnectedComponent :=
    (G.induce R₂).connectedComponentMk ⟨x₀.val, hsub ⟨x₀, hx₀, rfl⟩⟩
  have hImg : Subtype.val '' C.supp ⊆ Subtype.val '' D.supp := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (connected_induce_image_supp G R₁ C).preconnected
      ⟨x₀.val, x₀, hx₀, rfl⟩ ⟨y.val, y, hy, rfl⟩
    have hreach :
        (G.induce R₂).Reachable ⟨x₀.val, hsub ⟨x₀, hx₀, rfl⟩⟩ ⟨y.val, hsub ⟨y, hy, rfl⟩⟩ :=
      ⟨p.map (G.induceHomOfLE hsub).toHom⟩
    exact ⟨⟨y.val, hsub ⟨y, hy, rfl⟩⟩,
      (D.mem_supp_iff _).mpr (ConnectedComponent.eq.mpr hreach.symm), rfl⟩
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hImg (Set.toFinite _))).trans (hR₂ D)

/-- Enlarging a balanced separator preserves balancedness, since deleting additional vertices can
only split connected components into smaller subsets. -/
theorem IsBalancedSeparator.mono [Finite V] {G : SimpleGraph V} {S S' : Set V}
    (hS : IsBalancedSeparator G S) (hsub : S ⊆ S') : IsBalancedSeparator G S' := fun C' ↦
  ncard_image_supp_le_of_subset_induce
    ((image_supp_subset G S'ᶜ C').trans (Set.compl_subset_compl.mpr hsub)) hS

private lemma not_disjoint_of_gt_two_thirds [Finite V] {A B : Set V}
    (hA : 2 * (Nat.card V : ℝ) / 3 < (A.ncard : ℝ))
    (hB : 2 * (Nat.card V : ℝ) / 3 < (B.ncard : ℝ)) : ¬ Disjoint A B := by
  intro hdisj
  have hsum : (A.ncard : ℝ) + (B.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
    have hc : A.ncard + B.ncard ≤ Nat.card V := by
      rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
      exact ncard_le_natCard _
    exact_mod_cast hc
  have hn : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
  linarith

/-- In any induced subgraph `G[R]` of a finite graph `G`, at most one connected component can
contain strictly more than `2 * |V| / 3` vertices. -/
theorem existsUnique_heavy_component_induce [Finite V] (G : SimpleGraph V) (R : Set V)
    (hex : ∃ C : (G.induce R).ConnectedComponent,
      2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C.supp).ncard : ℝ)) :
    ∃! C : (G.induce R).ConnectedComponent,
      2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C.supp).ncard : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := hex
  refine ⟨C₀, hC₀, fun C₁ hC₁ ↦ by_contra fun hne ↦ not_disjoint_of_gt_two_thirds hC₁ hC₀ ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx₁, rfl⟩ ⟨y, hy₂, hxy⟩
  have hEq : x = y := Subtype.ext hxy.symm
  subst hEq
  exact hne (((C₁.mem_supp_iff x).mp hx₁).symm.trans ((C₀.mem_supp_iff x).mp hy₂))

/-- If the empty set is not a balanced separator of a finite graph `G`, then `G` has a unique
connected component with strictly more than `2 * |V| / 3` vertices. -/
theorem existsUnique_heavy_component [Finite V] (G : SimpleGraph V)
    (hnot : ¬ IsBalancedSeparator G ∅) :
    ∃! C : G.ConnectedComponent, 2 * (Nat.card V : ℝ) / 3 < (C.supp.ncard : ℝ) := by
  have hex : ∃ C : G.ConnectedComponent, 2 * (Nat.card V : ℝ) / 3 < (C.supp.ncard : ℝ) := by
    rw [isBalancedSeparator_iff] at hnot
    push Not at hnot
    obtain ⟨C₀, hC₀⟩ := hnot
    obtain ⟨x₀, hx₀⟩ := C₀.nonempty_supp
    refine ⟨G.connectedComponentMk x₀.val, lt_of_lt_of_le hC₀ ?_⟩
    have hsub : Subtype.val '' C₀.supp ⊆ (G.connectedComponentMk x₀.val).supp := by
      rintro _ ⟨y, hy, rfl⟩
      have hreach : (G.induce (∅ : Set V)ᶜ).Reachable x₀ y :=
        ConnectedComponent.exact
          (((C₀.mem_supp_iff x₀).mp hx₀).trans ((C₀.mem_supp_iff y).mp hy).symm)
      exact (ConnectedComponent.mem_supp_iff _ _).mpr
        (ConnectedComponent.eq.mpr (hreach.map (Embedding.induce _).toHom).symm)
    exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _)
  obtain ⟨C₀, hC₀⟩ := hex
  refine ⟨C₀, hC₀, fun C₁ hC₁ ↦ by_contra fun hne ↦ not_disjoint_of_gt_two_thirds hC₁ hC₀ ?_⟩
  exact Set.disjoint_left.mpr fun x hx₁ hx₀ ↦
    hne (((C₁.mem_supp_iff x).mp hx₁).symm.trans ((C₀.mem_supp_iff x).mp hx₀))

end BalancedSeparator

/-! ### 2. Relative External Neighborhood and Distance Balls -/

section RelativeNeighborhood

variable {V : Type*}

/-- The *relative external neighborhood* $N_H(U)$ of a vertex set `U` inside an induced vertex set
`H`: all vertices in `H \ U` that have a neighbor in `U` in `G`. -/
@[expose] def relExternalNeighborSet (G : SimpleGraph V) (H U : Set V) : Set V :=
  {v ∈ H \ U | ∃ u ∈ U, G.Adj u v}

/-- Membership characterization for `PaperLib.SimpleGraph.relExternalNeighborSet`. -/
@[grind =]
lemma mem_relExternalNeighborSet_iff {G : SimpleGraph V} {H U : Set V} {v : V} :
    v ∈ relExternalNeighborSet G H U ↔ v ∈ H ∧ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := by
  simp only [relExternalNeighborSet, Set.mem_sep_iff, Set.mem_sdiff, and_assoc]

/-- The relative external neighborhood `relExternalNeighborSet G H U` is contained in `H \ U`. -/
theorem relExternalNeighborSet_subset_diff (G : SimpleGraph V) (H U : Set V) :
    relExternalNeighborSet G H U ⊆ H \ U := fun _ hv ↦
  ⟨(mem_relExternalNeighborSet_iff.mp hv).1, (mem_relExternalNeighborSet_iff.mp hv).2.1⟩

/-- Monotonicity of `PaperLib.SimpleGraph.relExternalNeighborSet` in the ambient induced set. -/
theorem relExternalNeighborSet_mono_left {G : SimpleGraph V} {H₁ H₂ U : Set V} (h : H₁ ⊆ H₂) :
    relExternalNeighborSet G H₁ U ⊆ relExternalNeighborSet G H₂ U := by
  intro v hv
  rcases mem_relExternalNeighborSet_iff.mp hv with ⟨hvH, hvU, u, hu, hadj⟩
  exact mem_relExternalNeighborSet_iff.mpr ⟨h hvH, hvU, u, hu, hadj⟩

/-- For `U ⊆ H`, `relExternalNeighborSet G H U` is the subtype image of
`(G.induce H).externalNeighborSet {x : H | x.1 ∈ U}`. -/
theorem relExternalNeighborSet_eq_image_externalNeighborSet_induce (G : SimpleGraph V)
    {H U : Set V} (hU : U ⊆ H) :
    relExternalNeighborSet G H U =
      Subtype.val '' ((G.induce H).externalNeighborSet {x : H | x.val ∈ U}) := by
  ext v
  simp only [mem_relExternalNeighborSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hvH, hvU, u, hu, hadj⟩
    refine ⟨⟨v, hvH⟩, (mem_externalNeighborSet_iff (G := G.induce H)).mpr ⟨hvU, ?_⟩, rfl⟩
    exact ⟨⟨u, hU hu⟩, hu, hadj⟩
  · rintro ⟨⟨_, hvH⟩, hmem, rfl⟩
    obtain ⟨hvU, ⟨u, _⟩, hu, hadj⟩ := (mem_externalNeighborSet_iff (G := G.induce H)).mp hmem
    exact ⟨hvH, hvU, u, hu, hadj⟩

/-- Cardinality bridge between `PaperLib.SimpleGraph.relExternalNeighborSet` and
`SimpleGraph.externalNeighborSet` on the induced subgraph `G.induce H`. -/
theorem ncard_relExternalNeighborSet_eq_induce (G : SimpleGraph V) {H U : Set V} (hU : U ⊆ H) :
    (relExternalNeighborSet G H U).ncard =
      ((G.induce H).externalNeighborSet {x : H | x.val ∈ U}).ncard := by
  rw [relExternalNeighborSet_eq_image_externalNeighborSet_induce G hU,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Transport a hitting-set / low-expansion dichotomy stated on the subtype `G.induce U` with
hitting-set budget `B` to the ambient vertex set `U : Set V` using
`PaperLib.SimpleGraph.relExternalNeighborSet`. -/
theorem hitting_set_on_induce_to_ambient {G : SimpleGraph V} {h : ℕ} {ℓ B : ℝ}
    {U : Set V}
    (hsub : ∀ (A : Fin h → Set U),
      (∀ i : Fin h, (Nat.card U : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
      (∃ W : Set U, W.Nonempty ∧ (W.ncard : ℝ) ≤ (Nat.card U : ℝ) / 2 ∧
        (((G.induce U).externalNeighborSet W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
      (∃ T₀ : Set U, T₀.Nonempty ∧ ((G.induce U).induce T₀).Connected ∧
        (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ B)) :
    ∀ (A : Fin h → Set V),
      (∀ i : Fin h, A i ⊆ U) →
      (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
      (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
        (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ B) := by
  intro A hAsub hAcard
  let A' : Fin h → Set U := fun i ↦ {x : U | x.val ∈ A i}
  have hUcard : Nat.card U = U.ncard := Nat.card_coe_set_eq U
  have hA'card : ∀ i, (A' i).ncard = (A i).ncard := fun i ↦ by
    have hEq : Subtype.val '' A' i = A i := by
      ext v
      exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, hAsub i hv⟩, hv, rfl⟩⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  rcases hsub A' (fun i ↦ by rw [hUcard, hA'card i]; exact hAcard i) with
    ⟨W, hWne, hWcard, hWnbr⟩ | ⟨T₀, hTne, hTconn, hThit, hTcard⟩
  · left
    have hWsub : Subtype.val '' W ⊆ U := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hWeq : {x : U | x.val ∈ Subtype.val '' W} = W := by
      ext x
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ Subtype.ext hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    refine ⟨Subtype.val '' W, hWne.image _, hWsub, ?_, ?_⟩
    · rwa [Set.ncard_image_of_injective _ Subtype.val_injective, ← hUcard]
    · rw [ncard_relExternalNeighborSet_eq_induce G hWsub, hWeq,
        Set.ncard_image_of_injective _ Subtype.val_injective]
      exact hWnbr
  · right
    refine ⟨Subtype.val '' T₀, hTne.image _, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property,
      connected_induce_image_of_induce_connected hTconn, ?_, ?_⟩
    · intro i
      obtain ⟨x, hxT, hxA⟩ := hThit i
      exact ⟨x.val, ⟨x, hxT, rfl⟩, hxA⟩
    · rwa [Set.ncard_image_of_injective _ Subtype.val_injective]

/-- The `r`-step walk-distance ball $B_r(C)$ inside `G[U]` around the relative external
neighborhood `relExternalNeighborSet G U C`. -/
@[expose] def relNeighborBall (G : SimpleGraph V) (U C : Set V) (r : ℕ) : Set V :=
  {v : V | ∃ (hv : v ∈ U), ∃ (u : V) (hu : u ∈ relExternalNeighborSet G U C),
    ∃ p : (G.induce U).Walk ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ ⟨v, hv⟩,
      p.length ≤ r}

/-- Membership characterization for `PaperLib.SimpleGraph.relNeighborBall`. -/
@[grind =]
lemma mem_relNeighborBall_iff {G : SimpleGraph V} {U C : Set V} {r : ℕ} {v : V} :
    v ∈ relNeighborBall G U C r ↔
      ∃ (hv : v ∈ U), ∃ (u : V) (hu : u ∈ relExternalNeighborSet G U C),
        ∃ p : (G.induce U).Walk ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ ⟨v, hv⟩,
          p.length ≤ r := Iff.rfl

/-- Every distance ball `relNeighborBall G U C r` is contained in `U`. -/
theorem relNeighborBall_subset (G : SimpleGraph V) (U C : Set V) (r : ℕ) :
    relNeighborBall G U C r ⊆ U := fun _ ⟨hv, _⟩ ↦ hv

/-- At radius `0`, `relNeighborBall G U C 0` equals `relExternalNeighborSet G U C`. -/
@[simp]
theorem relNeighborBall_zero (G : SimpleGraph V) (U C : Set V) :
    relNeighborBall G U C 0 = relExternalNeighborSet G U C := by
  ext v
  simp only [mem_relNeighborBall_iff, Nat.le_zero]
  constructor
  · rintro ⟨hv, u, hu, p, hp⟩
    cases Walk.eq_of_length_eq_zero hp
    exact hu
  · intro hv
    exact ⟨(mem_relExternalNeighborSet_iff.mp hv).1, v, hv, .nil, rfl⟩

/-- Monotonicity of `PaperLib.SimpleGraph.relNeighborBall` in the radius. -/
theorem relNeighborBall_mono (G : SimpleGraph V) (U C : Set V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    relNeighborBall G U C r₁ ⊆ relNeighborBall G U C r₂ := fun _ ⟨hv, u, hu, p, hp⟩ ↦
  ⟨hv, u, hu, p, hp.trans hr⟩

/-- If `C` induces a connected subgraph of `G`, then `C ∪ relNeighborBall G U C r` induces a
connected subgraph of `G`. -/
theorem connected_induce_union_relNeighborBall {G : SimpleGraph V} {U C : Set V}
    (hC : (G.induce C).Connected) (r : ℕ) :
    (G.induce (C ∪ relNeighborBall G U C r)).Connected := by
  obtain ⟨⟨c₀, hc₀⟩⟩ := hC.nonempty
  have : Nonempty ↑(C ∪ relNeighborBall G U C r) := ⟨⟨c₀, Or.inl hc₀⟩⟩
  have hreach_C : ∀ {c : V} (hc : c ∈ C),
      (G.induce (C ∪ relNeighborBall G U C r)).Reachable ⟨c₀, Or.inl hc₀⟩ ⟨c, Or.inl hc⟩ :=
    fun {c} hc ↦
      (hC.preconnected ⟨c₀, hc₀⟩ ⟨c, hc⟩).map (G.induceHomOfLE Set.subset_union_left).toHom
  have hwalk : ∀ {a b : U} (q : (G.induce U).Walk a b) (k : ℕ),
      q.length ≤ k → k ≤ r → (ha : a.val ∈ relNeighborBall G U C (r - k)) →
      (G.induce (C ∪ relNeighborBall G U C r)).Reachable
        ⟨c₀, Or.inl hc₀⟩ ⟨a.val, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r k) ha)⟩ →
      ∀ hb : b.val ∈ relNeighborBall G U C r,
        (G.induce (C ∪ relNeighborBall G U C r)).Reachable ⟨c₀, Or.inl hc₀⟩ ⟨b.val, Or.inr hb⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _ _ _ hr_a _; exact hr_a
    | @cons a a' b hadj q' ih =>
      intro k hq hk ha hr_a hb
      simp only [Walk.length_cons] at hq
      have ha' : a'.val ∈ relNeighborBall G U C (r - (k - 1)) := by
        rcases ha with ⟨_, u₀, hu₀, p₀, hp₀⟩
        exact ⟨a'.property, u₀, hu₀, p₀.concat hadj, by simp only [Walk.length_concat]; omega⟩
      have hadj' : (G.induce (C ∪ relNeighborBall G U C r)).Adj
          ⟨a.val, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r k) ha)⟩
          ⟨a'.val, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r (k - 1)) ha')⟩ := hadj
      exact ih (k - 1) (by omega) (by omega) ha' (hr_a.trans hadj'.reachable) hb
  have hto : ∀ z : ↑(C ∪ relNeighborBall G U C r),
      (G.induce (C ∪ relNeighborBall G U C r)).Reachable ⟨c₀, Or.inl hc₀⟩ z := by
    rintro ⟨v, hvC | hvB⟩
    · exact hreach_C hvC
    · rcases hvB with ⟨hvU, u, hu, p, hp⟩
      obtain ⟨_, _, c, hc, hcu⟩ := mem_relExternalNeighborSet_iff.mp hu
      have hu0 : u ∈ relNeighborBall G U C (r - r) := by simpa using hu
      have hcu' : (G.induce (C ∪ relNeighborBall G U C r)).Adj
          ⟨c, Or.inl hc⟩ ⟨u, Or.inr (relNeighborBall_mono G U C (Nat.sub_le r r) hu0)⟩ := hcu
      exact hwalk p r hp le_rfl hu0 ((hreach_C hc).trans hcu'.reachable) ⟨hvU, u, hu, p, hp⟩
  exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩

private lemma exists_adj_of_walk_le_succ {W : Type*} {H : SimpleGraph W} {r : ℕ}
    {a b : W} (q : H.Walk a b) (hq : q.length ≤ r + 1) (hne : a ≠ b) :
    ∃ w : W, H.Adj w a ∧ ∃ q' : H.Walk b w, q'.length ≤ r := by
  cases q with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj q' =>
    simp only [Walk.length_cons] at hq
    exact ⟨w, hadj.symm, q'.reverse, by simpa using Nat.le_of_succ_le_succ hq⟩

/-- Exact shell identity: when `C ⊆ Uᶜ`, the relative external neighborhood of `C ∪ B_r(C)` in
`G[U]` equals `B_{r+1}(C) \ B_r(C)`. -/
theorem relExternalNeighborSet_union_relNeighborBall {G : SimpleGraph V} {U C : Set V}
    (hCU : C ⊆ Uᶜ) (r : ℕ) :
    relExternalNeighborSet G U (C ∪ relNeighborBall G U C r) =
      relNeighborBall G U C (r + 1) \ relNeighborBall G U C r := by
  ext v
  simp only [mem_relExternalNeighborSet_iff, Set.mem_union, not_or, Set.mem_sdiff]
  constructor
  · rintro ⟨hvU, ⟨hvC, hvBr⟩, w, hwC | ⟨hwU, u, hu, p, hp⟩, hwv⟩
    · exfalso
      have hvN : v ∈ relExternalNeighborSet G U C :=
        mem_relExternalNeighborSet_iff.mpr ⟨hvU, hvC, w, hwC, hwv⟩
      exact hvBr (relNeighborBall_mono G U C (Nat.zero_le r) (by simpa using hvN))
    · exact ⟨⟨hvU, u, hu, p.concat (show (G.induce U).Adj ⟨w, hwU⟩ ⟨v, hvU⟩ from hwv),
        by simp only [Walk.length_concat]; omega⟩, hvBr⟩
  · rintro ⟨⟨hvU, u, hu, p, hp⟩, hvBr⟩
    refine ⟨hvU, ⟨fun h ↦ hCU h hvU, hvBr⟩, ?_⟩
    have hne : (⟨v, hvU⟩ : U) ≠ ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ := fun hEq ↦ by
      have : v = u := congrArg Subtype.val hEq
      subst this
      exact hvBr (relNeighborBall_mono G U C (Nat.zero_le r) (by simpa using hu))
    obtain ⟨w, hadj, q, hq⟩ := exists_adj_of_walk_le_succ p.reverse (by simpa using hp) hne
    exact ⟨w.val, Or.inr ⟨w.property, u, hu, q, hq⟩, hadj⟩

end RelativeNeighborhood

/-! ### 3. Branch-Set Minor Models and Separator Triple Invariants -/

section SeparatorTriple

variable {V : Type*}

/-- Any finite pairwise-disjoint family `K` of nonempty connected vertex sets in `G` with an edge
between every pair of distinct members forms a complete minor `K_{|K|}` in `G`. -/
theorem isMinor_completeGraph_of_branch_family [Finite V] {G : SimpleGraph V} {K : Set (Set V)}
    (hne : ∀ C ∈ K, C.Nonempty) (hconn : ∀ C ∈ K, (G.induce C).Connected)
    (hdisj : K.PairwiseDisjoint id)
    (hadj : ∀ C ∈ K, ∀ C' ∈ K, C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y) :
    IsMinor (completeGraph (Fin K.ncard)) G := by
  let e : Fin K.ncard ≃ K := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq K)).symm
  rw [isMinor_iff]
  refine ⟨fun i ↦ (e i).val, (isMinorModel_iff _ _ _).mpr
    ⟨fun i ↦ hne _ (e i).property, fun i ↦ hconn _ (e i).property, ?_, ?_⟩⟩
  · exact fun i j hij ↦ hdisj (e i).property (e j).property (fun hEq ↦ hij (e.injective
      (Subtype.ext hEq)))
  · exact fun i j hij ↦ hadj _ (e i).property _ (e j).property (fun hEq ↦ hij (e.injective
      (Subtype.ext hEq)))

/-- Monotonicity of complete-graph minors in the clique order. -/
theorem isMinor_completeGraph_of_le {G : SimpleGraph V} {m k : ℕ} (hmk : m ≤ k)
    (hk : IsMinor (completeGraph (Fin k)) G) : IsMinor (completeGraph (Fin m)) G :=
  (IsMinor.of_injective_of_adj (f := Fin.castLE hmk) (Fin.castLE_injective hmk)
    fun _ _ hne ↦ (Fin.castLE_injective hmk).ne hne).trans hk

/-- The Alon–Seymour–Thomas separator invariants (i)–(iii) for a triple `(U, X, K)` in a finite
graph `G` with neighborhood budget `B` and scale `ℓ`: `G[U]` is connected with
`|U| > 2 * |V| / 3`, `X ⊆ Uᶜ`, (i) `K` is a pairwise-disjoint, pairwise-adjacent family of
nonempty connected subsets of `(U ∪ X)ᶜ` meeting `N_G(U)`, (ii) every edge leaving `U` enters
`X ∪ ⋃₀ K`, and (iii) every `C ∈ K` satisfies `min |C| |N_{G[U]}(C)| ≤ B + |C| / ℓ`. -/
@[expose] def IsSeparatorTriple (G : SimpleGraph V) (B ℓ : ℝ)
    (U X : Set V) (K : Set (Set V)) : Prop :=
  (G.induce U).Connected ∧
    2 * (Nat.card V : ℝ) / 3 < (U.ncard : ℝ) ∧
    X ⊆ Uᶜ ∧
    (∀ C ∈ K, C.Nonempty ∧ C ⊆ (U ∪ X)ᶜ ∧ (G.induce C).Connected ∧
      (relExternalNeighborSet G U C).Nonempty) ∧
    K.PairwiseDisjoint id ∧
    (∀ C ∈ K, ∀ C' ∈ K, C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y) ∧
    (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → v ∈ X ∪ ⋃₀ K) ∧
    (∀ C ∈ K, min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) ≤
      B + (C.ncard : ℝ) / ℓ)

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsSeparatorTriple`. -/
@[grind =]
lemma isSeparatorTriple_iff (G : SimpleGraph V) (B ℓ : ℝ)
    (U X : Set V) (K : Set (Set V)) :
    IsSeparatorTriple G B ℓ U X K ↔
      (G.induce U).Connected ∧ 2 * (Nat.card V : ℝ) / 3 < (U.ncard : ℝ) ∧ X ⊆ Uᶜ ∧
        (∀ C ∈ K, C.Nonempty ∧ C ⊆ (U ∪ X)ᶜ ∧ (G.induce C).Connected ∧
          (relExternalNeighborSet G U C).Nonempty) ∧
        K.PairwiseDisjoint id ∧
        (∀ C ∈ K, ∀ C' ∈ K, C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y) ∧
        (∀ u ∈ U, ∀ v ∉ U, G.Adj u v → v ∈ X ∪ ⋃₀ K) ∧
        (∀ C ∈ K, min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) ≤
          B + (C.ncard : ℝ) / ℓ) := Iff.rfl

/-- Initialization of the separator triple on a connected component `C` of `G` with more than
`2 * |V| / 3` vertices. -/
theorem isSeparatorTriple_init {G : SimpleGraph V} {B ℓ : ℝ}
    {C : G.ConnectedComponent} (hC : 2 * (Nat.card V : ℝ) / 3 < (C.supp.ncard : ℝ)) :
    IsSeparatorTriple G B ℓ C.supp ∅ ∅ := by
  refine (isSeparatorTriple_iff _ _ _ _ _ _).mpr ⟨connected_induce_supp G C, hC,
    Set.empty_subset _, by simp, by simp, by simp, ?_, by simp⟩
  intro u hu v hv hadj
  exfalso
  apply hv
  rw [C.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.eq.mpr ⟨hadj.toWalk⟩).symm.trans hu

/-- In a $K_h$-minor-free graph, the branch family `K` of any separator triple has strictly fewer
than `h` members. -/
theorem ncard_lt_of_isSeparatorTriple [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (htrip : IsSeparatorTriple G B ℓ U X K) :
    K.ncard < h := by
  by_contra hge
  push Not at hge
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with ⟨-, -, -, hK, hdisj, hadj, -, -⟩
  exact hfree (isMinor_completeGraph_of_le hge
    (isMinor_completeGraph_of_branch_family (fun C hC ↦ (hK C hC).1)
      (fun C hC ↦ (hK C hC).2.2.1) hdisj hadj))

/-- In a $K_h$-minor-free graph, the branch family `K` of any separator triple has at most `h - 1`
members. -/
theorem ncard_le_sub_one_of_isSeparatorTriple [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G) (htrip : IsSeparatorTriple G B ℓ U X K) :
    K.ncard ≤ h - 1 :=
  Nat.le_sub_one_of_lt (ncard_lt_of_isSeparatorTriple hfree htrip)

end SeparatorTriple

/-! ### 4. Triple Modifications (a)–(c) and Invariant Preservation -/

section Preservation

variable {V : Type*}

private lemma min_ncard_relNeighbor_le_of_subset [Finite V] {G : SimpleGraph V} {R U C : Set V}
    (hRU : R ⊆ U) :
    min (C.ncard : ℝ) ((relExternalNeighborSet G R C).ncard : ℝ) ≤
      min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) :=
  min_le_min_left _ (Nat.cast_le.mpr
    (Set.ncard_le_ncard (relExternalNeighborSet_mono_left hRU) (Set.toFinite _)))

private lemma ncard_image_supp_lt_of_sdiff [Finite V] {G : SimpleGraph V} {U A D : Set V}
    (hAne : A.Nonempty) (hAsub : A ⊆ U) (hDsub : D ⊆ U \ A)
    {C' : (G.induce D).ConnectedComponent} :
    Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard := by
  have hsubR : Subtype.val '' C'.supp ⊆ U \ A := (image_supp_subset G D C').trans hDsub
  have hsubU : Subtype.val '' C'.supp ⊆ U := hsubR.trans Set.sdiff_subset
  refine ⟨hsubU, Set.ncard_lt_ncard ⟨hsubU, fun hUsub ↦ ?_⟩ (Set.toFinite _)⟩
  obtain ⟨a, ha⟩ := hAne
  exact (hsubR (hUsub (hAsub ha))).2 ha

private lemma isSeparatorTriple_of_remainder [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {R X' : Set V} {K' : Set (Set V)}
    (hX' : X' ⊆ Rᶜ)
    (hK' : ∀ C ∈ K', C.Nonempty ∧ C ⊆ (R ∪ X')ᶜ ∧ (G.induce C).Connected)
    (hdisj : K'.PairwiseDisjoint id)
    (hadj : ∀ C ∈ K', ∀ C' ∈ K', C ≠ C' → ∃ x ∈ C, ∃ y ∈ C', G.Adj x y)
    (hbdy : ∀ u ∈ R, ∀ v ∉ R, G.Adj u v → v ∈ X' ∪ ⋃₀ K')
    (hbound : ∀ C ∈ K', min (C.ncard : ℝ) ((relExternalNeighborSet G R C).ncard : ℝ) ≤
      B + (C.ncard : ℝ) / ℓ)
    {C' : (G.induce R).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) X'
      {C ∈ K' | (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} := by
  let U' : Set V := Subtype.val '' C'.supp
  have hU'R : U' ⊆ R := image_supp_subset G R C'
  refine (isSeparatorTriple_iff _ _ _ _ _ _).mpr ⟨connected_induce_image_supp G R C', hC',
    hX'.trans (Set.compl_subset_compl.mpr hU'R), ?_, hdisj.subset fun _ h ↦ h.1,
    fun C hC D hD hne ↦ hadj C hC.1 D hD.1 hne, ?_,
    fun C hC ↦ (min_ncard_relNeighbor_le_of_subset hU'R).trans (hbound C hC.1)⟩
  · rintro C ⟨hCK', hN⟩
    obtain ⟨hne, hCsub, hCconn⟩ := hK' C hCK'
    exact ⟨hne, hCsub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_left X' hU'R)),
      hCconn, hN⟩
  · intro u hu v hv huv
    have hvR : v ∉ R := fun hvR ↦ hv (mem_image_supp_of_adj hu hvR huv)
    rcases hbdy u (hU'R hu) v hvR huv with hvX | ⟨C, hCK', hvC⟩
    · exact Or.inl hvX
    · exact Or.inr ⟨C, ⟨hCK', ⟨u, mem_relExternalNeighborSet_iff.mpr
        ⟨hu, fun huC ↦ (hK' C hCK').2.1 huC (Or.inl (hU'R hu)), v, hvC, huv.symm⟩⟩⟩, hvC⟩

/-- **Preservation under modification (a)**: removing a connected subset `T ⊆ U` of size at most
`B` meeting every branch-set neighborhood and passing to a heavy component of `G[U \ T]`
preserves `IsSeparatorTriple` and strictly decreases `|U|`. -/
theorem isSeparatorTriple_step_a [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (htrip : IsSeparatorTriple G B ℓ U X K) (hℓ : 0 < ℓ)
    {T : Set V} (hTne : T.Nonempty) (hTsub : T ⊆ U) (hTconn : (G.induce T).Connected)
    (hTcard : (T.ncard : ℝ) ≤ B)
    (hThit : ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty)
    {C' : (G.induce (U \ T)).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) X
      {C ∈ insert T K | (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} ∧
      Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard := by
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, -, hXU, hK, hdisj, hadj, hbdy, hbound⟩
  have hRU : U \ T ⊆ U := Set.sdiff_subset
  refine ⟨isSeparatorTriple_of_remainder (hX' := hXU.trans (Set.compl_subset_compl.mpr hRU))
    ?_ ?_ ?_ ?_ ?_ hC', ncard_image_supp_lt_of_sdiff hTne hTsub Set.Subset.rfl⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | hCK
    · exact ⟨hTne, fun x hxT hx ↦ hx.elim (fun h ↦ h.2 hxT) (fun h ↦ hXU h (hTsub hxT)), hTconn⟩
    · obtain ⟨hne, hCsub, hCconn, -⟩ := hK C hCK
      exact ⟨hne, hCsub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_left X hRU)),
        hCconn⟩
  · exact hdisj.insert fun C hCK _ ↦
      Set.disjoint_left.mpr fun x hxT hxC ↦ (hK C hCK).2.1 hxC (Or.inl (hTsub hxT))
  · intro C hC D hD hne
    rcases Set.mem_insert_iff.mp hC with rfl | hCK <;>
      rcases Set.mem_insert_iff.mp hD with rfl | hDK
    · exact absurd rfl hne
    · obtain ⟨t, htT, htN⟩ := hThit D hDK
      obtain ⟨-, -, d, hdD, hdt⟩ := mem_relExternalNeighborSet_iff.mp htN
      exact ⟨t, htT, d, hdD, hdt.symm⟩
    · obtain ⟨t, htT, htN⟩ := hThit C hCK
      obtain ⟨-, -, c, hcC, hct⟩ := mem_relExternalNeighborSet_iff.mp htN
      exact ⟨c, hcC, t, htT, hct⟩
    · exact hadj C hCK D hDK hne
  · intro u hu v hv huv
    by_cases hvU : v ∈ U
    · exact Or.inr ⟨T, Set.mem_insert T K, by_contra fun hvT ↦ hv ⟨hvU, hvT⟩⟩
    · rcases hbdy u hu.1 v hvU huv with hvX | ⟨C, hCK, hvC⟩
      · exact Or.inl hvX
      · exact Or.inr ⟨C, Set.mem_insert_of_mem T hCK, hvC⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with hEq | hCK
    · rw [hEq]
      have hnn : (0 : ℝ) ≤ (T.ncard : ℝ) / ℓ := div_nonneg (Nat.cast_nonneg _) hℓ.le
      exact (min_le_left _ _).trans (by linarith)
    · exact (min_ncard_relNeighbor_le_of_subset hRU).trans (hbound C hCK)

/-- **Preservation under modification (b)**: absorbing a nonempty set `Z ⊆ U` into a branch set
`C₀ ∈ K` when `G[C₀ ∪ Z]` is connected and satisfies the neighborhood bound, then passing to a heavy
component of `G[U \ Z]`, preserves `IsSeparatorTriple` and strictly decreases `|U|`. -/
theorem isSeparatorTriple_step_b [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {U X : Set V} {K : Set (Set V)}
    (htrip : IsSeparatorTriple G B ℓ U X K)
    {C₀ Z : Set V} (hC₀ : C₀ ∈ K) (hZne : Z.Nonempty) (hZsub : Z ⊆ U)
    (hCZconn : (G.induce (C₀ ∪ Z)).Connected)
    (hCZnbr : ((relExternalNeighborSet G U (C₀ ∪ Z)).ncard : ℝ) ≤
      B + ((C₀.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ)
    {C' : (G.induce (U \ Z)).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) X
      {C ∈ insert (C₀ ∪ Z) (K \ {C₀}) |
        (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} ∧
      Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard := by
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, -, hXU, hK, hdisj, hadj, hbdy, hbound⟩
  have hRU : U \ Z ⊆ U := Set.sdiff_subset
  have hZdisjK : ∀ C ∈ K, Disjoint Z C := fun C hC ↦
    Set.disjoint_left.mpr fun x hxZ hxC ↦ (hK C hC).2.1 hxC (Or.inl (hZsub hxZ))
  have hCZcard : ((C₀ ∪ Z).ncard : ℝ) = (C₀.ncard : ℝ) + (Z.ncard : ℝ) := by
    rw [Set.ncard_union_eq (hZdisjK C₀ hC₀).symm (Set.toFinite _) (Set.toFinite _)]
    push_cast; rfl
  refine ⟨isSeparatorTriple_of_remainder (hX' := hXU.trans (Set.compl_subset_compl.mpr hRU))
    ?_ ?_ ?_ ?_ ?_ hC', ncard_image_supp_lt_of_sdiff hZne hZsub Set.Subset.rfl⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with rfl | ⟨hCK, -⟩
    · refine ⟨hZne.mono Set.subset_union_right, ?_, hCZconn⟩
      rintro x (hxC₀ | hxZ) (⟨hxU, hxZ'⟩ | hxX)
      · exact (hK C₀ hC₀).2.1 hxC₀ (Or.inl hxU)
      · exact (hK C₀ hC₀).2.1 hxC₀ (Or.inr hxX)
      · exact hxZ' hxZ
      · exact hXU hxX (hZsub hxZ)
    · obtain ⟨hne, hCsub, hCconn, -⟩ := hK C hCK
      exact ⟨hne, hCsub.trans (Set.compl_subset_compl.mpr (Set.union_subset_union_left X hRU)),
        hCconn⟩
  · exact (hdisj.subset Set.sdiff_subset).insert fun C ⟨hCK, hCne⟩ _ ↦
      Disjoint.union_left (hdisj hC₀ hCK fun h ↦ hCne h.symm) (hZdisjK C hCK)
  · intro C hC D hD hne
    rcases Set.mem_insert_iff.mp hC with rfl | ⟨hCK, hCne⟩ <;>
      rcases Set.mem_insert_iff.mp hD with rfl | ⟨hDK, hDne⟩
    · exact absurd rfl hne
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj C₀ hC₀ D hDK (fun h ↦ hDne h.symm)
      exact ⟨x, Or.inl hx, y, hy, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hadj C hCK C₀ hC₀ hCne
      exact ⟨x, hx, y, Or.inl hy, hxy⟩
    · exact hadj C hCK D hDK hne
  · intro u hu v hv huv
    by_cases hvU : v ∈ U
    · exact Or.inr ⟨C₀ ∪ Z, Set.mem_insert _ _, Or.inr (by_contra fun hvZ ↦ hv ⟨hvU, hvZ⟩)⟩
    · rcases hbdy u hu.1 v hvU huv with hvX | ⟨C, hCK, hvC⟩
      · exact Or.inl hvX
      · by_cases hEq : C = C₀
        · subst hEq; exact Or.inr ⟨C ∪ Z, Set.mem_insert _ _, Or.inl hvC⟩
        · exact Or.inr ⟨C, Set.mem_insert_of_mem _ ⟨hCK, hEq⟩, hvC⟩
  · intro C hC
    rcases Set.mem_insert_iff.mp hC with hEq | ⟨hCK, -⟩
    · rw [hEq, hCZcard]
      have hNle : ((relExternalNeighborSet G (U \ Z) (C₀ ∪ Z)).ncard : ℝ) ≤
          ((relExternalNeighborSet G U (C₀ ∪ Z)).ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard (relExternalNeighborSet_mono_left hRU) (Set.toFinite _))
      exact (min_le_right _ _).trans (hNle.trans hCZnbr)
    · exact (min_ncard_relNeighbor_le_of_subset hRU).trans (hbound C hCK)

/-- **Preservation under modification (c)**: removing a low-expansion set `W ⊆ U` together with its
neighborhood `N_U(W)`, adding `N_U(W)` to `X`, and passing to a heavy component of
`G[U \ (W ∪ N_U(W))]` preserves `IsSeparatorTriple`, strictly decreases `|U|`, and maintains the
bookkeeping bound `|X'| ≤ |V_init \ U'| / ℓ`. -/
theorem isSeparatorTriple_step_c [Finite V] {G : SimpleGraph V} {B ℓ : ℝ}
    {U X Vinit : Set V} {K : Set (Set V)}
    (htrip : IsSeparatorTriple G B ℓ U X K) (hℓ : 0 < ℓ)
    (hUV : U ⊆ Vinit) (hXbound : (X.ncard : ℝ) ≤ ((Vinit \ U).ncard : ℝ) / ℓ)
    {W : Set V} (hWne : W.Nonempty) (hWsub : W ⊆ U)
    (hWnbr : ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ)
    {C' : (G.induce (U \ (W ∪ relExternalNeighborSet G U W))).ConnectedComponent}
    (hC' : 2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)) :
    IsSeparatorTriple G B ℓ (Subtype.val '' C'.supp) (X ∪ relExternalNeighborSet G U W)
      {C ∈ K | (relExternalNeighborSet G (Subtype.val '' C'.supp) C).Nonempty} ∧
      Subtype.val '' C'.supp ⊆ U ∧ (Subtype.val '' C'.supp).ncard < U.ncard ∧
      (((X ∪ relExternalNeighborSet G U W).ncard : ℝ) ≤
        ((Vinit \ Subtype.val '' C'.supp).ncard : ℝ) / ℓ) := by
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, -, hXU, hK, hdisj, hadj, hbdy, hbound⟩
  let N : Set V := relExternalNeighborSet G U W
  let R : Set V := U \ (W ∪ N)
  have hRU : R ⊆ U := Set.sdiff_subset
  have hNU : N ⊆ U := fun _ hv ↦ (mem_relExternalNeighborSet_iff.mp hv).1
  have hsubR : Subtype.val '' C'.supp ⊆ R := image_supp_subset G R C'
  have hlt := ncard_image_supp_lt_of_sdiff hWne hWsub
    (Set.sdiff_subset_sdiff_right Set.subset_union_left : R ⊆ U \ W) (C' := C')
  refine ⟨isSeparatorTriple_of_remainder ?_ ?_ hdisj hadj ?_
    (fun C hCK ↦ (min_ncard_relNeighbor_le_of_subset hRU).trans (hbound C hCK)) hC',
    hlt.1, hlt.2, ?_⟩
  · exact fun x hx hxR ↦ hx.elim (fun h ↦ hXU h hxR.1) (fun h ↦ hxR.2 (Or.inr h))
  · intro C hCK
    obtain ⟨hne, hCsub, hCconn, -⟩ := hK C hCK
    exact ⟨hne, fun x hxC hx ↦ hx.elim (fun h ↦ hCsub hxC (Or.inl h.1))
      (fun h ↦ h.elim (fun hX ↦ hCsub hxC (Or.inr hX)) (fun hN ↦ hCsub hxC (Or.inl (hNU hN)))),
      hCconn⟩
  · intro u hu v hv huv
    by_cases hvU : v ∈ U
    · rcases (by_contra fun hvnot ↦ hv ⟨hvU, hvnot⟩ : v ∈ W ∪ N) with hvW | hvN
      · exact absurd (Or.inr (mem_relExternalNeighborSet_iff.mpr
          ⟨hu.1, fun huW ↦ hu.2 (Or.inl huW), v, hvW, huv.symm⟩)) hu.2
      · exact Or.inl (Or.inr hvN)
    · exact (hbdy u hu.1 v hvU huv).elim (Or.inl ∘ Or.inl) Or.inr
  · have hdisjVW : Disjoint (Vinit \ U) W :=
      Set.disjoint_left.mpr fun _ hxV hxW ↦ hxV.2 (hWsub hxW)
    have hsubV' : (Vinit \ U) ∪ W ⊆ Vinit \ Subtype.val '' C'.supp := by
      rintro x (⟨hxV, hxnotU⟩ | hxW)
      · exact ⟨hxV, fun hxU' ↦ hxnotU (hlt.1 hxU')⟩
      · exact ⟨hUV (hWsub hxW), fun hxU' ↦ (hsubR hxU').2 (Or.inl hxW)⟩
    have hcardV' : ((Vinit \ U).ncard : ℝ) + (W.ncard : ℝ) ≤
        ((Vinit \ Subtype.val '' C'.supp).ncard : ℝ) := by
      have hc : (Vinit \ U).ncard + W.ncard ≤ (Vinit \ Subtype.val '' C'.supp).ncard := by
        rw [← Set.ncard_union_eq hdisjVW (Set.toFinite _) (Set.toFinite _)]
        exact Set.ncard_le_ncard hsubV' (Set.toFinite _)
      exact_mod_cast hc
    calc ((X ∪ N).ncard : ℝ) ≤ (X.ncard : ℝ) + (N.ncard : ℝ) := by
            exact_mod_cast Set.ncard_union_le X N
      _ ≤ ((Vinit \ U).ncard : ℝ) / ℓ + (W.ncard : ℝ) / ℓ := add_le_add hXbound hWnbr
      _ = (((Vinit \ U).ncard : ℝ) + (W.ncard : ℝ)) / ℓ := (add_div _ _ _).symm
      _ ≤ ((Vinit \ Subtype.val '' C'.supp).ncard : ℝ) / ℓ :=
          div_le_div_of_nonneg_right hcardV' hℓ.le

end Preservation

/-! ### 5. Availability of a Modification -/

section Availability

variable {V : Type*}

private lemma ncard_biUnion_le_sum {ι : Type*} (s : Finset ι) (f : ι → Set V) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_biUnion_eq_sum [Finite V] {ι : Type*} (s : Finset ι) (f : ι → Set V)
    (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Set.ncard_union_eq hdisj_a (Set.toFinite _) (Set.toFinite _),
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private lemma sum_ncard_relNeighborBall_diff_le [Finite V] (G : SimpleGraph V) (U C : Set V) :
    ∀ k : ℕ, ∑ r ∈ Finset.range k,
        ((relNeighborBall G U C (r + 1) \ relNeighborBall G U C r).ncard : ℝ) ≤
      ((relNeighborBall G U C k).ncard : ℝ)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := sum_ncard_relNeighborBall_diff_le G U C k
    have hunion : relNeighborBall G U C k ∪
        (relNeighborBall G U C (k + 1) \ relNeighborBall G U C k) =
        relNeighborBall G U C (k + 1) :=
      Set.union_sdiff_cancel (relNeighborBall_mono G U C (Nat.le_succ k))
    have hc := Set.ncard_union_eq
      (disjoint_sdiff_self_right :
        Disjoint (relNeighborBall G U C k)
          (relNeighborBall G U C (k + 1) \ relNeighborBall G U C k))
      (Set.toFinite _) (Set.toFinite _)
    rw [hunion] at hc
    have hcR : ((relNeighborBall G U C k).ncard : ℝ) +
        ((relNeighborBall G U C (k + 1) \ relNeighborBall G U C k).ncard : ℝ) =
        ((relNeighborBall G U C (k + 1)).ncard : ℝ) := by exact_mod_cast hc.symm
    linarith

private lemma reachable_induce_of_mem_walk_support {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {S : Set W} (hS : ∀ x ∈ p.support, x ∈ S)
    {x : W} (hx : x ∈ p.support) :
    (H.induce S).Reachable ⟨x, hS x hx⟩ ⟨v, hS v p.end_mem_support⟩ := by
  induction p generalizing x with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact .refl _
  | @cons a b _ hadj q ih =>
    have hSq : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ hS z (List.mem_cons_of_mem a hz)
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact (show (H.induce S).Adj ⟨x, hS x (List.mem_cons_self ..)⟩
        ⟨b, hSq b q.start_mem_support⟩ from hadj).reachable.trans (ih hSq q.start_mem_support)
    · exact ih hSq hxq

private lemma ncard_walk_support_diff_le [Finite V] {G : SimpleGraph V} {U : Set V}
    {u v : U} (p : (G.induce U).Walk u v) :
    ((Subtype.val '' {x : U | x ∈ p.support}) \ {v.val}).ncard ≤ p.length := by
  classical
  let q := p.reverse
  let L : List V := q.support.tail.map Subtype.val
  have hsub : (Subtype.val '' {x : U | x ∈ p.support}) \ {v.val} ⊆ (L.toFinset : Set V) := by
    rintro w ⟨⟨x, hx, rfl⟩, hne⟩
    have hx' : x ∈ q.support := by
      simpa only [q, Walk.support_reverse, List.mem_reverse] using Set.mem_ofPred_eq.mp hx
    have hqcons : q.support = v :: q.support.tail := by cases q <;> rfl
    rw [hqcons, List.mem_cons] at hx'
    rcases hx' with rfl | hxtail
    · exact absurd rfl hne
    · exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hxtail))
  calc ((Subtype.val '' {x : U | x ∈ p.support}) \ {v.val}).ncard
      ≤ L.toFinset.card := by
        simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ L.length := List.toFinset_card_le L
    _ = p.length := by
        simp only [L, List.length_map, List.length_tail, Walk.length_support,
          Nat.add_sub_cancel, q, Walk.length_reverse]

private lemma relNeighborBall_large_of_no_mod_b [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U C : Set V} (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hB : (h : ℝ) * ℓ ≤ B)
    (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hCU : C ⊆ Uᶜ) (hCconn : (G.induce C).Connected)
    (hCN : (relExternalNeighborSet G U C).Nonempty)
    (hnoB : ∀ Z : Set V, Z.Nonempty → Z ⊆ U → (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 →
      (G.induce (C ∪ Z)).Connected →
      ¬ (((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
        B + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ)) :
    (U.ncard : ℝ) / (h : ℝ) ≤ ((relNeighborBall G U C (Nat.ceil ℓ)).ncard : ℝ) := by
  let R : ℕ := Nat.ceil ℓ
  have hℓpos : 0 < ℓ := by linarith
  have hℓ_le_R : ℓ ≤ (R : ℝ) := Nat.le_ceil ℓ
  have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
  by_cases hbig : ∃ r < R, (U.ncard : ℝ) / 2 < ((relNeighborBall G U C r).ncard : ℝ)
  · obtain ⟨r, hrR, hrbig⟩ := hbig
    have hmono : ((relNeighborBall G U C r).ncard : ℝ) ≤
        ((relNeighborBall G U C R).ncard : ℝ) :=
      Nat.cast_le.mpr
        (Set.ncard_le_ncard (relNeighborBall_mono G U C hrR.le) (Set.toFinite _))
    have hdiv : (U.ncard : ℝ) / (h : ℝ) ≤ (U.ncard : ℝ) / 2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    linarith
  · push Not at hbig
    have hstep : ∀ r ∈ Finset.range R,
        B ≤ ((relNeighborBall G U C (r + 1) \ relNeighborBall G U C r).ncard : ℝ) := by
      intro r hr
      have hrR : r < R := Finset.mem_range.mp hr
      have hnotB := hnoB (relNeighborBall G U C r)
        (hCN.mono (by simpa using relNeighborBall_mono G U C (Nat.zero_le r)))
        (relNeighborBall_subset G U C r) (hbig r hrR)
        (connected_induce_union_relNeighborBall hCconn r)
      rw [relExternalNeighborSet_union_relNeighborBall hCU r] at hnotB
      push Not at hnotB
      have hnn : (0 : ℝ) ≤ ((C.ncard : ℝ) + ((relNeighborBall G U C r).ncard : ℝ)) / ℓ := by
        positivity
      linarith
    have hsum_ge : B * (R : ℝ) ≤ ((relNeighborBall G U C R).ncard : ℝ) := by
      have h1 : B * (R : ℝ) = ∑ _r ∈ Finset.range R, B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      rw [h1]
      exact (Finset.sum_le_sum hstep).trans (sum_ncard_relNeighborBall_diff_le G U C R)
    have hUn : (U.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast ncard_le_natCard U
    have hUh : (U.ncard : ℝ) / (h : ℝ) ≤ (h : ℝ) * ℓ ^ 2 := by
      rw [div_le_iff₀ hhpos]; nlinarith
    have hBnn : 0 ≤ B := by nlinarith
    nlinarith

/-- **Availability of a modification**: given a separator triple `(U, X, K)` with neighborhood
budget `B` in a $K_h$-minor-free graph (`h ≥ 3`, `ℓ ≥ 1`, `n = h^2 ℓ^2`) and the connected
hitting-set dichotomy on `G[U]` with hitting-set budget `B₀ ≥ 0` satisfying `B₀ + 2 h ℓ ≤ B`, at
least one of modifications (a), (b), or (c) is available. -/
theorem exists_modification_of_isSeparatorTriple [Finite V] {G : SimpleGraph V} {h : ℕ}
    {B₀ B ℓ : ℝ} {U X : Set V} {K : Set (Set V)}
    (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hB₀ : 0 ≤ B₀) (hB : B₀ + 2 * (h : ℝ) * ℓ ≤ B)
    (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (htrip : IsSeparatorTriple G B ℓ U X K)
    (hHit : ∀ (A : Fin h → Set V),
      (∀ i : Fin h, A i ⊆ U) →
      (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
      (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
        (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ B₀)) :
    (∃ T : Set V, T.Nonempty ∧ T ⊆ U ∧ (G.induce T).Connected ∧ (T.ncard : ℝ) ≤ B ∧
        ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty) ∨
      (∃ C ∈ K, ∃ Z : Set V, Z.Nonempty ∧ Z ⊆ U ∧ (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        (G.induce (C ∪ Z)).Connected ∧
        ((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
          B + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ) ∨
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) := by
  classical
  have hℓpos : 0 < ℓ := by linarith
  have hhR : (3 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhlB : (h : ℝ) * ℓ ≤ B := by nlinarith
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with ⟨hUconn, -, -, hK, -, -, -, -⟩
  by_cases hKempty : K = ∅
  · left
    obtain ⟨⟨v, hv⟩⟩ := hUconn.nonempty
    refine ⟨{v}, Set.singleton_nonempty v, Set.singleton_subset_iff.mpr hv, ?_, ?_, ?_⟩
    · rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
    · rw [Set.ncard_singleton, Nat.cast_one]; nlinarith
    · intro C hC; rw [hKempty] at hC; exact absurd hC (Set.notMem_empty C)
  · by_cases hmodB : ∃ C ∈ K, ∃ Z : Set V, Z.Nonempty ∧ Z ⊆ U ∧
        (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧ (G.induce (C ∪ Z)).Connected ∧
        ((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
          B + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ
    · exact Or.inr (Or.inl hmodB)
    · let R : ℕ := Nat.ceil ℓ
      have hR_le : (R : ℝ) ≤ 2 * ℓ := by linarith [Nat.ceil_lt_add_one hℓpos.le]
      have hball_large : ∀ C ∈ K,
          (U.ncard : ℝ) / (h : ℝ) ≤ ((relNeighborBall G U C R).ncard : ℝ) := by
        intro C hCK
        obtain ⟨-, hCsub, hCconn, hCN⟩ := hK C hCK
        exact relNeighborBall_large_of_no_mod_b hh hℓ hhlB hn
          (fun x hx hxU ↦ hCsub hx (Or.inl hxU)) hCconn hCN
          (fun Z hZne hZsub hZhalf hCZconn hbd ↦
            hmodB ⟨C, hCK, Z, hZne, hZsub, hZhalf, hCZconn, hbd⟩)
      let s : ℕ := K.ncard
      have hs_pos : 0 < s :=
        (Set.ncard_pos (Set.toFinite K)).mpr (Set.ne_empty_iff_nonempty.mp hKempty)
      have hsh : s < h := ncard_lt_of_isSeparatorTriple hfree htrip
      let e : Fin s ≃ K := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq K)).symm
      let A : Fin h → Set V := fun i ↦
        if hi : i.val < s then relNeighborBall G U (e ⟨i.val, hi⟩).val R
        else relNeighborBall G U (e ⟨0, hs_pos⟩).val R
      have hAsub : ∀ i : Fin h, A i ⊆ U := fun i ↦ by
        dsimp only [A]; split_ifs <;> exact relNeighborBall_subset G U _ R
      have hAcard : ∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ) := fun i ↦ by
        dsimp only [A]; split_ifs with hi
        · exact hball_large _ (e ⟨i.val, hi⟩).property
        · exact hball_large _ (e ⟨0, hs_pos⟩).property
      rcases hHit A hAsub hAcard with hmodC | ⟨T₀, hT₀ne, hT₀sub, hT₀conn, hT₀hit, hT₀card⟩
      · exact Or.inr (Or.inr hmodC)
      · left
        have hpath : ∀ j : Fin s,
            ∃ (v : U) (u : V) (hu : u ∈ relExternalNeighborSet G U (e j).val), v.val ∈ T₀ ∧
              ∃ p : (G.induce U).Walk ⟨u, (mem_relExternalNeighborSet_iff.mp hu).1⟩ v,
                p.length ≤ R := by
          intro j
          have hhit := hT₀hit ⟨j.val, lt_trans j.isLt hsh⟩
          simp only [A, j.isLt, ↓reduceDIte] at hhit
          obtain ⟨w, hwT₀, hwU, u, hu, p, hp⟩ := hhit
          exact ⟨⟨w, hwU⟩, u, hu, hwT₀, p, hp⟩
        choose v u huN hvT₀ p hp using hpath
        let P : Fin s → Set V := fun j ↦ Subtype.val '' {x : U | x ∈ (p j).support}
        let T : Set V := T₀ ∪ ⋃ j : Fin s, P j
        have hTsub : T ⊆ U :=
          Set.union_subset hT₀sub (Set.iUnion_subset fun j _ ⟨x, _, hx⟩ ↦ hx ▸ x.property)
        have hTconn : (G.induce T).Connected := by
          obtain ⟨⟨t₀, ht₀⟩⟩ := hT₀conn.nonempty
          have : Nonempty T := ⟨⟨t₀, Or.inl ht₀⟩⟩
          have hreach_T₀ : ∀ {w : V} (hw : w ∈ T₀),
              (G.induce T).Reachable ⟨t₀, Or.inl ht₀⟩ ⟨w, Or.inl hw⟩ := fun {w} hw ↦
            (hT₀conn.preconnected ⟨t₀, ht₀⟩ ⟨w, hw⟩).map
              (G.induceHomOfLE Set.subset_union_left).toHom
          have hto : ∀ z : T, (G.induce T).Reachable ⟨t₀, Or.inl ht₀⟩ z := by
            rintro ⟨w, hwT₀ | hwU⟩
            · exact hreach_T₀ hwT₀
            · rcases Set.mem_iUnion.mp hwU with ⟨j, x, hx, rfl⟩
              have hS : ∀ y ∈ (p j).support, y ∈ {y : U | y.val ∈ T} :=
                fun y hy ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, y, hy, rfl⟩)
              let f : ((G.induce U).induce {y : U | y.val ∈ T}) →g (G.induce T) :=
                { toFun := fun z ↦ ⟨z.val.val, z.property⟩, map_rel' := fun h ↦ h }
              have hr := (reachable_induce_of_mem_walk_support (p j) hS hx).map f
              exact (hreach_T₀ (hvT₀ j)).trans hr.symm
          exact ⟨fun x y ↦ (hto x).symm.trans (hto y)⟩
        have hThit : ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty := by
          intro C hCK
          let j : Fin s := e.symm ⟨C, hCK⟩
          have hej : (e j).val = C := congrArg Subtype.val (e.apply_symm_apply ⟨C, hCK⟩)
          exact ⟨u j, Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨u j,
            (mem_relExternalNeighborSet_iff.mp (huN j)).1⟩, (p j).start_mem_support, rfl⟩),
            hej ▸ huN j⟩
        have hTcard : (T.ncard : ℝ) ≤ B := by
          have hTsub' : T ⊆ T₀ ∪ ⋃ j ∈ (Finset.univ : Finset (Fin s)), (P j \ {(v j).val}) := by
            rintro w (hwT₀ | hwU)
            · exact Or.inl hwT₀
            · rcases Set.mem_iUnion.mp hwU with ⟨j, hwPj⟩
              by_cases hwv : w = (v j).val
              · exact Or.inl (hwv ▸ hvT₀ j)
              · exact Or.inr (Set.mem_biUnion (Finset.mem_univ j) ⟨hwPj, hwv⟩)
          have hsum_le : ∑ j : Fin s, (P j \ {(v j).val}).ncard ≤ s * R :=
            (Finset.sum_le_sum fun j _ ↦ (ncard_walk_support_diff_le (p j)).trans (hp j)).trans_eq
              (by simp)
          have hTle : (T.ncard : ℝ) ≤ (T₀.ncard : ℝ) + (s : ℝ) * (R : ℝ) := by
            have h1 : T.ncard ≤ T₀.ncard + s * R :=
              (Set.ncard_le_ncard hTsub' (Set.toFinite _)).trans
                ((Set.ncard_union_le _ _).trans
                  (Nat.add_le_add_left ((ncard_biUnion_le_sum Finset.univ _).trans hsum_le) _))
            exact_mod_cast h1
          have hs_le_h : (s : ℝ) ≤ (h : ℝ) := by exact_mod_cast hsh.le
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith
        exact ⟨T, hT₀ne.mono Set.subset_union_left, hTsub, hTconn, hTcard, hThit⟩

end Availability

/-! ### 6. Stopping Separator and Main Conditional Bound -/

section StoppingSeparator

variable {V : Type*}

private lemma subset_of_no_crossing_edges {G : SimpleGraph V} {R A : Set V}
    (hnocross : ∀ u ∈ R ∩ A, ∀ v ∈ R ∩ Aᶜ, ¬ G.Adj u v)
    (C : (G.induce R).ConnectedComponent) :
    Subtype.val '' C.supp ⊆ A ∨ Subtype.val '' C.supp ⊆ Aᶜ := by
  obtain ⟨x₀, hx₀⟩ := C.nonempty_supp
  have hwalk : ∀ {a b : R} (_ : (G.induce R).Walk a b), (a.val ∈ A ↔ b.val ∈ A) := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a a' _ hadj _ ih =>
      exact (Iff.intro
        (fun ha ↦ by_contra fun ha' ↦ hnocross a.val ⟨a.property, ha⟩ a'.val ⟨a'.property, ha'⟩
            hadj)
        (fun ha' ↦ by_contra fun ha ↦ hnocross a'.val ⟨a'.property, ha'⟩ a.val ⟨a.property, ha⟩
            hadj.symm)).trans ih
  by_cases hx₀A : x₀.val ∈ A
  · left
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := ConnectedComponent.exact
      (((C.mem_supp_iff x₀).mp hx₀).trans ((C.mem_supp_iff y).mp hy).symm)
    exact (hwalk p).mp hx₀A
  · right
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := ConnectedComponent.exact
      (((C.mem_supp_iff x₀).mp hx₀).trans ((C.mem_supp_iff y).mp hy).symm)
    exact fun hyA ↦ hx₀A ((hwalk p).mpr hyA)

private lemma X_bound_of_subset [Finite V] {X Vinit U U' : Set V} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hsub : U' ⊆ U) (hX : (X.ncard : ℝ) ≤ ((Vinit \ U).ncard : ℝ) / ℓ) :
    (X.ncard : ℝ) ≤ ((Vinit \ U').ncard : ℝ) / ℓ :=
  hX.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right hsub) (Set.toFinite _)))
    hℓ.le)

private lemma exists_stopping_separator [Finite V] {G : SimpleGraph V} {h : ℕ} {B ℓ : ℝ}
    {U X₀ : Set V} {K₀ : Set (Set V)}
    (hh : 1 ≤ h) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (htrip : IsSeparatorTriple G B ℓ U X₀ K₀)
    (hX₀ : (X₀.ncard : ℝ) ≤ (Nat.card V : ℝ) / ℓ)
    {A : Set V}
    (hAcard : (A.ncard : ℝ) ≤ B + (Nat.card V : ℝ) / ℓ)
    (hAbal : ∀ D : (G.induce (U \ A)).ConnectedComponent,
      ((Subtype.val '' D.supp).ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ (h : ℝ) * B + 3 * ((Nat.card V : ℝ) / ℓ) := by
  classical
  rcases (isSeparatorTriple_iff _ _ _ _ _ _).mp htrip with
    ⟨-, hUcard, -, hK₀, hdisj, -, hbdy, hbound⟩
  let Fc : Set V → Set V := fun C ↦
    if C.ncard ≤ (relExternalNeighborSet G U C).ncard then C
    else relExternalNeighborSet G U C
  let F₀ : Set V := ⋃ C ∈ K₀, Fc C
  let S : Set V := X₀ ∪ F₀ ∪ A
  have hnocross : ∀ u ∈ Sᶜ ∩ U, ∀ v ∈ Sᶜ ∩ Uᶜ, ¬ G.Adj u v := by
    intro u hu v hv huv
    rcases hbdy u hu.2 v hv.2 huv with hvX | ⟨C, hCK₀, hvC⟩
    · exact hv.1 (Or.inl (Or.inl hvX))
    · by_cases hle : C.ncard ≤ (relExternalNeighborSet G U C).ncard
      · exact hv.1 (Or.inl (Or.inr
          (Set.mem_biUnion hCK₀ (by simp only [Fc, hle, ↓reduceIte]; exact hvC))))
      · have huN : u ∈ relExternalNeighborSet G U C := mem_relExternalNeighborSet_iff.mpr
          ⟨hu.2, fun huC ↦ (hK₀ C hCK₀).2.1 huC (Or.inl hu.2), v, hvC, huv.symm⟩
        exact hu.1 (Or.inl (Or.inr
          (Set.mem_biUnion hCK₀ (by simp only [Fc, hle, ↓reduceIte]; exact huN))))
  have hSbal : IsBalancedSeparator G S := by
    intro C
    rcases subset_of_no_crossing_edges hnocross C with hsubU | hsubUc
    · exact ncard_image_supp_le_of_subset_induce (R₂ := U \ A)
        (fun v hv ↦ ⟨hsubU hv, fun hvA ↦ image_supp_subset G Sᶜ C hv (Or.inr hvA)⟩) hAbal
    · have hadd : U.ncard + Uᶜ.ncard = Nat.card V := by
        rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
          Set.union_compl_self, Set.ncard_univ]
      have haddR : (U.ncard : ℝ) + (Uᶜ.ncard : ℝ) = (Nat.card V : ℝ) := by exact_mod_cast hadd
      have hle : ((Subtype.val '' C.supp).ncard : ℝ) ≤ (Uᶜ.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard hsubUc (Set.toFinite _))
      have hn0 : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
      linarith
  have hF₀card : (F₀.ncard : ℝ) ≤ ((h : ℝ) - 1) * B + (Nat.card V : ℝ) / ℓ := by
    let Kf : Finset (Set V) := (Set.toFinite K₀).toFinset
    have hF₀eq : F₀ = ⋃ C ∈ Kf, Fc C := by
      ext v; simp only [F₀, Kf, Set.mem_iUnion, Set.Finite.mem_toFinset]
    have hF₀le : (F₀.ncard : ℝ) ≤ ∑ C ∈ Kf, ((Fc C).ncard : ℝ) := by
      rw [hF₀eq]; exact_mod_cast ncard_biUnion_le_sum Kf Fc
    have hterm : ∀ C ∈ Kf, ((Fc C).ncard : ℝ) ≤ B + (C.ncard : ℝ) / ℓ := by
      intro C hCKf
      have hmin : ((Fc C).ncard : ℝ) =
          min (C.ncard : ℝ) ((relExternalNeighborSet G U C).ncard : ℝ) := by
        dsimp only [Fc]; split_ifs with hle
        · exact (min_eq_left (Nat.cast_le.mpr hle)).symm
        · exact (min_eq_right (Nat.cast_le.mpr (not_le.mp hle).le)).symm
      rw [hmin]
      exact hbound C ((Set.Finite.mem_toFinset _).mp hCKf)
    have hsumC : ∑ C ∈ Kf, C.ncard ≤ Nat.card V := by
      have hEq : (⋃ C ∈ Kf, C).ncard = ∑ C ∈ Kf, C.ncard := by
        simpa only [id_eq] using
          ncard_biUnion_eq_sum Kf id (by simpa only [Kf, Set.Finite.coe_toFinset] using hdisj)
      rw [← hEq]
      exact ncard_le_natCard _
    have hKfcard : (Kf.card : ℝ) ≤ (h : ℝ) - 1 := by
      rw [show Kf.card = K₀.ncard by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]]
      have hle' : (K₀.ncard : ℝ) ≤ ((h - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (ncard_le_sub_one_of_isSeparatorTriple hfree htrip)
      rwa [Nat.cast_sub hh, Nat.cast_one] at hle'
    calc (F₀.ncard : ℝ) ≤ ∑ C ∈ Kf, ((Fc C).ncard : ℝ) := hF₀le
      _ ≤ ∑ C ∈ Kf, (B + (C.ncard : ℝ) / ℓ) := Finset.sum_le_sum hterm
      _ = (Kf.card : ℝ) * B + (∑ C ∈ Kf, (C.ncard : ℝ)) / ℓ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      _ ≤ ((h : ℝ) - 1) * B + (Nat.card V : ℝ) / ℓ :=
          add_le_add (mul_le_mul_of_nonneg_right hKfcard hB)
            (div_le_div_of_nonneg_right (by exact_mod_cast hsumC) hℓ.le)
  have hScard : (S.ncard : ℝ) ≤ (h : ℝ) * B + 3 * ((Nat.card V : ℝ) / ℓ) := by
    have h1 : (S.ncard : ℝ) ≤ (X₀.ncard : ℝ) + (F₀.ncard : ℝ) + (A.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    linarith
  exact ⟨S, hSbal, hScard⟩

private lemma exists_balancedSeparator_from_triple [Finite V] {G : SimpleGraph V} {h : ℕ}
    {c ℓ : ℝ} {Vinit : Set V}
    (hc : 0 ≤ c) (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (hHit : ∀ (U : Set V), (G.induce U).Connected →
      ∀ (A : Fin h → Set V),
        (∀ i : Fin h, A i ⊆ U) →
        (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
        (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
          ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) ∨
        (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
          (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧ (T₀.ncard : ℝ) ≤ c * (h : ℝ) * ℓ)) :
    ∀ (m : ℕ) (U X : Set V) (K : Set (Set V)),
      U.ncard = m → U ⊆ Vinit → IsSeparatorTriple G ((c + 2) * (h : ℝ) * ℓ) ℓ U X K →
      (X.ncard : ℝ) ≤ ((Vinit \ U).ncard : ℝ) / ℓ →
      ∃ S : Set V, IsBalancedSeparator G S ∧
        (S.ncard : ℝ) ≤ (c + 5) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
  have hℓpos : 0 < ℓ := by linarith
  have hB₀nn : 0 ≤ c * (h : ℝ) * ℓ := by positivity
  have hBnn : 0 ≤ (c + 2) * (h : ℝ) * ℓ := by positivity
  have hBge : c * (h : ℝ) * ℓ + 2 * (h : ℝ) * ℓ ≤ (c + 2) * (h : ℝ) * ℓ := by linarith
  have hsqrt : Real.sqrt (Nat.card V : ℝ) = (h : ℝ) * ℓ := by
    rw [hn, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hdiv : (Nat.card V : ℝ) / ℓ = (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
    rw [hsqrt, hn]; field_simp [hℓpos.ne']
  have hbound_eq : (h : ℝ) * ((c + 2) * (h : ℝ) * ℓ) + 3 * ((Nat.card V : ℝ) / ℓ) =
      (c + 5) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by
    rw [hdiv, hsqrt]; ring
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U X K hUm hUV htrip hXbound
    have hUconn : (G.induce U).Connected := ((isSeparatorTriple_iff _ _ _ _ _ _).mp htrip).1
    have hX_le_n : (X.ncard : ℝ) ≤ (Nat.card V : ℝ) / ℓ :=
      hXbound.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (ncard_le_natCard (Vinit \ U))) hℓpos.le)
    have hUn : (U.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast ncard_le_natCard U
    have hn0 : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _
    rcases exists_modification_of_isSeparatorTriple hh hℓ hB₀nn hBge hn hfree htrip
        (hHit U hUconn) with
      ⟨T, hTne, hTsub, hTconn, hTcard, hThit⟩ |
      ⟨C₀, hC₀, Z, hZne, hZsub, hZhalf, hCZconn, hCZnbr⟩ |
      ⟨W, hWne, hWsub, hWhalf, hWnbr⟩
    · by_cases hheavy : ∃ C' : (G.induce (U \ T)).ConnectedComponent,
          2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)
      · obtain ⟨C', hC'⟩ := hheavy
        obtain ⟨htrip', hsubU, hlt⟩ :=
          isSeparatorTriple_step_a htrip hℓpos hTne hTsub hTconn hTcard hThit hC'
        exact ih _ (hUm ▸ hlt) _ _ _ rfl (hsubU.trans hUV) htrip'
          (X_bound_of_subset hℓpos hsubU hXbound)
      · push Not at hheavy
        have hAcard : (T.ncard : ℝ) ≤ (c + 2) * (h : ℝ) * ℓ + (Nat.card V : ℝ) / ℓ := by
          have : (0 : ℝ) ≤ (Nat.card V : ℝ) / ℓ := by positivity
          linarith
        obtain ⟨S, hSbal, hSle⟩ := exists_stopping_separator (by omega : 1 ≤ h) hℓpos hBnn
          hfree htrip hX_le_n hAcard hheavy
        exact ⟨S, hSbal, hSle.trans_eq hbound_eq⟩
    · by_cases hheavy : ∃ C' : (G.induce (U \ Z)).ConnectedComponent,
          2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)
      · obtain ⟨C', hC'⟩ := hheavy
        obtain ⟨htrip', hsubU, hlt⟩ :=
          isSeparatorTriple_step_b htrip hC₀ hZne hZsub hCZconn hCZnbr hC'
        exact ih _ (hUm ▸ hlt) _ _ _ rfl (hsubU.trans hUV) htrip'
          (X_bound_of_subset hℓpos hsubU hXbound)
      · push Not at hheavy
        have hC₀sub : C₀ ⊆ Uᶜ := fun x hx hxU ↦
          (((isSeparatorTriple_iff _ _ _ _ _ _).mp htrip).2.2.2.1 C₀ hC₀).2.1 hx (Or.inl hxU)
        have hCZcard : (C₀.ncard : ℝ) + (Z.ncard : ℝ) ≤ (Nat.card V : ℝ) := by
          have hc' : C₀.ncard + Z.ncard ≤ Nat.card V := by
            rw [← Set.ncard_union_eq
              (Set.disjoint_left.mpr fun x hxC₀ hxZ ↦ hC₀sub hxC₀ (hZsub hxZ))
              (Set.toFinite _) (Set.toFinite _)]
            exact ncard_le_natCard _
          exact_mod_cast hc'
        have hAcard : ((relExternalNeighborSet G U (C₀ ∪ Z)).ncard : ℝ) ≤
            (c + 2) * (h : ℝ) * ℓ + (Nat.card V : ℝ) / ℓ := by
          have hdiv' := div_le_div_of_nonneg_right hCZcard hℓpos.le
          linarith
        obtain ⟨S, hSbal, hSle⟩ := exists_stopping_separator (by omega : 1 ≤ h) hℓpos hBnn
          hfree htrip hX_le_n hAcard fun D ↦ by
            have hnocross : ∀ u ∈ (U \ relExternalNeighborSet G U (C₀ ∪ Z)) ∩ Z,
                ∀ v ∈ (U \ relExternalNeighborSet G U (C₀ ∪ Z)) ∩ Zᶜ, ¬ G.Adj u v :=
              fun u hu v hv huv ↦ hv.1.2 (mem_relExternalNeighborSet_iff.mpr
                ⟨hv.1.1, fun hvCZ ↦ hvCZ.elim (fun hvC ↦ hC₀sub hvC hv.1.1) hv.2,
                  u, Or.inr hu.2, huv⟩)
            rcases subset_of_no_crossing_edges hnocross D with hsubZ | hsubZc
            · have hle : ((Subtype.val '' D.supp).ncard : ℝ) ≤ (Z.ncard : ℝ) :=
                Nat.cast_le.mpr (Set.ncard_le_ncard hsubZ (Set.toFinite _))
              linarith
            · exact ncard_image_supp_le_of_subset_induce (R₂ := U \ Z)
                (fun v hv ↦ ⟨(image_supp_subset G _ D hv).1, hsubZc hv⟩) hheavy
        exact ⟨S, hSbal, hSle.trans_eq hbound_eq⟩
    · by_cases hheavy :
          ∃ C' : (G.induce (U \ (W ∪ relExternalNeighborSet G U W))).ConnectedComponent,
            2 * (Nat.card V : ℝ) / 3 < ((Subtype.val '' C'.supp).ncard : ℝ)
      · obtain ⟨C', hC'⟩ := hheavy
        obtain ⟨htrip', hsubU, hlt, hX'bound⟩ :=
          isSeparatorTriple_step_c htrip hℓpos hUV hXbound hWne hWsub hWnbr hC'
        exact ih _ (hUm ▸ hlt) _ _ _ rfl (hsubU.trans hUV) htrip' hX'bound
      · push Not at hheavy
        have hAcard : ((relExternalNeighborSet G U W).ncard : ℝ) ≤
            (c + 2) * (h : ℝ) * ℓ + (Nat.card V : ℝ) / ℓ := by
          have hdiv' : (W.ncard : ℝ) / ℓ ≤ (Nat.card V : ℝ) / ℓ :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_natCard W)) hℓpos.le
          linarith
        obtain ⟨S, hSbal, hSle⟩ := exists_stopping_separator (by omega : 1 ≤ h) hℓpos hBnn
          hfree htrip hX_le_n hAcard fun D ↦ by
            have hnocross : ∀ u ∈ (U \ relExternalNeighborSet G U W) ∩ W,
                ∀ v ∈ (U \ relExternalNeighborSet G U W) ∩ Wᶜ, ¬ G.Adj u v :=
              fun u hu v hv huv ↦
                hv.1.2 (mem_relExternalNeighborSet_iff.mpr ⟨hv.1.1, hv.2, u, hu.2, huv⟩)
            rcases subset_of_no_crossing_edges hnocross D with hsubW | hsubWc
            · have hle : ((Subtype.val '' D.supp).ncard : ℝ) ≤ (W.ncard : ℝ) :=
                Nat.cast_le.mpr (Set.ncard_le_ncard hsubW (Set.toFinite _))
              linarith
            · exact ncard_image_supp_le_of_subset_induce
                (R₂ := U \ (W ∪ relExternalNeighborSet G U W))
                (fun v hv ↦ ⟨(image_supp_subset G _ D hv).1,
                  fun hvWN ↦ hvWN.elim (hsubWc hv) (image_supp_subset G _ D hv).2⟩) hheavy
        exact ⟨S, hSbal, hSle.trans_eq hbound_eq⟩

/-- **Conditional Alon–Seymour–Thomas Balanced Separator Theorem**: if `c ≥ 0`, `h ≥ 3`, `G` is a
finite $K_h$-minor-free simple graph, and the connected hitting-set dichotomy holds at
`ℓ = √|V| / h` with hitting-set bound `c * h * ℓ` whenever `h ^ 2 < |V|`, then `G` admits a
balanced separator `S` of cardinality at most `min |V| ((c + 5) * h * √|V|)`. -/
theorem exists_isBalancedSeparator_of_hitting [Finite V] {G : SimpleGraph V} {h : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hh : 3 ≤ h) (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (hHit : h ^ 2 < Nat.card V →
      ∀ (U : Set V), (G.induce U).Connected →
        ∀ (A : Fin h → Set V),
          (∀ i : Fin h, A i ⊆ U) →
          (∀ i : Fin h, (U.ncard : ℝ) / (h : ℝ) ≤ ((A i).ncard : ℝ)) →
          (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
            ((relExternalNeighborSet G U W).ncard : ℝ) ≤
              (W.ncard : ℝ) / (Real.sqrt (Nat.card V : ℝ) / (h : ℝ))) ∨
          (∃ T₀ : Set V, T₀.Nonempty ∧ T₀ ⊆ U ∧ (G.induce T₀).Connected ∧
            (∀ i : Fin h, (T₀ ∩ A i).Nonempty) ∧
            (T₀.ncard : ℝ) ≤ c * (h : ℝ) * (Real.sqrt (Nat.card V : ℝ) / (h : ℝ)))) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) ((c + 5) * (h : ℝ) * Real.sqrt (Nat.card V : ℝ)) := by
  by_cases hsmall : Nat.card V ≤ h ^ 2
  · refine ⟨Set.univ, isBalancedSeparator_univ G, ?_⟩
    rw [Set.ncard_univ]
    refine le_min le_rfl ?_
    have hsqrt_le : Real.sqrt (Nat.card V : ℝ) ≤ (h : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg h)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall)
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Nat.card V))
    have hsqrt_nn : 0 ≤ Real.sqrt (Nat.card V : ℝ) := Real.sqrt_nonneg _
    have hcnn : 0 ≤ c * (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by positivity
    nlinarith
  · push Not at hsmall
    by_cases hemp : IsBalancedSeparator G ∅
    · refine ⟨∅, hemp, ?_⟩
      rw [Set.ncard_empty, Nat.cast_zero]
      exact le_min (Nat.cast_nonneg _) (by positivity)
    · obtain ⟨C, hC, -⟩ := existsUnique_heavy_component G hemp
      let ℓ : ℝ := Real.sqrt (Nat.card V : ℝ) / (h : ℝ)
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hℓge1 : 1 ≤ ℓ := by
        dsimp only [ℓ]
        rw [one_le_div hhpos, ← Real.sqrt_sq (Nat.cast_nonneg h)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
      have hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2 := by
        dsimp only [ℓ]
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hhpos.ne'), Real.sq_sqrt (Nat.cast_nonneg _)]
      obtain ⟨S, hSbal, hSbd⟩ := exists_balancedSeparator_from_triple hc hh hℓge1 hn hfree
        (hHit hsmall) C.supp.ncard C.supp ∅ ∅ rfl Set.Subset.rfl (isSeparatorTriple_init hC)
        (by simp)
      exact ⟨S, hSbal, le_min (Nat.cast_le.mpr (ncard_le_natCard S)) hSbd⟩

end StoppingSeparator

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Witnesses

private theorem not_isBalancedSeparator_empty_top_finFour :
    ¬ IsBalancedSeparator (⊤ : SimpleGraph (Fin 4)) ∅ := by
  intro hbal
  let C : ((⊤ : SimpleGraph (Fin 4)).induce (∅ : Set (Fin 4))ᶜ).ConnectedComponent :=
    ((⊤ : SimpleGraph (Fin 4)).induce (∅ : Set (Fin 4))ᶜ).connectedComponentMk
      ⟨0, Set.notMem_empty 0⟩
  have hle := hbal C
  have hEq : Subtype.val '' C.supp = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨⟨x, Set.notMem_empty x⟩, ?_, rfl⟩
    rw [C.mem_supp_iff]
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · exact ConnectedComponent.eq.mpr
        ⟨(show ((⊤ : SimpleGraph (Fin 4)).induce (∅ : Set (Fin 4))ᶜ).Adj
          ⟨x, Set.notMem_empty x⟩ ⟨0, Set.notMem_empty 0⟩ from hx0).toWalk⟩
  rw [hEq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  norm_num at hle

private theorem isBalancedSeparator_top_finFour_pair :
    IsBalancedSeparator (⊤ : SimpleGraph (Fin 4)) ({0, 1} : Set (Fin 4)) := by
  intro C
  have hsub : Subtype.val '' C.supp ⊆ ({2, 3} : Set (Fin 4)) := by
    rintro x ⟨⟨y, hy⟩, -, rfl⟩
    fin_cases y <;> simp [Set.mem_compl_iff] at hy ⊢
  have hcard : (Subtype.val '' C.supp).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_pair (by decide))
  have hcardR : ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  linarith

private theorem isSeparatorTriple_top_finFour :
    IsSeparatorTriple (⊤ : SimpleGraph (Fin 4)) 1 1 Set.univ ∅ ∅ := by
  have hconn : ((⊤ : SimpleGraph (Fin 4)).induce Set.univ).Connected := by
    have : Nonempty (Set.univ : Set (Fin 4)) := ⟨⟨0, Set.mem_univ 0⟩⟩
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact .refl _
    · exact (show ((⊤ : SimpleGraph (Fin 4)).induce Set.univ).Adj
        ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable
  refine (isSeparatorTriple_iff _ _ _ _ _ _).mpr ⟨hconn, ?_, Set.empty_subset _,
    by simp, by simp, by simp, fun _ _ v hv _ ↦ absurd (Set.mem_univ v) hv, by simp⟩
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num

private theorem not_isSeparatorTriple_empty_top_finFour :
    ¬ IsSeparatorTriple (⊤ : SimpleGraph (Fin 4)) 1 1 ∅ ∅ ∅ := by
  intro htrip
  have hgt := ((isSeparatorTriple_iff _ _ _ _ _ _).mp htrip).2.1
  rw [Set.ncard_empty, Nat.card_eq_fintype_card, Fintype.card_fin] at hgt
  norm_num at hgt

end Witnesses

end PaperLib.SimpleGraph
