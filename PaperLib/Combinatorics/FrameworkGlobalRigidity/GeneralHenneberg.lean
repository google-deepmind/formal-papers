module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity

/-!
# General-Dimension Henneberg Extensions, Rigidity Rank, and Midpoint Stress Propagation

General-$d$ Henneberg $0$- and $1$-extensions of simple graphs, exact edge-count formulas and
isomorphism step predicates, Asimow--Roth kernel isomorphisms and generic rigidity rank /
independence propagation in arbitrary dimension $d \ge 0$, and the midpoint equilibrium stress
extension with its quadratic-form preservation identity and exact Schur-complement rank jump.

## Main declarations

* `SimpleGraph`: `zeroExtension`, `oneExtension`, `card_edgeSet_zeroExtension`,
  `card_edgeSet_oneExtension`, `IsZeroExtensionStep`, `IsOneExtensionStep`, `IsHennebergStep`,
  `IsHennebergStep.card_eq_add_one`, `IsHennebergStep.card_edgeSet_eq_add`,
  `rigidityRank_zeroExtension`, `isRigidityIndep_zeroExtension_iff`,
  `IsRigidityIndep.zeroExtension`, `rigidityRank_add_le_rigidityRank_oneExtension`,
  `IsRigidityIndep.oneExtension`, `rigidityRank_oneExtension_of_eq_max`,
  `IsHennebergStep.rigidityRank_add_le`, `IsHennebergStep.isRigidityIndep`,
  `IsHennebergStep.rigidityRank_eq_max`, `exists_isZeroExtensionStep_and_not_fin_three`,
  `exists_isOneExtensionStep_and_not_fin_four`, `exists_isHennebergStep_and_not_fin_four`.
* `EuclideanGeometry`: `midpointConfig`, `existsUnique_inner_eq_of_linearIndependent`,
  `solveInnerEq`, `kerZeroExtensionLinearEquiv`,
  `finrank_range_asimowRothRigidityMap_zeroExtension`,
  `isInfinitesimallyRigid_zeroExtension_iff`,
  `linearIndependent_midpointConfig_of_affineIndependent`, `kerOneExtensionLinearEquiv`,
  `finrank_range_asimowRothRigidityMap_oneExtension`,
  `isInfinitesimallyRigid_oneExtension_midpointConfig_iff`, `oneExtensionStress`,
  `IsFrameworkStress.oneExtensionStress`, `IsEquilibriumStress.oneExtensionStress`,
  `dotProduct_stressMatrix_oneExtensionStress_mulVec`, `rank_stressMatrix_oneExtensionStress`,
  `exists_oneExtensionStress_unitSquare_witness`.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

/-! ### General-dimension Henneberg graph operations and step predicates -/

namespace SimpleGraph
section GeneralHennebergDefs
variable {V : Type*}

/-- General-$d$ Henneberg $0$-extension of `G` with neighbor set `N ⊆ V`: on `Option V`, `none`
is adjacent to `some v` iff `v ∈ N`, and `some u`, `some v` remain adjacent iff `G.Adj u v`. -/
def zeroExtension (G : SimpleGraph V) (N : Set V) : SimpleGraph (Option V) where
  Adj | some u, some v => G.Adj u v | none, some v => v ∈ N
      | some u, none => u ∈ N | none, none => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

theorem zeroExtension_def (G : SimpleGraph V) (N : Set V) (x y : Option V) :
    (G.zeroExtension N).Adj x y = match x, y with
      | some u, some v => G.Adj u v | none, some v => v ∈ N
      | some u, none => u ∈ N | none, none => False := rfl

@[grind =] theorem zeroExtension_adj (G : SimpleGraph V) (N : Set V) (x y : Option V) :
    (G.zeroExtension N).Adj x y ↔ match x, y with
      | some u, some v => G.Adj u v | none, some v => v ∈ N
      | some u, none => u ∈ N | none, none => False := Iff.rfl

@[simp, grind =] theorem zeroExtension_adj_some_some (G : SimpleGraph V) (N : Set V) (u v : V) :
    (G.zeroExtension N).Adj (some u) (some v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =] theorem zeroExtension_adj_none_some (G : SimpleGraph V) (N : Set V) (v : V) :
    (G.zeroExtension N).Adj none (some v) ↔ v ∈ N := Iff.rfl

@[simp, grind =] theorem zeroExtension_adj_some_none (G : SimpleGraph V) (N : Set V) (u : V) :
    (G.zeroExtension N).Adj (some u) none ↔ u ∈ N := Iff.rfl

@[grind =] theorem zeroExtension_adj_none_none (G : SimpleGraph V) (N : Set V) :
    (G.zeroExtension N).Adj none none ↔ False := Iff.rfl

/-- General-$d$ Henneberg $1$-extension of `G` splitting `s(u, v)` with extra neighbor set
`N ⊆ V`: deletes `s(some u, some v)` on `some '' univ` and joins `none` to `some w` iff
`w = u ∨ w = v ∨ w ∈ N`. -/
def oneExtension (G : SimpleGraph V) (u v : V) (N : Set V) : SimpleGraph (Option V) where
  Adj | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(u, v)
      | none, some w => w = u ∨ w = v ∨ w ∈ N
      | some w, none => w = u ∨ w = v ∨ w ∈ N | none, none => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;>
      first | exact h | exact ⟨h.1.symm, fun e ↦ h.2 (Sym2.eq_swap.trans e)⟩⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

theorem oneExtension_def (G : SimpleGraph V) (u v : V) (N : Set V) (x y : Option V) :
    (G.oneExtension u v N).Adj x y = match x, y with
      | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(u, v)
      | none, some w => w = u ∨ w = v ∨ w ∈ N
      | some w, none => w = u ∨ w = v ∨ w ∈ N | none, none => False := rfl

@[grind =] theorem oneExtension_adj (G : SimpleGraph V) (u v : V) (N : Set V) (x y : Option V) :
    (G.oneExtension u v N).Adj x y ↔ match x, y with
      | some a, some b => G.Adj a b ∧ s(a, b) ≠ s(u, v)
      | none, some w => w = u ∨ w = v ∨ w ∈ N
      | some w, none => w = u ∨ w = v ∨ w ∈ N | none, none => False := Iff.rfl

@[simp, grind =] theorem oneExtension_adj_some_some (G : SimpleGraph V) (u v a b : V) (N : Set V) :
    (G.oneExtension u v N).Adj (some a) (some b) ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := Iff.rfl

@[simp, grind =] theorem oneExtension_adj_none_some (G : SimpleGraph V) (u v w : V) (N : Set V) :
    (G.oneExtension u v N).Adj none (some w) ↔ w = u ∨ w = v ∨ w ∈ N := Iff.rfl

@[simp, grind =] theorem oneExtension_adj_some_none (G : SimpleGraph V) (u v w : V) (N : Set V) :
    (G.oneExtension u v N).Adj (some w) none ↔ w = u ∨ w = v ∨ w ∈ N := Iff.rfl

@[grind =] theorem oneExtension_adj_none_none (G : SimpleGraph V) (u v : V) (N : Set V) :
    (G.oneExtension u v N).Adj none none ↔ False := Iff.rfl
end GeneralHennebergDefs

section EdgeCounts
private lemma natCard_edgeSet_option_eq {V : Type*} [Finite V]
    (H : SimpleGraph (Option V)) (G₀ : SimpleGraph V)
    (hadj : ∀ a b : V, H.Adj (some a) (some b) ↔ G₀.Adj a b) :
    Nat.card H.edgeSet = Nat.card G₀.edgeSet + Nat.card {w : V // H.Adj none (some w)} := by
  let f : G₀.edgeSet ⊕ {w : V // H.Adj none (some w)} → H.edgeSet
    | Sum.inl ⟨e, he⟩ => ⟨Sym2.map Option.some e, by
        induction e using Sym2.inductionOn with | _ a b => exact (hadj a b).mpr he⟩
    | Sum.inr ⟨w, hw⟩ => ⟨s(none, some w), hw⟩
  have hbij : Function.Bijective f := ⟨by
    rintro (⟨e₁, _⟩ | ⟨w₁, _⟩) (⟨e₂, _⟩ | ⟨w₂, _⟩) h
    · have hv := congrArg Subtype.val h
      induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
      induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
      exact congrArg Sum.inl (Subtype.ext (by simpa [f, Sym2.eq_iff] using hv))
    · have hv := congrArg Subtype.val h
      induction e₁ using Sym2.inductionOn with | _ _ _ => simp [f] at hv
    · have hv := congrArg Subtype.val h
      induction e₂ using Sym2.inductionOn with | _ _ _ => simp [f] at hv
    · exact congrArg Sum.inr (Subtype.ext (by simpa [f] using congrArg Subtype.val h)), by
    rintro ⟨e, he⟩; induction e using Sym2.inductionOn with | _ x y =>
    rcases x with _ | a <;> rcases y with _ | b
    · exact (H.loopless.irrefl none he).elim
    · exact ⟨Sum.inr ⟨b, he⟩, rfl⟩
    · exact ⟨Sum.inr ⟨a, he.symm⟩, Subtype.ext Sym2.eq_swap⟩
    · exact ⟨Sum.inl ⟨s(a, b), (hadj a b).mp he⟩, rfl⟩⟩
  rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective f hbij)]

/-- Exact edge count of a $0$-extension on a finite vertex type: $|E(G^{+0}_N)| = |E(G)| + |N|$. -/
theorem card_edgeSet_zeroExtension {V : Type*} [Finite V] (G : SimpleGraph V) (N : Set V) :
    Nat.card (G.zeroExtension N).edgeSet = Nat.card G.edgeSet + N.ncard := by
  rw [natCard_edgeSet_option_eq (G.zeroExtension N) G (fun _ _ ↦ Iff.rfl), Set.ncard_def]; rfl

/-- Exact edge count of a $1$-extension splitting `G.Adj u v` with `u, v ∉ N` on a finite vertex
type: $|E(G^{+1}_{u, v; N})| = |E(G)| + |N| + 1$. -/
theorem card_edgeSet_oneExtension {V : Type*} [Finite V] (G : SimpleGraph V) {u v : V}
    {N : Set V} (huv : G.Adj u v) (huN : u ∉ N) (hvN : v ∉ N) :
    Nat.card (G.oneExtension u v N).edgeSet = Nat.card G.edgeSet + N.ncard + 1 := by
  classical
  let G₀ := G.deleteEdges ({s(u, v)} : Set (Sym2 V))
  rw [natCard_edgeSet_option_eq (G.oneExtension u v N) G₀ (fun a b ↦ by
    rw [oneExtension_adj_some_some, deleteEdges_adj, Set.mem_singleton_iff])]
  have hdel : Nat.card G₀.edgeSet + 1 = Nat.card G.edgeSet := by
    let _ : Fintype V := Fintype.ofFinite V
    have heq : G₀.edgeFinset = G.edgeFinset.erase s(u, v) := by
      ext e; simp [G₀, edgeSet_deleteEdges, Finset.mem_erase, and_comm]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet, card_edgeSet, heq]
    exact Finset.card_erase_add_one (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr huv))
  have hnbr : Nat.card {w : V // (G.oneExtension u v N).Adj none (some w)} = N.ncard + 2 := by
    change Nat.card {w : V | (G.oneExtension u v N).Adj none (some w)} = N.ncard + 2
    rw [show {w : V | (G.oneExtension u v N).Adj none (some w)} = insert u (insert v N) by
        ext w; simp, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem (by simp [huv.ne, huN]) (Set.toFinite _),
      Set.ncard_insert_of_notMem hvN (Set.toFinite N)]
  omega
end EdgeCounts

section StepPredicates
variable {V W : Type*}

/-- `H` is a $d$-dimensional Henneberg $0$-extension step of `G` if `G.zeroExtension N ≃g H`
for some $d$-element `N : Finset V`. -/
def IsZeroExtensionStep (d : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ N : Finset V, N.card = d ∧ Nonempty (G.zeroExtension (N : Set V) ≃g H)

theorem isZeroExtensionStep_def (d : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsZeroExtensionStep d H =
      (∃ N : Finset V, N.card = d ∧ Nonempty (G.zeroExtension (N : Set V) ≃g H)) := rfl

@[grind =] theorem isZeroExtensionStep_iff {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsZeroExtensionStep d H ↔
      ∃ N : Finset V, N.card = d ∧ Nonempty (G.zeroExtension (N : Set V) ≃g H) := Iff.rfl

/-- Every canonical `zeroExtension` on a $d$-element neighbor set is a $0$-extension step. -/
theorem isZeroExtensionStep_zeroExtension {d : ℕ} (G : SimpleGraph V) {N : Finset V}
    (hN : N.card = d) : G.IsZeroExtensionStep d (G.zeroExtension (N : Set V)) :=
  ⟨N, hN, ⟨Iso.refl⟩⟩

/-- `H` is a $d$-dimensional Henneberg $1$-extension step of `G` if `G.oneExtension u v N ≃g H`
for some `G.Adj u v` and `N : Finset V` with `u, v ∉ N` and `N.card + 1 = d`. -/
def IsOneExtensionStep (d : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (u v : V) (N : Finset V), G.Adj u v ∧ u ∉ N ∧ v ∉ N ∧ N.card + 1 = d ∧
    Nonempty (G.oneExtension u v (N : Set V) ≃g H)

theorem isOneExtensionStep_def (d : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsOneExtensionStep d H =
      (∃ (u v : V) (N : Finset V), G.Adj u v ∧ u ∉ N ∧ v ∉ N ∧ N.card + 1 = d ∧
        Nonempty (G.oneExtension u v (N : Set V) ≃g H)) := rfl

@[grind =] theorem isOneExtensionStep_iff {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsOneExtensionStep d H ↔
      ∃ (u v : V) (N : Finset V), G.Adj u v ∧ u ∉ N ∧ v ∉ N ∧ N.card + 1 = d ∧
        Nonempty (G.oneExtension u v (N : Set V) ≃g H) := Iff.rfl

/-- Every canonical `oneExtension` splitting `G.Adj u v` with `u, v ∉ N` and `N.card + 1 = d`
is a $1$-extension step. -/
theorem isOneExtensionStep_oneExtension {d : ℕ} (G : SimpleGraph V) {u v : V} {N : Finset V}
    (huv : G.Adj u v) (huN : u ∉ N) (hvN : v ∉ N) (hN : N.card + 1 = d) :
    G.IsOneExtensionStep d (G.oneExtension u v (N : Set V)) :=
  ⟨u, v, N, huv, huN, hvN, hN, ⟨Iso.refl⟩⟩

/-- `H` is a $d$-dimensional Henneberg step of `G` if it is a $0$- or $1$-extension step. -/
def IsHennebergStep (d : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.IsZeroExtensionStep d H ∨ G.IsOneExtensionStep d H

theorem isHennebergStep_def (d : ℕ) (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsHennebergStep d H = (G.IsZeroExtensionStep d H ∨ G.IsOneExtensionStep d H) := rfl

@[simp, grind =] theorem isHennebergStep_iff {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsHennebergStep d H ↔ G.IsZeroExtensionStep d H ∨ G.IsOneExtensionStep d H := Iff.rfl

/-- Every $0$-extension step is a Henneberg step. -/
theorem IsZeroExtensionStep.isHennebergStep {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsZeroExtensionStep d H) : G.IsHennebergStep d H := Or.inl h

/-- Every $1$-extension step is a Henneberg step. -/
theorem IsOneExtensionStep.isHennebergStep {d : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsOneExtensionStep d H) : G.IsHennebergStep d H := Or.inr h

private lemma mem_map_iso_iff {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (eG : G ≃g G') (N : Finset V) (x : V') :
    eG.symm x ∈ N ↔ x ∈ N.map eG.toEquiv.toEmbedding :=
  ⟨fun hx ↦ Finset.mem_map.mpr ⟨eG.symm x, hx, eG.apply_symm_apply x⟩, fun hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; simpa using hy⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsZeroExtensionStep`. -/
theorem IsZeroExtensionStep.congr {V' W' : Type*} {d : ℕ} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (h : G.IsZeroExtensionStep d H) (eG : G ≃g G') (eH : H ≃g H') :
    G'.IsZeroExtensionStep d H' := by
  obtain ⟨N, hN, ⟨σ⟩⟩ := h
  let N' : Finset V' := N.map eG.toEquiv.toEmbedding
  have hmem : ∀ x : V', eG.symm x ∈ N ↔ x ∈ N' := mem_map_iso_iff eG N
  exact ⟨N', (Finset.card_map _).trans hN, ⟨(⟨Equiv.optionCongr eG.symm.toEquiv,
    fun {x y} ↦ by cases x <;> cases y <;> simp [eG.symm.map_rel_iff, hmem]⟩ :
      G'.zeroExtension (N' : Set V') ≃g G.zeroExtension (N : Set V)).trans (σ.trans eH)⟩⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsOneExtensionStep`. -/
theorem IsOneExtensionStep.congr {V' W' : Type*} {d : ℕ} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (h : G.IsOneExtensionStep d H) (eG : G ≃g G') (eH : H ≃g H') :
    G'.IsOneExtensionStep d H' := by
  obtain ⟨u, v, N, huv, huN, hvN, hN, ⟨σ⟩⟩ := h
  let N' : Finset V' := N.map eG.toEquiv.toEmbedding
  have hmem : ∀ x : V', eG.symm x ∈ N ↔ x ∈ N' := mem_map_iso_iff eG N
  exact ⟨eG u, eG v, N', eG.map_rel_iff.mpr huv,
    fun hm ↦ huN (by simpa using (hmem (eG u)).mpr hm),
    fun hm ↦ hvN (by simpa using (hmem (eG v)).mpr hm),
    by rw [Finset.card_map, hN], ⟨(⟨Equiv.optionCongr eG.symm.toEquiv,
      fun {x y} ↦ by cases x <;> cases y <;>
        simp [eG.symm.map_rel_iff, eG.symm_apply_eq, hmem]⟩ :
        G'.oneExtension (eG u) (eG v) (N' : Set V') ≃g
          G.oneExtension u v (N : Set V)).trans (σ.trans eH)⟩⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsHennebergStep`. -/
theorem IsHennebergStep.congr {V' W' : Type*} {d : ℕ} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (h : G.IsHennebergStep d H) (eG : G ≃g G') (eH : H ≃g H') :
    G'.IsHennebergStep d H' :=
  h.elim (fun h0 ↦ (h0.congr eG eH).isHennebergStep)
    (fun h1 ↦ (h1.congr eG eH).isHennebergStep)

/-- A $0$-extension step increases the vertex count by $1$. -/
theorem IsZeroExtensionStep.card_eq_add_one [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsZeroExtensionStep d H) :
    Fintype.card W = Fintype.card V + 1 := by
  obtain ⟨_, _, ⟨σ⟩⟩ := h; rw [← Fintype.card_congr σ.toEquiv, Fintype.card_option]

/-- A $1$-extension step increases the vertex count by $1$. -/
theorem IsOneExtensionStep.card_eq_add_one [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsOneExtensionStep d H) :
    Fintype.card W = Fintype.card V + 1 := by
  obtain ⟨_, _, _, _, _, _, _, ⟨σ⟩⟩ := h; rw [← Fintype.card_congr σ.toEquiv, Fintype.card_option]

/-- Every Henneberg step increases the vertex count by $1$. -/
theorem IsHennebergStep.card_eq_add_one [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsHennebergStep d H) :
    Fintype.card W = Fintype.card V + 1 :=
  h.elim IsZeroExtensionStep.card_eq_add_one IsOneExtensionStep.card_eq_add_one

/-- A $d$-dimensional $0$-extension step increases the edge count by $d$. -/
theorem IsZeroExtensionStep.card_edgeSet_eq_add [Finite V] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsZeroExtensionStep d H) :
    Nat.card H.edgeSet = Nat.card G.edgeSet + d := by
  obtain ⟨N, hN, ⟨σ⟩⟩ := h
  rw [← Nat.card_congr σ.mapEdgeSet, card_edgeSet_zeroExtension, Set.ncard_coe_finset, hN]

/-- A $d$-dimensional $1$-extension step increases the edge count by $d$. -/
theorem IsOneExtensionStep.card_edgeSet_eq_add [Finite V] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsOneExtensionStep d H) :
    Nat.card H.edgeSet = Nat.card G.edgeSet + d := by
  obtain ⟨u, v, N, huv, huN, hvN, hN, ⟨σ⟩⟩ := h
  rw [← Nat.card_congr σ.mapEdgeSet, card_edgeSet_oneExtension G huv huN hvN,
    Set.ncard_coe_finset, add_assoc, hN]

/-- Every $d$-dimensional Henneberg step increases the edge count by $d$. -/
theorem IsHennebergStep.card_edgeSet_eq_add [Finite V] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsHennebergStep d H) :
    Nat.card H.edgeSet = Nat.card G.edgeSet + d :=
  h.elim IsZeroExtensionStep.card_edgeSet_eq_add IsOneExtensionStep.card_edgeSet_eq_add
end StepPredicates
end SimpleGraph

/-! ### General-dimension rigidity rank preservation under $0$- and $1$-extensions -/

namespace EuclideanGeometry
section MidpointConfig
variable {V E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Midpoint extension of `p : V → E` to `Option V`, placing `none` at $\frac{1}{2}(p(u) + p(v))$
and retaining `p` on `some`. -/
noncomputable def midpointConfig (u v : V) (p : V → E) : Option V → E :=
  Option.elim' ((1 / 2 : ℝ) • (p u + p v)) p

theorem midpointConfig_def (u v : V) (p : V → E) :
    midpointConfig u v p = Option.elim' ((1 / 2 : ℝ) • (p u + p v)) p := rfl

@[simp, grind =] theorem midpointConfig_none (u v : V) (p : V → E) :
    midpointConfig u v p none = (1 / 2 : ℝ) • (p u + p v) := rfl

@[simp, grind =] theorem midpointConfig_some (u v : V) (p : V → E) (w : V) :
    midpointConfig u v p (some w) = p w := rfl
end MidpointConfig

section GeneralDimDualSolver
/-- Any $d$-element linearly independent family in $\mathbb{R}^d$ uniquely determines a vector
from its inner products with the family. -/
theorem existsUnique_inner_eq_of_linearIndependent {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : Fintype.card ι = d) {v : ι → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ v)
    (r : ι → ℝ) : ∃! w : EuclideanSpace ℝ (Fin d), ∀ i : ι, ⟪v i, w⟫_ℝ = r i := by
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hli, hcard, finrank_euclideanSpace_fin])
  let Φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun w i ↦ ⟪v i, w⟫_ℝ
      map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ real_inner_smul_right _ _ _ }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun w hw ↦
    have hmem : ∀ z ∈ Submodule.span ℝ (Set.range v), ⟪z, w⟫_ℝ = 0 := fun z hz ↦
      Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ congr_fun hw i) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hz
    inner_self_eq_zero.mp (hmem w (hspan ▸ Submodule.mem_top))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ (ι → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card, hcard]
  obtain ⟨w, hw, hw_uniq⟩ := Function.Bijective.existsUnique
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩ r
  exact ⟨w, fun i ↦ congr_fun hw i, fun w' hw' ↦ hw_uniq w' (funext hw')⟩

/-- Unique vector `w ∈ ℝ^d` solving `⟪v i, w⟫ = r i` for a $d$-element linearly independent
family `v : ι → ℝ^d`. -/
noncomputable def solveInnerEq {ι : Type*} [Fintype ι] {d : ℕ} (hcard : Fintype.card ι = d)
    {v : ι → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ v) (r : ι → ℝ) :
    EuclideanSpace ℝ (Fin d) := (existsUnique_inner_eq_of_linearIndependent hcard hli r).choose

@[simp] theorem solveInnerEq_spec {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : Fintype.card ι = d) {v : ι → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ v)
    (r : ι → ℝ) (i : ι) : ⟪v i, solveInnerEq hcard hli r⟫_ℝ = r i :=
  (existsUnique_inner_eq_of_linearIndependent hcard hli r).choose_spec.1 i

/-- Uniqueness characterization of `EuclideanGeometry.solveInnerEq`. -/
theorem eq_solveInnerEq {ι : Type*} [Fintype ι] {d : ℕ} (hcard : Fintype.card ι = d)
    {v : ι → EuclideanSpace ℝ (Fin d)} (hli : LinearIndependent ℝ v) {r : ι → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : ∀ i : ι, ⟪v i, w⟫_ℝ = r i) :
    w = solveInnerEq hcard hli r :=
  (existsUnique_inner_eq_of_linearIndependent hcard hli r).choose_spec.2 w hw

private lemma finrank_range_of_kerEquiv {V : Type*} [Finite V] {d : ℕ} {G : SimpleGraph V}
    {H : SimpleGraph (Option V)} {p : V → EuclideanSpace ℝ (Fin d)}
    {q : Option V → EuclideanSpace ℝ (Fin d)}
    (e : LinearMap.ker (asimowRothRigidityMap H q) ≃ₗ[ℝ]
      LinearMap.ker (asimowRothRigidityMap G p)) :
    Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap H q)) =
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) + d := by
  let _ : Fintype V := Fintype.ofFinite V
  have hker := e.finrank_eq
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap G p)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (asimowRothRigidityMap H q)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_euclideanSpace_fin] at hrn1 hrn2
  rw [Fintype.card_option, add_mul, one_mul] at hrn2; omega

private lemma isInfinitesimallyRigid_iff_of_kerEquiv {V E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : SimpleGraph V} {H : SimpleGraph (Option V)} {p : V → E}
    {q : Option V → E} (hq : ∀ w : V, q (some w) = p w)
    (e : LinearMap.ker (asimowRothRigidityMap H q) ≃ₗ[ℝ]
      LinearMap.ker (asimowRothRigidityMap G p))
    (he : ∀ ξ w, (e ξ : V → E) w = ξ.val (some w)) :
    IsInfinitesimallyRigid H q ↔ IsInfinitesimallyRigid G p := by
  rw [isInfinitesimallyRigid_iff, isInfinitesimallyRigid_iff]; constructor <;> intro hrig
  · refine le_antisymm (fun η hη ↦ ?_) (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
    let ξ := e.symm ⟨η, hη⟩
    obtain ⟨m, hm, hm_eq⟩ := mem_trivialFlexSubmodule_iff.mp (by rw [← hrig]; exact ξ.property)
    refine mem_trivialFlexSubmodule_iff.mpr ⟨m, hm, funext fun w ↦ ?_⟩
    have h2 : ξ.val (some w) = η w := by
      rw [← he ξ w]; exact congr_fun (congrArg Subtype.val (e.apply_symm_apply ⟨η, hη⟩)) w
    simpa [hq w, h2] using congr_fun hm_eq (some w)
  · refine le_antisymm (fun ξ hξ ↦ ?_) (trivialFlexSubmodule_le_ker_asimowRothRigidityMap H q)
    let η := e ⟨ξ, hξ⟩
    obtain ⟨m, hm, hm_eq⟩ := mem_trivialFlexSubmodule_iff.mp (by rw [← hrig]; exact η.property)
    have heq : e ⟨m ∘ q, trivialFlexSubmodule_le_ker_asimowRothRigidityMap H q ⟨m, hm, rfl⟩⟩ =
        η := Subtype.ext <| funext fun w ↦ by
      rw [he]; change m (q (some w)) = η.val w; rw [hq w]; exact congr_fun hm_eq w
    exact mem_trivialFlexSubmodule_iff.mpr ⟨m, hm, congrArg Subtype.val (e.injective heq)⟩
end GeneralDimDualSolver

section GeneralZeroExtensionRigidity
variable {V : Type*} {d : ℕ} (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
  {N : Finset V} {x₀ : EuclideanSpace ℝ (Fin d)}

/-- Restricting velocities from `Option V` to `V` gives an $\mathbb{R}$-linear isomorphism
$\ker(R_{G^{+0}_N, \mathrm{Option.elim'}\,x_0\,p}) \simeq_{\mathbb{R}} \ker(R_{G, p})$ when
$|N| = d$ and $(x_0 - p(w))_{w \in N}$ is linearly independent in $\mathbb{R}^d$. -/
noncomputable def kerZeroExtensionLinearEquiv (hN : N.card = d)
    (hli : LinearIndependent ℝ (fun w : N ↦ x₀ - p w.val)) :
    LinearMap.ker (asimowRothRigidityMap (G.zeroExtension (N : Set V)) (Option.elim' x₀ p)) ≃ₗ[ℝ]
      LinearMap.ker (asimowRothRigidityMap G p) where
  toFun ξ := ⟨fun w ↦ ξ.val (some w), by
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
    exact fun a b hab ↦ (mem_infinitesimalFlexSubmodule_iff (G := G.zeroExtension (N : Set V))
      (p := Option.elim' x₀ p)).mp ξ.property (some a) (some b) hab⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun η :=
    let hcard : Fintype.card N = d := (Fintype.card_coe N).trans hN
    let v₀ := solveInnerEq hcard hli (fun w : N ↦ ⟪x₀ - p w.val, η.val w.val⟫_ℝ)
    ⟨Option.elim' v₀ η.val, by
      rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
      intro x y hxy; rcases x with _ | a <;> rcases y with _ | b
      · exact hxy.elim
      · simpa [v₀, inner_sub_right, sub_eq_zero] using
          solveInnerEq_spec hcard hli (fun w : N ↦ ⟪x₀ - p w.val, η.val w.val⟫_ℝ) ⟨b, hxy⟩
      · rw [Option.elim'_some, Option.elim'_none, Option.elim'_some, Option.elim'_none,
          inner_sub_neg_swap, inner_sub_right, sub_eq_zero]
        exact solveInnerEq_spec hcard hli (fun w : N ↦ ⟪x₀ - p w.val, η.val w.val⟫_ℝ) ⟨a, hxy⟩
      · exact (mem_infinitesimalFlexSubmodule_iff (G := G) (p := p)).mp η.property a b hxy⟩
  left_inv ξ := Subtype.ext <| funext fun
    | none => (eq_solveInnerEq ((Fintype.card_coe N).trans hN) hli fun w ↦ by
        simpa [inner_sub_right, sub_eq_zero] using (mem_infinitesimalFlexSubmodule_iff
          (G := G.zeroExtension (N : Set V)) (p :=
              Option.elim' x₀ p)).mp ξ.property none (some w.val)
          w.property).symm
    | some _ => rfl
  right_inv _ := Subtype.ext rfl

theorem kerZeroExtensionLinearEquiv_def (hN : N.card = d)
    (hli : LinearIndependent ℝ (fun w : N ↦ x₀ - p w.val))
    (ξ : LinearMap.ker (asimowRothRigidityMap (G.zeroExtension (N : Set V)) (Option.elim' x₀ p))) :
    (kerZeroExtensionLinearEquiv G p hN hli ξ : V → _) = fun w ↦ ξ.val (some w) := rfl

@[simp, grind =] theorem kerZeroExtensionLinearEquiv_apply (hN : N.card = d)
    (hli : LinearIndependent ℝ (fun w : N ↦ x₀ - p w.val))
    (ξ : LinearMap.ker (asimowRothRigidityMap (G.zeroExtension (N : Set V)) (Option.elim' x₀ p)))
    (w : V) : (kerZeroExtensionLinearEquiv G p hN hli ξ : V → _) w = ξ.val (some w) := rfl

@[simp, grind =] theorem kerZeroExtensionLinearEquiv_symm_apply_some (hN : N.card = d)
    (hli : LinearIndependent ℝ (fun w : N ↦ x₀ - p w.val))
    (η : LinearMap.ker (asimowRothRigidityMap G p)) (w : V) :
    ((kerZeroExtensionLinearEquiv G p hN hli).symm η : Option V → _) (some w) = η.val w := rfl

/-- General-$d$ Henneberg $0$-extension rank jump: adjoining `none` at $x_0$ with $|N| = d$ and
$(x_0 - p(w))_{w \in N}$ linearly independent increases $\mathrm{rank}(R_{G, p})$ by $d$. -/
theorem finrank_range_asimowRothRigidityMap_zeroExtension [Finite V] (hN : N.card = d)
    (hli : LinearIndependent ℝ (fun w : N ↦ x₀ - p w.val)) :
    Module.finrank ℝ (LinearMap.range
        (asimowRothRigidityMap (G.zeroExtension (N : Set V)) (Option.elim' x₀ p))) =
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) + d :=
  finrank_range_of_kerEquiv (kerZeroExtensionLinearEquiv G p hN hli)

/-- General-$d$ Henneberg $0$-extension infinitesimal rigidity equivalence when $|N| = d$ and
$(x_0 - p(w))_{w \in N}$ is linearly independent in $\mathbb{R}^d$. -/
theorem isInfinitesimallyRigid_zeroExtension_iff (hN : N.card = d)
    (hli : LinearIndependent ℝ (fun w : N ↦ x₀ - p w.val)) :
    IsInfinitesimallyRigid (G.zeroExtension (N : Set V)) (Option.elim' x₀ p) ↔
      IsInfinitesimallyRigid G p :=
  isInfinitesimallyRigid_iff_of_kerEquiv (fun _ ↦ rfl) (kerZeroExtensionLinearEquiv G p hN hli)
    (fun _ _ ↦ rfl)
end GeneralZeroExtensionRigidity

section GeneralOneExtensionRigidity
private lemma sum_insert_insert_eq {V M : Type*} [DecidableEq V] [AddCommMonoid M]
    {u v : V} (huv : u ≠ v) {N : Finset V} (huN : u ∉ N) (hvN : v ∉ N)
    (f : (insert u (insert v N) : Finset V) → M) :
    ∑ x : (insert u (insert v N) : Finset V), f x =
      f ⟨u, Finset.mem_insert_self u _⟩ +
      f ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩ +
      ∑ w : N, f ⟨w.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem w.property)⟩ := by
  let s : Finset V := insert u (insert v N)
  let g : V → M := fun y ↦ if hy : y ∈ s then f ⟨y, hy⟩ else 0
  have h1 : ∑ x : s, f x = ∑ y ∈ s, g y := by
    rw [← Finset.sum_coe_sort s g]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [g]
  have hN_eq : ∑ y ∈ N, g y =
      ∑ w : N, f ⟨w.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem w.property)⟩ := by
    rw [← Finset.sum_coe_sort N g]
    exact Finset.sum_congr rfl fun w _ ↦ by
      simp [g, show w.val ∈ s from Finset.mem_insert_of_mem (Finset.mem_insert_of_mem w.property)]
  rw [h1, Finset.sum_insert (by simp [huv, huN] : u ∉ insert v N), Finset.sum_insert hvN, hN_eq]
  simp [g, show u ∈ s from Finset.mem_insert_self u _,
    show v ∈ s from Finset.mem_insert_of_mem (Finset.mem_insert_self v _), add_assoc]

/-- For distinct `u, v` and `N ⊆ V \ {u, v}` whose configuration points in `E` are affinely
independent, the family consisting of `p u - p v` and `midpointConfig u v p none - p w`
(`w ∈ N`) is linearly independent. -/
theorem linearIndependent_midpointConfig_of_affineIndependent {V E : Type*} [AddCommGroup E]
    [Module ℝ E] {u v : V} (huv : u ≠ v) {N : Finset V} (huN : u ∉ N) (hvN : v ∉ N)
    {p : V → E} (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val)) :
    LinearIndependent ℝ
      (Option.elim' (p u - p v) (fun w : N ↦ midpointConfig u v p none - p w.val)) := by
  classical
  let s : Finset V := insert u (insert v N)
  have hs_coe : (s : Set V) = ({u, v} ∪ (N : Set V) : Set V) := by ext w; simp [s, or_assoc]
  have haff_s : AffineIndependent ℝ (fun w : s ↦ p w.val) := haff.comp_embedding
    ⟨fun w ↦ ⟨w.val, hs_coe ▸ Finset.mem_coe.mpr w.property⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fintype.sum_option] at hc
  let S : ℝ := ∑ w : N, c (some w)
  let weight : s → ℝ := fun x ↦
    if x.val = u then c none + (1 / 2 : ℝ) * S else if x.val = v then -c none + (1 / 2 : ℝ) * S
    else if hx : x.val ∈ N then -c (some ⟨x.val, hx⟩) else 0
  have hu_mem : u ∈ s := Finset.mem_insert_self u _
  have hv_mem : v ∈ s := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hN_sub : ∀ w : N, w.val ∈ s := fun w ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem w.property)
  have hw_u : weight ⟨u, hu_mem⟩ = c none + (1 / 2 : ℝ) * S := by simp [weight]
  have hw_v : weight ⟨v, hv_mem⟩ = -c none + (1 / 2 : ℝ) * S := by simp [weight, huv.symm]
  have hw_N : ∀ w : N, weight ⟨w.val, hN_sub w⟩ = -c (some w) := fun w ↦ by
    simp [weight, show w.val ≠ u from fun h ↦ huN (h ▸ w.property),
      show w.val ≠ v from fun h ↦ hvN (h ▸ w.property), w.property]
  have hwt_sum : ∑ x : s, weight x = 0 := by
    rw [sum_insert_insert_eq huv huN hvN weight, hw_u, hw_v]
    simp_rw [hw_N, Finset.sum_neg_distrib]; dsimp [S]; ring
  have hwt_vsub : Finset.univ.weightedVSub (fun x : s ↦ p x.val) weight = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hwt_sum (0 : E),
      Finset.weightedVSubOfPoint_apply]; simp_rw [vsub_eq_sub, sub_zero]
    rw [sum_insert_insert_eq huv huN hvN (fun x : s ↦ weight x • p x.val), hw_u, hw_v]
    simp_rw [hw_N, neg_smul, Finset.sum_neg_distrib]
    have hcomb : (c none + (1 / 2 : ℝ) * S) • p u + (-c none + (1 / 2 : ℝ) * S) • p v +
        -∑ w : N, c (some w) • p w.val =
        c none • (p u - p v) + ∑ w : N, c (some w) • (midpointConfig u v p none - p w.val) := by
      simp_rw [midpointConfig_none, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      dsimp only [S]; module
    rw [hcomb]; simpa only [Option.elim'_none, Option.elim'_some] using hc
  have hall0 := (affineIndependent_iff_of_fintype ℝ (fun x : s ↦ p x.val)).mp haff_s weight
    hwt_sum hwt_vsub
  have hc_some : ∀ w : N, c (some w) = 0 := fun w ↦ by
    have h := hall0 ⟨w.val, hN_sub w⟩; rwa [hw_N w, neg_eq_zero] at h
  rintro (_ | w)
  · have h := hall0 ⟨u, hu_mem⟩
    rwa [hw_u, show S = 0 from Finset.sum_eq_zero fun w _ ↦ hc_some w, mul_zero, add_zero] at h
  · exact hc_some w

section OneExtKerEquiv
variable {V : Type*} {d : ℕ} (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin d))
  {u v : V} {N : Finset V}

private lemma midpoint_sub_left (p : V → EuclideanSpace ℝ (Fin d)) (u v : V) :
    midpointConfig u v p none - p u = -(1 / 2 : ℝ) • (p u - p v) := by
  simp only [midpointConfig_none]; module

private lemma midpoint_sub_right (p : V → EuclideanSpace ℝ (Fin d)) (u v : V) :
    midpointConfig u v p none - p v = (1 / 2 : ℝ) • (p u - p v) := by
  simp only [midpointConfig_none]; module

/-- Restricting velocities from `Option V` to `V` gives an $\mathbb{R}$-linear isomorphism
$\ker(R_{G^{+1}_{u, v; N}, \mathrm{midpointConfig}\,u\,v\,p}) \simeq_{\mathbb{R}} \ker(R_{G, p})$
when `G.Adj u v`, `u, v ∉ N`, `N.card + 1 = d`, and `p` is affinely independent on
`{u, v} ∪ N`. -/
noncomputable def kerOneExtensionLinearEquiv (huv : G.Adj u v) (huN : u ∉ N) (hvN : v ∉ N)
    (hN : N.card + 1 = d)
    (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val)) :
    LinearMap.ker (asimowRothRigidityMap (G.oneExtension u v (N : Set V))
        (midpointConfig u v p)) ≃ₗ[ℝ]
      LinearMap.ker (asimowRothRigidityMap G p) :=
  let hcard : Fintype.card (Option N) = d := by rw [Fintype.card_option, Fintype.card_coe, hN]
  let vec : Option N → EuclideanSpace ℝ (Fin d) :=
    Option.elim' (p u - p v) (fun w : N ↦ midpointConfig u v p none - p w.val)
  let hli : LinearIndependent ℝ vec :=
    linearIndependent_midpointConfig_of_affineIndependent huv.ne huN hvN haff
  { toFun := fun ξ ↦ ⟨fun w ↦ ξ.val (some w), by
      rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
      have hξ := (mem_infinitesimalFlexSubmodule_iff
        (G := G.oneExtension u v (N : Set V)) (p := midpointConfig u v p)).mp ξ.property
      have h_nu : ⟪p u - p v, ξ.val none - ξ.val (some u)⟫_ℝ = 0 := by
        have h := hξ none (some u) (Or.inl rfl)
        rw [midpointConfig_some, midpoint_sub_left, neg_smul, inner_neg_left,
          real_inner_smul_left] at h; linarith
      have h_nv : ⟪p u - p v, ξ.val none - ξ.val (some v)⟫_ℝ = 0 := by
        have h := hξ none (some v) (Or.inr (Or.inl rfl))
        rw [midpointConfig_some, midpoint_sub_right, real_inner_smul_left] at h; linarith
      have h_uv : ⟪p u - p v, ξ.val (some u) - ξ.val (some v)⟫_ℝ = 0 := by
        rw [show ξ.val (some u) - ξ.val (some v) =
          (ξ.val none - ξ.val (some v)) - (ξ.val none - ξ.val (some u)) by abel,
          inner_sub_right, h_nv, h_nu, sub_self]
      intro a b hab; by_cases hsym : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h_uv
        · exact inner_sub_neg_swap.trans h_uv
      · exact hξ (some a) (some b) ⟨hab, hsym⟩⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    invFun := fun η ↦
      let rhs : Option N → ℝ := Option.elim' ⟪p u - p v, η.val u⟫_ℝ
        (fun w : N ↦ ⟪midpointConfig u v p none - p w.val, η.val w.val⟫_ℝ)
      let v₀ := solveInnerEq hcard hli rhs
      ⟨Option.elim' v₀ η.val, by
        rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
        have hη := (mem_infinitesimalFlexSubmodule_iff (G := G) (p := p)).mp η.property
        have h_u : ⟪p u - p v, v₀⟫_ℝ = ⟪p u - p v, η.val u⟫_ℝ :=
            solveInnerEq_spec hcard hli rhs none
        have h_uv_η : ⟪p u - p v, η.val u⟫_ℝ = ⟪p u - p v, η.val v⟫_ℝ :=
          sub_eq_zero.mp <| by simpa [inner_sub_right] using hη u v huv
        have h_ns : ∀ w : V, (w = u ∨ w = v ∨ w ∈ N) →
            ⟪midpointConfig u v p none - p w, v₀ - η.val w⟫_ℝ = 0 := by
          rintro w (rfl | rfl | hw)
          · rw [midpoint_sub_left, neg_smul, inner_neg_left, real_inner_smul_left,
              inner_sub_right, h_u, sub_self, mul_zero, neg_zero]
          · rw [midpoint_sub_right, real_inner_smul_left, inner_sub_right, h_u, h_uv_η,
              sub_self, mul_zero]
          · simpa [vec, rhs, v₀, inner_sub_right, sub_eq_zero] using
              solveInnerEq_spec hcard hli rhs (some ⟨w, hw⟩)
        intro x y hxy; rcases x with _ | a <;> rcases y with _ | b
        · exact hxy.elim
        · exact h_ns b hxy
        · rw [midpointConfig_some, Option.elim'_some, Option.elim'_none, inner_sub_neg_swap]
          exact h_ns a hxy
        · exact hη a b hxy.1⟩
    left_inv := fun ξ ↦ Subtype.ext <| funext fun
      | none => (eq_solveInnerEq hcard hli fun
          | none => by
              have h := (mem_infinitesimalFlexSubmodule_iff (G := G.oneExtension u v (N : Set V))
                (p := midpointConfig u v p)).mp ξ.property none (some u) (Or.inl rfl)
              rw [midpointConfig_some, midpoint_sub_left, neg_smul, inner_neg_left,
                real_inner_smul_left, inner_sub_right] at h
              change ⟪p u - p v, ξ.val none⟫_ℝ = ⟪p u - p v, ξ.val (some u)⟫_ℝ; linarith
          | some w => by
              simpa [vec, inner_sub_right, sub_eq_zero] using (mem_infinitesimalFlexSubmodule_iff
                (G := G.oneExtension u v (N : Set V)) (p :=
                    midpointConfig u v p)).mp ξ.property none
                (some w.val) (Or.inr (Or.inr w.property))).symm
      | some _ => rfl
    right_inv := fun _ ↦ Subtype.ext rfl }

theorem kerOneExtensionLinearEquiv_def (huv : G.Adj u v) (huN : u ∉ N) (hvN : v ∉ N)
    (hN : N.card + 1 = d)
    (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val))
    (ξ : LinearMap.ker (asimowRothRigidityMap (G.oneExtension u v (N : Set V))
      (midpointConfig u v p))) :
    (kerOneExtensionLinearEquiv G p huv huN hvN hN haff ξ : V → _) = fun w ↦ ξ.val (some w) := rfl

@[simp, grind =] theorem kerOneExtensionLinearEquiv_apply (huv : G.Adj u v) (huN : u ∉ N)
    (hvN : v ∉ N) (hN : N.card + 1 = d)
    (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val))
    (ξ : LinearMap.ker (asimowRothRigidityMap (G.oneExtension u v (N : Set V))
      (midpointConfig u v p))) (w : V) :
    (kerOneExtensionLinearEquiv G p huv huN hvN hN haff ξ : V → _) w = ξ.val (some w) := rfl

@[simp, grind =] theorem kerOneExtensionLinearEquiv_symm_apply_some (huv : G.Adj u v)
    (huN : u ∉ N) (hvN : v ∉ N) (hN : N.card + 1 = d)
    (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val))
    (η : LinearMap.ker (asimowRothRigidityMap G p)) (w : V) :
    ((kerOneExtensionLinearEquiv G p huv huN hvN hN haff).symm η : Option V → _) (some w) =
      η.val w := rfl

/-- General-$d$ Henneberg $1$-extension collinear-midpoint rank jump: placing `none` at the
midpoint of `p u` and `p v` when `{u, v} ∪ N` is affinely independent and `|N| + 1 = d`
increases $\mathrm{rank}(R_{G, p})$ by $d$. -/
theorem finrank_range_asimowRothRigidityMap_oneExtension [Finite V] (huv : G.Adj u v)
    (huN : u ∉ N) (hvN : v ∉ N) (hN : N.card + 1 = d)
    (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val)) :
    Module.finrank ℝ (LinearMap.range
        (asimowRothRigidityMap (G.oneExtension u v (N : Set V)) (midpointConfig u v p))) =
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) + d :=
  finrank_range_of_kerEquiv (kerOneExtensionLinearEquiv G p huv huN hvN hN haff)

/-- General-$d$ Henneberg $1$-extension infinitesimal rigidity equivalence at the collinear
midpoint realization when `p` is affinely independent on `{u, v} ∪ N` and `|N| + 1 = d`. -/
theorem isInfinitesimallyRigid_oneExtension_midpointConfig_iff (huv : G.Adj u v) (huN : u ∉ N)
    (hvN : v ∉ N) (hN : N.card + 1 = d)
    (haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val)) :
    IsInfinitesimallyRigid (G.oneExtension u v (N : Set V)) (midpointConfig u v p) ↔
      IsInfinitesimallyRigid G p :=
  isInfinitesimallyRigid_iff_of_kerEquiv (fun _ ↦ rfl)
    (kerOneExtensionLinearEquiv G p huv huN hvN hN haff) (fun _ _ ↦ rfl)
end OneExtKerEquiv
end GeneralOneExtensionRigidity
end EuclideanGeometry

/-! ### Generic rigidity rank and independence under general-$d$ Henneberg extensions -/

namespace SimpleGraph
section GenericHennebergRigidity
variable {V W : Type*}

/-- Generic $d$-dimensional rigidity rank increases by $d$ under a $0$-extension on $|N| = d$. -/
theorem rigidityRank_zeroExtension [Finite V] (G : SimpleGraph V) {d : ℕ} {N : Finset V}
    (hN : N.card = d) : (G.zeroExtension (N : Set V)).rigidityRank d = G.rigidityRank d + d := by
  classical
  obtain ⟨q, hq⟩ := @EuclideanGeometry.exists_isGenericConfig (Option V) Finite.to_countable d
  let p := q ∘ Option.some
  have hp := hq.comp_injective (Option.some_injective V)
  let s : Finset (Option V) := insert none (N.map ⟨Option.some, Option.some_injective V⟩)
  have hscard : s.card = d + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hN]
  have hli_sub : LinearIndependent ℝ (fun w : N ↦ p w.val - q none) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ (fun y : s ↦ q y.val)
      ⟨none, Finset.mem_insert_self none _⟩).mp (hq.inGeneralPosition s (by omega))).comp
      (fun w : N ↦ ⟨⟨some w.val, Finset.mem_insert_of_mem
          (Finset.mem_map_of_mem _ w.property)⟩, by simp⟩)
      (fun _ _ h ↦ Subtype.ext <| Option.some_injective V <|
        congrArg (fun z : {y : s // y ≠ _} ↦ z.val.val) h)
  have hli : LinearIndependent ℝ (fun w : N ↦ q none - p w.val) := by
    rw [Fintype.linearIndependent_iff] at hli_sub ⊢; intro c hc; refine hli_sub c ?_
    rw [show ∑ w : N, c w • (p w.val - q none) = -(∑ w : N, c w • (q none - p w.val)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by module, hc, neg_zero]
  rw [rigidityRank_eq_finrank_range_of_isGenericConfig (G.zeroExtension (N : Set V)) hq,
    rigidityRank_eq_finrank_range_of_isGenericConfig G hp,
    show q = Option.elim' (q none) p from funext fun | none => rfl | some _ => rfl]
  exact EuclideanGeometry.finrank_range_asimowRothRigidityMap_zeroExtension G p hN hli

/-- A $0$-extension on $|N| = d$ preserves and reflects $\mathcal{R}_d$-independence. -/
theorem isRigidityIndep_zeroExtension_iff [Finite V] (G : SimpleGraph V) {d : ℕ} {N : Finset V}
    (hN : N.card = d) : (G.zeroExtension (N : Set V)).IsRigidityIndep d ↔ G.IsRigidityIndep d := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet,
    isRigidityIndep_iff_rigidityRank_eq_card_edgeSet,
    rigidityRank_zeroExtension G hN, card_edgeSet_zeroExtension, Set.ncard_coe_finset, hN]; omega

/-- A $0$-extension on $|N| = d$ preserves $\mathcal{R}_d$-independence. -/
theorem IsRigidityIndep.zeroExtension [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsRigidityIndep d) {N : Finset V} (hN : N.card = d) :
    (G.zeroExtension (N : Set V)).IsRigidityIndep d :=
  (isRigidityIndep_zeroExtension_iff G hN).mpr hG

/-- Generic $d$-dimensional rigidity rank increases by at least $d$ under a $1$-extension
splitting `G.Adj u v` with `u, v ∉ N` and `|N| + 1 = d`. -/
theorem rigidityRank_add_le_rigidityRank_oneExtension [Finite V] (G : SimpleGraph V) {d : ℕ}
    {u v : V} {N : Finset V} (huv : G.Adj u v) (huN : u ∉ N) (hvN : v ∉ N)
    (hN : N.card + 1 = d) :
    G.rigidityRank d + d ≤ (G.oneExtension u v (N : Set V)).rigidityRank d := by
  classical
  obtain ⟨p, hp⟩ := @EuclideanGeometry.exists_isGenericConfig V Finite.to_countable d
  let s : Finset V := insert u (insert v N)
  have hscard : s.card ≤ d + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, huN]), Finset.card_insert_of_notMem hvN]
    omega
  have hs_coe : (s : Set V) = ({u, v} ∪ (N : Set V) : Set V) := by ext w; simp [s, or_assoc]
  let emb : ({u, v} ∪ (N : Set V) : Set V) ↪ s :=
    ⟨fun w ↦ ⟨w.val, by rw [← Finset.mem_coe, hs_coe]; exact w.property⟩,
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have haff : AffineIndependent ℝ (fun w : ({u, v} ∪ (N : Set V) : Set V) ↦ p w.val) :=
    (hp.inGeneralPosition s hscard).comp_embedding emb
  have hrank := EuclideanGeometry.finrank_range_asimowRothRigidityMap_oneExtension G p huv huN hvN
    hN haff
  rw [rigidityRank_eq_finrank_range_of_isGenericConfig G hp, ← hrank]
  exact finrank_range_asimowRothRigidityMap_le_rigidityRank
    (G.oneExtension u v (N : Set V)) (EuclideanGeometry.midpointConfig u v p)

/-- A $1$-extension splitting `G.Adj u v` with `u, v ∉ N` and `|N| + 1 = d` preserves
$\mathcal{R}_d$-independence. -/
theorem IsRigidityIndep.oneExtension [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsRigidityIndep d) {u v : V} {N : Finset V} (huv : G.Adj u v) (huN : u ∉ N)
    (hvN : v ∉ N) (hN : N.card + 1 = d) :
    (G.oneExtension u v (N : Set V)).IsRigidityIndep d := by
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet] at hG ⊢
  have hge := rigidityRank_add_le_rigidityRank_oneExtension G huv huN hvN hN
  have hle := rigidityRank_le_card_edgeSet (G.oneExtension u v (N : Set V)) d
  have hedge := card_edgeSet_oneExtension G huv huN hvN; rw [Set.ncard_coe_finset] at hedge; omega

/-- A $1$-extension preserves maximal generic $d$-dimensional rigidity rank
$d|V| - \binom{d + 1}{2}$. -/
theorem rigidityRank_oneExtension_of_eq_max [Fintype V] (G : SimpleGraph V) {d : ℕ}
    {u v : V} {N : Finset V} (huv : G.Adj u v) (huN : u ∉ N) (hvN : v ∉ N)
    (hN : N.card + 1 = d) (hmax : G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V) :
    (G.oneExtension u v (N : Set V)).rigidityRank d + (d + 1).choose 2 =
      d * Fintype.card (Option V) := by
  classical
  let s : Finset V := insert u (insert v N)
  have hV : d + 1 ≤ Fintype.card (Option V) := by
    have hsc : s.card = d + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [huv.ne, huN]), Finset.card_insert_of_notMem hvN]
      omega
    rw [Fintype.card_option]; have := s.card_le_univ; omega
  have hge := rigidityRank_add_le_rigidityRank_oneExtension G huv huN hvN hN
  have hle := rigidityRank_add_choose_le (G.oneExtension u v (N : Set V)) hV
  rw [Fintype.card_option, mul_add, mul_one] at hle ⊢; omega

/-- A $0$-extension step increases generic $d$-dimensional rigidity rank by $d$. -/
theorem IsZeroExtensionStep.rigidityRank_eq [Finite V] [Finite W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsZeroExtensionStep d H) :
    H.rigidityRank d = G.rigidityRank d + d := by
  obtain ⟨N, hN, ⟨σ⟩⟩ := h; rw [← σ.rigidityRank_eq d, rigidityRank_zeroExtension G hN]

/-- A $0$-extension step preserves and reflects $\mathcal{R}_d$-independence. -/
theorem IsZeroExtensionStep.isRigidityIndep_iff [Finite V] [Finite W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsZeroExtensionStep d H) :
    H.IsRigidityIndep d ↔ G.IsRigidityIndep d := by
  obtain ⟨N, hN, ⟨σ⟩⟩ := h; rw [← σ.isRigidityIndep_iff d, isRigidityIndep_zeroExtension_iff G hN]

/-- A $1$-extension step increases generic $d$-dimensional rigidity rank by at least $d$. -/
theorem IsOneExtensionStep.rigidityRank_add_le [Finite V] [Finite W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsOneExtensionStep d H) :
    G.rigidityRank d + d ≤ H.rigidityRank d := by
  obtain ⟨u, v, N, huv, huN, hvN, hN, ⟨σ⟩⟩ := h
  rw [← σ.rigidityRank_eq d]; exact rigidityRank_add_le_rigidityRank_oneExtension G huv huN hvN hN

/-- A $1$-extension step preserves $\mathcal{R}_d$-independence. -/
theorem IsOneExtensionStep.isRigidityIndep [Finite V] [Finite W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsOneExtensionStep d H)
    (hG : G.IsRigidityIndep d) : H.IsRigidityIndep d := by
  obtain ⟨u, v, N, huv, huN, hvN, hN, ⟨σ⟩⟩ := h
  exact (σ.isRigidityIndep_iff d).mp (hG.oneExtension huv huN hvN hN)

/-- A $1$-extension step preserves maximal generic $d$-dimensional rigidity rank. -/
theorem IsOneExtensionStep.rigidityRank_eq_max [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsOneExtensionStep d H)
    (hmax : G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V) :
    H.rigidityRank d + (d + 1).choose 2 = d * Fintype.card W := by
  obtain ⟨u, v, N, huv, huN, hvN, hN, ⟨σ⟩⟩ := h
  rw [← σ.rigidityRank_eq d, ← Fintype.card_congr σ.toEquiv]
  exact rigidityRank_oneExtension_of_eq_max G huv huN hvN hN hmax

/-- Every $d$-dimensional Henneberg step increases generic rigidity rank by at least $d$. -/
theorem IsHennebergStep.rigidityRank_add_le [Finite V] [Finite W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsHennebergStep d H) :
    G.rigidityRank d + d ≤ H.rigidityRank d :=
  h.elim (fun h0 ↦ h0.rigidityRank_eq.ge) IsOneExtensionStep.rigidityRank_add_le

/-- Every $d$-dimensional Henneberg step preserves $\mathcal{R}_d$-independence. -/
theorem IsHennebergStep.isRigidityIndep [Finite V] [Finite W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsHennebergStep d H)
    (hG : G.IsRigidityIndep d) : H.IsRigidityIndep d :=
  h.elim (fun h0 ↦ h0.isRigidityIndep_iff.mpr hG) (fun h1 ↦ h1.isRigidityIndep hG)

/-- Every $d$-dimensional Henneberg step preserves maximal generic $d$-dimensional rigidity rank. -/
theorem IsHennebergStep.rigidityRank_eq_max [Fintype V] [Fintype W] {d : ℕ}
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsHennebergStep d H)
    (hmax : G.rigidityRank d + (d + 1).choose 2 = d * Fintype.card V) :
    H.rigidityRank d + (d + 1).choose 2 = d * Fintype.card W := by
  rcases h with h0 | h1
  · rw [h0.rigidityRank_eq, h0.card_eq_add_one, mul_add, mul_one]; omega
  · exact h1.rigidityRank_eq_max hmax
end GenericHennebergRigidity
end SimpleGraph

/-! ### General-dimension midpoint stress extension and Schur-complement rank jump -/

namespace EuclideanGeometry
section OneExtensionStress
variable {V : Type*} [DecidableEq V]

/-- Midpoint Henneberg $1$-extension stress kernel on `Option V`: deletes the weight on
`s(u, v)` and assigns `2 * ω u v` to the subdivision edges joining `none` to `some u` and
`some v`. -/
def oneExtensionStress (ω : V → V → ℝ) (u v : V) : Option V → Option V → ℝ
  | some a, some b => if s(a, b) = s(u, v) then 0 else ω a b
  | none, some a => if a = u ∨ a = v then 2 * ω u v else 0
  | some a, none => if a = u ∨ a = v then 2 * ω u v else 0 | none, none => 0

theorem oneExtensionStress_def (ω : V → V → ℝ) (u v : V) (x y : Option V) :
    oneExtensionStress ω u v x y = match x, y with
      | some a, some b => if s(a, b) = s(u, v) then 0 else ω a b
      | none, some a => if a = u ∨ a = v then 2 * ω u v else 0
      | some a, none => if a = u ∨ a = v then 2 * ω u v else 0 | none, none => 0 := rfl

@[simp, grind =] theorem oneExtensionStress_none_none (ω : V → V → ℝ) (u v : V) :
    oneExtensionStress ω u v none none = 0 := rfl

@[simp, grind =] theorem oneExtensionStress_none_some (ω : V → V → ℝ) (u v a : V) :
    oneExtensionStress ω u v none (some a) = if a = u ∨ a = v then 2 * ω u v else 0 := rfl

@[simp, grind =] theorem oneExtensionStress_some_none (ω : V → V → ℝ) (u v a : V) :
    oneExtensionStress ω u v (some a) none = if a = u ∨ a = v then 2 * ω u v else 0 := rfl

@[simp, grind =] theorem oneExtensionStress_some_some (ω : V → V → ℝ) (u v a b : V) :
    oneExtensionStress ω u v (some a) (some b) = if s(a, b) = s(u, v) then 0 else ω a b := rfl

private lemma oneExtensionStress_symm {ω : V → V → ℝ} (hsym : ∀ a b : V, ω a b = ω b a)
    (u v : V) (x y : Option V) :
    oneExtensionStress ω u v x y = oneExtensionStress ω u v y x := by
  rcases x with _ | a <;> rcases y with _ | b
  · rfl
  · rfl
  · rfl
  · simp only [oneExtensionStress_some_some]; by_cases h : s(a, b) = s(u, v)
    · simp [h, Sym2.eq_swap.trans h]
    · simp [h, show s(b, a) ≠ s(u, v) from fun hs ↦ h (Sym2.eq_swap.trans hs), hsym a b]

private lemma oneExtensionStress_diag {ω : V → V → ℝ} (hdiag : ∀ a : V, ω a a = 0)
    (u v : V) (x : Option V) : oneExtensionStress ω u v x x = 0 := by
  rcases x with _ | a; · rfl
  · simp only [oneExtensionStress_some_some]; split_ifs <;> [rfl; exact hdiag a]

private lemma sum_ite_or_pair [Fintype V] {M : Type*} [AddCommMonoid M] {u v : V} (huv : u ≠ v)
    (f : V → M) : ∑ w : V, (if w = u ∨ w = v then f w else 0) = f u + f v := by
  rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun w _ hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; simp [hw.1, hw.2]),
    Finset.sum_pair huv]
  simp

private lemma sum_oneExtensionStress_some_smul [Fintype V] {M : Type*} [AddCommGroup M]
    [Module ℝ M] {ω : V → V → ℝ} (hsym : ∀ a b : V, ω a b = ω b a) {u v : V} (huv : u ≠ v)
    (a : V) (f : V → M) :
    ∑ b : V, oneExtensionStress ω u v (some a) (some b) • f b =
      (∑ b : V, ω a b • f b) -
        (if a = u then ω u v • f v else if a = v then ω u v • f u else 0) := by
  have hdiff : ∀ b : V, oneExtensionStress ω u v (some a) (some b) • f b =
      ω a b • f b - if s(a, b) = s(u, v) then ω a b • f b else 0 := fun b ↦ by
    simp only [oneExtensionStress_some_some]; split_ifs <;> simp
  simp_rw [hdiff, Finset.sum_sub_distrib]; congr 1
  by_cases hau : a = u
  · subst hau; simp only [↓reduceIte]
    rw [Finset.sum_eq_single v (fun b _ hbv ↦ by
      simp [show s(a, b) ≠ s(a, v) from fun hs ↦ by
        rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨h, _⟩ <;> [exact hbv rfl; exact huv h]])
      (fun hv ↦ (hv (Finset.mem_univ v)).elim)]; simp
  · by_cases hav : a = v
    · subst hav; simp only [hau, ↓reduceIte]
      rw [Finset.sum_eq_single u (fun b _ hbu ↦ by
        simp [show s(a, b) ≠ s(u, a) from fun hs ↦ by
          rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨_, rfl⟩ <;> [exact huv h.symm; exact hbu rfl]])
        (fun hu ↦ (hu (Finset.mem_univ u)).elim)]; simp [Sym2.eq_swap, hsym a u]
    · simp only [hau, hav, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ by
        simp [show s(a, b) ≠ s(u, v) from fun hs ↦ by
          rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hau rfl; exact hav rfl]]

/-- Every symmetric `G`-supported stress lifts via `oneExtensionStress` to a symmetric
`G.oneExtension u v N`-supported stress. -/
theorem IsFrameworkStress.oneExtensionStress {G : SimpleGraph V} {ω : V → V → ℝ}
    (hω : IsFrameworkStress G ω) (u v : V) (N : Set V) :
    IsFrameworkStress (G.oneExtension u v N) (EuclideanGeometry.oneExtensionStress ω u v) := by
  refine ⟨oneExtensionStress_symm hω.symm u v, fun x y hxy ↦ ?_⟩
  rcases x with _ | a <;> rcases y with _ | b
  · rfl
  · simp [show ¬ (b = u ∨ b = v) from fun h ↦ hxy (h.elim Or.inl (fun hv ↦ Or.inr (Or.inl hv)))]
  · simp [show ¬ (a = u ∨ a = v) from fun h ↦ hxy (h.elim Or.inl (fun hv ↦ Or.inr (Or.inl hv)))]
  · simp only [SimpleGraph.oneExtension_adj_some_some, not_and_or, not_not] at hxy
    rcases hxy with hna | hsym
    · simp only [oneExtensionStress_some_some]; split_ifs <;> [rfl; exact hω.eq_zero_of_not_adj hna]
    · simp [hsym]

/-- Midpoint equilibrium stress extension in arbitrary real vector spaces: if `ω` is an
equilibrium stress of `(G, p)`, then `oneExtensionStress ω u v` is an equilibrium stress of
`(G.oneExtension u v N, midpointConfig u v p)`. -/
theorem IsEquilibriumStress.oneExtensionStress [Fintype V] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {G : SimpleGraph V} {p : V → E} {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω) (u v : V) (N : Set V) :
    IsEquilibriumStress (G.oneExtension u v N) (midpointConfig u v p)
      (EuclideanGeometry.oneExtensionStress ω u v) := by
  refine ⟨hω.isFrameworkStress.oneExtensionStress u v N, fun x ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; have hdiag : ω u u = 0 := hω.isFrameworkStress.diag_eq_zero u
    rcases x with _ | a
    · simp [Fintype.sum_option, hdiag]
    · rw [Fintype.sum_option]
      simp only [oneExtensionStress_some_none, hdiag, mul_zero, ite_self, zero_smul, zero_add]
      have hsame : ∀ b : V, EuclideanGeometry.oneExtensionStress ω u u (some a) (some b) •
          (p a - p b) = ω a b • (p a - p b) := fun b ↦ by
        simp only [oneExtensionStress_some_some]; split_ifs with hs
        · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        · rfl
      simpa only [midpointConfig_some, hsame] using hω.sum_smul_sub_eq_zero a
  · rcases x with _ | a
    · rw [Fintype.sum_option]; simp only [oneExtensionStress_none_none, zero_smul, zero_add,
        oneExtensionStress_none_some, midpointConfig_none, midpointConfig_some, ite_smul, zero_smul]
      rw [sum_ite_or_pair huv]; module
    · rw [Fintype.sum_option]
      simp only [midpointConfig_some, midpointConfig_none,
        sum_oneExtensionStress_some_smul hω.isFrameworkStress.symm huv a (fun b ↦ p a - p b),
        hω.sum_smul_sub_eq_zero a, zero_sub, oneExtensionStress_some_none]
      by_cases hau : a = u
      · subst hau; simp only [true_or, ↓reduceIte]; module
      · by_cases hav : a = v
        · subst hav; simp only [or_true, hau, ↓reduceIte]; module
        · simp [hau, hav]

private noncomputable def schurL (u v : V) (c : ℝ) : Matrix (Option V) (Option V) ℝ :=
  Matrix.of fun | none, none => 1 | none, some _ => 0
                | some a, none => if a = u ∨ a = v then c else 0
                | some a, some b => if a = b then 1 else 0

private lemma schurL_mul_neg [Fintype V] (u v : V) (c : ℝ) :
    schurL u v (-c) * schurL u v c = 1 := by
  ext x y; simp only [Matrix.mul_apply, Fintype.sum_option, schurL, Matrix.of_apply,
    Matrix.one_apply]
  cases x <;> cases y
  · simp
  · simp
  · simp only [mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, reduceCtorEq]; split_ifs <;> ring
  · simp only [mul_zero, zero_add, Option.some.injEq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma schurL_conj_eq [Fintype V] (u v : V) (A : Matrix (Option V) (Option V) ℝ) :
    A = schurL u v (-(1 / 2)) * (schurL u v (1 / 2) * A * (schurL u v (1 / 2))ᵀ) *
      (schurL u v (-(1 / 2)))ᵀ := by
  have hL : schurL u v (-(1 / 2)) * schurL u v (1 / 2) = 1 := schurL_mul_neg u v (1 / 2)
  have hT : (schurL u v (1 / 2))ᵀ * (schurL u v (-(1 / 2)))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  calc A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (schurL u v (-(1 / 2)) * schurL u v (1 / 2)) * A *
          ((schurL u v (1 / 2))ᵀ * (schurL u v (-(1 / 2)))ᵀ) := by rw [hL, hT]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma schur_congruence [Fintype V] {ω : V → V → ℝ} (hsym : ∀ a b : V, ω a b = ω b a)
    (hdiag : ∀ a : V, ω a a = 0) {u v : V} (huv : u ≠ v) :
    let M := schurL u v (1 / 2) * stressMatrix (oneExtensionStress ω u v) * (schurL u v (1 / 2))ᵀ
    M none none = 4 * ω u v ∧ (∀ b : V, M none (some b) = 0) ∧
    (∀ a : V, M (some a) none = 0) ∧ (∀ a b : V, M (some a) (some b) = stressMatrix ω a b) := by
  intro M
  have hnn : stressMatrix (oneExtensionStress ω u v) none none = 4 * ω u v := by
    rw [stressMatrix_apply_diag_of_diag_zero (oneExtensionStress_diag hdiag u v none),
      Fintype.sum_option]; simp only [oneExtensionStress_none_none, zero_add,
      oneExtensionStress_none_some, sum_ite_or_pair huv]; ring
  have hns : ∀ b : V, stressMatrix (oneExtensionStress ω u v) none (some b) =
      if b = u ∨ b = v then -(2 * ω u v) else 0 := fun b ↦ by
    rw [stressMatrix_apply_of_ne _ (by simp), oneExtensionStress_none_some]; split_ifs <;> ring
  have hsn : ∀ a : V, stressMatrix (oneExtensionStress ω u v) (some a) none =
      if a = u ∨ a = v then -(2 * ω u v) else 0 := fun a ↦ by
    rw [stressMatrix_apply_of_ne _ (by simp), oneExtensionStress_some_none]; split_ifs <;> ring
  have hss : ∀ a b : V, stressMatrix (oneExtensionStress ω u v) (some a) (some b) =
      stressMatrix ω a b + (if (a = u ∨ a = v) ∧ (b = u ∨ b = v) then ω u v else 0) := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      rw [stressMatrix_apply_diag_of_diag_zero (oneExtensionStress_diag hdiag u v (some a)),
        stressMatrix_apply_diag_of_diag_zero (hdiag a), Fintype.sum_option]
      have hsum := sum_oneExtensionStress_some_smul hsym huv a (fun _ : V ↦ (1 : ℝ))
      simp only [smul_eq_mul, mul_one] at hsum
      change oneExtensionStress ω u v (some a) none +
          ∑ k : V, oneExtensionStress ω u v (some a) (some k) = _
      rw [oneExtensionStress_some_none, hsum]
      by_cases hau : a = u
      · subst hau; simp only [true_or, and_self, ↓reduceIte]; ring
      · by_cases hav : a = v
        · subst hav; simp only [or_true, and_self, hau, ↓reduceIte]; ring
        · simp [hau, hav]
    · rw [stressMatrix_apply_of_ne _ (fun h ↦ hab (Option.some.inj h)),
        stressMatrix_apply_of_ne ω hab]
      by_cases hsym_ab : s(a, b) = s(u, v)
      · rcases Sym2.eq_iff.mp hsym_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp only [oneExtensionStress_some_some, Sym2.eq_swap, ↓reduceIte, or_true, true_or,
            and_self, hsym a b]; ring
      · have hnot : ¬ ((a = u ∨ a = v) ∧ (b = u ∨ b = v)) := by
          rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact hab rfl
          · exact hsym_ab rfl
          · exact hsym_ab Sym2.eq_swap
          · exact hab rfl
        simp [hsym_ab, hnot]
  refine ⟨?_, fun b ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
  · simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, schurL,
      Matrix.of_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero, mul_one, mul_zero, hnn]
  · simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, schurL,
      Matrix.of_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnn, hns]; split_ifs <;> ring
  · simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, schurL,
      Matrix.of_apply, mul_one, mul_zero, Finset.sum_const_zero, add_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hnn, hsn]; split_ifs <;> ring
  · simp only [M, Matrix.mul_apply, Fintype.sum_option, Matrix.transpose_apply, schurL,
      Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hnn, hns, hsn, hss]
    by_cases ha : a = u ∨ a = v <;> by_cases hb : b = u ∨ b = v <;> simp [ha, hb]; ring

/-- Exact quadratic-form preservation identity for `oneExtensionStress`: for every symmetric
zero-diagonal kernel `ω` and every scalar function `z : V → ℝ` extended by `(z u + z v) / 2`
at `none`, $(z')^\top \Omega(\omega') z' = z^\top \Omega(\omega) z$. -/
theorem dotProduct_stressMatrix_oneExtensionStress_mulVec [Fintype V] {ω : V → V → ℝ}
    (hsym : ∀ a b : V, ω a b = ω b a) (hdiag : ∀ a : V, ω a a = 0) (u v : V) (z : V → ℝ) :
    let z' : Option V → ℝ := Option.elim' ((z u + z v) / 2) z
    z' ⬝ᵥ (stressMatrix (oneExtensionStress ω u v) *ᵥ z') = z ⬝ᵥ (stressMatrix ω *ᵥ z) := by
  intro z'; by_cases huv : u = v
  · subst huv; have h0 : ω u u = 0 := hdiag u
    rw [dotProduct_stressMatrix_mulVec (oneExtensionStress_symm hsym u u)
        (oneExtensionStress_diag hdiag u u), dotProduct_stressMatrix_mulVec hsym hdiag]
    congr 1; rw [Fintype.sum_option]; simp_rw [Fintype.sum_option]
    simp only [oneExtensionStress_none_none, oneExtensionStress_none_some,
      oneExtensionStress_some_none, h0, mul_zero, ite_self, zero_mul, Finset.sum_const_zero,
      zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [oneExtensionStress_some_some, z', Option.elim'_some]; split_ifs with hs
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rfl
  · obtain ⟨_, _, _, hM_ss⟩ := schur_congruence hsym hdiag huv
    have hy : (schurL u v (-(1 / 2)))ᵀ *ᵥ z' = Option.elim' 0 z := by
      ext (_ | a)
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.transpose_apply, schurL,
          Matrix.of_apply, one_mul, z', Option.elim'_none, Option.elim'_some, ite_mul, zero_mul,
          sum_ite_or_pair huv]; ring
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_option, schurL, z']
    conv_lhs => rw [schurL_conj_eq u v (stressMatrix (oneExtensionStress ω u v))]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hy]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, Option.elim'_none, Option.elim'_some,
      zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (z a * ·)
      (Finset.sum_congr rfl fun b _ ↦ congrArg (· * z b) (hM_ss a b))

/-- Quadratic-form preservation specialized to `IsFrameworkStress G ω`. -/
theorem IsFrameworkStress.dotProduct_stressMatrix_oneExtensionStress_mulVec [Fintype V]
    {G : SimpleGraph V} {ω : V → V → ℝ} (hω : IsFrameworkStress G ω) (u v : V) (z : V → ℝ) :
    let z' : Option V → ℝ := Option.elim' ((z u + z v) / 2) z
    z' ⬝ᵥ (stressMatrix (EuclideanGeometry.oneExtensionStress ω u v) *ᵥ z') =
      z ⬝ᵥ (stressMatrix ω *ᵥ z) :=
  EuclideanGeometry.dotProduct_stressMatrix_oneExtensionStress_mulVec hω.symm hω.diag_eq_zero u v z

/-- Exact Schur-complement stress-matrix rank jump for `oneExtensionStress`: for any symmetric
zero-diagonal kernel `ω` with `ω u v ≠ 0`,
$\mathrm{rank}(\Omega(\omega')) = \mathrm{rank}(\Omega(\omega)) + 1$. -/
theorem rank_stressMatrix_oneExtensionStress [Fintype V] {ω : V → V → ℝ}
    (hsym : ∀ a b : V, ω a b = ω b a) (hdiag : ∀ a : V, ω a a = 0) {u v : V}
    (hω_uv : ω u v ≠ 0) :
    (stressMatrix (oneExtensionStress ω u v)).rank = (stressMatrix ω).rank + 1 := by
  have huv : u ≠ v := fun h ↦ hω_uv (h ▸ hdiag u)
  obtain ⟨hM_nn, hM_ns, hM_sn, hM_ss⟩ := schur_congruence hsym hdiag huv
  set Ω' := stressMatrix (oneExtensionStress ω u v); set Ω := stressMatrix ω
  set M := schurL u v (1 / 2) * Ω' * (schurL u v (1 / 2))ᵀ
  have hrk_eq : Ω'.rank = M.rank := le_antisymm
    (by conv_lhs => rw [schurL_conj_eq u v Ω']
        exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  have hM_none : ∀ x : Option V → ℝ, (M *ᵥ x) none = (4 * ω u v) * x none := fun x ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option]; rw [hM_nn]; simp_rw [hM_ns]; simp
  have hM_some : ∀ (x : Option V → ℝ) (a : V),
      (M *ᵥ x) (some a) = (Ω *ᵥ (fun b ↦ x (some b))) a := fun x a ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option]; rw [hM_sn]; simp_rw [hM_ss]; simp [Ω]
  have h4lam : 4 * ω u v ≠ 0 := mul_ne_zero (by norm_num) hω_uv
  let eRange : LinearMap.range M.mulVecLin ≃ₗ[ℝ] ℝ × LinearMap.range Ω.mulVecLin :=
    { toFun := fun y ↦ (y.val none, ⟨fun a ↦ y.val (some a), by
        obtain ⟨x, hx⟩ := y.property; exact ⟨fun b ↦ x (some b), funext fun a ↦ by
          simpa [Matrix.mulVecLin_apply, hM_some] using congr_fun hx (some a)⟩⟩),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun rz ↦ ⟨Option.elim' rz.1 rz.2.val, by
        obtain ⟨x₀, hx₀⟩ := rz.2.property; refine ⟨Option.elim' (rz.1 / (4 * ω u v)) x₀, ?_⟩
        ext (_ | a)
        · simp [hM_none, mul_div_cancel₀ _ h4lam]
        · simpa [Matrix.mulVecLin_apply, hM_some] using congr_fun hx₀ a⟩,
      left_inv := fun _ ↦ Subtype.ext <| funext fun | none => rfl | some _ => rfl,
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subtype.ext rfl) }
  rw [hrk_eq, ← Matrix.finrank_range_mulVecLin, eRange.finrank_eq, Module.finrank_prod,
    Module.finrank_self, Matrix.finrank_range_mulVecLin, add_comm]

/-- Exact Schur-complement stress-matrix rank jump specialized to `IsFrameworkStress G ω`
with `ω u v ≠ 0`. -/
theorem IsFrameworkStress.rank_stressMatrix_oneExtensionStress [Fintype V] {G : SimpleGraph V}
    {ω : V → V → ℝ} (hω : IsFrameworkStress G ω) {u v : V} (hω_uv : ω u v ≠ 0) :
    (stressMatrix (EuclideanGeometry.oneExtensionStress ω u v)).rank =
      (stressMatrix ω).rank + 1 :=
  EuclideanGeometry.rank_stressMatrix_oneExtensionStress hω.symm hω.diag_eq_zero hω_uv
end OneExtensionStress
end EuclideanGeometry

/-! ### Non-vacuity positive and negative witnesses on nontrivial carriers -/

namespace SimpleGraph
section HennebergStepWitnesses
private def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun | none => Fin.last n | some i => i.castSucc
  invFun i := if h : i.val < n then some ⟨i.val, h⟩ else none
  left_inv | none => by simp | some i => by simp [i.isLt]
  right_inv i := by
    by_cases h : i.val < n
    · simp [h]
    · ext; simp [h]; omega

/-- $K_3$ on `Fin 3` is a $2$-dimensional Henneberg $0$-extension step of $K_2$ on `Fin 2`. -/
theorem isZeroExtensionStep_top_fin_two_three :
    (⊤ : SimpleGraph (Fin 2)).IsZeroExtensionStep 2 (⊤ : SimpleGraph (Fin 3)) :=
  ⟨Finset.univ, by decide, ⟨⟨optionFinEquiv 2, fun {x y} ↦ by
    rcases x with _ | i <;> rcases y with _ | j
    · simp [optionFinEquiv]
    · fin_cases j <;> simp [optionFinEquiv]
    · fin_cases i <;> simp [optionFinEquiv]
    · fin_cases i <;> fin_cases j <;> simp [optionFinEquiv]⟩⟩⟩

/-- Nontrivial positive and negative witnesses for `SimpleGraph.IsZeroExtensionStep` on `Fin 3`. -/
theorem exists_isZeroExtensionStep_and_not_fin_three :
    (∃ H : SimpleGraph (Fin 3), (⊤ : SimpleGraph (Fin 2)).IsZeroExtensionStep 2 H) ∧
      (∃ H : SimpleGraph (Fin 3), ¬ (⊤ : SimpleGraph (Fin 2)).IsZeroExtensionStep 2 H) :=
  ⟨⟨⊤, isZeroExtensionStep_top_fin_two_three⟩, ⟨⊥, fun h ↦ by
    have h1 := h.card_edgeSet_eq_add
    have h2 : Nat.card (⊥ : SimpleGraph (Fin 3)).edgeSet = 0 := by simp
    omega⟩⟩

/-- The diamond $K_4 \setminus \{s(0, 1)\}$ on `Fin 4` is a $2$-dimensional Henneberg
$1$-extension step of $K_3$ on `Fin 3`. -/
theorem isOneExtensionStep_top_fin_three_diamond_four :
    (⊤ : SimpleGraph (Fin 3)).IsOneExtensionStep 2
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}) :=
  ⟨0, 1, {2}, by decide, by decide, by decide, by decide, ⟨⟨optionFinEquiv 3, fun {x y} ↦ by
    rcases x with _ | i <;> rcases y with _ | j
    · simp [optionFinEquiv]
    · fin_cases j <;> simp [optionFinEquiv, deleteEdges_adj]
    · fin_cases i <;> simp [optionFinEquiv, deleteEdges_adj]
    · fin_cases i <;> fin_cases j <;> simp [optionFinEquiv, deleteEdges_adj]⟩⟩⟩

/-- Nontrivial positive and negative witnesses for `SimpleGraph.IsOneExtensionStep` on `Fin 4`. -/
theorem exists_isOneExtensionStep_and_not_fin_four :
    (∃ H : SimpleGraph (Fin 4), (⊤ : SimpleGraph (Fin 3)).IsOneExtensionStep 2 H) ∧
      (∃ H : SimpleGraph (Fin 4), ¬ (⊤ : SimpleGraph (Fin 3)).IsOneExtensionStep 2 H) :=
  ⟨⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}, isOneExtensionStep_top_fin_three_diamond_four⟩,
   ⟨⊥, fun h ↦ by
    have h1 := h.card_edgeSet_eq_add
    have h2 : Nat.card (⊥ : SimpleGraph (Fin 4)).edgeSet = 0 := by simp
    omega⟩⟩

/-- Nontrivial positive and negative witnesses for `SimpleGraph.IsHennebergStep` on `Fin 4`. -/
theorem exists_isHennebergStep_and_not_fin_four :
    (∃ H : SimpleGraph (Fin 4), (⊤ : SimpleGraph (Fin 3)).IsHennebergStep 2 H) ∧
      (∃ H : SimpleGraph (Fin 4), ¬ (⊤ : SimpleGraph (Fin 3)).IsHennebergStep 2 H) :=
  ⟨⟨(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)},
     isOneExtensionStep_top_fin_three_diamond_four.isHennebergStep⟩,
   ⟨⊥, fun h ↦ by
    have h1 := h.card_edgeSet_eq_add
    have h2 : Nat.card (⊥ : SimpleGraph (Fin 4)).edgeSet = 0 := by simp
    omega⟩⟩
end HennebergStepWitnesses
end SimpleGraph

namespace EuclideanGeometry
section OneExtensionStressWitness
/-- Active positive and negative witness for `EuclideanGeometry.oneExtensionStress` on the
planar unit square $K_4$: the extended stress is nonzero, in equilibrium at the midpoint
realization, raises stress-matrix rank from $1$ to $2$, and fails to be supported on
`K_4.zeroExtension {2}`. -/
theorem exists_oneExtensionStress_unitSquare_witness :
    let ω' := oneExtensionStress unitSquareCauchyStress 0 1
    ω' ≠ 0 ∧
    IsEquilibriumStress ((⊤ : SimpleGraph (Fin 4)).oneExtension 0 1 ({2} : Set (Fin 4)))
      (midpointConfig 0 1 unitSquareConfig) ω' ∧
    (stressMatrix ω').rank = 2 ∧
    ¬ IsFrameworkStress ((⊤ : SimpleGraph (Fin 4)).zeroExtension ({2} : Set (Fin 4))) ω' := by
  intro ω'
  have h01 : unitSquareCauchyStress 0 1 ≠ 0 := by simp [unitSquareCauchyStress_def]
  refine ⟨?_, isEquilibriumStress_unitSquareCauchyStress.oneExtensionStress 0 1 {2}, ?_, ?_⟩
  · intro h0; have hv := congr_fun (congr_fun h0 none) (some 0)
    simp [ω', unitSquareCauchyStress_def] at hv
  · rw [isFrameworkStress_unitSquareCauchyStress.rank_stressMatrix_oneExtensionStress h01,
      rank_stressMatrix_unitSquareCauchyStress]
  · intro hfs
    have hv := hfs.eq_zero_of_not_adj
      (show ¬ ((⊤ : SimpleGraph (Fin 4)).zeroExtension ({2} : Set (Fin 4))).Adj none (some 0) by
        simp)
    simp [ω', unitSquareCauchyStress_def] at hv
end OneExtensionStressWitness
end EuclideanGeometry
