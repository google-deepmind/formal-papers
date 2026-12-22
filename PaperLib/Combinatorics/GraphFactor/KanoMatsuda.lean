module

public import PaperLib.Combinatorics.GraphFactor.PartialParityFactor
public import PaperLib.Combinatorics.GraphFactor.PartialParityClamping
public import PaperLib.Combinatorics.GraphFactor.KanoMatsudaBlowup
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Kano–Matsuda Characterization of Partial Parity $(g, f)$-Factors

This module completes the proof of the Kano–Matsuda partial parity $(g, f)$-factor theorem. Given
a finite simple graph $G = (V, E)$, a parity-constrained subset $W \subseteq V$, and integer degree
bounds $g, f : V \to \mathbb{Z}$ with $g \le f$ on $V$ and $g \equiv f \pmod{2}$ on $W$, it
proves that every optimal Tutte violator of the Kano–Matsuda blow-up graph $G^*$ yields disjoint
subsets $A, B \subseteq V$ with $\delta_G(A, B) < 0$. Combining Tutte's $1$-factor theorem with
the blow-up projection (`PaperLib.Combinatorics.GraphFactor.KanoMatsudaBlowup`), the clamping
reduction (`PaperLib.Combinatorics.GraphFactor.PartialParityClamping`), and the necessity
theorem (`PaperLib.Combinatorics.GraphFactor.PartialParityFactor`) establishes the full
Kano–Matsuda equivalence under standard Lean axioms.

## Main declarations

- `SimpleGraph.exists_partialParityDelta_lt_zero_of_forall_not_isPerfectMatching`: reduction from
  nonexistence of a perfect matching in $G^*$ to $\delta_G(A, B) < 0$.
- `SimpleGraph.hasPartialParityFactor_of_clamped_forall_partialParityDelta_nonneg`: Kano–Matsuda
  sufficiency criterion for clamped natural bounds $0 \le g \le f \le d_G$.
- `SimpleGraph.hasPartialParityFactor_iff_forall_partialParityDelta_nonneg`: full Kano–Matsuda
  characterization of partial parity $(g, f)$-factors for integer bounds $g \le f$ with
  $g \equiv f \pmod{2}$ on $W$.
- Concrete positive and negative witnesses on `Fin 3`.

## References

* Yuping Gao, Songling Shan, Gexin Yu, *A sufficient condition for a hypergraph to have a
  Berge-$k$-factor*, arXiv:2304.14172 (2023) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

section Helpers

private theorem ncard_le_two_of_forall_triple {α : Type*} {s : Set α} (hs : s.Finite)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a = b ∨ a = c ∨ b = c) : s.ncard ≤ 2 := by
  by_contra hgt; push Not at hgt
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := s) (by omega)
  have := Set.ncard_sdiff_singleton_add_one ha hs
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := s \ {a}) (by omega)
  have := Set.ncard_sdiff_singleton_add_one (s := s \ {a}) hb hs.sdiff
  obtain ⟨c, ⟨hc, hca⟩, hcb⟩ := Set.nonempty_of_ncard_ne_zero (s := (s \ {a}) \ {b}) (by omega)
  rcases h a ha b hb.1 c hc with rfl | rfl | rfl; exacts [hb.2 rfl, hca rfl, hcb rfl]

private theorem deleteVerts_top_coe_adj {W : Type*} {H : SimpleGraph W} {U : Set W}
    {a b : ((⊤ : H.Subgraph).deleteVerts U).verts} :
    ((⊤ : H.Subgraph).deleteVerts U).coe.Adj a b ↔ H.Adj a.val b.val := by
  change ((⊤ : H.Subgraph).deleteVerts U).Adj a.val b.val ↔ H.Adj a.val b.val
  rw [Subgraph.deleteVerts_adj]
  exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj, fun h ↦ ⟨Set.mem_univ _, a.property.2, Set.mem_univ _,
      b.property.2, h⟩⟩

private theorem mem_supp_of_adj {W : Type*} {H : SimpleGraph W} {C : H.ConnectedComponent}
    {x y : W} (hx : x ∈ C.supp) (hxy : H.Adj x y) : y ∈ C.supp :=
  (ConnectedComponent.mem_supp_iff _ _).mpr <|
    (ConnectedComponent.sound hxy.reachable).symm.trans
      ((ConnectedComponent.mem_supp_iff _ _).mp hx)

private theorem mem_supp_of_reachable {W : Type*} {H : SimpleGraph W}
    {C : H.ConnectedComponent} {x y : W} (hx : x ∈ C.supp) (hxy : H.Reachable x y) :
    y ∈ C.supp :=
  (ConnectedComponent.mem_supp_iff _ _).mpr <|
    (ConnectedComponent.sound hxy).symm.trans ((ConnectedComponent.mem_supp_iff _ _).mp hx)

private theorem sum_modEq_two {α : Type*} (s : Finset α) {a b : α → ℤ}
    (h : ∀ x ∈ s, a x ≡ b x [ZMOD 2]) : ∑ x ∈ s, a x ≡ ∑ x ∈ s, b x [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x s)).add (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy))

private def deleteVertsInclHom {W : Type*} (H : SimpleGraph W) (U : Set W) (x : W) :
    ((⊤ : H.Subgraph).deleteVerts U).coe →g ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe where
  toFun y := ⟨y.val, ⟨Set.mem_univ _, fun hy ↦ y.property.2 hy.1⟩⟩
  map_rel' hadj :=
    (deleteVerts_top_coe_adj (U := U \ {x})).mpr ((deleteVerts_top_coe_adj (U := U)).mp hadj)

private theorem deleteVertsInclHom_injective {W : Type*} (H : SimpleGraph W) (U : Set W) (x : W) :
    Function.Injective (deleteVertsInclHom H U x) := fun _ _ hab ↦
  Subtype.ext (congrArg (fun z : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts ↦ z.val) hab)

private theorem supp_map_deleteVertsInclHom {W : Type*} {H : SimpleGraph W} {U : Set W} {x : W}
    {C : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent}
    (hCN : ¬ ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.val) :
    (C.map (deleteVertsInclHom H U x)).supp = deleteVertsInclHom H U x '' C.supp := by
  let ι := deleteVertsInclHom H U x
  have hwalk : ∀ {a z : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts},
      ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.Walk a z →
      (∃ y, y ∈ C.supp ∧ a = ι y) → ∃ y', y' ∈ C.supp ∧ z = ι y' := by
    intro a z p; induction p with
    | nil => exact id
    | @cons a b z hab _ ih =>
      rintro ⟨y, hyC, rfl⟩
      have hb_ne : b.val ≠ x := fun hbx ↦ hCN ⟨y, hyC, by
        have h : H.Adj y.val b.val := (deleteVerts_top_coe_adj (U := U \ {x})).mp hab
        rw [hbx] at h; exact h.symm⟩
      exact ih ⟨⟨b.val, ⟨Set.mem_univ _, fun hbU ↦ b.property.2 ⟨hbU, hb_ne⟩⟩⟩,
        mem_supp_of_adj hyC ((deleteVerts_top_coe_adj (U := U)).mpr
          ((deleteVerts_top_coe_adj (U := U \ {x})).mp hab)),
        Subtype.ext rfl⟩
  ext z; constructor
  · intro hz; obtain ⟨y, hyC⟩ := C.nonempty_supp
    have hreach : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.Reachable (ι y) z := by
      rw [← ConnectedComponent.eq, (ConnectedComponent.mem_supp_iff _ _).mp hz,
        ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]; rfl
    obtain ⟨p⟩ := hreach; obtain ⟨y', hy'C, rfl⟩ := hwalk p ⟨y, hyC, rfl⟩; exact ⟨y', hy'C, rfl⟩
  · rintro ⟨y, hyC, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]; rfl

private theorem ncard_oddComponents_sdiff_singleton_le
    {W : Type*} [Finite W] {H : SimpleGraph W} {U : Set W} {x : W} (hx : x ∈ U)
    (hOin : (((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents ∩
      {C : ((⊤ : H.Subgraph).deleteVerts U).coe.ConnectedComponent |
        ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.val}).ncard ≤ 2) :
    ((⊤ : H.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
      ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe.oddComponents.ncard + 1 := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let HU := ((⊤ : H.Subgraph).deleteVerts U).coe
  let HU' := ((⊤ : H.Subgraph).deleteVerts (U \ {x})).coe
  let N : Set HU.ConnectedComponent :=
    {C | ∃ y : ((⊤ : H.Subgraph).deleteVerts U).verts, y ∈ C.supp ∧ H.Adj x y.val}
  let ι := deleteVertsInclHom H U x; have hι_inj := deleteVertsInclHom_injective H U x
  let x' : ((⊤ : H.Subgraph).deleteVerts (U \ {x})).verts :=
    ⟨x, ⟨Set.mem_univ _, fun h ↦ h.2 rfl⟩⟩
  let Kx : HU'.ConnectedComponent := HU'.connectedComponentMk x'
  let φ : HU.ConnectedComponent → HU'.ConnectedComponent := ConnectedComponent.map ι
  have hφ_in : ∀ C ∈ N, φ C = Kx := fun C ⟨y, hyC, hxy⟩ ↦ by
    rw [← (ConnectedComponent.mem_supp_iff _ _).mp hyC]
    exact ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr hxy.symm).reachable
  have hφ_ne_Kx : ∀ {C : HU.ConnectedComponent}, C ∉ N → φ C ≠ Kx := fun {C} hCN hEq ↦ by
    have hxmem : x' ∈ (φ C).supp := by rw [hEq, ConnectedComponent.mem_supp_iff]
    rw [supp_map_deleteVertsInclHom hCN] at hxmem; obtain ⟨y, -, hyx⟩ := hxmem
    exact y.property.2 (congrArg Subtype.val hyx ▸ hx)
  have hφ_injOn : Set.InjOn φ Nᶜ := fun C₁ hC₁ C₂ hC₂ hEq ↦ by
    obtain ⟨y, hy₁⟩ := C₁.nonempty_supp
    have hmem : ι y ∈ (φ C₂).supp := by
      rw [← hEq, supp_map_deleteVertsInclHom hC₁]; exact ⟨y, hy₁, rfl⟩
    rw [supp_map_deleteVertsInclHom hC₂] at hmem; obtain ⟨y', hy₂, hyy'⟩ := hmem
    rw [hι_inj hyy'] at hy₂; exact ConnectedComponent.eq_of_common_vertex hy₁ hy₂
  have hKx_supp : Kx.supp = insert x' (⋃ C ∈ N, ι '' C.supp) := by
    ext z; constructor
    · intro hz; by_cases hzx : z = x'; · exact Or.inl hzx
      · refine Or.inr ?_
        let y : ((⊤ : H.Subgraph).deleteVerts U).verts :=
          ⟨z.val, ⟨Set.mem_univ _, fun hzU ↦ z.property.2 ⟨hzU, fun h ↦ hzx (Subtype.ext h)⟩⟩⟩
        let C : HU.ConnectedComponent := HU.connectedComponentMk y
        have hCN : C ∈ N := by_contra fun hnot ↦ hφ_ne_Kx hnot
          (by rw [← (ConnectedComponent.mem_supp_iff _ _).mp hz]; rfl)
        exact Set.mem_biUnion hCN
          ⟨y, (ConnectedComponent.mem_supp_iff C y).mpr rfl, Subtype.ext rfl⟩
    · rintro (rfl | hz); · exact (ConnectedComponent.mem_supp_iff Kx x').mpr rfl
      · obtain ⟨C, hCN, y, hyC, rfl⟩ := Set.mem_iUnion₂.mp hz
        rw [ConnectedComponent.mem_supp_iff, ← hφ_in C hCN,
          ← (ConnectedComponent.mem_supp_iff _ _).mp hyC]; rfl
  let O_out := HU.oddComponents \ N; let O_in := HU.oddComponents ∩ N
  have hHU_split : HU.oddComponents.ncard = O_out.ncard + O_in.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter (Set.toFinite _) (Set.toFinite _),
      Set.sdiff_union_inter]
  have hO_out_le : O_out.ncard ≤ (HU'.oddComponents \ {Kx}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun C : O_out ↦ ⟨φ C.val, ⟨by
        change Odd (φ C.val).supp.ncard
        rw [supp_map_deleteVertsInclHom C.property.2, Set.ncard_image_of_injective _ hι_inj];
            exact C.property.1,
        hφ_ne_Kx C.property.2⟩⟩)
      fun C₁ C₂ hEq ↦ Subtype.ext (hφ_injOn C₁.property.2 C₂.property.2 (congrArg Subtype.val hEq))
  change O_in.ncard ≤ 2 at hOin; by_cases h2 : O_in.ncard ≤ 1
  · have := Set.ncard_le_ncard (Set.sdiff_subset (s := HU'.oddComponents) (t := {Kx}))
      (Set.toFinite _)
    change HU.oddComponents.ncard ≤ HU'.oddComponents.ncard + 1; omega
  · have hO_in_eq2 : O_in.ncard = 2 := by omega
    have hKx_card : Kx.supp.ncard = 1 + ∑ C ∈ N.toFinset, C.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card' Kx.supp, show Kx.supp.toFinset = insert x'
          (N.toFinset.biUnion fun C ↦ (ι '' C.supp).toFinset) from by ext z; simp [hKx_supp],
        Finset.card_insert_of_notMem]
      · rw [Finset.card_biUnion]
        · rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun C _ ↦ ?_
          rw [← Set.ncard_eq_toFinset_card', Set.ncard_image_of_injective _ hι_inj]
        · intro C₁ _ C₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro z hz₁ hz₂; rw [Set.mem_toFinset] at hz₁ hz₂
          obtain ⟨y₁, hy₁, rfl⟩ := hz₁; obtain ⟨y₂, hy₂, hy⟩ := hz₂
          rw [hι_inj hy] at hy₂; exact hne (ConnectedComponent.eq_of_common_vertex hy₁ hy₂)
      · simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_image, not_exists, not_and]
        intro C _ y _ hyx; exact y.property.2 (congrArg Subtype.val hyx ▸ hx)
    have hKx_odd : Kx ∈ HU'.oddComponents := by
      change Odd Kx.supp.ncard; rw [hKx_card]
      have heven_sum : Even (∑ C ∈ N.toFinset, C.supp.ncard) := by
        rw [← Nat.not_odd_iff_even, Finset.odd_sum_iff_odd_card_odd]
        have hfilt : (N.toFinset.filter fun C ↦ Odd C.supp.ncard) = O_in.toFinset := by
          ext C; rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset]
          exact ⟨fun ⟨hNC, hO⟩ ↦ ⟨hO, hNC⟩, fun ⟨hO, hNC⟩ ↦ ⟨hNC, hO⟩⟩
        rw [hfilt, ← Set.ncard_eq_toFinset_card', hO_in_eq2]; decide
      obtain ⟨r, _⟩ := heven_sum; exact ⟨r, by omega⟩
    have := Set.ncard_sdiff_singleton_add_one hKx_odd (Set.toFinite _)
    change HU.oddComponents.ncard ≤ HU'.oddComponents.ncard + 1; omega

end Helpers

section TutteViolatorStructure

variable {V : Type*}

private abbrev KMDelVerts {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) (U : Set (KMBlowupVert G g f extra)) :=
  ((⊤ : (G.kmBlowupGraph W g f extra).Subgraph).deleteVerts U).verts

private abbrev KMDelGraph {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) (U : Set (KMBlowupVert G g f extra)) :=
  ((⊤ : (G.kmBlowupGraph W g f extra).Subgraph).deleteVerts U).coe

private def inHV {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (g f : V → ℕ) (extra : Bool)
    (v : V) : KMBlowupVert G g f extra → Prop
  | .base p | .slack p => p.1 = v
  | _ => False

private def inSFree {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) : KMBlowupVert G g f extra → Prop
  | .slack p => p.1 ∉ W
  | .parity _ => True
  | _ => False

private theorem kmBlowupGraph_adj_inSFree {G : SimpleGraph V} [G.LocallyFinite] {W : Set V}
    {g f : V → ℕ} {extra : Bool} {x y : KMBlowupVert G g f extra}
    (hx : inSFree G W g f extra x) (hy : inSFree G W g f extra y) (hne : x ≠ y) :
    (G.kmBlowupGraph W g f extra).Adj x y := by
  cases x <;> cases y <;> simp only [inSFree] at hx hy
  · rw [kmBlowupGraph_adj_slack_slack]
    exact ⟨fun heq ↦ hne (congrArg KMBlowupVert.slack heq), Or.inr ⟨hx, hy⟩⟩
  · rw [kmBlowupGraph_adj_slack_parity]; exact hx
  · rw [kmBlowupGraph_adj_parity_slack]; exact hy
  · refine (hne (congrArg KMBlowupVert.parity (Fin.ext ?_))).elim
    have : (if extra then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega

private theorem kmBlowupGraph_adj_inHV_dart {G : SimpleGraph V} [G.LocallyFinite] {W : Set V}
    {g f : V → ℕ} {extra : Bool} {v : V} {x : KMBlowupVert G g f extra} {d : G.Dart}
    (hx : inHV G g f extra v x) (hd : d.fst = v) :
    (G.kmBlowupGraph W g f extra).Adj x (.dart d) := by
  cases x <;> simp only [inHV] at hx
  · rw [kmBlowupGraph_adj_base_dart]; exact hd.trans hx.symm
  · rw [kmBlowupGraph_adj_slack_dart]; exact hd.trans hx.symm

private def isOptimalViolator {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (W : Set V)
    (g f : V → ℕ) (extra : Bool) (U : Finset (KMBlowupVert G g f extra)) : Prop :=
  ∀ x ∈ U, ¬ ({C : (KMDelGraph G W g f extra (U : Set _)).ConnectedComponent |
    ∃ y, y ∈ C.supp ∧ (G.kmBlowupGraph W g f extra).Adj x y.val}).ncard ≤ 2

private theorem exists_optimal_tutteViolator_kmBlowupGraph [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (W : Set V) (g f : V → ℕ)
    (hgf : ∀ v, g v ≤ f v) (hfdeg : ∀ v, f v ≤ G.degree v)
    (hnoPM : ∀ M : (G.kmBlowupGraph W g f (decide (Odd (∑ v : V, g v)))).Subgraph,
      ¬ M.IsPerfectMatching) :
    ∃ U : Finset (KMBlowupVert G g f (decide (Odd (∑ v : V, g v)))),
      (G.kmBlowupGraph W g f (decide (Odd (∑ v : V, g v)))).IsTutteViolator (U : Set _) ∧
      isOptimalViolator G W g f (decide (Odd (∑ v : V, g v))) U := by
  classical
  let extra := decide (Odd (∑ v : V, g v))
  let G' := G.kmBlowupGraph W g f extra; let V' := KMBlowupVert G g f extra
  obtain ⟨U₀, hU₀⟩ :=
    SimpleGraph.exists_isTutteViolator hnoPM (even_card_kmBlowupVert G g f hgf hfdeg)
  let violDiff (S : Finset V') : ℤ :=
    ((((⊤ : G'.Subgraph).deleteVerts (S : Set V')).coe.oddComponents.ncard : ℤ) - (S.card : ℤ))
  let violators : Finset (Finset V') := Finset.univ.filter fun S ↦ 1 ≤ violDiff S
  have hU₀_mem : U₀.toFinset ∈ violators := by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    change (U₀ : Set V').ncard < _ at hU₀
    rw [Set.ncard_eq_toFinset_card' U₀] at hU₀
    dsimp only [violDiff]; rw [Set.coe_toFinset]; omega
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ :=
    Finset.exists_max_image violators violDiff ⟨U₀.toFinset, hU₀_mem⟩
  let maxViolators : Finset (Finset V') := violators.filter fun S ↦ violDiff S = violDiff U₁
  obtain ⟨U, hU_mem, hU_min⟩ :=
    Finset.exists_min_image maxViolators Finset.card ⟨U₁, Finset.mem_filter.mpr ⟨hU₁_mem, rfl⟩⟩
  have hU_ge1 : 1 ≤ violDiff U := (Finset.mem_filter.mp (Finset.mem_filter.mp hU_mem).1).2
  have hU_viol : G'.IsTutteViolator (U : Set V') := by
    change (U : Set V').ncard < _; rw [Set.ncard_coe_finset]
    dsimp only [violDiff] at hU_ge1; omega
  refine ⟨U, hU_viol, fun x hx hN ↦ ?_⟩
  have hOin : (((⊤ : G'.Subgraph).deleteVerts (U : Set V')).coe.oddComponents ∩
      {C | ∃ y, y ∈ C.supp ∧ G'.Adj x y.val}).ncard ≤ 2 :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans hN
  have hcoe : ((U.erase x : Finset V') : Set V') = (U : Set V') \ {x} := by ext z; simp
  have hle := ncard_oddComponents_sdiff_singleton_le (H := G') (U := (U : Set V')) hx hOin
  have hcard := Finset.card_erase_add_one hx
  have hge : violDiff U ≤ violDiff (U.erase x) := by dsimp only [violDiff]; rw [hcoe]; omega
  have herase_viol : U.erase x ∈ violators :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hU_ge1 hge⟩
  have hmin := hU_min (U.erase x) (Finset.mem_filter.mpr ⟨herase_viol,
    le_antisymm (hU₁_max _ herase_viol) ((Finset.mem_filter.mp hU_mem).2 ▸ hge)⟩)
  omega

private theorem absurd_of_two_bucket_neighbor [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {W : Set V} {g f : V → ℕ} {extra : Bool} {U : Finset (KMBlowupVert G g f extra)}
    (hopt : isOptimalViolator G W g f extra U) {x : KMBlowupVert G g f extra} (hx : x ∈ U)
    (P Q : KMDelVerts G W g f extra (U : Set _) → Prop)
    (hcov : ∀ y : KMDelVerts G W g f extra (U : Set _),
      (G.kmBlowupGraph W g f extra).Adj x y.val → P y ∨ Q y)
    (hP : ∀ y₁ y₂, P y₁ → P y₂ →
      (KMDelGraph G W g f extra (U : Set _)).connectedComponentMk y₁ =
      (KMDelGraph G W g f extra (U : Set _)).connectedComponentMk y₂)
    (hQ : ∀ y₁ y₂, Q y₁ → Q y₂ →
      (KMDelGraph G W g f extra (U : Set _)).connectedComponentMk y₁ =
      (KMDelGraph G W g f extra (U : Set _)).connectedComponentMk y₂) : False := by
  apply hopt x hx; refine ncard_le_two_of_forall_triple (Set.toFinite _) ?_
  rintro C₁ ⟨y₁, hy₁C, hy₁⟩ C₂ ⟨y₂, hy₂C, hy₂⟩ C₃ ⟨y₃, hy₃C, hy₃⟩
  rw [← (ConnectedComponent.mem_supp_iff C₁ y₁).mp hy₁C,
    ← (ConnectedComponent.mem_supp_iff C₂ y₂).mp hy₂C,
    ← (ConnectedComponent.mem_supp_iff C₃ y₃).mp hy₃C]
  by_cases p1 : P y₁ <;> by_cases p2 : P y₂
  · exact Or.inl (hP y₁ y₂ p1 p2)
  · by_cases p3 : P y₃; exacts [Or.inr (Or.inl (hP y₁ y₃ p1 p3)),
      Or.inr (Or.inr (hQ y₂ y₃ ((hcov y₂ hy₂).resolve_left p2) ((hcov y₃ hy₃).resolve_left p3)))]
  · by_cases p3 : P y₃; exacts [Or.inr (Or.inr (hP y₂ y₃ p2 p3)),
      Or.inr (Or.inl (hQ y₁ y₃ ((hcov y₁ hy₁).resolve_left p1) ((hcov y₃ hy₃).resolve_left p3)))]
  · exact Or.inl (hQ y₁ y₂ ((hcov y₁ hy₁).resolve_left p1) ((hcov y₂ hy₂).resolve_left p2))

private theorem parity_notMem_U [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {W : Set V} {g f : V → ℕ} {extra : Bool} {U : Finset (KMBlowupVert G g f extra)}
    (hopt : isOptimalViolator G W g f extra U)
    (i : Fin (if extra then 1 else 0)) : (.parity i : KMBlowupVert G g f extra) ∉ U := fun hi ↦
  absurd_of_two_bucket_neighbor hopt hi (fun y ↦ inSFree G W g f extra y.val) (fun _ ↦ False)
    (fun y hy ↦ Or.inl (by cases hy1 : y.val with
      | base _ | dart _ | parity _ => rw [hy1] at hy; simp at hy
      | slack _ => rw [hy1, kmBlowupGraph_adj_parity_slack] at hy; exact hy))
    (fun y₁ y₂ h1 h2 ↦ by
      by_cases h12 : y₁ = y₂; · rw [h12]
      · exact ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
          (kmBlowupGraph_adj_inSFree h1 h2 (Subtype.val_injective.ne h12))).reachable)
    (fun _ _ h _ ↦ h.elim)

private theorem dart_notMem_U_of_exists_notMem [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {W : Set V} {g f : V → ℕ} {extra : Bool} {U : Finset (KMBlowupVert G g f extra)}
    (hopt : isOptimalViolator G W g f extra U) {v : V} {d₀ : G.Dart} (hd₀ : d₀.fst = v)
    (hd₀_not : (.dart d₀ : KMBlowupVert G g f extra) ∉ U)
    {d : G.Dart} (hd : d.fst = v) : (.dart d : KMBlowupVert G g f extra) ∉ U := by
  intro hdU; let HU := KMDelGraph G W g f extra (U : Set _)
  let z₀ : KMDelVerts G W g f extra (U : Set _) := ⟨.dart d₀, ⟨Set.mem_univ _, hd₀_not⟩⟩
  refine absurd_of_two_bucket_neighbor hopt hdU (fun y ↦ y.val = .dart d.symm)
    (fun y ↦ HU.connectedComponentMk y = HU.connectedComponentMk z₀)
    (fun y hy ↦ by cases hy1 : y.val with
      | dart _ => rw [hy1, kmBlowupGraph_adj_dart_dart] at hy; exact Or.inl (congrArg _ hy)
      | parity _ => rw [hy1] at hy; simp at hy
      | base _ =>
        rw [hy1, kmBlowupGraph_adj_dart_base] at hy
        exact Or.inr (ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
          (kmBlowupGraph_adj_inHV_dart (by rw [hy1]; exact hy.symm.trans hd) hd₀)).reachable)
      | slack _ =>
        rw [hy1, kmBlowupGraph_adj_dart_slack] at hy
        exact Or.inr (ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
          (kmBlowupGraph_adj_inHV_dart (by rw [hy1]; exact hy.symm.trans hd) hd₀)).reachable))
    (fun _ _ h1 h2 ↦ congrArg HU.connectedComponentMk (Subtype.ext (h1.trans h2.symm)))
    (fun _ _ h1 h2 ↦ h1.trans h2.symm)

private theorem slack_notMem_U_of_darts_same_comp [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {W : Set V} {g f : V → ℕ} {extra : Bool}
    {U : Finset (KMBlowupVert G g f extra)} (hopt : isOptimalViolator G W g f extra U)
    {p : Σ v : V, Fin (f v - g v)} (hpU : (.slack p : KMBlowupVert G g f extra) ∈ U)
    (hd_same : ∀ y₁ y₂ : KMDelVerts G W g f extra (U : Set _),
      (∃ d : G.Dart, d.fst = p.1 ∧ y₁.val = .dart d) →
      (∃ d : G.Dart, d.fst = p.1 ∧ y₂.val = .dart d) →
      (KMDelGraph G W g f extra (U : Set _)).connectedComponentMk y₁ =
      (KMDelGraph G W g f extra (U : Set _)).connectedComponentMk y₂) : False := by
  by_cases hvW : p.1 ∈ W
  · refine absurd_of_two_bucket_neighbor hopt hpU
      (fun y ↦ ∃ d : G.Dart, d.fst = p.1 ∧ y.val = .dart d)
      (fun y ↦ ∃ q : Σ v : V, Fin (f v - g v), y.val = .slack q ∧ q.1 = p.1)
      (fun y hy ↦ by cases hy1 : y.val with
        | base _ => rw [hy1] at hy; simp at hy
        | parity _ => rw [hy1, kmBlowupGraph_adj_slack_parity] at hy; exact (hy hvW).elim
        | dart d => rw [hy1, kmBlowupGraph_adj_slack_dart] at hy; exact Or.inl ⟨d, hy, rfl⟩
        | slack q =>
          rw [hy1, kmBlowupGraph_adj_slack_slack] at hy
          rcases hy.2 with ⟨_, hpq⟩ | ⟨hnW, _⟩
          exacts [Or.inr ⟨q, rfl, hpq.symm⟩, (hnW hvW).elim])
      hd_same (fun y₁ y₂ ⟨q₁, h1, hp1⟩ ⟨q₂, h2, hp2⟩ ↦ by
        by_cases h12 : y₁ = y₂; · rw [h12]
        · refine ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr ?_).reachable
          rw [h1, h2, kmBlowupGraph_adj_slack_slack]
          exact ⟨fun heq ↦ h12 (Subtype.ext (h1.trans (by rw [heq, h2]))),
            Or.inl ⟨hp1.symm ▸ hvW, hp1.trans hp2.symm⟩⟩)
  · refine absurd_of_two_bucket_neighbor hopt hpU
      (fun y ↦ ∃ d : G.Dart, d.fst = p.1 ∧ y.val = .dart d) (fun y ↦ inSFree G W g f extra y.val)
      (fun y hy ↦ by cases hy1 : y.val with
        | base _ => rw [hy1] at hy; simp at hy
        | parity _ => exact Or.inr (by simp [inSFree])
        | dart d => rw [hy1, kmBlowupGraph_adj_slack_dart] at hy; exact Or.inl ⟨d, hy, rfl⟩
        | slack q =>
          rw [hy1, kmBlowupGraph_adj_slack_slack] at hy
          rcases hy.2 with ⟨hw, _⟩ | ⟨_, hqW⟩
          exacts [(hvW hw).elim, Or.inr (by simp [inSFree, hqW])])
      hd_same (fun y₁ y₂ h1 h2 ↦ by
        by_cases h12 : y₁ = y₂; · rw [h12]
        · exact ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
            (kmBlowupGraph_adj_inSFree h1 h2 (Subtype.val_injective.ne h12))).reachable)

private theorem inHV_notMem_U_of_forall_dart_mem [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {W : Set V} {g f : V → ℕ} {extra : Bool} {U : Finset (KMBlowupVert G g f extra)}
    (hopt : isOptimalViolator G W g f extra U)
    {v : V} (hd : ∀ d : G.Dart, d.fst = v → (.dart d : KMBlowupVert G g f extra) ∈ U)
    {x : KMBlowupVert G g f extra} (hx : inHV G g f extra v x) : x ∉ U := by
  intro hxU; cases x with
  | dart _ | parity _ => exact False.elim hx
  | base _ =>
    refine absurd_of_two_bucket_neighbor hopt hxU (fun _ ↦ False) (fun _ ↦ False)
      (fun y hy ↦ by cases hy1 : y.val with
        | base _ | slack _ | parity _ => rw [hy1] at hy; simp at hy
        | dart d =>
          rw [hy1, kmBlowupGraph_adj_base_dart] at hy
          exact (y.property.2 (hy1 ▸ hd d (hy.trans hx))).elim)
      (fun _ _ h _ ↦ h.elim) (fun _ _ h _ ↦ h.elim)
  | slack _ =>
    simp only [inHV] at hx; subst hx
    exact slack_notMem_U_of_darts_same_comp hopt hxU fun y₁ _ ⟨d, hfst, hy1⟩ _ ↦
      (y₁.property.2 (hy1 ▸ hd d hfst)).elim

private theorem inHV_notMem_U_of_forall_dart_notMem [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {W : Set V} {g f : V → ℕ} {extra : Bool}
    {U : Finset (KMBlowupVert G g f extra)} (hopt : isOptimalViolator G W g f extra U)
    {h₀ : KMBlowupVert G g f extra} {v : V} (hh₀ : inHV G g f extra v h₀) (hh₀_not : h₀ ∉ U)
    {x : KMBlowupVert G g f extra} (hx : inHV G g f extra v x) : x ∉ U := by
  intro hxU; let HU := KMDelGraph G W g f extra (U : Set _)
  let z₀ : KMDelVerts G W g f extra (U : Set _) := ⟨h₀, ⟨Set.mem_univ _, hh₀_not⟩⟩
  have hcomp : ∀ y : KMDelVerts G W g f extra (U : Set _), ∀ d : G.Dart, d.fst = v →
      y.val = .dart d → HU.connectedComponentMk y = HU.connectedComponentMk z₀ := fun y d hfst hy ↦
    ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
      (by rw [hy]; exact (kmBlowupGraph_adj_inHV_dart hh₀ hfst).symm)).reachable
  cases x with
  | dart _ | parity _ => exact False.elim hx
  | base _ =>
    refine absurd_of_two_bucket_neighbor hopt hxU
      (fun y ↦ HU.connectedComponentMk y = HU.connectedComponentMk z₀) (fun _ ↦ False)
      (fun y hy ↦ by cases hy1 : y.val with
        | base _ | slack _ | parity _ => rw [hy1] at hy; simp at hy
        | dart d =>
          rw [hy1, kmBlowupGraph_adj_base_dart] at hy; exact Or.inl (hcomp y d (hy.trans hx) hy1))
      (fun _ _ h1 h2 ↦ h1.trans h2.symm) (fun _ _ h _ ↦ h.elim)
  | slack _ =>
    simp only [inHV] at hx; subst hx
    exact slack_notMem_U_of_darts_same_comp hopt hxU fun y₁ y₂ ⟨d₁, h1, hy1⟩ ⟨d₂, h2, hy2⟩ ↦
      (hcomp y₁ d₁ h1 hy1).trans (hcomp y₂ d₂ h2 hy2).symm

private def dartSigmaEquiv (G : SimpleGraph V) : G.Dart ≃ Σ v : V, G.neighborSet v where
  toFun d := ⟨d.fst, d.snd, d.adj⟩
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instFintypeDart [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] :
    Fintype G.Dart := Fintype.ofEquiv _ (dartSigmaEquiv G).symm

private theorem card_dart_filter_fst_eq [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    (by classical exact (Finset.univ.filter fun d : G.Dart ↦ d.fst = v).card) = G.degree v := by
  classical
  let e : {d : G.Dart // d.fst = v} ≃ G.neighborSet v :=
    { toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, hd ▸ d.adj⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨(v, w), hw⟩, rfl⟩
      left_inv := fun ⟨_, hd⟩ ↦ Subtype.ext (Dart.ext _ _ (Prod.ext hd.symm rfl))
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, G.card_neighborSet_eq_degree]

private theorem card_dart_filter_fst_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (S : Finset V) :
    (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ S).card = ∑ v ∈ S, G.degree v := by
  classical
  rw [show (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ S) =
      S.biUnion fun v ↦ Finset.univ.filter fun d : G.Dart ↦ d.fst = v from by ext d; simp,
    Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun v _ ↦ by convert card_dart_filter_fst_eq G v
  · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact huv (h1.symm.trans h2)

private theorem card_dart_filter_fst_snd_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (B S : Finset V) :
    (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ S).card = G.crossEdgeCount B S := by
  classical
  rw [crossEdgeCount_eq_sum_neighborFinset, show
      (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ S) =
        B.biUnion fun v ↦ Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.snd ∈ S from by
      ext d; simp,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    let e : {d : G.Dart // d ∈ Finset.univ.filter fun d : G.Dart ↦ d.fst = v ∧ d.snd ∈ S} ≃
        {w : V // w ∈ G.neighborFinset v ∩ S} :=
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hd.1 ▸ d.adj), hd.2⟩⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨⟨(v, w), (G.mem_neighborFinset _ _).mp
          (Finset.mem_inter.mp hw).1⟩, by simpa using (Finset.mem_inter.mp hw).2⟩
        left_inv := fun ⟨_, hd⟩ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          exact Subtype.ext (Dart.ext _ _ (Prod.ext hd.1.symm rfl))
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, ← Fintype.card_coe]; exact Fintype.card_congr e
  · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact huv (h1.1.symm.trans h2.1)

private theorem add_two_le_oddComponents_of_isTutteViolator_of_even {W : Type*} [Finite W]
    {H : SimpleGraph W} {U : Finset W}
    (heven : Even (Nat.card W)) (hU : H.IsTutteViolator (U : Set W)) :
    U.card + 2 ≤ ((⊤ : H.Subgraph).deleteVerts (U : Set W)).coe.oddComponents.ncard := by
  have : Fintype W := Fintype.ofFinite W
  let HU := ((⊤ : H.Subgraph).deleteVerts (U : Set W)).coe
  change U.card + 2 ≤ HU.oddComponents.ncard
  have hodd_iff := odd_ncard_oddComponents HU
  have hverts : ((⊤ : H.Subgraph).deleteVerts (U : Set W)).verts = (U : Set W)ᶜ := by ext x; simp
  have hsum_card : Nat.card ((⊤ : H.Subgraph).deleteVerts (U : Set W)).verts + U.card =
      Nat.card W := by
    rw [hverts, Nat.card_coe_set_eq, ← Set.ncard_coe_finset U, add_comm,
      Set.ncard_add_ncard_compl (U : Set W)]
  have hlt : U.card < HU.oddComponents.ncard := by
    change (U : Set W).ncard < _ at hU; rwa [Set.ncard_coe_finset] at hU
  obtain ⟨m, hm⟩ := heven; rcases Nat.even_or_odd U.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hnot : ¬ Odd HU.oddComponents.ncard := by
      rw [hodd_iff, Nat.not_odd_iff_even]; exact ⟨m - k, by omega⟩
    obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.mp hnot; omega
  · obtain ⟨r, hr⟩ := hodd_iff.mpr ⟨m - k - 1, by omega⟩; omega

private theorem notMem_A_of_slack_mem_oddComponent {G : SimpleGraph V}
    [G.LocallyFinite] {W : Set V} {g f : V → ℕ} {extra : Bool}
    (hgf : ∀ v, g v ≤ f v) (hmod : ∀ v ∈ W, (g v : ℤ) ≡ (f v : ℤ) [ZMOD 2])
    {U : Finset (KMBlowupVert G g f extra)}
    {K : (KMDelGraph G W g f extra (U : Set _)).ConnectedComponent}
    (hKodd : K ∈ (KMDelGraph G W g f extra (U : Set _)).oddComponents)
    {v : V} {j : Fin (f v - g v)} (hvW : v ∈ W)
    {h} (hz : (⟨.slack ⟨v, j⟩, h⟩ : KMDelVerts G W g f extra (U : Set _)) ∈ K.supp)
    (hdU : ∀ d : G.Dart, d.fst = v → (.dart d : KMBlowupVert G g f extra) ∈ U)
    (hHU : ∀ j' : Fin (f v - g v), (.slack ⟨v, j'⟩ : KMBlowupVert G g f extra) ∉ U) : False := by
  let HU := KMDelGraph G W g f extra (U : Set _)
  have hK_walk : ∀ z' ∈ K.supp, ∃ j' : Fin (f v - g v), z'.val = .slack ⟨v, j'⟩ := fun z' hz' ↦ by
    obtain ⟨pw⟩ := ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff K _).mp hz).trans
      ((ConnectedComponent.mem_supp_iff K z').mp hz').symm)
    have hind : ∀ {a b : KMDelVerts G W g f extra (U : Set _)}, HU.Walk a b →
        (∃ j₁, a.val = .slack ⟨v, j₁⟩) → ∃ j₂, b.val = .slack ⟨v, j₂⟩ := by
      intro a b pw_w; induction pw_w with
      | nil => exact id
      | @cons a m b ham _ ih =>
        rintro ⟨j₁, ha1⟩; apply ih
        have hadj := deleteVerts_top_coe_adj.mp ham; rw [ha1] at hadj
        rcases m with ⟨mval, hm⟩; cases mval with
        | base _ => simp at hadj
        | parity _ => simp only [kmBlowupGraph_adj_slack_parity] at hadj; exact (hadj hvW).elim
        | dart d => simp only [kmBlowupGraph_adj_slack_dart] at hadj; exact (hm.2 (hdU d hadj)).elim
        | slack q =>
          simp only [kmBlowupGraph_adj_slack_slack] at hadj; rcases q with ⟨u, j₂⟩
          obtain rfl : u = v := by
            rcases hadj.2 with ⟨_, hu⟩ | ⟨hnW, _⟩; exacts [hu.symm, (hnW hvW).elim]
          exact ⟨j₂, rfl⟩
    exact hind pw ⟨j, rfl⟩
  have hK_all : ∀ j' : Fin (f v - g v),
      ∃ h', (⟨.slack ⟨v, j'⟩, h'⟩ : KMDelVerts G W g f extra (U : Set _)) ∈ K.supp := by
    intro j'; refine ⟨⟨Set.mem_univ _, hHU j'⟩, ?_⟩
    by_cases hj' : j' = j; · subst hj'; exact hz
    · refine mem_supp_of_adj hz (deleteVerts_top_coe_adj.mpr ?_)
      rw [kmBlowupGraph_adj_slack_slack]
      exact ⟨fun heq ↦ hj' (eq_of_heq (Sigma.mk.inj heq).2).symm, Or.inl ⟨hvW, rfl⟩⟩
  let e : K.supp ≃ Fin (f v - g v) :=
    { toFun := fun ⟨z', hz'⟩ ↦ (hK_walk z' hz').choose
      invFun := fun j' ↦ ⟨⟨.slack ⟨v, j'⟩, (hK_all j').choose⟩, (hK_all j').choose_spec⟩
      left_inv := fun ⟨_, hz'⟩ ↦ Subtype.ext (Subtype.ext ((hK_walk _ hz').choose_spec.symm))
      right_inv := fun j' ↦ (eq_of_heq (Sigma.mk.inj
        (KMBlowupVert.slack.inj (hK_walk _ (hK_all j').choose_spec).choose_spec)).2).symm }
  have hcard_eq : K.supp.ncard = f v - g v := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨r, _⟩ := (hmod v hvW).dvd; have := hgf v
  have heven : Even (f v - g v) := ⟨r.toNat, by omega⟩
  change Odd K.supp.ncard at hKodd; rw [hcard_eq] at hKodd
  exact (Nat.not_odd_iff_even.mpr heven) hKodd

private theorem not_both_inHV_mem_U_of_dart_mem_oddComponent {G : SimpleGraph V}
    [G.LocallyFinite] {W : Set V} {g f : V → ℕ} {extra : Bool}
    {U : Finset (KMBlowupVert G g f extra)}
    {K : (KMDelGraph G W g f extra (U : Set _)).ConnectedComponent}
    (hKodd : K ∈ (KMDelGraph G W g f extra (U : Set _)).oddComponents)
    {d : G.Dart} {h₁ h₂}
    (hz : (⟨.dart d, h₁⟩ : KMDelVerts G W g f extra (U : Set _)) ∈ K.supp)
    (hdsymm : (⟨.dart d.symm, h₂⟩ : KMDelVerts G W g f extra (U : Set _)) ∈ K.supp)
    (hB₁ : ∀ x, inHV G g f extra d.fst x → x ∈ U)
    (hB₂ : ∀ x, inHV G g f extra d.snd x → x ∈ U) : False := by
  let HU := KMDelGraph G W g f extra (U : Set _)
  have hK_sub : ∀ z' ∈ K.supp, z'.val = .dart d ∨ z'.val = .dart d.symm := fun z' hz' ↦ by
    obtain ⟨pw⟩ := ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff K _).mp hz).trans
      ((ConnectedComponent.mem_supp_iff K z').mp hz').symm)
    have hind : ∀ {a b : KMDelVerts G W g f extra (U : Set _)}, HU.Walk a b →
        (a.val = .dart d ∨ a.val = .dart d.symm) → b.val = .dart d ∨ b.val = .dart d.symm := by
      intro a b pw_w; induction pw_w with
      | nil => exact id
      | @cons a m b ham _ ih =>
        intro ha; apply ih; have hadj := deleteVerts_top_coe_adj.mp ham; rcases m with ⟨mval, hm⟩
        rcases ha with ha | ha
        · rw [ha] at hadj; cases mval with
          | parity _ => simp at hadj
          | base p =>
            simp only [kmBlowupGraph_adj_dart_base] at hadj
            exact (hm.2 ((hadj ▸ hB₁) _ rfl)).elim
          | slack p =>
            simp only [kmBlowupGraph_adj_dart_slack] at hadj
            exact (hm.2 ((hadj ▸ hB₁) _ rfl)).elim
          | dart _ => simp only [kmBlowupGraph_adj_dart_dart] at hadj; subst hadj; exact Or.inr rfl
        · rw [ha] at hadj; cases mval with
          | parity _ => simp at hadj
          | base p =>
            simp only [kmBlowupGraph_adj_dart_base] at hadj
            have hfst : d.snd = p.1 := hadj; exact (hm.2 ((hfst ▸ hB₂) _ rfl)).elim
          | slack p =>
            simp only [kmBlowupGraph_adj_dart_slack] at hadj
            have hfst : d.snd = p.1 := hadj; exact (hm.2 ((hfst ▸ hB₂) _ rfl)).elim
          | dart _ => simp only [kmBlowupGraph_adj_dart_dart] at hadj; subst hadj; simp
    exact hind pw (Or.inl rfl)
  have himg : Subtype.val '' K.supp = {(.dart d : KMBlowupVert G g f extra), .dart d.symm} := by
    ext y; refine ⟨fun ⟨z', hz', h⟩ ↦ h ▸ hK_sub z' hz', ?_⟩
    rintro (rfl | rfl); exacts [⟨_, hz, rfl⟩, ⟨_, hdsymm, rfl⟩]
  have hcard_eq : K.supp.ncard = 2 := by
    rw [← Set.ncard_image_of_injective K.supp Subtype.val_injective, himg]
    exact Set.ncard_pair (fun h ↦ d.symm_ne (KMBlowupVert.dart.inj h).symm)
  change Odd K.supp.ncard at hKodd; rw [hcard_eq] at hKodd; exact absurd hKodd (by decide)

private noncomputable def kmCompVertsAB [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (A B : Set V)
    (C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent) : Finset V :=
  (Set.toFinite C.supp).toFinset.image Subtype.val

private theorem mem_kmCompVertsAB_iff [Finite V] [DecidableEq V] {G : SimpleGraph V} {A B : Set V}
    {C : ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).coe.ConnectedComponent} {v : V} :
    v ∈ kmCompVertsAB G A B C ↔
      ∃ h : v ∈ ((⊤ : G.Subgraph).deleteVerts (A ∪ B)).verts, ⟨v, h⟩ ∈ C.supp := by
  simp only [kmCompVertsAB, Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨⟨_, hu⟩, hm, heq⟩ ↦ ⟨heq ▸ hu, heq ▸ hm⟩, fun ⟨hv, hm⟩ ↦ ⟨⟨v, hv⟩, hm, rfl⟩⟩

private theorem partialParityCompWeight_eq_sum_kmCompVertsAB [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (f : V → ℤ) (A B : Finset V)
    (C : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent) :
    G.partialParityCompWeight f (A : Set V) (B : Set V) C =
      ∑ v ∈ kmCompVertsAB G (A : Set V) (B : Set V) C, f v +
        (G.crossEdgeCount (kmCompVertsAB G (A : Set V) (B : Set V) C) B : ℤ) := by
  rw [partialParityCompWeight_eq]
  have himg : (Set.toFinite C.supp).toFinset.image Subtype.val =
      kmCompVertsAB G (A : Set V) (B : Set V) C := by ext v; simp [kmCompVertsAB]
  have h1 : ∑ v ∈ (Set.toFinite C.supp).toFinset, f v.val =
      ∑ v ∈ kmCompVertsAB G (A : Set V) (B : Set V) C, f v := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)]
  have h2 : (Set.toFinite (B : Set V)).toFinset = B := by ext x; simp
  rw [h1, himg, h2]

/-- If the Kano–Matsuda blow-up graph $G^*$ admits no perfect matching under
`g v ≤ f v ≤ G.degree v` and `(g v : ℤ) ≡ (f v : ℤ) [ZMOD 2]` on `W`, then there exist disjoint
vertex subsets `A B : Finset V` violating the Kano–Matsuda deficit condition
(`G.partialParityDelta W g f A B < 0`). -/
theorem exists_partialParityDelta_lt_zero_of_forall_not_isPerfectMatching [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {W : Set V} {g f : V → ℕ}
    (hgf : ∀ v, g v ≤ f v) (hfdeg : ∀ v, f v ≤ G.degree v)
    (hmod : ∀ v ∈ W, (g v : ℤ) ≡ (f v : ℤ) [ZMOD 2])
    (hnoPM : ∀ M : (G.kmBlowupGraph W g f (decide (Odd (∑ v : V, g v)))).Subgraph,
      ¬ M.IsPerfectMatching) :
    ∃ A B : Finset V, Disjoint A B ∧
      G.partialParityDelta W (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) A B < 0 := by
  classical
  let extra := decide (Odd (∑ v : V, g v)); let V' := KMBlowupVert G g f extra
  obtain ⟨U, hU_viol, hU_opt⟩ := exists_optimal_tutteViolator_kmBlowupGraph G W g f hgf hfdeg hnoPM
  have hparity_not : ∀ i : Fin (if extra then 1 else 0), (.parity i : V') ∉ U :=
    parity_notMem_U hU_opt
  let A : Finset V := Finset.univ.filter fun v ↦
    0 < G.degree v ∧ ∀ d : G.Dart, d.fst = v → (.dart d : V') ∈ U
  let B₀ : Finset V := Finset.univ.filter fun v ↦
    0 < G.degree v ∧ g v < G.degree v ∧ ∀ x : V', inHV G g f extra v x → x ∈ U
  let V_full : Finset V := Finset.univ.filter fun v ↦
    v ∉ A ∧ v ∉ B₀ ∧ 0 < G.degree v ∧ g v = G.degree v
  let B : Finset V := B₀ ∪ V_full
  have hA_dart : ∀ v ∈ A, ∀ d : G.Dart, d.fst = v → (.dart d : V') ∈ U :=
    fun _ hv ↦ (Finset.mem_filter.mp hv).2.2
  have hA_inHV : ∀ v ∈ A, ∀ x : V', inHV G g f extra v x → x ∉ U :=
    fun v hv _ hx ↦ inHV_notMem_U_of_forall_dart_mem hU_opt (hA_dart v hv) hx
  have hnotA_dart : ∀ v ∉ A, ∀ d : G.Dart, d.fst = v → (.dart d : V') ∉ U := fun v hvA d hd ↦ by
    by_cases hdeg : 0 < G.degree v
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, hdeg, not_forall] at hvA
      obtain ⟨d₀, hd₀, hd₀_not⟩ := hvA; exact dart_notMem_U_of_exists_notMem hU_opt hd₀ hd₀_not hd
    · have := (G.degree_pos_iff_exists_adj v).mpr ⟨d.snd, hd ▸ d.adj⟩; omega
  have hdart_mem_U : ∀ d : G.Dart, (.dart d : V') ∈ U ↔ d.fst ∈ A := fun d ↦
    ⟨fun hdU ↦ by_contra fun hn ↦ hnotA_dart d.fst hn d rfl hdU, fun hA ↦ hA_dart d.fst hA d rfl⟩
  have hinHV_mem_U : ∀ v : V, ∀ x : V', inHV G g f extra v x → (x ∈ U ↔ v ∈ B) := fun v x hx ↦ by
    have hbounds : 0 < G.degree v ∧ g v < G.degree v := by cases x with
      | dart _ | parity _ => exact False.elim hx
      | base p =>
        simp only [inHV] at hx; subst hx; have := p.2.isLt; have := hgf p.1
        exact ⟨by omega, by omega⟩
      | slack p =>
        simp only [inHV] at hx; subst hx; have := p.2.isLt; have := hfdeg p.1
        exact ⟨by omega, by omega⟩
    constructor
    · intro hxU
      have hnot_ex : ¬ ∃ h₀ : V', inHV G g f extra v h₀ ∧ h₀ ∉ U := by
        rintro ⟨h₀, hh₀, hh₀_not⟩
        exact inHV_notMem_U_of_forall_dart_notMem hU_opt hh₀ hh₀_not hx hxU
      push Not at hnot_ex
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbounds.1, hbounds.2, hnot_ex⟩)
    · intro hvB; rcases Finset.mem_union.mp hvB with hvB₀ | hvFull
      · exact (Finset.mem_filter.mp hvB₀).2.2.2 x hx
      · have := (Finset.mem_filter.mp hvFull).2.2.2.2; omega
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    rcases Finset.mem_union.mp hvB with hvB₀ | hvFull
    · obtain ⟨_, hlt, hall⟩ := (Finset.mem_filter.mp hvB₀).2
      have hex : ∃ x : V', inHV G g f extra v x := by
        by_cases hfg : g v < f v; · exact ⟨.slack ⟨v, ⟨0, by omega⟩⟩, rfl⟩
        · exact ⟨.base ⟨v, ⟨0, by have := hgf v; have := hfdeg v; omega⟩⟩, rfl⟩
      obtain ⟨x, hx⟩ := hex; exact hA_inHV v hvA x hx (hall x hx)
    · exact (Finset.mem_filter.mp hvFull).2.1 hvA
  have hU_card : U.card = ∑ a ∈ A, G.degree a + ∑ b ∈ B, (G.degree b - g b) := by
    let UD : Finset V' := (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ A).image .dart
    let UB : Finset V' :=
      (B.sigma fun b ↦ (Finset.univ : Finset (Fin (G.degree b - f b)))).image .base
    let US : Finset V' :=
      (B.sigma fun b ↦ (Finset.univ : Finset (Fin (f b - g b)))).image .slack
    have hU_eq : U = UD ∪ (UB ∪ US) := by
      ext x; simp only [UD, UB, US, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_sigma, and_true]
      cases x with
      | parity i => simp [hparity_not i]
      | dart d =>
        refine ⟨fun h ↦ Or.inl ⟨d, (hdart_mem_U d).mp h, rfl⟩, fun h ↦ ?_⟩
        rcases h with ⟨_, h, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e; exact (hdart_mem_U d).mpr h
      | base p =>
        refine ⟨fun h ↦ Or.inr (Or.inl ⟨p, (hinHV_mem_U p.1 (.base p) rfl).mp h, rfl⟩), fun h ↦ ?_⟩
        rcases h with ⟨_, _, e⟩ | ⟨⟨b, i⟩, hb, e⟩ | ⟨_, _, e⟩ <;> cases e
        exact (hinHV_mem_U b (.base ⟨b, i⟩) rfl).mpr hb
      | slack p =>
        refine ⟨fun h ↦ Or.inr (Or.inr ⟨p, (hinHV_mem_U p.1 (.slack p) rfl).mp h, rfl⟩),
          fun h ↦ ?_⟩
        rcases h with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨⟨b, j⟩, hb, e⟩ <;> cases e
        exact (hinHV_mem_U b (.slack ⟨b, j⟩) rfl).mpr hb
    have hd1 : Disjoint UD (UB ∪ US) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [UD, UB, US, Finset.mem_union, Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    have hd2 : Disjoint UB US := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [UB, US, Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
    rw [hU_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.dart.inj h),
      card_dart_filter_fst_mem G A,
      Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.base.inj h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.slack.inj h),
      Finset.card_sigma, Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]; rw [← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ by have := hgf b; have := hfdeg b; omega
  let delV := KMDelVerts G W g f extra (U : Set V')
  let HU := KMDelGraph G W g f extra (U : Set V')
  let O₁ : Set HU.ConnectedComponent :=
    {K ∈ HU.oddComponents | ∃ x ∈ K.supp, inSFree G W g f extra x.val}
  let O₂ : Set HU.ConnectedComponent := {K ∈ HU.oddComponents |
    ∃ (a : A) (i : Fin (G.degree a.val - f a.val)), ∃ h, (⟨.base ⟨a.val, i⟩, h⟩ : delV) ∈ K.supp}
  let O₃ : Set HU.ConnectedComponent := {K ∈ HU.oddComponents |
    ∃ d : G.Dart, d.fst ∈ B ∧ d.snd ∈ A ∧ ∃ h, (⟨.dart d, h⟩ : delV) ∈ K.supp}
  let O₄ : Set HU.ConnectedComponent := HU.oddComponents \ (O₁ ∪ O₂ ∪ O₃)
  have hO₁_le : O₁.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite O₁)).mpr fun K₁ hK₁ K₂ hK₂ ↦ by
    obtain ⟨_, x₁, hx₁K, hx₁f⟩ := hK₁; obtain ⟨_, x₂, hx₂K, hx₂f⟩ := hK₂
    rw [← (ConnectedComponent.mem_supp_iff K₁ x₁).mp hx₁K,
      ← (ConnectedComponent.mem_supp_iff K₂ x₂).mp hx₂K]
    by_cases h12 : x₁ = x₂; · rw [h12]
    · exact ConnectedComponent.sound (deleteVerts_top_coe_adj.mpr
        (kmBlowupGraph_adj_inSFree hx₁f hx₂f (Subtype.val_injective.ne h12))).reachable
  have hO₂_le : O₂.ncard ≤ ∑ a ∈ A, (G.degree a - f a) := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_le_card_of_injective
      (fun K : O₂ ↦ (⟨K.property.2.choose, K.property.2.choose_spec.choose⟩ :
        Σ a : A, Fin (G.degree a.val - f a.val)))
      fun ⟨_, hK₁⟩ ⟨_, hK₂⟩ heq ↦ Subtype.ext (by
        have hbase_eq : KMBlowupVert.base ⟨hK₁.2.choose.val, hK₁.2.choose_spec.choose⟩ =
            (.base ⟨hK₂.2.choose.val, hK₂.2.choose_spec.choose⟩ : V') :=
          congrArg (fun p : Σ a : A, Fin (G.degree a.val - f a.val) ↦
            (KMBlowupVert.base ⟨p.1.val, p.2⟩ : V')) heq
        obtain ⟨h1', hx1⟩ := hK₁.2.choose_spec.choose_spec
        obtain ⟨h2', hx2⟩ := hK₂.2.choose_spec.choose_spec
        exact ConnectedComponent.eq_of_common_vertex hx1 ((Subtype.ext hbase_eq :
          (⟨.base ⟨hK₁.2.choose.val, hK₁.2.choose_spec.choose⟩, h1'⟩ : delV) =
            ⟨.base ⟨hK₂.2.choose.val, hK₂.2.choose_spec.choose⟩, h2'⟩) ▸ hx2))).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact Finset.sum_attach A (fun a ↦ G.degree a - f a)
  have hO₃_le : O₃.ncard ≤ G.crossEdgeCount B A := by
    let T := Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ A
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_le_card_of_injective (fun K : O₃ ↦ (⟨K.property.2.choose, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, K.property.2.choose_spec.1, K.property.2.choose_spec.2.1⟩⟩ : T))
      fun ⟨_, hK₁⟩ ⟨_, hK₂⟩ heq ↦ Subtype.ext (by
        obtain ⟨h1, hx1⟩ := hK₁.2.choose_spec.2.2; obtain ⟨h2, hx2⟩ := hK₂.2.choose_spec.2.2
        exact ConnectedComponent.eq_of_common_vertex hx1 ((Subtype.ext (congrArg KMBlowupVert.dart
          (congrArg Subtype.val heq)) :
            (⟨.dart hK₁.2.choose, h1⟩ : delV) = ⟨.dart hK₂.2.choose, h2⟩) ▸ hx2))).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact card_dart_filter_fst_snd_mem G B A
  have hO₄_class : ∀ K ∈ O₄,
      ∃ C ∈ G.partialParityOddComponents W (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ))
        (A : Set V) (B : Set V),
      ∀ w ∈ C.supp, 0 < G.degree w.val ∧ ∀ d : G.Dart, d.fst = w.val →
        ∃ h, (⟨.dart d, h⟩ : delV) ∈ K.supp := by
    intro K hK; have hKodd := hK.1
    have hnot1 : K ∉ O₁ := fun h ↦ hK.2 (Or.inl (Or.inl h))
    have hnot2 : K ∉ O₂ := fun h ↦ hK.2 (Or.inl (Or.inr h))
    have hnot3 : K ∉ O₃ := fun h ↦ hK.2 (Or.inr h)
    have hex_v₀ : ∃ v₀ : V, v₀ ∉ A ∧ v₀ ∉ B ∧ 0 < G.degree v₀ ∧
        ∃ z ∈ K.supp, inHV G g f extra v₀ z.val ∨ ∃ d : G.Dart, d.fst = v₀ ∧ z.val = .dart d := by
      obtain ⟨⟨zval, hz_verts⟩, hzK⟩ := K.nonempty_supp
      cases zval with
      | parity i => exact (hnot1 ⟨hKodd, ⟨.parity i, hz_verts⟩, hzK, trivial⟩).elim
      | base p =>
        rcases p with ⟨v, i⟩
        exact ⟨v, fun hvA ↦ hnot2 ⟨hKodd, ⟨v, hvA⟩, i, hz_verts, hzK⟩,
          fun hvB ↦ hz_verts.2 ((hinHV_mem_U v (.base ⟨v, i⟩) rfl).mpr hvB),
          by have := i.isLt; omega, ⟨.base ⟨v, i⟩, hz_verts⟩, hzK, Or.inl rfl⟩
      | slack p =>
        rcases p with ⟨v, j⟩
        by_cases hvW : v ∈ W
        · exact ⟨v, fun hvA ↦ notMem_A_of_slack_mem_oddComponent hgf hmod hKodd hvW
            hzK (hA_dart v hvA) (fun j' ↦ hA_inHV v hvA _ rfl),
            fun hvB ↦ hz_verts.2 ((hinHV_mem_U v (.slack ⟨v, j⟩) rfl).mpr hvB),
            by have := j.isLt; have := hfdeg v; omega, ⟨.slack ⟨v, j⟩, hz_verts⟩, hzK, Or.inl rfl⟩
        · exact (hnot1 ⟨hKodd, ⟨.slack ⟨v, j⟩, hz_verts⟩, hzK, hvW⟩).elim
      | dart d =>
        have hfstA : d.fst ∉ A := fun hA ↦ hz_verts.2 ((hdart_mem_U d).mpr hA)
        by_cases hfstB : d.fst ∈ B
        · have hsndA : d.snd ∉ A := fun hA ↦ hnot3 ⟨hKodd, d, hfstB, hA, hz_verts, hzK⟩
          have hdsymm_notU : (.dart d.symm : V') ∉ U := by rw [hdart_mem_U]; exact hsndA
          have hsymm_in : (⟨.dart d.symm, ⟨Set.mem_univ _, hdsymm_notU⟩⟩ : delV) ∈ K.supp :=
            mem_supp_of_adj hzK (deleteVerts_top_coe_adj.mpr (by simp))
          by_cases hsndB : d.snd ∈ B
          · exact (not_both_inHV_mem_U_of_dart_mem_oddComponent hKodd hzK hsymm_in
              (fun x hx ↦ (hinHV_mem_U d.fst x hx).mpr hfstB)
              (fun x hx ↦ (hinHV_mem_U d.snd x hx).mpr hsndB)).elim
          · exact ⟨d.snd, hsndA, hsndB, (G.degree_pos_iff_exists_adj d.snd).mpr ⟨d.fst, d.adj.symm⟩,
              _, hsymm_in, Or.inr ⟨d.symm, rfl, rfl⟩⟩
        · exact ⟨d.fst, hfstA, hfstB, (G.degree_pos_iff_exists_adj d.fst).mpr ⟨d.snd, d.adj⟩,
            ⟨.dart d, hz_verts⟩, hzK, Or.inr ⟨d, rfl, rfl⟩⟩
    obtain ⟨v₀, hv₀A, hv₀B, hv₀deg, z₀, hz₀K, hz₀_fiber⟩ := hex_v₀
    let GS := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
    have hv₀_verts : v₀ ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
      ⟨Set.mem_univ _, fun h ↦ h.elim hv₀A hv₀B⟩
    let C : GS.ConnectedComponent := GS.connectedComponentMk ⟨v₀, hv₀_verts⟩
    let S : Finset V := kmCompVertsAB G (A : Set V) (B : Set V) C
    have hS_notA : ∀ w ∈ S, w ∉ A :=
      fun _ hw hA ↦ (mem_kmCompVertsAB_iff.mp hw).choose.2 (Or.inl hA)
    have hS_notB : ∀ w ∈ S, w ∉ B :=
      fun _ hw hB ↦ (mem_kmCompVertsAB_iff.mp hw).choose.2 (Or.inr hB)
    have hS_deg_pos : ∀ w ∈ S, 0 < G.degree w := fun w hw ↦ by
      by_cases hweq : w = v₀; · rwa [hweq]
      · obtain ⟨hwV, hwC⟩ := mem_kmCompVertsAB_iff.mp hw
        obtain ⟨pw2⟩ := (ConnectedComponent.eq.mp
          ((ConnectedComponent.mem_supp_iff C ⟨w, hwV⟩).mp hwC).symm).symm
        cases pw2 with
        | nil => exact (hweq rfl).elim
        | @cons _ u _ hadj_wu _ =>
          exact (G.degree_pos_iff_exists_adj w).mpr ⟨u.val, deleteVerts_top_coe_adj.mp hadj_wu⟩
    have hS_lt_deg : ∀ w ∈ S, g w < G.degree w := fun w hw ↦ by
      by_contra hge; have hdeg := hS_deg_pos w hw; have := hgf w; have := hfdeg w
      exact hS_notB w hw (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hS_notA w hw, fun hb₀ ↦ hS_notB w hw (Finset.mem_union_left _ hb₀), hdeg, by omega⟩))
    have hfiber_conn : ∀ {w : V}, w ∉ A → w ∉ B → 0 < G.degree w → g w < G.degree w →
        ∀ {x y : V'}, (inHV G g f extra w x ∨ ∃ d : G.Dart, d.fst = w ∧ x = .dart d) →
        (inHV G g f extra w y ∨ ∃ d : G.Dart, d.fst = w ∧ y = .dart d) →
        ∃ hx : x ∉ U, ∃ hy : y ∉ U,
          HU.Reachable ⟨x, Set.mem_univ _, hx⟩ ⟨y, Set.mem_univ _, hy⟩ := by
      intro w hwA hwB hdeg hlt x y hx hy
      have hnotU : ∀ {z : V'}, (inHV G g f extra w z ∨ ∃ d : G.Dart, d.fst = w ∧ z = .dart d) →
          z ∉ U := by
        rintro z (hz | ⟨d, hd, rfl⟩)
        · exact fun hzU ↦ hwB ((hinHV_mem_U w z hz).mp hzU)
        · exact fun hzU ↦ hwA (hd ▸ (hdart_mem_U d).mp hzU)
      obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj w).mp hdeg
      let d₀ : G.Dart := ⟨(w, u), hu⟩
      have hd₀_notU : (.dart d₀ : V') ∉ U := hnotU (Or.inr ⟨d₀, rfl, rfl⟩)
      have hex_h : ∃ h₀ : V', inHV G g f extra w h₀ := by
        by_cases hfg : g w < f w; · exact ⟨.slack ⟨w, ⟨0, by omega⟩⟩, rfl⟩
        · exact ⟨.base ⟨w, ⟨0, by have := hgf w; have := hfdeg w; omega⟩⟩, rfl⟩
      obtain ⟨h₀, hh₀⟩ := hex_h; have hh₀_notU : h₀ ∉ U := hnotU (Or.inl hh₀)
      have hto_d₀ : ∀ {z : V'} (hz : inHV G g f extra w z ∨ ∃ d : G.Dart, d.fst = w ∧ z = .dart d)
          (hz_not : z ∉ U),
          HU.Reachable ⟨z, Set.mem_univ _, hz_not⟩ ⟨.dart d₀, Set.mem_univ _, hd₀_notU⟩ := by
        intro z hz _; rcases hz with hzHV | ⟨d, hd, rfl⟩
        · exact (deleteVerts_top_coe_adj.mpr (kmBlowupGraph_adj_inHV_dart hzHV rfl)).reachable
        · exact ((deleteVerts_top_coe_adj.mpr (kmBlowupGraph_adj_inHV_dart hh₀ hd).symm).reachable
            (v := ⟨h₀, Set.mem_univ _, hh₀_notU⟩)).trans
              (deleteVerts_top_coe_adj.mpr (kmBlowupGraph_adj_inHV_dart hh₀ rfl)).reachable
      exact ⟨hnotU hx, hnotU hy, (hto_d₀ hx (hnotU hx)).trans (hto_d₀ hy (hnotU hy)).symm⟩
    have hv₀_inK : ∀ x : V', (inHV G g f extra v₀ x ∨ ∃ d : G.Dart, d.fst = v₀ ∧ x = .dart d) →
        ∃ h, (⟨x, h⟩ : delV) ∈ K.supp := fun x hx ↦ by
      have hv₀_S : v₀ ∈ S := mem_kmCompVertsAB_iff.mpr
        ⟨hv₀_verts, (ConnectedComponent.mem_supp_iff C ⟨v₀, hv₀_verts⟩).mpr rfl⟩
      obtain ⟨hx_not, hz_not, hreach⟩ :=
        hfiber_conn hv₀A hv₀B hv₀deg (hS_lt_deg v₀ hv₀_S) hx hz₀_fiber
      rw [(Subtype.ext rfl : (⟨z₀.val, ⟨Set.mem_univ _, hz_not⟩⟩ : delV) = z₀)] at hreach
      exact ⟨⟨Set.mem_univ _, hx_not⟩, mem_supp_of_reachable hz₀K hreach.symm⟩
    have hS_inK : ∀ w ∈ S, ∀ x : V',
        (inHV G g f extra w x ∨ ∃ d : G.Dart, d.fst = w ∧ x = .dart d) →
        ∃ h, (⟨x, h⟩ : delV) ∈ K.supp := by
      intro w hw; obtain ⟨hwV, hwC⟩ := mem_kmCompVertsAB_iff.mp hw
      obtain ⟨pw⟩ :=
        ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C ⟨w, hwV⟩).mp hwC).symm
      have hind : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts},
          GS.Walk a b → a ∈ C.supp →
          (∀ x : V', (inHV G g f extra a.val x ∨ ∃ d : G.Dart, d.fst = a.val ∧ x = .dart d) →
            ∃ h, (⟨x, h⟩ : delV) ∈ K.supp) →
          (∀ x : V', (inHV G g f extra b.val x ∨ ∃ d : G.Dart, d.fst = b.val ∧ x = .dart d) →
            ∃ h, (⟨x, h⟩ : delV) ∈ K.supp) := by
        intro a b pw_w; induction pw_w with
        | nil => intro _ ha; exact ha
        | @cons a m b ham _ ih =>
          intro haC ha_in; have hmC := mem_supp_of_adj haC ham
          have hmS : m.val ∈ S := mem_kmCompVertsAB_iff.mpr ⟨m.property, hmC⟩
          let d_am : G.Dart := ⟨(a.val, m.val), deleteVerts_top_coe_adj.mp ham⟩
          obtain ⟨_, ha_mem⟩ := ha_in (.dart d_am) (Or.inr ⟨d_am, rfl, rfl⟩)
          have hdsymm_notU : (.dart d_am.symm : V') ∉ U := by
            rw [hdart_mem_U]; exact hS_notA m.val hmS
          have hsymm_in : (⟨.dart d_am.symm, ⟨Set.mem_univ _, hdsymm_notU⟩⟩ : delV) ∈ K.supp :=
            mem_supp_of_adj ha_mem (deleteVerts_top_coe_adj.mpr (by simp))
          refine ih hmC fun x hx ↦ ?_
          obtain ⟨hx_not, hy_not, hreach⟩ := hfiber_conn (hS_notA m.val hmS) (hS_notB m.val hmS)
            (hS_deg_pos m.val hmS) (hS_lt_deg m.val hmS) hx (Or.inr ⟨d_am.symm, rfl, rfl⟩)
          rw [(Subtype.ext rfl : (⟨.dart d_am.symm, ⟨Set.mem_univ _, hy_not⟩⟩ : delV) =
            ⟨.dart d_am.symm, ⟨Set.mem_univ _, hdsymm_notU⟩⟩)] at hreach
          exact ⟨⟨Set.mem_univ _, hx_not⟩, mem_supp_of_reachable hsymm_in hreach.symm⟩
      exact hind pw ((ConnectedComponent.mem_supp_iff C ⟨v₀, hv₀_verts⟩).mpr rfl) hv₀_inK
    have hS_W : ∀ w ∈ S, w ∉ W → g w = f w := fun w hw hwW ↦ by
      by_contra hne; have hlt := lt_of_le_of_ne (hgf w) hne
      obtain ⟨hs_h, hs_mem⟩ := hS_inK w hw (.slack ⟨w, ⟨0, by omega⟩⟩) (Or.inl rfl)
      exact hnot1 ⟨hKodd, ⟨.slack ⟨w, ⟨0, by omega⟩⟩, hs_h⟩, hs_mem, hwW⟩
    let inSC : V' → Prop := fun y ↦ (∃ w ∈ S, inHV G g f extra w y) ∨
      (∃ d : G.Dart, d.fst ∈ S ∧ y = .dart d) ∨
      (∃ d : G.Dart, d.fst ∈ B ∧ d.snd ∈ S ∧ y = .dart d)
    have hinSC_notU : ∀ y, inSC y → y ∉ U := by
      rintro y (⟨w, hw, hy⟩ | ⟨d, hd, rfl⟩ | ⟨d, hdB, _, rfl⟩)
      · exact fun hU ↦ hS_notB w hw ((hinHV_mem_U w y hy).mp hU)
      · exact fun hU ↦ hS_notA d.fst hd ((hdart_mem_U d).mp hU)
      · exact fun hU ↦ Finset.disjoint_left.mp hAB_disj ((hdart_mem_U d).mp hU) hdB
    have hinSC_inK : ∀ y, inSC y → ∃ h, (⟨y, h⟩ : delV) ∈ K.supp := by
      rintro y (⟨w, hw, hy⟩ | ⟨d, hd, rfl⟩ | ⟨d, hdB, hdS, rfl⟩)
      · exact hS_inK w hw y (Or.inl hy)
      · exact hS_inK d.fst hd (.dart d) (Or.inr ⟨d, rfl, rfl⟩)
      · obtain ⟨_, hs_mem⟩ := hS_inK d.snd hdS (.dart d.symm) (Or.inr ⟨d.symm, rfl, rfl⟩)
        exact ⟨⟨Set.mem_univ _, hinSC_notU (.dart d) (Or.inr (Or.inr ⟨d, hdB, hdS, rfl⟩))⟩,
          mem_supp_of_adj hs_mem (deleteVerts_top_coe_adj.mpr (by simp))⟩
    have hK_inSC : ∀ z' ∈ K.supp, inSC z'.val := by
      have hz₀_SC : inSC z₀.val := by
        have hv₀_C : v₀ ∈ S := mem_kmCompVertsAB_iff.mpr
          ⟨hv₀_verts, (ConnectedComponent.mem_supp_iff C ⟨v₀, hv₀_verts⟩).mpr rfl⟩
        rcases hz₀_fiber with h | ⟨d, hd, hzd⟩
        exacts [Or.inl ⟨v₀, hv₀_C, h⟩, Or.inr (Or.inl ⟨d, hd ▸ hv₀_C, hzd⟩)]
      intro z' hz'
      obtain ⟨pw⟩ := ConnectedComponent.eq.mp (((ConnectedComponent.mem_supp_iff K z₀).mp
        hz₀K).trans ((ConnectedComponent.mem_supp_iff K z').mp hz').symm)
      have hind : ∀ {a b : delV}, HU.Walk a b → inSC a.val → inSC b.val := by
        intro a b pw_w; induction pw_w with
        | nil => exact id
        | @cons a m b ham _ ih =>
          intro haSC; apply ih; have hadj := deleteVerts_top_coe_adj.mp ham
          rcases a with ⟨aval, _⟩; rcases m with ⟨mval, hm_v⟩; dsimp only at haSC hadj ⊢
          rcases haSC with ⟨w, hwS, haHV⟩ | ⟨d, hdS, haD⟩ | ⟨d, hdB, hdS, haD⟩
          · cases aval with
            | dart _ | parity _ => exact False.elim haHV
            | base _ =>
              simp only [inHV] at haHV; cases mval with
              | base _ | slack _ | parity _ => simp at hadj
              | dart d =>
                simp only [kmBlowupGraph_adj_base_dart] at hadj
                exact Or.inr (Or.inl ⟨d, (hadj.trans haHV).symm ▸ hwS, rfl⟩)
            | slack p =>
              simp only [inHV] at haHV
              have hpW : p.1 ∈ W := by
                by_contra hnW; have := hS_W p.1 (haHV ▸ hwS) hnW; have := p.2.isLt; omega
              cases mval with
              | base _ => simp at hadj
              | parity _ =>
                simp only [kmBlowupGraph_adj_slack_parity] at hadj; exact (hadj hpW).elim
              | dart d =>
                simp only [kmBlowupGraph_adj_slack_dart] at hadj
                exact Or.inr (Or.inl ⟨d, (hadj.trans haHV).symm ▸ hwS, rfl⟩)
              | slack _ =>
                simp only [kmBlowupGraph_adj_slack_slack] at hadj
                rcases hadj.2 with ⟨_, hpq⟩ | ⟨hnW, _⟩
                exacts [Or.inl ⟨w, hwS, hpq.symm.trans haHV⟩, (hnW hpW).elim]
          · subst haD; cases mval with
            | parity _ => simp at hadj
            | base _ =>
              simp only [kmBlowupGraph_adj_dart_base] at hadj
              exact Or.inl ⟨d.fst, hdS, hadj.symm⟩
            | slack _ =>
              simp only [kmBlowupGraph_adj_dart_slack] at hadj
              exact Or.inl ⟨d.fst, hdS, hadj.symm⟩
            | dart _ =>
              simp only [kmBlowupGraph_adj_dart_dart] at hadj; subst hadj
              have hsndA : d.snd ∉ A := fun hA ↦ hm_v.2 ((hdart_mem_U d.symm).mpr hA)
              by_cases hsndB : d.snd ∈ B
              · exact Or.inr (Or.inr ⟨d.symm, hsndB, hdS, rfl⟩)
              · obtain ⟨_, hdC⟩ := mem_kmCompVertsAB_iff.mp hdS
                have hsndV : d.snd ∈ ((⊤ : G.Subgraph).deleteVerts
                    ((A : Set V) ∪ (B : Set V))).verts :=
                  ⟨Set.mem_univ _, fun h ↦ h.elim hsndA hsndB⟩
                exact Or.inr (Or.inl ⟨d.symm, mem_kmCompVertsAB_iff.mpr
                  ⟨hsndV, mem_supp_of_adj hdC (deleteVerts_top_coe_adj.mpr d.adj)⟩, rfl⟩)
          · subst haD; cases mval with
            | parity _ => simp at hadj
            | base p =>
              simp only [kmBlowupGraph_adj_dart_base] at hadj
              exact (hm_v.2 ((hinHV_mem_U p.1 (.base p) rfl).mpr (hadj ▸ hdB))).elim
            | slack p =>
              simp only [kmBlowupGraph_adj_dart_slack] at hadj
              exact (hm_v.2 ((hinHV_mem_U p.1 (.slack p) rfl).mpr (hadj ▸ hdB))).elim
            | dart _ =>
              simp only [kmBlowupGraph_adj_dart_dart] at hadj; subst hadj
              exact Or.inr (Or.inl ⟨d.symm, hdS, rfl⟩)
      exact hind pw hz₀_SC
    let P₁ : Finset V' :=
      (S.sigma fun w ↦ (Finset.univ : Finset (Fin (G.degree w - f w)))).image .base
    let P₂ : Finset V' :=
      (S.sigma fun w ↦ (Finset.univ : Finset (Fin (f w - g w)))).image .slack
    let P₃ : Finset V' := (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ S).image .dart
    let P₄ : Finset V' := (Finset.univ.filter fun d : G.Dart ↦ d.fst ∈ B ∧ d.snd ∈ S).image .dart
    have hK_img_eq : Subtype.val '' K.supp = ((P₁ ∪ P₂ ∪ P₃ ∪ P₄ : Finset V') : Set V') := by
      ext y; simp only [Finset.mem_coe, Finset.mem_union, P₁, P₂, P₃, P₄, Finset.mem_image,
        Finset.mem_sigma, Finset.mem_univ, and_true, true_and, Finset.mem_filter, Set.mem_image]
      constructor
      · rintro ⟨z', hz', rfl⟩
        rcases hK_inSC z' hz' with ⟨w, hw, hy⟩ | ⟨d, hd, hy⟩ | ⟨d, hdB, hdS, hy⟩
        · cases hz1 : z'.val with
          | dart _ | parity _ => rw [hz1] at hy; exact False.elim hy
          | base p =>
            rw [hz1] at hy; simp only [inHV] at hy
            exact Or.inl (Or.inl (Or.inl ⟨p, hy.symm ▸ hw, rfl⟩))
          | slack p =>
            rw [hz1] at hy; simp only [inHV] at hy
            exact Or.inl (Or.inl (Or.inr ⟨p, hy.symm ▸ hw, rfl⟩))
        · exact Or.inl (Or.inr ⟨d, hd, hy.symm⟩)
        · exact Or.inr ⟨d, ⟨hdB, hdS⟩, hy.symm⟩
      · intro hy
        have hsc : inSC y := by
          rcases hy with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨d, hd, rfl⟩) | ⟨d, ⟨hdB, hdS⟩, rfl⟩)
          exacts [Or.inl ⟨p.1, hp, rfl⟩, Or.inl ⟨p.1, hp, rfl⟩, Or.inr (Or.inl ⟨d, hd, rfl⟩),
            Or.inr (Or.inr ⟨d, hdB, hdS, rfl⟩)]
        obtain ⟨h, hz⟩ := hinSC_inK y hsc; exact ⟨⟨y, h⟩, hz, rfl⟩
    have hdisj_12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [P₁, P₂, Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h
    have hdisj_123 : Disjoint (P₁ ∪ P₂) P₃ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [P₁, P₂, P₃, Finset.mem_union, Finset.mem_image] at h1 h2
      obtain ⟨_, _, h⟩ := h2; rcases h1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
    have hdisj_1234 : Disjoint (P₁ ∪ P₂ ∪ P₃) P₄ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [P₁, P₂, P₃, P₄, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at h1 h2
      obtain ⟨d₂, ⟨_, hd₂B, _⟩, rfl⟩ := h2
      rcases h1 with ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨d₁, ⟨_, hd₁S⟩, h⟩) <;> cases h
      exact hS_notB d₂.fst hd₁S hd₂B
    have hK_card : K.supp.ncard = ∑ w ∈ S, (G.degree w - f w) + ∑ w ∈ S, (f w - g w) +
        ∑ w ∈ S, G.degree w + G.crossEdgeCount B S := by
      rw [← Set.ncard_image_of_injective K.supp Subtype.val_injective, hK_img_eq,
        Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_1234,
        Finset.card_union_of_disjoint hdisj_123, Finset.card_union_of_disjoint hdisj_12,
        Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.base.inj h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.slack.inj h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.dart.inj h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ KMBlowupVert.dart.inj h),
        Finset.card_sigma, Finset.card_sigma, card_dart_filter_fst_mem G S,
        card_dart_filter_fst_snd_mem G B S]; simp
    have hC_odd : C ∈ G.partialParityOddComponents W (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ))
        (A : Set V) (B : Set V) := by
      rw [mem_partialParityOddComponents_iff, isPartialParityOddComponent_iff]
      refine ⟨fun w hw hwW ↦
        congrArg Nat.cast (hS_W w.val (mem_kmCompVertsAB_iff.mpr ⟨w.property, hw⟩) hwW), ?_⟩
      rw [partialParityCompWeight_eq_sum_kmCompVertsAB]; change Odd K.supp.ncard at hKodd
      have hK_mod : (K.supp.ncard : ℤ) ≡ 1 [ZMOD 2] := by
        obtain ⟨k, hk⟩ := hKodd; rw [hk, Int.ModEq]; omega
      have hsum_cast : (K.supp.ncard : ℤ) =
          ∑ w ∈ S, (2 * (G.degree w : ℤ) - (g w : ℤ)) + (G.crossEdgeCount S B : ℤ) := by
        rw [hK_card, crossEdgeCount_comm G B S]; push_cast
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1
        exact Finset.sum_congr rfl fun w _ ↦ by have := hgf w; have := hfdeg w; omega
      have hwt_mod : (K.supp.ncard : ℤ) ≡
          ∑ w ∈ S, (f w : ℤ) + (G.crossEdgeCount S B : ℤ) [ZMOD 2] := by
        rw [hsum_cast]; refine Int.ModEq.add_right _ (sum_modEq_two S fun w hw ↦ ?_)
        by_cases hwW : w ∈ W
        · have hm := hmod w hwW; rw [Int.ModEq] at hm ⊢; omega
        · rw [hS_W w hw hwW, Int.ModEq]; omega
      exact hwt_mod.symm.trans hK_mod
    refine ⟨C, hC_odd, fun w hw ↦ ?_⟩
    have hwS : w.val ∈ S := mem_kmCompVertsAB_iff.mpr ⟨w.property, hw⟩
    exact ⟨hS_deg_pos w.val hwS, fun d hd ↦ hS_inK w.val hwS (.dart d) (Or.inr ⟨d, hd, rfl⟩)⟩
  have hO₄_le : O₄.ncard ≤ G.partialParityOddComponentsCard W (fun v ↦ (g v : ℤ))
      (fun v ↦ (f v : ℤ)) (A : Set V) (B : Set V) := by
    rw [G.partialParityOddComponentsCard_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective
      (fun K : O₄ ↦ ⟨(hO₄_class K.val K.property).choose,
          (hO₄_class K.val K.property).choose_spec.1⟩)
      fun ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ heq ↦ Subtype.ext (by
        have hC_eq : (hO₄_class K₁ hK₁).choose = (hO₄_class K₂ hK₂).choose :=
          congrArg Subtype.val heq
        obtain ⟨w, hwC⟩ := (hO₄_class K₁ hK₁).choose.nonempty_supp
        have hspec₁ := (hO₄_class K₁ hK₁).choose_spec.2 w hwC
        have hspec₂ := (hO₄_class K₂ hK₂).choose_spec.2 w (hC_eq ▸ hwC)
        obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj w.val).mp hspec₁.1
        let d : G.Dart := ⟨(w.val, u), hu⟩
        obtain ⟨h1, hd1⟩ := hspec₁.2 d rfl; obtain ⟨h2, hd2⟩ := hspec₂.2 d rfl
        exact ConnectedComponent.eq_of_common_vertex hd1
          ((Subtype.ext rfl : (⟨.dart d, h1⟩ : delV) = ⟨.dart d, h2⟩) ▸ hd2))
  have hHU_le : HU.oddComponents.ncard ≤ O₁.ncard + O₂.ncard + O₃.ncard + O₄.ncard := by
    have hsub : HU.oddComponents ⊆ O₁ ∪ O₂ ∪ O₃ ∪ O₄ := fun K hK ↦ by
      by_cases h1 : K ∈ O₁; · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : K ∈ O₂; · exact Or.inl (Or.inl (Or.inr h2))
        · by_cases h3 : K ∈ O₃; · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨hK, fun h ↦ by rcases h with (h | h) | h <;> contradiction⟩
    have := Set.ncard_union_le (O₁ ∪ O₂ ∪ O₃) O₄; have := Set.ncard_union_le (O₁ ∪ O₂) O₃
    have := Set.ncard_union_le O₁ O₂; have := Set.ncard_le_ncard hsub (Set.toFinite _); omega
  have hparity_gap : U.card + 2 ≤ HU.oddComponents.ncard :=
    add_two_le_oddComponents_of_isTutteViolator_of_even
      (even_card_kmBlowupVert G g f hgf hfdeg) hU_viol
  refine ⟨A, B, hAB_disj, ?_⟩; rw [partialParityDelta_eq]
  have hdeg_sdiff : ∑ b ∈ B, ((G.neighborFinset b \ A).card : ℤ) =
      ∑ b ∈ B, (G.degree b : ℤ) - (G.crossEdgeCount B A : ℤ) := by
    rw [crossEdgeCount_eq_sum_neighborFinset, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset b) A
    rw [G.card_neighborFinset_eq_degree] at h; omega
  have hA_sum : ((∑ a ∈ A, (G.degree a - f a) : ℕ) : ℤ) =
      ∑ a ∈ A, (G.degree a : ℤ) - ∑ a ∈ A, (f a : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by have := hfdeg a; omega
  have hB_sum : ((∑ b ∈ B, (G.degree b - g b) : ℕ) : ℤ) =
      ∑ b ∈ B, (G.degree b : ℤ) - ∑ b ∈ B, (g b : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by have := (hgf b).trans (hfdeg b); omega
  have hU_z : (U.card : ℤ) =
      (∑ a ∈ A, (G.degree a : ℤ)) + ((∑ b ∈ B, (G.degree b - g b) : ℕ) : ℤ) := by
    exact_mod_cast hU_card
  rw [hdeg_sdiff]; omega

end TutteViolatorStructure

section MainTheorem

variable {V : Type*}

/-- **Kano–Matsuda sufficiency theorem (clamped natural bounds)**: if a finite simple graph `G`
and natural bounds `0 ≤ g v ≤ f v ≤ G.degree v` satisfy `(g v : ℤ) ≡ (f v : ℤ) [ZMOD 2]` on `W`
and `0 ≤ G.partialParityDelta W g f A B` for all disjoint `A, B : Finset V`, then `G` admits a
partial parity `(g, f)`-factor with respect to `W`. -/
theorem hasPartialParityFactor_of_clamped_forall_partialParityDelta_nonneg [Finite V]
    (G : SimpleGraph V) [G.LocallyFinite] {W : Set V} {g f : V → ℕ}
    (hgf : ∀ v, g v ≤ f v) (hfdeg : ∀ v, f v ≤ G.degree v)
    (hmod : ∀ v ∈ W, (g v : ℤ) ≡ (f v : ℤ) [ZMOD 2])
    (hdelta : ∀ A B : Finset V, Disjoint A B →
      0 ≤ G.partialParityDelta W (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) A B) :
    G.HasPartialParityFactor W (fun v ↦ (g v : ℤ)) (fun v ↦ (f v : ℤ)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_cases hpm : ∃ M : (G.kmBlowupGraph W g f (decide (Odd (∑ v : V, g v)))).Subgraph,
      M.IsPerfectMatching
  · obtain ⟨M, hM⟩ := hpm
    exact ⟨_, isPartialParityFactor_factorOfKMBlowupSubgraph hgf hfdeg hmod hM⟩
  · push Not at hpm
    obtain ⟨A, B, hdisj, hlt⟩ :=
      exists_partialParityDelta_lt_zero_of_forall_not_isPerfectMatching G hgf hfdeg hmod hpm
    exact absurd (hdelta A B hdisj) (not_le.mpr hlt)

/-- **Kano–Matsuda Theorem (2001)**: a finite simple graph `G` admits a partial parity
`(g, f)`-factor with respect to `W` (for integer bounds `g ≤ f` satisfying `g ≡ f [ZMOD 2]` on
`W`) if and only if `0 ≤ G.partialParityDelta W g f A B` for all disjoint finite vertex subsets
`A, B : Finset V`. -/
theorem hasPartialParityFactor_iff_forall_partialParityDelta_nonneg [Finite V]
    {G : SimpleGraph V} {W : Set V} {g f : V → ℤ}
    (hgf : ∀ v, g v ≤ f v) (hmod : ∀ v ∈ W, g v ≡ f v [ZMOD 2]) :
    G.HasPartialParityFactor W g f ↔
      ∀ A B : Finset V, Disjoint A B → 0 ≤ G.partialParityDelta W g f A B := by
  refine ⟨fun hG _ _ hdisj ↦ hG.partialParityDelta_nonneg hdisj, fun hdelta ↦ ?_⟩
  classical
  have : Fintype V := Fintype.ofFinite V
  have : G.LocallyFinite := fun _ ↦ inferInstance
  obtain ⟨g', f', hg'f', hf'deg, hmod', hdelta', hlift⟩ :=
    exists_clamped_of_forall_partialParityDelta_nonneg G hgf hmod hdelta
  exact hlift (hasPartialParityFactor_of_clamped_forall_partialParityDelta_nonneg
    G hg'f' hf'deg hmod' hdelta')

end MainTheorem

section Witnesses

/-- Positive witness: `K₃` admits a partial parity `(0, f)`-factor with respect to `{0}`, where
`f 0 = 2` and `f 1 = f 2 = 1`, proved via
`SimpleGraph.hasPartialParityFactor_iff_forall_partialParityDelta_nonneg`. -/
theorem hasPartialParityFactor_top_fin_three_partial_witness :
    (⊤ : SimpleGraph (Fin 3)).HasPartialParityFactor ({0} : Set (Fin 3))
      (fun _ ↦ (0 : ℤ)) (fun i ↦ if i = 0 then (2 : ℤ) else 1) := by
  let f : Fin 3 → ℕ := fun i ↦ if i = 0 then 2 else 1
  rw [show (fun i : Fin 3 ↦ if i = 0 then (2 : ℤ) else 1) = fun i ↦ (f i : ℤ) from by
    funext i; fin_cases i <;> rfl]
  refine (hasPartialParityFactor_iff_forall_partialParityDelta_nonneg
    (G := (⊤ : SimpleGraph (Fin 3)))
    (fun v ↦ by fin_cases v <;> decide)
    (fun v hv ↦ by simp only [Set.mem_singleton_iff] at hv; subst hv; decide)).mpr fun A B _ ↦ ?_
  rw [partialParityDelta_eq]; simp only [Finset.sum_const_zero, sub_zero]
  have hcomp_le : (⊤ : SimpleGraph (Fin 3)).componentsCard ((A : Set (Fin 3)) ∪ B) ≤ 1 := by
    rw [componentsCard_def]
    have hsub : Subsingleton ((⊤ : SimpleGraph (Fin 3)).induce
        ((A : Set (Fin 3)) ∪ B)ᶜ).ConnectedComponent := ⟨fun C D ↦ by
      obtain ⟨u, hu⟩ := C.nonempty_supp; obtain ⟨v, hv⟩ := D.nonempty_supp
      rw [← (ConnectedComponent.mem_supp_iff C u).mp hu,
        ← (ConnectedComponent.mem_supp_iff D v).mp hv]
      by_cases huv : u = v; · rw [huv]
      · exact ConnectedComponent.sound (show ((⊤ : SimpleGraph (Fin 3)).induce _).Adj u v from
          Subtype.val_injective.ne huv).reachable⟩
    rcases isEmpty_or_nonempty ((⊤ : SimpleGraph (Fin 3)).induce
        ((A : Set (Fin 3)) ∪ B)ᶜ).ConnectedComponent with hE | hNE
    · rw [Nat.card_eq_zero.mpr (Or.inl hE)]; exact Nat.zero_le 1
    · have : Unique ((⊤ : SimpleGraph (Fin 3)).induce
          ((A : Set (Fin 3)) ∪ B)ᶜ).ConnectedComponent := ⟨⟨hNE.some⟩, fun x ↦ hsub.elim x _⟩
      rw [Nat.card_unique]
  have hodd_le := (⊤ : SimpleGraph (Fin 3)).partialParityOddComponentsCard_le_componentsCard
    ({0} : Set (Fin 3)) (fun _ ↦ (0 : ℤ)) (fun i ↦ (f i : ℤ)) (A : Set (Fin 3)) B
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA; have hfa : (1 : ℤ) ≤ f a := by fin_cases a <;> decide
    have := hfa.trans (Finset.single_le_sum (fun x _ ↦ Int.natCast_nonneg (f x)) ha)
    have : (0 : ℤ) ≤ ∑ v ∈ B, (((⊤ : SimpleGraph (Fin 3)).neighborFinset v \ A).card : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hA; subst hA
    simp only [Finset.coe_empty] at hodd_le hcomp_le
    by_cases hB : B.Nonempty
    · have hsum_nn : (0 : ℤ) ≤
          ∑ v ∈ B, (((⊤ : SimpleGraph (Fin 3)).neighborFinset v \ ∅).card : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
      by_cases hB_all : B = Finset.univ
      · subst hB_all
        have hcard0 : (⊤ : SimpleGraph (Fin 3)).componentsCard
            ((∅ : Set (Fin 3)) ∪ (Finset.univ : Finset (Fin 3))) = 0 := by
          rw [componentsCard_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun C ↦ ?_⟩)
          obtain ⟨u, _⟩ := C.nonempty_supp; exact u.property (Or.inr (Finset.mem_univ _))
        simp only [Finset.sum_empty, Finset.coe_empty] at *; omega
      · obtain ⟨w, hwB⟩ : ∃ w : Fin 3, w ∉ B := by
          by_contra h; push Not at h; exact hB_all (Finset.eq_univ_iff_forall.mpr h)
        obtain ⟨b, hb⟩ := hB
        have h1 : (1 : ℤ) ≤ (((⊤ : SimpleGraph (Fin 3)).neighborFinset b \ ∅).card : ℤ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr fun (h : b = w) ↦ hwB (h ▸ hb),
              Finset.notMem_empty w⟩⟩
        have hsum : (1 : ℤ) ≤
            ∑ v ∈ B, (((⊤ : SimpleGraph (Fin 3)).neighborFinset v \ ∅).card : ℤ) :=
          h1.trans (Finset.single_le_sum (fun x _ ↦ Int.natCast_nonneg _) hb)
        simp only [Finset.sum_empty, Finset.coe_empty] at *; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB; subst hB
      have hempty : (⊤ : SimpleGraph (Fin 3)).partialParityOddComponents ({0} : Set (Fin 3))
          (fun _ ↦ (0 : ℤ)) (fun i ↦ (f i : ℤ)) ∅ ∅ = ∅ := by
        ext C; simp only [mem_partialParityOddComponents_iff, isPartialParityOddComponent_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; intro h
        have h1v : (1 : Fin 3) ∈ ((⊤ : (⊤ : SimpleGraph (Fin 3)).Subgraph).deleteVerts
            ((∅ : Set (Fin 3)) ∪ ∅)).verts := ⟨Set.mem_univ _, by simp⟩
        obtain ⟨u, hu⟩ := C.nonempty_supp
        have hu1 : ⟨1, h1v⟩ ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hu ⊢; rw [← hu]
          by_cases heq : (⟨1, h1v⟩ : _) = u; · rw [heq]
          · exact ConnectedComponent.sound
              (deleteVerts_top_coe_adj.mpr (Subtype.val_injective.ne heq)).reachable
        have h01 := h ⟨1, h1v⟩ hu1 (by simp); simp [f] at h01
      simp [partialParityOddComponentsCard_def, hempty]

/-- Negative witness: `K₃` admits no partial parity `(1, 1)`-factor with respect to
`Set.univ`. -/
theorem not_hasPartialParityFactor_top_fin_three_const_one :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasPartialParityFactor Set.univ
      (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) := by
  classical
  rintro ⟨F, hF⟩; let _ : DecidableRel F.Adj := Classical.decRel _
  have hdeg : ∀ v : Fin 3, F.degree v = 1 := fun v ↦ by
    have h1 := hF.le_ncard_neighborSet v; have h2 := hF.ncard_neighborSet_le v
    rw [F.ncard_neighborSet] at h1 h2; omega
  have hsum : ∑ v : Fin 3, F.degree v = 3 := by simp [hdeg]
  have heven := F.sum_degrees_eq_twice_card_edges; omega

/-- Negative witness on `⊥`: `∅` is a Tutte violator of the Kano–Matsuda blow-up graph of the
edgeless graph on `Fin 3` with `g = f = 0` and `extra = true`, and `(⊥ : SimpleGraph (Fin 3))`
admits no partial parity `(1, 1)`-factor with respect to `{0}`. -/
theorem isTutteViolator_empty_kmBlowupGraph_bot_fin_three :
    ((⊥ : SimpleGraph (Fin 3)).kmBlowupGraph ({0} : Set (Fin 3))
      (fun _ ↦ 0) (fun _ ↦ 0) true).IsTutteViolator ∅ ∧
    ¬ (⊥ : SimpleGraph (Fin 3)).HasPartialParityFactor ({0} : Set (Fin 3))
      (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) := by
  refine ⟨IsTutteViolator.empty ?_, ?_⟩
  · rw [card_kmBlowupVert_bot_fin_three]; exact odd_one
  · rintro ⟨F, hF⟩; have hbot : F = ⊥ := le_bot_iff.mp hF.le; subst hbot
    have hle := hF.le_ncard_neighborSet 0; simp at hle

end Witnesses

end SimpleGraph
