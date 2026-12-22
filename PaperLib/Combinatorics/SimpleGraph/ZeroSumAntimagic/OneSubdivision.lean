module

public import PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.Partition
import PaperLib.Combinatorics.SimpleGraph.ZeroSumAntimagic.RootedLabeling

/-!
# `1`-Subdivisions of Forests and Trees and the Liang–Wong–Zhu Subdivision Theorem

This module establishes the structural graph-theoretic properties of `1`-subdivisions
(`SimpleGraph.oneSubdivision`) and proves the Liang–Wong–Zhu (2014) subdivision theorem: for every
finite tree `T` having no vertex of degree `2`, its `1`-subdivision `T.oneSubdivision` is antimagic.

## Main declarations

- **`1`-subdivision edge equivalence, degrees, connectivity, and acyclicity**:
  `SimpleGraph.oneSubdivisionEdgeEquiv`, `SimpleGraph.oneSubdivisionEdgeEquiv_symm_apply_coe`,
  `SimpleGraph.instFiniteOneSubdivVertex`, `SimpleGraph.instFiniteOneSubdivisionEdgeSet`,
  `SimpleGraph.ncard_edgeSet_oneSubdivision`, `SimpleGraph.ncard_neighborSet_oneSubdivision_inl`,
  `SimpleGraph.ncard_neighborSet_oneSubdivision_inr`, `SimpleGraph.Connected.oneSubdivision`,
  `SimpleGraph.IsAcyclic.oneSubdivision`, `SimpleGraph.IsTree.oneSubdivision`.
- **Liang–Wong–Zhu subdivision theorem**:
  `SimpleGraph.IsTree.isAntimagic_oneSubdivision_of_forall_degree_ne_two`.

## References

* Johnny Sierra, Daphne Der-Fen Liu, Jessica Toy, *Antimagic Labelings of Forests*,
  arXiv:2307.16836 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Structural Properties of `1`-Subdivisions -/

section StructuralProperties

/-- Canonical bijection between edges of `H.oneSubdivision` and incident edge-vertex pairs
`⟨e, ⟨v, hv⟩⟩` (`e : H.edgeSet`, `v ∈ e.1`), sending `s(.inl v, .inr e)` to `⟨e, ⟨v, hv⟩⟩`. -/
def oneSubdivisionEdgeEquiv {V : Type*} (H : SimpleGraph V) :
    H.oneSubdivision.edgeSet ≃ Σ e : H.edgeSet, {v : V // v ∈ e.val} where
  toFun s :=
    let pair : Sym2 (OneSubdivVertex H) → Option (V × H.edgeSet) :=
      Sym2.lift ⟨fun x y ↦ match x, y with
        | .inl v, .inr e => some (v, e)
        | .inr e, .inl v => some (v, e)
        | _, _ => none,
        fun x y ↦ by cases x <;> cases y <;> rfl⟩
    match h : pair s.val with
    | some (v, e) => ⟨e, ⟨v, by
        rcases s with ⟨q, hq⟩
        induction q using Sym2.ind with
        | _ x y =>
          cases x <;> cases y
          · simp [pair] at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact oneSubdivision_adj_inl_inr.mp (H.oneSubdivision.mem_edgeSet.mp hq)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact oneSubdivision_adj_inr_inl.mp (H.oneSubdivision.mem_edgeSet.mp hq)
          · simp [pair] at h⟩⟩
    | none => False.elim (by
        rcases s with ⟨q, hq⟩
        induction q using Sym2.ind with
        | _ x y =>
          cases x <;> cases y
          · exact oneSubdivision_adj_inl_inl (H.oneSubdivision.mem_edgeSet.mp hq)
          · simp [pair] at h
          · simp [pair] at h
          · exact oneSubdivision_adj_inr_inr (H.oneSubdivision.mem_edgeSet.mp hq))
  invFun p :=
    ⟨s(.inl p.2.val, .inr p.1),
      H.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr p.2.property)⟩
  left_inv s := by
    apply Subtype.ext
    dsimp only
    split
    · rename_i v e h
      rcases s with ⟨q, hq⟩
      induction q using Sym2.ind with
      | _ x y =>
        cases x <;> cases y
        · simp at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact Sym2.eq_swap.symm
        · simp at h
    · rename_i h
      rcases s with ⟨q, hq⟩
      induction q using Sym2.ind with
      | _ x y =>
        cases x <;> cases y
        · exact False.elim (oneSubdivision_adj_inl_inl (H.oneSubdivision.mem_edgeSet.mp hq))
        · simp at h
        · simp at h
        · exact False.elim (oneSubdivision_adj_inr_inr (H.oneSubdivision.mem_edgeSet.mp hq))
  right_inv p := by
    rcases p with ⟨e, ⟨v, hv⟩⟩
    rfl

@[simp]
lemma oneSubdivisionEdgeEquiv_symm_apply_coe {V : Type*} (H : SimpleGraph V)
    (p : Σ e : H.edgeSet, {v : V // v ∈ e.val}) :
    ((H.oneSubdivisionEdgeEquiv.symm p : H.oneSubdivision.edgeSet) :
      Sym2 (OneSubdivVertex H)) = s(.inl p.2.val, .inr p.1) := rfl

@[simp]
lemma oneSubdivisionEdgeEquiv_apply_inl_inr {V : Type*} (H : SimpleGraph V)
    (v : V) (e : H.edgeSet) (h : s(.inl v, .inr e) ∈ H.oneSubdivision.edgeSet) :
    H.oneSubdivisionEdgeEquiv ⟨s(.inl v, .inr e), h⟩ =
      ⟨e, ⟨v, oneSubdivision_adj_inl_inr.mp (H.oneSubdivision.mem_edgeSet.mp h)⟩⟩ := rfl

@[simp]
lemma oneSubdivisionEdgeEquiv_apply_inr_inl {V : Type*} (H : SimpleGraph V)
    (e : H.edgeSet) (v : V) (h : s(.inr e, .inl v) ∈ H.oneSubdivision.edgeSet) :
    H.oneSubdivisionEdgeEquiv ⟨s(.inr e, .inl v), h⟩ =
      ⟨e, ⟨v, oneSubdivision_adj_inr_inl.mp (H.oneSubdivision.mem_edgeSet.mp h)⟩⟩ := rfl

private lemma finite_and_natCard_mem_edge {V : Type*} (H : SimpleGraph V) (e : H.edgeSet) :
    Finite {v : V // v ∈ e.val} ∧ Nat.card {v : V // v ∈ e.val} = 2 := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.mp hq)
    let f : Bool → {v : V // v ∈ s(a, b)}
      | false => ⟨a, Sym2.mem_mk_left a b⟩
      | true => ⟨b, Sym2.mem_mk_right a b⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · cases x <;> cases y <;> simp [f, hab, hab.symm] at h ⊢
      · rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    let eqv : Bool ≃ {v : V // v ∈ s(a, b)} := Equiv.ofBijective f hbij
    exact ⟨Finite.of_equiv Bool eqv, by simpa using (Nat.card_congr eqv).symm⟩

/-- Finite vertex-type instance for `OneSubdivVertex H` when `V` is finite. -/
instance instFiniteOneSubdivVertex {V : Type*} [Finite V] (H : SimpleGraph V) :
    Finite (OneSubdivVertex H) :=
  inferInstanceAs (Finite (V ⊕ {e : Sym2 V // e ∈ H.edgeSet}))

/-- Finiteness of `H.oneSubdivision.edgeSet` whenever `H.edgeSet` is finite. -/
instance instFiniteOneSubdivisionEdgeSet {V : Type*} (H : SimpleGraph V) [Finite H.edgeSet] :
    Finite H.oneSubdivision.edgeSet := by
  have _ : ∀ e : H.edgeSet, Finite {v : V // v ∈ e.val} :=
    fun e ↦ (finite_and_natCard_mem_edge H e).1
  exact Finite.of_equiv _ H.oneSubdivisionEdgeEquiv.symm

/-- Every edge of `H` splits into `2` edges in `H.oneSubdivision`, giving
`H.oneSubdivision.edgeSet.ncard = 2 * H.edgeSet.ncard`. -/
theorem ncard_edgeSet_oneSubdivision {V : Type*} (H : SimpleGraph V) [Finite H.edgeSet] :
    H.oneSubdivision.edgeSet.ncard = 2 * H.edgeSet.ncard := by
  classical
  have _ : ∀ e : H.edgeSet, Finite {v : V // v ∈ e.val} :=
    fun e ↦ (finite_and_natCard_mem_edge H e).1
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let _ : ∀ e : H.edgeSet, Fintype {v : V // v ∈ e.val} := fun _ ↦ Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_congr H.oneSubdivisionEdgeEquiv,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h2 : ∀ e : H.edgeSet, Fintype.card {v : V // v ∈ e.val} = 2 := fun e ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact (finite_and_natCard_mem_edge H e).2
  simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Every original vertex `.inl v` has the same degree (`neighborSet.ncard`) in
`H.oneSubdivision` as `v` has in `H`. -/
theorem ncard_neighborSet_oneSubdivision_inl {V : Type*} (H : SimpleGraph V) (v : V) :
    (H.oneSubdivision.neighborSet (.inl v)).ncard = (H.neighborSet v).ncard := by
  let f : H.neighborSet v → H.oneSubdivision.neighborSet (.inl v) :=
    fun w ↦ ⟨.inr ⟨s(v, w.val), H.mem_edgeSet.mpr w.property⟩, Sym2.mem_mk_left v w.val⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun w₁ w₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hs : s(v, w₁.val) = s(v, w₂.val) := by
        simpa [f] using congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨_, h12⟩ | ⟨hvw₂, _⟩
      · exact Subtype.ext h12
      · exact False.elim (H.ne_of_adj w₂.property hvw₂)
    · rcases y with u | ⟨q, hq⟩
      · exact False.elim hy
      · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hy
        exact ⟨⟨w, H.mem_edgeSet.mp hq⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- Every edge-midpoint vertex `.inr e` has degree (`neighborSet.ncard`) equal to `2` in
`H.oneSubdivision`. -/
theorem ncard_neighborSet_oneSubdivision_inr {V : Type*} (H : SimpleGraph V) (e : H.edgeSet) :
    (H.oneSubdivision.neighborSet (.inr e)).ncard = 2 := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.mp hq)
    have hset : H.oneSubdivision.neighborSet (.inr ⟨s(a, b), hq⟩) = {.inl a, .inl b} := by
      ext z
      rcases z with v | e'
      · simp [Sym2.mem_iff]
      · simp
    rw [hset, Set.ncard_pair (by simp [hab])]

private lemma reachable_oneSubdivision_inl_of_adj {V : Type*} {H : SimpleGraph V} {u v : V}
    (hadj : H.Adj u v) : H.oneSubdivision.Reachable (.inl u) (.inl v) := by
  let e : H.edgeSet := ⟨s(u, v), H.mem_edgeSet.mpr hadj⟩
  have h1 : H.oneSubdivision.Adj (.inl u) (.inr e) := Sym2.mem_mk_left u v
  have h2 : H.oneSubdivision.Adj (.inr e) (.inl v) := Sym2.mem_mk_right u v
  exact h1.reachable.trans h2.reachable

private lemma reachable_oneSubdivision_inl_of_reachable {V : Type*} {H : SimpleGraph V} {u v : V}
    (hr : H.Reachable u v) : H.oneSubdivision.Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | cons hadj _ ih => exact (reachable_oneSubdivision_inl_of_adj hadj).trans ih

/-- If `H` is connected, then its `1`-subdivision `H.oneSubdivision` is connected. -/
theorem Connected.oneSubdivision {V : Type*} {H : SimpleGraph V} (hH : H.Connected) :
    H.oneSubdivision.Connected := by
  obtain ⟨v₀⟩ := hH.nonempty
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl v₀, fun z ↦ ?_⟩
  rcases z with v | ⟨q, hq⟩
  · exact reachable_oneSubdivision_inl_of_reachable (hH.preconnected v₀ v)
  · induction q using Sym2.ind with
    | _ a b =>
      have h1 := reachable_oneSubdivision_inl_of_reachable (hH.preconnected v₀ a)
      have h2 : H.oneSubdivision.Adj (.inl a) (.inr ⟨s(a, b), hq⟩) := Sym2.mem_mk_left a b
      exact h1.trans h2.reachable

private lemma sym2_eq_of_mem_of_mem_of_ne {V : Type*} {q : Sym2 V} {u v : V}
    (hu : u ∈ q) (hv : v ∈ q) (hne : u ≠ v) : q = s(u, v) := by
  induction q using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact False.elim (hne rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (hne rfl)

private lemma walk_support_eq_cons {W : Type*} {G : SimpleGraph W} {a b : W} (p : G.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

private lemma exists_contracted_trail {V : Type*} {F : SimpleGraph V} :
    ∀ (k : ℕ) {x y : OneSubdivVertex F} {u v : V} (w : F.oneSubdivision.Walk x y),
      x = .inl u → y = .inl v → w.length ≤ 2 * k → w.IsTrail →
      ∃ q : F.Walk u v,
        2 * q.length = w.length ∧
        q.edges = w.support.tail.filterMap (fun | .inl _ => none | .inr e => some e.val) ∧
        q.support.tail = w.support.tail.filterMap (fun | .inl z => some z | .inr _ => none)
  | 0, _, _, u, v, w, hx, hy, hlen, _ => by
    cases w with
    | nil =>
      obtain rfl : u = v := Sum.inl.inj (hx.symm.trans hy)
      exact ⟨.nil, rfl, rfl, rfl⟩
    | cons _ _ =>
      simp only [Walk.length_cons, Nat.mul_zero, nonpos_iff_eq_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false] at hlen
  | k + 1, _, _, u, v, w, hx, hy, hlen, ht => by
    cases w with
    | nil =>
      obtain rfl : u = v := Sum.inl.inj (hx.symm.trans hy)
      exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x z y h1 w₁ =>
      cases w₁ with
      | nil =>
        subst hx hy
        exact False.elim h1
      | @cons z z' y h2 w₂ =>
        subst hx
        rcases z with _ | e
        · exact False.elim h1
        rcases z' with u' | _
        · have hnodup : (s(.inl u, .inr e) :: s(.inr e, .inl u') :: w₂.edges).Nodup := by
            simpa [Walk.isTrail_def] using ht
          have hne_edge : (s(.inl u, .inr e) : Sym2 (OneSubdivVertex F)) ≠ s(.inr e, .inl u') := by
            intro h
            rw [h] at hnodup
            exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
          have huu' : u ≠ u' := fun h ↦ hne_edge (h ▸ Sym2.eq_swap)
          have he_eq : e.val = s(u, u') := sym2_eq_of_mem_of_mem_of_ne h1 h2 huu'
          have hadj : F.Adj u u' := F.mem_edgeSet.mp (he_eq ▸ e.property)
          have ht₂ : w₂.IsTrail := ⟨(List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).2⟩
          have hlen₂ : w₂.length ≤ 2 * k := by
            simp only [Walk.length_cons] at hlen
            omega
          obtain ⟨q₂, hqlen, hqedges, hqsupp⟩ :=
            exists_contracted_trail k w₂ rfl hy hlen₂ ht₂
          refine ⟨.cons hadj q₂, ?_, ?_, ?_⟩
          · simp only [Walk.length_cons]
            omega
          · simp only [Walk.edges_cons, Walk.support_cons, List.tail_cons, List.filterMap_cons]
            rw [walk_support_eq_cons w₂, List.filterMap_cons, he_eq, hqedges]
          · simp only [Walk.support_cons, List.tail_cons, List.filterMap_cons]
            rw [walk_support_eq_cons w₂, List.filterMap_cons, ← hqsupp]
            exact walk_support_eq_cons q₂
        · exact False.elim h2

private lemma not_isCycle_oneSubdivision_inl {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic)
    {v₀ : V} (c : F.oneSubdivision.Walk (.inl v₀) (.inl v₀)) (hc : c.IsCycle) : False := by
  obtain ⟨q, hqlen, hqedges, hqsupp⟩ :=
    exists_contracted_trail c.length c rfl rfl (by omega) hc.isTrail
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hq_ne_nil : q ≠ .nil := by
    rintro rfl
    simp at hqlen
    omega
  have hq_trail : q.IsTrail := by
    rw [Walk.isTrail_def, hqedges]
    refine hc.support_nodup.filterMap fun x y z hx hy ↦ ?_
    rcases x with _ | e₁ <;> simp at hx
    rcases y with _ | e₂ <;> simp at hy
    exact congrArg Sum.inr (Subtype.ext (hx.trans hy.symm))
  have hq_supp : q.support.tail.Nodup := by
    rw [hqsupp]
    refine hc.support_nodup.filterMap fun x y z hx hy ↦ ?_
    rcases x with u₁ | _ <;> simp at hx
    rcases y with u₂ | _ <;> simp at hy
    exact congrArg Sum.inl (hx.trans hy.symm)
  have hq_cycle : q.IsCycle := ⟨⟨hq_trail, hq_ne_nil⟩, hq_supp⟩
  exact hF q hq_cycle

/-- If `F` is acyclic (a forest), then its `1`-subdivision `F.oneSubdivision` is acyclic. -/
theorem IsAcyclic.oneSubdivision {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.oneSubdivision.IsAcyclic := by
  classical
  intro x c hc
  rcases x with v₀ | e₀
  · exact not_isCycle_oneSubdivision_inl hF c hc
  · cases h : c with
    | nil => exact hc.not_nil (h ▸ Walk.Nil.nil)
    | @cons _ y _ hadj p =>
      rcases y with v₀ | _
      · have hmem : (.inl v₀ : OneSubdivVertex F) ∈ c.support := by
          rw [h, Walk.support_cons]
          exact List.mem_cons_of_mem _ p.start_mem_support
        exact not_isCycle_oneSubdivision_inl hF (c.rotate (.inl v₀) hmem) (hc.rotate hmem)
      · exact False.elim hadj

/-- If `T` is a tree, then its `1`-subdivision `T.oneSubdivision` is a tree. -/
theorem IsTree.oneSubdivision {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    T.oneSubdivision.IsTree :=
  ⟨hT.connected.oneSubdivision, hT.isAcyclic.oneSubdivision⟩

end StructuralProperties

/-! ### 2. The Liang–Wong–Zhu Subdivision Theorem -/

section LiangWongZhuSubdivision

private noncomputable def subdivEdgeLabeling {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (a : T.EdgeLabeling ℕ) : T.oneSubdivision.EdgeLabeling ℕ := by
  classical
  exact fun E ↦
    let p := T.oneSubdivisionEdgeEquiv E
    if p.1 ∈ hT.outEdgeSet r p.2.val then T.edgeSet.ncard + a p.1 else a p.1

private lemma subdivEdgeLabeling_of_mem_outEdgeSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (a : T.EdgeLabeling ℕ) {e : T.edgeSet} {w : V}
    {hE : s(.inl w, .inr e) ∈ T.oneSubdivision.edgeSet} (he : e ∈ hT.outEdgeSet r w) :
    subdivEdgeLabeling hT r a ⟨s(.inl w, .inr e), hE⟩ = T.edgeSet.ncard + a e := by
  classical
  simp [subdivEdgeLabeling, he]

private lemma subdivEdgeLabeling_of_notMem_outEdgeSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (a : T.EdgeLabeling ℕ) {e : T.edgeSet} {w : V}
    {hE : s(.inl w, .inr e) ∈ T.oneSubdivision.edgeSet} (he : e ∉ hT.outEdgeSet r w) :
    subdivEdgeLabeling hT r a ⟨s(.inl w, .inr e), hE⟩ = a e := by
  classical
  simp [subdivEdgeLabeling, he]

private lemma parentEdge_notMem_outEdgeSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    hT.parentEdge r hv ∉ hT.outEdgeSet r v := by
  rw [IsTree.mem_outEdgeSet_iff]
  rintro ⟨c, hc, hs⟩
  rw [IsTree.parentEdge_coe] at hs
  rcases Sym2.eq_iff.mp hs with ⟨hpv, _⟩ | ⟨hpc, _⟩
  · exact (hT.isChild_treeParent hv).ne hpv
  · have hl1 := hc.vertexLength_eq
    have hl2 := hT.vertexLength_treeParent_add_one hv
    rw [hpc] at hl2
    omega

private lemma isBijectiveEdgeLabeling_subdivEdgeLabeling {V : Type*} {T : SimpleGraph V}
    [Finite T.edgeSet] (hT : T.IsTree) (r : V) {a : T.EdgeLabeling ℕ}
    (ha : T.IsBijectiveEdgeLabeling a) :
    T.oneSubdivision.IsBijectiveEdgeLabeling (subdivEdgeLabeling hT r a) := by
  classical
  rw [isBijectiveEdgeLabeling_iff, ncard_edgeSet_oneSubdivision]
  let m₀ := T.edgeSet.ncard
  refine ⟨fun E _ ↦ ?_, fun E₁ _ E₂ _ hfeq ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : 1 ≤ a (T.oneSubdivisionEdgeEquiv E).1 := ha.one_le _
    have h2 : a (T.oneSubdivisionEdgeEquiv E).1 ≤ T.edgeSet.ncard := ha.le_ncard_edgeSet _
    change (if (T.oneSubdivisionEdgeEquiv E).1 ∈ hT.outEdgeSet r (T.oneSubdivisionEdgeEquiv E).2.val
      then T.edgeSet.ncard + a (T.oneSubdivisionEdgeEquiv E).1
      else a (T.oneSubdivisionEdgeEquiv E).1) ∈ Set.Icc 1 (2 * T.edgeSet.ncard)
    split_ifs <;> exact ⟨by omega, by omega⟩
  · set p₁ := T.oneSubdivisionEdgeEquiv E₁
    set p₂ := T.oneSubdivisionEdgeEquiv E₂
    have ha₁_lo : 1 ≤ a p₁.1 := ha.one_le _
    have ha₁_hi : a p₁.1 ≤ T.edgeSet.ncard := ha.le_ncard_edgeSet _
    have ha₂_lo : 1 ≤ a p₂.1 := ha.one_le _
    have ha₂_hi : a p₂.1 ≤ T.edgeSet.ncard := ha.le_ncard_edgeSet _
    change (if p₁.1 ∈ hT.outEdgeSet r p₁.2.val
      then T.edgeSet.ncard + a p₁.1 else a p₁.1) =
      (if p₂.1 ∈ hT.outEdgeSet r p₂.2.val
      then T.edgeSet.ncard + a p₂.1 else a p₂.1) at hfeq
    have hiff_and_eq :
        (p₁.1 ∈ hT.outEdgeSet r p₁.2.val ↔ p₂.1 ∈ hT.outEdgeSet r p₂.2.val) ∧ a p₁.1 = a p₂.1 := by
      split_ifs at hfeq with h₁ h₂ h₂
      · exact ⟨iff_of_true h₁ h₂, by omega⟩
      · omega
      · omega
      · exact ⟨iff_of_false h₁ h₂, hfeq⟩
    have he_eq : p₁.1 = p₂.1 := ha.injective hiff_and_eq.2
    obtain ⟨u, hc_mem⟩ := Set.mem_iUnion.mp (show p₁.1 ∈ ⋃ u : V, hT.outEdgeSet r u by
      rw [hT.iUnion_outEdgeSet_eq_univ r]; trivial)
    obtain ⟨c, huc, hs⟩ := (hT.mem_outEdgeSet_iff).mp hc_mem
    have hc_not : p₁.1 ∉ hT.outEdgeSet r c := fun h ↦
      Set.disjoint_left.mp (hT.pairwiseDisjoint_outEdgeSet r trivial trivial huc.ne) hc_mem h
    have hw₁_or : p₁.2.val = u ∨ p₁.2.val = c := Sym2.mem_iff.mp (hs ▸ p₁.2.property)
    have hp₂_mem : p₂.2.val ∈ s(u, c) := by
      rw [← hs, he_eq]
      exact p₂.2.property
    have hw₂_or : p₂.2.val = u ∨ p₂.2.val = c := Sym2.mem_iff.mp hp₂_mem
    have hw_eq : p₁.2.val = p₂.2.val := by
      have hiff' : p₁.1 ∈ hT.outEdgeSet r p₁.2.val ↔ p₁.1 ∈ hT.outEdgeSet r p₂.2.val := by
        simpa [← he_eq] using hiff_and_eq.1
      rcases hw₁_or with hw₁ | hw₁ <;> rcases hw₂_or with hw₂ | hw₂
      · exact hw₁.trans hw₂.symm
      · rw [hw₁, hw₂] at hiff'
        exact False.elim (hc_not (hiff'.mp hc_mem))
      · rw [hw₁, hw₂] at hiff'
        exact False.elim (hc_not (hiff'.mpr hc_mem))
      · exact hw₁.trans hw₂.symm
    have hp_eq : p₁ = p₂ := by
      rcases p₁ with ⟨e₁, w₁, hw₁⟩
      rcases p₂ with ⟨e₂, w₂, hw₂⟩
      dsimp only at he_eq hw_eq
      subst he_eq hw_eq
      rfl
    exact T.oneSubdivisionEdgeEquiv.injective hp_eq
  · rcases hy with ⟨hy₁, hy₂⟩
    by_cases hle : y ≤ m₀
    · obtain ⟨e, hae⟩ := ha.exists_edge_eq hy₁ hle
      obtain ⟨u, hc_mem⟩ := Set.mem_iUnion.mp (show e ∈ ⋃ u : V, hT.outEdgeSet r u by
        rw [hT.iUnion_outEdgeSet_eq_univ r]; trivial)
      obtain ⟨c, huc, hs⟩ := (hT.mem_outEdgeSet_iff).mp hc_mem
      have hc_not : e ∉ hT.outEdgeSet r c := fun h ↦
        Set.disjoint_left.mp (hT.pairwiseDisjoint_outEdgeSet r trivial trivial huc.ne) hc_mem h
      have hce : c ∈ e.val := hs ▸ Sym2.mem_mk_right u c
      refine ⟨⟨s(.inl c, .inr e),
        T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hce)⟩,
        Set.mem_univ _, ?_⟩
      rw [subdivEdgeLabeling_of_notMem_outEdgeSet hT r a hc_not, hae]
    · obtain ⟨e, hae⟩ := ha.exists_edge_eq (k := y - m₀) (by omega) (by omega)
      obtain ⟨u, hc_mem⟩ := Set.mem_iUnion.mp (show e ∈ ⋃ u : V, hT.outEdgeSet r u by
        rw [hT.iUnion_outEdgeSet_eq_univ r]; trivial)
      obtain ⟨c, _, hs⟩ := (hT.mem_outEdgeSet_iff).mp hc_mem
      have hue : u ∈ e.val := hs ▸ Sym2.mem_mk_left u c
      refine ⟨⟨s(.inl u, .inr e),
        T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hue)⟩,
        Set.mem_univ _, ?_⟩
      rw [subdivEdgeLabeling_of_mem_outEdgeSet hT r a hc_mem, hae]
      omega

private lemma inducedWeight_oneSubdivision_inl_eq {V : Type*} {H : SimpleGraph V}
    [Finite H.edgeSet] (f : H.oneSubdivision.EdgeLabeling ℕ) (v : V) :
    H.oneSubdivision.inducedWeight f (.inl v) =
      H.inducedWeight
        ((fun e ↦ by
          classical
          exact if hv : v ∈ e.val then
            f ⟨s(.inl v, .inr e),
              H.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hv)⟩
          else 0) : H.EdgeLabeling ℕ) v := by
  classical
  let b : H.EdgeLabeling ℕ := fun e ↦
    if hv : v ∈ e.val then
      f ⟨s(.inl v, .inr e),
        H.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hv)⟩
    else 0
  change H.oneSubdivision.inducedWeight f (.inl v) = H.inducedWeight b v
  rw [inducedWeight_def (G := H.oneSubdivision), inducedWeight_def (G := H)]
  refine (Finset.sum_bij
    (fun (e : H.edgeSet) he ↦
      have hv : v ∈ e.val :=
        (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using he :
          e.val ∈ H.incidenceSet v).2
      (⟨s(.inl v, .inr e),
        H.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hv)⟩ :
        H.oneSubdivision.edgeSet))
    (fun e he ↦ by
      have hv : v ∈ e.val :=
        (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using he :
          e.val ∈ H.incidenceSet v).2
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨H.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hv),
        Sym2.mem_mk_left (Sum.inl v) (Sum.inr e)⟩)
    (fun e₁ he₁ e₂ he₂ h ↦ by
      have h' := congrArg H.oneSubdivisionEdgeEquiv h
      simpa using congrArg Sigma.fst h')
    (fun E hE ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hE
      let p := H.oneSubdivisionEdgeEquiv E
      have hE_eq : E = H.oneSubdivisionEdgeEquiv.symm p :=
        (H.oneSubdivisionEdgeEquiv.symm_apply_apply E).symm
      have hmem : (.inl v : OneSubdivVertex H) ∈ s(.inl p.2.val, .inr p.1) := by
        simpa [← H.oneSubdivisionEdgeEquiv_symm_apply_coe p, ← hE_eq] using hE.2
      have hpv : v = p.2.val := by
        rcases Sym2.mem_iff.mp hmem with h | h
        · exact Sum.inl.inj h
        · cases h
      have hv_mem : v ∈ p.1.val := hpv ▸ p.2.property
      refine ⟨p.1, ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨p.1.property, hv_mem⟩
      · apply Subtype.ext
        rw [hE_eq, H.oneSubdivisionEdgeEquiv_symm_apply_coe]
        simp [hpv])
    (fun e he ↦ by
      have hv : v ∈ e.val :=
        (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using he :
          e.val ∈ H.incidenceSet v).2
      change b e = _
      simp [b, hv])).symm

private lemma inducedWeight_subdivEdgeLabeling_inl_root {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (a : T.EdgeLabeling ℕ) :
    T.oneSubdivision.inducedWeight (subdivEdgeLabeling hT r a) (.inl r) =
      hT.outDegree r r * T.edgeSet.ncard + ∑ e ∈ hT.outEdgeFinset r r, a e := by
  classical
  let a₀ : T.edgeSet → ℕ := a
  let b : T.EdgeLabeling ℕ := fun e ↦
    if hv : r ∈ e.val then
      subdivEdgeLabeling hT r a
        ⟨s(.inl r, .inr e),
          T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hv)⟩
    else 0
  have h1 : T.oneSubdivision.inducedWeight (subdivEdgeLabeling hT r a) (.inl r) =
      T.inducedWeight b r := inducedWeight_oneSubdivision_inl_eq _ r
  rw [h1, hT.inducedWeight_root_eq_sum_outEdgeFinset r b]
  have hcongr : ∑ e ∈ hT.outEdgeFinset r r, (b : T.edgeSet → ℕ) e =
      ∑ e ∈ hT.outEdgeFinset r r, (T.edgeSet.ncard + a₀ e) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : e ∈ hT.outEdgeSet r r := (hT.mem_outEdgeFinset_iff).mp he
    obtain ⟨c, _, hs⟩ := (hT.mem_outEdgeSet_iff).mp he'
    have hre : r ∈ e.val := hs ▸ Sym2.mem_mk_left r c
    change (if hv : r ∈ e.val then subdivEdgeLabeling hT r a
      ⟨s(.inl r, .inr e),
        T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hv)⟩ else 0) = _
    rw [dite_eq_left hre]
    exact subdivEdgeLabeling_of_mem_outEdgeSet hT r a he'
  change ∑ e ∈ hT.outEdgeFinset r r, (b : T.edgeSet → ℕ) e =
    hT.outDegree r r * T.edgeSet.ncard + ∑ e ∈ hT.outEdgeFinset r r, a₀ e
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, hT.card_outEdgeFinset_eq_outDegree,
    smul_eq_mul]

private lemma inducedWeight_subdivEdgeLabeling_inl_ne_root {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v : V} (hv : v ≠ r) (a : T.EdgeLabeling ℕ) :
    T.oneSubdivision.inducedWeight (subdivEdgeLabeling hT r a) (.inl v) =
      a (hT.parentEdge r hv) + hT.outDegree r v * T.edgeSet.ncard +
        ∑ e ∈ hT.outEdgeFinset r v, a e := by
  classical
  let a₀ : T.edgeSet → ℕ := a
  let b : T.EdgeLabeling ℕ := fun e ↦
    if h : v ∈ e.val then
      subdivEdgeLabeling hT r a
        ⟨s(.inl v, .inr e),
          T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr h)⟩
    else 0
  have h1 : T.oneSubdivision.inducedWeight (subdivEdgeLabeling hT r a) (.inl v) =
      T.inducedWeight b v := inducedWeight_oneSubdivision_inl_eq _ v
  rw [h1, hT.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset hv b]
  have hvp : v ∈ (hT.parentEdge r hv).val := by
    rw [IsTree.parentEdge_coe]
    exact Sym2.mem_mk_right _ v
  have hp_val : (b : T.edgeSet → ℕ) (hT.parentEdge r hv) = a₀ (hT.parentEdge r hv) := by
    change (if h : v ∈ (hT.parentEdge r hv).val then subdivEdgeLabeling hT r a
      ⟨s(.inl v, .inr (hT.parentEdge r hv)),
        T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr h)⟩ else 0) = _
    rw [dite_eq_left hvp]
    exact subdivEdgeLabeling_of_notMem_outEdgeSet hT r a (parentEdge_notMem_outEdgeSet hT hv)
  have hcongr : ∑ e ∈ hT.outEdgeFinset r v, (b : T.edgeSet → ℕ) e =
      ∑ e ∈ hT.outEdgeFinset r v, (T.edgeSet.ncard + a₀ e) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : e ∈ hT.outEdgeSet r v := (hT.mem_outEdgeFinset_iff).mp he
    obtain ⟨c, _, hs⟩ := (hT.mem_outEdgeSet_iff).mp he'
    have hve : v ∈ e.val := hs ▸ Sym2.mem_mk_left v c
    change (if h : v ∈ e.val then subdivEdgeLabeling hT r a
      ⟨s(.inl v, .inr e),
        T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr h)⟩ else 0) = _
    rw [dite_eq_left hve]
    exact subdivEdgeLabeling_of_mem_outEdgeSet hT r a he'
  change (b : T.edgeSet → ℕ) (hT.parentEdge r hv) +
      ∑ e ∈ hT.outEdgeFinset r v, (b : T.edgeSet → ℕ) e =
    a₀ (hT.parentEdge r hv) + hT.outDegree r v * T.edgeSet.ncard +
      ∑ e ∈ hT.outEdgeFinset r v, a₀ e
  rw [hp_val, hcongr, Finset.sum_add_distrib, Finset.sum_const,
    hT.card_outEdgeFinset_eq_outDegree, smul_eq_mul, add_assoc]

private lemma inducedWeight_subdivEdgeLabeling_inr {V : Type*} {T : SimpleGraph V}
    [Finite T.edgeSet] (hT : T.IsTree) (r : V) (a : T.EdgeLabeling ℕ) (e : T.edgeSet) :
    T.oneSubdivision.inducedWeight (subdivEdgeLabeling hT r a) (.inr e) =
      T.edgeSet.ncard + 2 * a e := by
  classical
  obtain ⟨u, hc_mem⟩ := Set.mem_iUnion.mp (show e ∈ ⋃ u : V, hT.outEdgeSet r u by
    rw [hT.iUnion_outEdgeSet_eq_univ r]; trivial)
  obtain ⟨c, huc, hs⟩ := (hT.mem_outEdgeSet_iff).mp hc_mem
  have hc_not : e ∉ hT.outEdgeSet r c := fun h ↦
    Set.disjoint_left.mp (hT.pairwiseDisjoint_outEdgeSet r trivial trivial huc.ne) hc_mem h
  have hue : u ∈ e.val := hs ▸ Sym2.mem_mk_left u c
  have hce : c ∈ e.val := hs ▸ Sym2.mem_mk_right u c
  let Eu : T.oneSubdivision.edgeSet :=
    ⟨s(.inl u, .inr e), T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hue)⟩
  let Ec : T.oneSubdivision.edgeSet :=
    ⟨s(.inl c, .inr e), T.oneSubdivision.mem_edgeSet.mpr (oneSubdivision_adj_inl_inr.mpr hce)⟩
  have hne : Eu ≠ Ec := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huc.ne (Sum.inl.inj h1)
    · cases h1
  have hinc : (Set.toFinite
      {E : T.oneSubdivision.edgeSet | E.val ∈ T.oneSubdivision.incidenceSet (.inr e)}).toFinset =
      {Eu, Ec} := by
    ext E
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩
    · let p := T.oneSubdivisionEdgeEquiv E
      have hE_eq : E = T.oneSubdivisionEdgeEquiv.symm p :=
        (T.oneSubdivisionEdgeEquiv.symm_apply_apply E).symm
      rcases p with ⟨e', w, hw⟩
      have hmem : (.inr e : OneSubdivVertex T) ∈ s(.inl w, .inr e') := by
        simpa [← T.oneSubdivisionEdgeEquiv_symm_apply_coe ⟨e', w, hw⟩, ← hE_eq] using hE.2
      have hpe : e' = e := by
        rcases Sym2.mem_iff.mp hmem with h | h
        · cases h
        · exact (Sum.inr.inj h).symm
      subst hpe
      rcases Sym2.mem_iff.mp (hs ▸ hw) with rfl | rfl
      · exact Or.inl (Subtype.ext (by rw [hE_eq]; rfl))
      · exact Or.inr (Subtype.ext (by rw [hE_eq]; rfl))
    · rcases hE with rfl | rfl
      · exact ⟨Eu.property, Sym2.mem_mk_right (Sum.inl u) (Sum.inr e)⟩
      · exact ⟨Ec.property, Sym2.mem_mk_right (Sum.inl c) (Sum.inr e)⟩
  rw [inducedWeight_def, hinc,
    Finset.sum_pair (f := (subdivEdgeLabeling hT r a : T.oneSubdivision.edgeSet → ℕ)) hne]
  have hfu : subdivEdgeLabeling hT r a Eu = T.edgeSet.ncard + a e :=
    subdivEdgeLabeling_of_mem_outEdgeSet hT r a hc_mem
  have hfc : subdivEdgeLabeling hT r a Ec = a e :=
    subdivEdgeLabeling_of_notMem_outEdgeSet hT r a hc_not
  change subdivEdgeLabeling hT r a Eu + subdivEdgeLabeling hT r a Ec = T.edgeSet.ncard + 2 * a e
  rw [hfu, hfc]
  omega

private lemma eq_of_mod_eq_of_mem_Icc {m x y : ℕ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ m)
    (hy₁ : 1 ≤ y) (hy₂ : y ≤ m) (hmod : x % m = y % m) : x = y := by
  by_cases hxm : x = m <;> by_cases hym : y = m
  · exact hxm.trans hym.symm
  · rw [hxm, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rw [hym, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod

private lemma isAntimagic_oneSubdivision_of_root_labeling {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    (r : V) (hr_deg : 3 ≤ (T.neighborSet r).ncard) {a : T.EdgeLabeling ℕ}
    (ha : T.IsBijectiveEdgeLabeling a)
    (hout_mod : ∀ u : V, u ≠ r → 1 ≤ hT.outDegree r u →
      (∑ e ∈ hT.outEdgeFinset r u, a e) % T.edgeSet.ncard = 0 ∧
        T.edgeSet.ncard ≤ ∑ e ∈ hT.outEdgeFinset r u, a e)
    (hrem_ne : ∀ (u : V) (hu : u ≠ r), ¬ T.IsLeaf u →
      a (hT.parentEdge r hu) % T.edgeSet.ncard ≠
        (∑ e ∈ hT.outEdgeFinset r r, a e) % T.edgeSet.ncard) :
    T.oneSubdivision.IsAntimagic := by
  classical
  set m₀ := T.edgeSet.ncard
  let f := subdivEdgeLabeling hT r a
  have hf_bij : T.oneSubdivision.IsBijectiveEdgeLabeling f :=
    isBijectiveEdgeLabeling_subdivEdgeLabeling hT r ha
  have hr_out : 3 ≤ hT.outDegree r r := by
    rwa [hT.outDegree_root_eq_ncard_neighborSet r]
  have hr_sum_pos : 1 ≤ ∑ e ∈ hT.outEdgeFinset r r, a e := by
    have hpos : 0 < (hT.outEdgeFinset r r).card := by
      rw [hT.card_outEdgeFinset_eq_outDegree]
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
    exact (ha.one_le e₀).trans (Finset.single_le_sum (fun e _ ↦ Nat.zero_le (a e)) he₀)
  have hleaf_ne_r : ∀ v : V, T.IsLeaf v → v ≠ r := fun v hv hvr ↦ by
    have h1 : (T.neighborSet v).ncard = 1 := isLeaf_iff_ncard_neighborSet_eq_one.mp hv
    rw [hvr] at h1
    omega
  have hleaf_wt : ∀ (v : V) (hv_leaf : T.IsLeaf v),
      T.oneSubdivision.inducedWeight f (.inl v) =
        a (hT.parentEdge r (hleaf_ne_r v hv_leaf)) := fun v hv_leaf ↦ by
    have hv : v ≠ r := hleaf_ne_r v hv_leaf
    have hout0 : hT.outDegree r v = 0 := (hT.outDegree_eq_zero_iff_isLeaf_of_ne hv).mpr hv_leaf
    have hempty : hT.outEdgeFinset r v = ∅ :=
      Finset.card_eq_zero.mp (by rw [hT.card_outEdgeFinset_eq_outDegree, hout0])
    rw [inducedWeight_subdivEdgeLabeling_inl_ne_root hT hv a, hout0, hempty,
      Finset.sum_empty (f := (a : T.edgeSet → ℕ))]
    simp
  have hnonleaf_gt : ∀ u : V, ¬ T.IsLeaf u →
      3 * m₀ < T.oneSubdivision.inducedWeight f (.inl u) := fun u hu_nl ↦ by
    by_cases hur : u = r
    · subst hur
      rw [inducedWeight_subdivEdgeLabeling_inl_root hT u a]
      have hmul : 3 * m₀ ≤ hT.outDegree u u * m₀ := Nat.mul_le_mul_right m₀ hr_out
      change 3 * m₀ < hT.outDegree u u * m₀ + ∑ e ∈ hT.outEdgeFinset u u, a e
      omega
    · have hout_ne0 : hT.outDegree r u ≠ 0 :=
        fun h0 ↦ hu_nl ((hT.outDegree_eq_zero_iff_isLeaf_of_ne hur).mp h0)
      have hout_ge2 : 2 ≤ hT.outDegree r u := by
        have h1 := hT.outDegree_add_one_eq_ncard_neighborSet hur
        have h2 := hdeg2 u
        omega
      have hsum_ge : m₀ ≤ ∑ e ∈ hT.outEdgeFinset r u, a e := (hout_mod u hur (by omega)).2
      have ha_pos : 1 ≤ a (hT.parentEdge r hur) := ha.one_le _
      have hmul : 2 * m₀ ≤ hT.outDegree r u * m₀ := Nat.mul_le_mul_right m₀ hout_ge2
      rw [inducedWeight_subdivEdgeLabeling_inl_ne_root hT hur a]
      change 3 * m₀ <
        a (hT.parentEdge r hur) + hT.outDegree r u * m₀ + ∑ e ∈ hT.outEdgeFinset r u, a e
      omega
  have hnonleaf_mod_ne : ∀ (u : V) (hu : u ≠ r), ¬ T.IsLeaf u →
      T.oneSubdivision.inducedWeight f (.inl u) % m₀ = a (hT.parentEdge r hu) % m₀ :=
    fun u hu hu_nl ↦ by
      have hout_pos : 1 ≤ hT.outDegree r u := by
        have h0 : hT.outDegree r u ≠ 0 :=
          fun h ↦ hu_nl ((hT.outDegree_eq_zero_iff_isLeaf_of_ne hu).mp h)
        omega
      have hmod0 : (∑ e ∈ hT.outEdgeFinset r u, a e) % m₀ = 0 := (hout_mod u hu hout_pos).1
      rw [inducedWeight_subdivEdgeLabeling_inl_ne_root hT hu a, add_assoc, Nat.add_mod,
        Nat.add_mod (hT.outDegree r u * m₀), Nat.mul_mod_left, hmod0]
      simp
  have hroot_mod :
      T.oneSubdivision.inducedWeight f (.inl r) % m₀ =
        (∑ e ∈ hT.outEdgeFinset r r, a e) % m₀ := by
    rw [inducedWeight_subdivEdgeLabeling_inl_root hT r a, Nat.add_mod, Nat.mul_mod_left,
      zero_add, Nat.mod_mod]
  refine ⟨f, hf_bij, fun z₁ z₂ heq ↦ ?_⟩
  rcases z₁ with v₁ | e₁ <;> rcases z₂ with v₂ | e₂
  · by_cases hl₁ : T.IsLeaf v₁ <;> by_cases hl₂ : T.IsLeaf v₂
    · rw [hleaf_wt v₁ hl₁, hleaf_wt v₂ hl₂] at heq
      exact congrArg Sum.inl
        (hT.parentEdge_injective r _ _ (ha.injective heq))
    · have hle : T.oneSubdivision.inducedWeight f (.inl v₁) ≤ m₀ := by
        rw [hleaf_wt v₁ hl₁]
        exact ha.le_ncard_edgeSet _
      have hgt := hnonleaf_gt v₂ hl₂
      omega
    · have hgt := hnonleaf_gt v₁ hl₁
      have hle : T.oneSubdivision.inducedWeight f (.inl v₂) ≤ m₀ := by
        rw [hleaf_wt v₂ hl₂]
        exact ha.le_ncard_edgeSet _
      omega
    · by_cases hv₁ : v₁ = r <;> by_cases hv₂ : v₂ = r
      · exact congrArg Sum.inl (hv₁.trans hv₂.symm)
      · subst hv₁
        have hm := congrArg (· % m₀) heq
        rw [hroot_mod, hnonleaf_mod_ne v₂ hv₂ hl₂] at hm
        exact False.elim (hrem_ne v₂ hv₂ hl₂ hm.symm)
      · subst hv₂
        have hm := congrArg (· % m₀) heq
        rw [hnonleaf_mod_ne v₁ hv₁ hl₁, hroot_mod] at hm
        exact False.elim (hrem_ne v₁ hv₁ hl₁ hm)
      · have hm := congrArg (· % m₀) heq
        rw [hnonleaf_mod_ne v₁ hv₁ hl₁, hnonleaf_mod_ne v₂ hv₂ hl₂] at hm
        have ha_eq : a (hT.parentEdge r hv₁) = a (hT.parentEdge r hv₂) :=
          eq_of_mod_eq_of_mem_Icc (ha.one_le _) (ha.le_ncard_edgeSet _)
            (ha.one_le _) (ha.le_ncard_edgeSet _) hm
        exact congrArg Sum.inl (hT.parentEdge_injective r hv₁ hv₂ (ha.injective ha_eq))
  · have he₂_wt : T.oneSubdivision.inducedWeight f (.inr e₂) = m₀ + 2 * a e₂ :=
      inducedWeight_subdivEdgeLabeling_inr hT r a e₂
    have ha₂_lo : 1 ≤ a e₂ := ha.one_le e₂
    have ha₂_hi : a e₂ ≤ m₀ := ha.le_ncard_edgeSet e₂
    by_cases hl₁ : T.IsLeaf v₁
    · have hle : T.oneSubdivision.inducedWeight f (.inl v₁) ≤ m₀ := by
        rw [hleaf_wt v₁ hl₁]
        exact ha.le_ncard_edgeSet _
      omega
    · have hgt := hnonleaf_gt v₁ hl₁
      omega
  · have he₁_wt : T.oneSubdivision.inducedWeight f (.inr e₁) = m₀ + 2 * a e₁ :=
      inducedWeight_subdivEdgeLabeling_inr hT r a e₁
    have ha₁_lo : 1 ≤ a e₁ := ha.one_le e₁
    have ha₁_hi : a e₁ ≤ m₀ := ha.le_ncard_edgeSet e₁
    by_cases hl₂ : T.IsLeaf v₂
    · have hle : T.oneSubdivision.inducedWeight f (.inl v₂) ≤ m₀ := by
        rw [hleaf_wt v₂ hl₂]
        exact ha.le_ncard_edgeSet _
      omega
    · have hgt := hnonleaf_gt v₂ hl₂
      omega
  · rw [inducedWeight_subdivEdgeLabeling_inr hT r a e₁,
      inducedWeight_subdivEdgeLabeling_inr hT r a e₂] at heq
    exact congrArg Sum.inr (ha.injective (by omega))

private lemma exists_isLeaf_ne {W : Type*} [Finite W] [Nontrivial W] {G : SimpleGraph W}
    (hG : G.IsTree) (o : W) : ∃ x : W, x ≠ o ∧ G.IsLeaf x := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨z, hzo⟩ := exists_ne o
  obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image Finset.univ (G.dist o) Finset.univ_nonempty
  have hxo : x ≠ o := by
    intro h
    have hd_pos : 0 < G.dist o z := hG.connected.pos_dist_of_ne hzo.symm
    have hd_le : G.dist o z ≤ G.dist o x := hxmax z (Finset.mem_univ z)
    rw [h, dist_self] at hd_le
    omega
  refine ⟨x, hxo, (hG.outDegree_eq_zero_iff_isLeaf_of_ne hxo).mp ?_⟩
  by_contra hpos
  have hne_c : (hG.children o x).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ← hG.outDegree_eq_ncard_children]
    omega
  obtain ⟨c, hc⟩ := hne_c
  have hdc : G.dist o c = G.dist o x + 1 := (hG.isChild_iff_adj_and_dist_eq.mp hc).2
  have hd_le : G.dist o c ≤ G.dist o x := hxmax c (Finset.mem_univ c)
  omega

private lemma outDegree_ge_two_of_mem_of_forall_degree_ne_two {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    {r : V} (hr_deg : 3 ≤ (T.neighborSet r).ncard) {u : V}
    (hu : u ∈ (Set.toFinite {v : V | 1 ≤ hT.outDegree r v}).toFinset) :
    2 ≤ hT.outDegree r u := by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  by_cases hur : u = r
  · subst hur
    have h := hT.outDegree_root_eq_ncard_neighborSet u
    omega
  · have h1 := hT.outDegree_add_one_eq_ncard_neighborSet hur
    have h2 := hdeg2 u
    omega

private lemma exists_odd_root_and_leaf_edge {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    (hm₀_ge : 3 ≤ T.edgeSet.ncard) (hm₀_odd : Odd T.edgeSet.ncard) :
    ∃ (r u₀ ℓ : V), 3 ≤ (T.neighborSet r).ncard ∧ Odd (hT.outDegree r u₀) ∧
      T.IsLeaf ℓ ∧ hT.IsChild r u₀ ℓ := by
  classical
  have hcardV : 4 ≤ Nat.card V := by
    have := hT.ncard_edgeSet_add_one
    omega
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_nl : ∀ u : V, T.IsNonLeaf u → 3 ≤ (T.neighborSet u).ncard := fun u hu ↦ by
    have h2 : 1 < (T.neighborSet u).ncard := (Set.one_lt_ncard_iff_nontrivial).mpr hu
    have hne := hdeg2 u
    omega
  obtain ⟨v₀, hv₀_nl⟩ := hT.connected.exists_isNonLeaf (by omega)
  have hNL_pos : 1 ≤ {u : V | T.IsNonLeaf u}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀_nl⟩
  by_cases hNL1 : {u : V | T.IsNonLeaf u}.ncard = 1
  · obtain ⟨r, hr_nl, _, hleaves, _⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one hNL1
    obtain ⟨ℓ, _, hℓ_leaf⟩ := exists_isLeaf_ne hT r
    have hadj : T.Adj r ℓ := (hleaves ▸ hℓ_leaf : ℓ ∈ T.leafNeighbors r).1
    have hI_eq : (Set.toFinite {v : V | 1 ≤ hT.outDegree r v}).toFinset = {r} := by
      ext v
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      refine ⟨fun hv ↦ ?_, fun hvr ↦ ?_⟩
      · by_contra hne
        have hv_nl : T.IsNonLeaf v := by
          rw [isNonLeaf_iff_not_isLeaf hT.connected]
          intro hleaf
          have h0 := (hT.outDegree_eq_zero_iff_isLeaf_of_ne hne).mpr hleaf
          omega
        have hsub : ({r, v} : Set V) ⊆ {u : V | T.IsNonLeaf u} := by
          intro x hx
          rcases hx with rfl | rfl
          · exact hr_nl
          · exact hv_nl
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair (Ne.symm hne), hNL1] at hle
        omega
      · subst hvr
        have := hdeg_nl v hr_nl
        rw [hT.outDegree_root_eq_ncard_neighborSet]
        omega
    have hr_odd : Odd (hT.outDegree r r) := by
      have hsum := hT.sum_outDegree_eq_ncard_edgeSet r
      rw [hI_eq, Finset.sum_singleton] at hsum
      rwa [hsum]
    exact ⟨r, r, ℓ, hdeg_nl r hr_nl, hr_odd, hℓ_leaf, ⟨hadj, hT.isAncestor_root r ℓ⟩⟩
  · have hNL2 : 2 ≤ {u : V | T.IsNonLeaf u}.ncard := by omega
    have hcompl : T.leafSetᶜ = {u : V | T.IsNonLeaf u} :=
      Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
    have hT' : (T.induce T.leafSetᶜ).IsTree := hT.isTree_induce_compl_leafSet (by omega)
    have _ : Nontrivial (T.leafSetᶜ : Set V) := by
      rw [← Finite.one_lt_card_iff_nontrivial, Nat.card_coe_set_eq, hcompl]
      omega
    obtain ⟨w₀⟩ := hT'.connected.nonempty
    obtain ⟨p₁, _, hp₁_leaf⟩ := exists_isLeaf_ne hT' w₀
    obtain ⟨p₂, hp₂_ne, _⟩ := exists_isLeaf_ne hT' p₁
    have hp₁_nl : T.IsNonLeaf p₁.val := (isNonLeaf_iff_not_isLeaf hT.connected).mpr p₁.property
    have hp₂_nl : T.IsNonLeaf p₂.val := (isNonLeaf_iff_not_isLeaf hT.connected).mpr p₂.property
    have hp₁_deg : 3 ≤ (T.neighborSet p₁.val).ncard := hdeg_nl p₁.val hp₁_nl
    have hp₂_deg : 3 ≤ (T.neighborSet p₂.val).ncard := hdeg_nl p₂.val hp₂_nl
    obtain ⟨q₁, _, hq₁_uniq⟩ := hp₁_leaf
    have hex_leaf : ∃ ℓ : V, T.Adj p₁.val ℓ ∧ T.IsLeaf ℓ := by
      by_contra! hall
      have hsub : T.neighborSet p₁.val ⊆ {q₁.val} := fun w hw ↦
        congrArg Subtype.val (hq₁_uniq ⟨w, hall w hw⟩ hw)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨ℓ, hadj₁, hℓ_leaf⟩ := hex_leaf
    by_cases hodd₁ : Odd (T.neighborSet p₁.val).ncard
    · refine ⟨p₁.val, p₁.val, ℓ, hp₁_deg, ?_, hℓ_leaf, ⟨hadj₁, hT.isAncestor_root p₁.val ℓ⟩⟩
      rwa [hT.outDegree_root_eq_ncard_neighborSet]
    · have hp₁₂_ne : p₁.val ≠ p₂.val := fun h ↦ hp₂_ne (Subtype.ext h.symm)
      have hout₁ : Odd (hT.outDegree p₂.val p₁.val) := by
        have h1 := hT.outDegree_add_one_eq_ncard_neighborSet hp₁₂_ne
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd₁
        refine ⟨k - 1, ?_⟩
        omega
      have hchild : hT.IsChild p₂.val p₁.val ℓ := by
        rcases (hT.adj_iff_isChild_or_isChild (o := p₂.val)).mp hadj₁ with hc | hc
        · exact hc
        · exfalso
          have hℓ_ne_p₂ : ℓ ≠ p₂.val := fun h ↦ hp₂_nl.not_isLeaf (h ▸ hℓ_leaf)
          have hadj_par : T.Adj ℓ (hT.treeParent p₂.val ℓ) := (hT.adj_treeParent hℓ_ne_p₂).symm
          have heq_par : hT.treeParent p₂.val ℓ = p₁.val := hℓ_leaf.eq_of_adj hadj_par hadj₁.symm
          have hl1 := hc.vertexLength_eq
          have hl2 := hT.vertexLength_treeParent_add_one hℓ_ne_p₂
          rw [heq_par] at hl2
          omega
      exact ⟨p₂.val, p₁.val, ℓ, hp₂_deg, hout₁, hℓ_leaf, hchild⟩

private lemma isAntimagic_oneSubdivision_of_odd {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    (hm₀_ge : 3 ≤ T.edgeSet.ncard) (hm₀_odd : Odd T.edgeSet.ncard) :
    T.oneSubdivision.IsAntimagic := by
  classical
  set m₀ := T.edgeSet.ncard
  obtain ⟨r, u₀, ℓ, hr_deg, hu₀_odd, hℓ_leaf, hchild⟩ :=
    exists_odd_root_and_leaf_edge hT hdeg2 hm₀_ge hm₀_odd
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree r v}).toFinset
  have hsum : ∑ v ∈ I, hT.outDegree r v = m₀ := hT.sum_outDegree_eq_ncard_edgeSet r
  have hr_ge2 : ∀ u ∈ I, 2 ≤ hT.outDegree r u :=
    fun _ hu ↦ outDegree_ge_two_of_mem_of_forall_degree_ne_two hT hdeg2 hr_deg hu
  have hu₀_I : u₀ ∈ I := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    obtain ⟨k, hk⟩ := hu₀_odd
    omega
  obtain ⟨D, hpd, hbi, hout, hm₀_mem, _, hD⟩ :=
    Nat.exists_odd_zerosum_partition_with_max I (hT.outDegree r) hr_ge2
      (hsum.symm ▸ hm₀_odd) hu₀_I hu₀_odd
  rw [hsum] at hbi hm₀_mem
  have hℓ_ne : ℓ ≠ r := hchild.ne_root
  have he₀_mem : hT.parentEdge r hℓ_ne ∈ hT.outEdgeSet r u₀ :=
    ⟨ℓ, hchild, by simp [IsTree.parentEdge_coe, hT.isAncestor_treeParent_of_isChild hchild]⟩
  obtain ⟨a, ha_bij, himg, ha_pin⟩ :=
    hT.exists_bijectiveEdgeLabeling_of_partition_pin_edge r D hpd hbi hout
      (fun u hu ↦ (hD u hu).1) he₀_mem hm₀_mem
  refine isAntimagic_oneSubdivision_of_root_labeling hT hdeg2 r hr_deg ha_bij ?_ ?_
  · intro u _ hu_pos
    have hu_I : u ∈ I := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hu_pos
    have hsum_eq := hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg u) ha_bij
    obtain ⟨_, hmod, hge⟩ := hD u hu_I
    rw [hsum] at hmod hge
    exact ⟨hsum_eq ▸ hmod, hsum_eq ▸ hge⟩
  · intro u hu hu_nl
    have hr_I : r ∈ I := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hT.outDegree_root_eq_ncard_neighborSet]
      omega
    have hr_mod : (∑ e ∈ hT.outEdgeFinset r r, a e) % m₀ = 0 := by
      rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg r) ha_bij]
      have hm := (hD r hr_I).2.1
      rwa [hsum] at hm
    rw [hr_mod]
    have hu_ne_ℓ : u ≠ ℓ := fun h ↦ hu_nl (h ▸ hℓ_leaf)
    have hp_ne : hT.parentEdge r hu ≠ hT.parentEdge r hℓ_ne :=
      fun h ↦ hu_ne_ℓ (hT.parentEdge_injective r hu hℓ_ne h)
    have ha_ne : a (hT.parentEdge r hu) ≠ m₀ := by
      rw [← ha_pin]
      exact fun h ↦ hp_ne (ha_bij.injective h)
    have ha_lo : 1 ≤ a (hT.parentEdge r hu) := ha_bij.one_le _
    have ha_hi : a (hT.parentEdge r hu) ≤ m₀ := ha_bij.le_ncard_edgeSet _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma update_insert_partition {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {F : ι → Finset ℕ} {U : Finset ℕ} {j : ι} {y : ℕ}
    (hpd : (I : Set ι).PairwiseDisjoint F) (hbi : I.biUnion F = U)
    (hempty : ∀ i ∉ I, F i = ∅) (hj : j ∈ I) (hy : y ∉ U) :
    let F' := Function.update F j (insert y (F j))
    (I : Set ι).PairwiseDisjoint F' ∧
      I.biUnion F' = insert y U ∧
      (∀ i ∉ I, F' i = ∅) ∧
      y ∈ F' j ∧
      ∀ i ∈ I, (F' i).card = (if i = j then (F j).card + 1 else (F i).card) ∧
        ∑ x ∈ F' i, x = (if i = j then y + ∑ x ∈ F j, x else ∑ x ∈ F i, x) := by
  intro F'
  have hy_not : ∀ i ∈ I, y ∉ F i := fun i hi hmem ↦
    hy (hbi ▸ Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
  refine ⟨?_, ?_, ?_, by simp [F'], fun i hi ↦ ?_⟩
  · intro i₁ hi₁ i₂ hi₂ hne
    dsimp only [Function.onFun, F']
    by_cases h1 : i₁ = j
    · subst h1
      rw [Function.update_self, Function.update_of_ne hne.symm]
      exact Finset.disjoint_insert_left.mpr ⟨hy_not i₂ hi₂, hpd hi₁ hi₂ hne⟩
    · by_cases h2 : i₂ = j
      · subst h2
        rw [Function.update_of_ne h1, Function.update_self]
        exact Finset.disjoint_insert_right.mpr ⟨hy_not i₁ hi₁, hpd hi₁ hi₂ hne⟩
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hpd hi₁ hi₂ hne
  · ext x
    simp only [F', ← hbi, Finset.mem_biUnion, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, hxi⟩
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, Finset.mem_insert] at hxi
        exact hxi.imp id fun h ↦ ⟨i, hi, h⟩
      · rw [Function.update_of_ne hij] at hxi
        exact Or.inr ⟨i, hi, hxi⟩
    · rintro (rfl | ⟨i, hi, hxi⟩)
      · exact ⟨j, hj, by simp⟩
      · by_cases hij : i = j
        · subst hij
          exact ⟨i, hi, by simp [hxi]⟩
        · exact ⟨i, hi, by simpa [hij] using hxi⟩
  · intro i hi
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simpa [F', hij] using hempty i hi
  · by_cases hij : i = j
    · subst hij
      simp [F', Finset.card_insert_of_notMem (hy_not i hi), Finset.sum_insert (hy_not i hi)]
    · simp [F', hij]

private lemma exists_odd_of_odd_sum {ι : Type*} {I : Finset ι} {f : ι → ℕ}
    (hodd : Odd (∑ i ∈ I, f i)) : ∃ j ∈ I, Odd (f j) := by
  by_contra! h
  have hev : Even (∑ i ∈ I, f i) := by
    rw [Nat.even_iff, Finset.sum_nat_mod]
    have hzero : ∑ i ∈ I, f i % 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Nat.even_iff.mp (h i hi)
    simp [hzero]
  exact (Nat.not_even_iff_odd.mpr hodd) hev

private lemma exists_even_root_partition {ι : Type*} (I : Finset ι) (d : ι → ℕ)
    {r : ι} (hr_I : r ∈ I) (hr_out : 3 ≤ d r) (hd_ge2 : ∀ u ∈ I, 2 ≤ d u)
    {m₀ : ℕ} (hsum : ∑ u ∈ I, d u = m₀) (hm₀_ge : 4 ≤ m₀) (hm₀_even : Even m₀) :
    ∃ D : ι → Finset ℕ,
      (I : Set ι).PairwiseDisjoint D ∧
      I.biUnion D = Finset.Icc 1 m₀ ∧
      (∀ u ∉ I, D u = ∅) ∧
      (∀ u ∈ I, (D u).card = d u) ∧
      m₀ / 2 ∈ D r ∧
      (∑ x ∈ D r, x) % m₀ = m₀ / 2 ∧
      ∀ u ∈ I, u ≠ r → (∑ x ∈ D u, x) % m₀ = 0 ∧ m₀ ≤ ∑ x ∈ D u, x := by
  classical
  let r₁ : ι → ℕ := Function.update d r (d r - 1)
  have hr₁_ge2 : ∀ u ∈ I, 2 ≤ r₁ u := fun u hu ↦ by
    by_cases hur : u = r
    · subst hur; simp only [r₁, Function.update_self]; omega
    · simpa [r₁, hur] using hd_ge2 u hu
  have hsum_r₁ : ∑ u ∈ I, r₁ u = m₀ - 1 := by
    have h1 := Finset.add_sum_erase I d hr_I
    have h2 := Finset.add_sum_erase I r₁ hr_I
    have herase : ∑ u ∈ I.erase r, r₁ u = ∑ u ∈ I.erase r, d u :=
      Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _
    rw [herase] at h2
    dsimp only [r₁] at h2 ⊢
    rw [Function.update_self] at h2
    omega
  have hodd_r₁ : Odd (∑ u ∈ I, r₁ u) := by
    rw [hsum_r₁]
    obtain ⟨k, hk⟩ := hm₀_even
    refine ⟨k - 1, ?_⟩
    omega
  obtain ⟨u₀, hu₀_I, hu₀_odd⟩ := exists_odd_of_odd_sum hodd_r₁
  have hr₁_u₀ : 3 ≤ r₁ u₀ := by
    have h := hr₁_ge2 u₀ hu₀_I
    obtain ⟨k, hk⟩ := hu₀_odd
    omega
  let r' : ι → ℕ := Function.update r₁ u₀ (r₁ u₀ - 1)
  have hr'_ge2 : ∀ u ∈ I, 2 ≤ r' u := fun u hu ↦ by
    by_cases huu₀ : u = u₀
    · subst huu₀; simp only [r', Function.update_self]; omega
    · simpa [r', huu₀] using hr₁_ge2 u hu
  have hsum_r' : ∑ u ∈ I, r' u = m₀ - 2 := by
    have h1 := Finset.add_sum_erase I r₁ hu₀_I
    have h2 := Finset.add_sum_erase I r' hu₀_I
    have herase : ∑ u ∈ I.erase u₀, r' u = ∑ u ∈ I.erase u₀, r₁ u :=
      Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _
    rw [herase] at h2
    dsimp only [r'] at h2 ⊢
    rw [Function.update_self] at h2
    omega
  obtain ⟨D', hpd', hbi', hout', hD'⟩ :=
    Nat.exists_even_mod_self_zerosum_partition I r' hr'_ge2 hm₀_even (by omega) hsum_r'
  have hm₀_notMem : m₀ ∉ (Finset.Icc 1 (m₀ - 1)).erase (m₀ / 2) := by
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  obtain ⟨hpd₂, hbi₂, hout₂, _, hD₂_spec⟩ :=
    update_insert_partition hpd' hbi' hout' hu₀_I hm₀_notMem
  set D₂ := Function.update D' u₀ (insert m₀ (D' u₀))
  have hU₂ : insert m₀ ((Finset.Icc 1 (m₀ - 1)).erase (m₀ / 2)) =
      (Finset.Icc 1 m₀).erase (m₀ / 2) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [hU₂] at hbi₂
  have hD₂ : ∀ u ∈ I, (D₂ u).card = r₁ u ∧ (∑ x ∈ D₂ u, x) % m₀ = 0 ∧ m₀ ≤ ∑ x ∈ D₂ u, x := by
    intro u hu
    obtain ⟨hc_eq, hs_eq⟩ := hD₂_spec u hu
    obtain ⟨hc', hm', hge'⟩ := hD' u hu
    by_cases huu₀ : u = u₀
    · subst huu₀
      simp only [↓reduceIte] at hc_eq hs_eq
      obtain ⟨hc₀', hm₀', _⟩ := hD' u hu
      simp only [r', Function.update_self] at hc₀'
      refine ⟨by omega, ?_, by omega⟩
      rw [hs_eq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, hm₀']
    · simp only [huu₀, ↓reduceIte] at hc_eq hs_eq
      simp only [r', Function.update_of_ne huu₀] at hc'
      exact ⟨hc_eq.trans hc', hs_eq.symm ▸ hm', hs_eq.symm ▸ hge'⟩
  have hhalf_notMem : m₀ / 2 ∉ (Finset.Icc 1 m₀).erase (m₀ / 2) := Finset.notMem_erase _ _
  obtain ⟨hpd, hbi, hout, hhalf_mem, hD_spec⟩ :=
    update_insert_partition hpd₂ hbi₂ hout₂ hr_I hhalf_notMem
  set D := Function.update D₂ r (insert (m₀ / 2) (D₂ r))
  have hU : insert (m₀ / 2) ((Finset.Icc 1 m₀).erase (m₀ / 2)) = Finset.Icc 1 m₀ :=
    Finset.insert_erase (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hU] at hbi
  refine ⟨D, hpd, hbi, hout, fun u hu ↦ ?_, hhalf_mem, ?_, fun u hu hur ↦ ?_⟩
  · obtain ⟨hc_eq, _⟩ := hD_spec u hu
    have hc₂ := (hD₂ u hu).1
    by_cases hur : u = r
    · subst hur
      have hc₂_r := (hD₂ u hu).1
      simp only [r₁, Function.update_self] at hc₂_r
      simp only [↓reduceIte] at hc_eq
      omega
    · simp only [hur, ↓reduceIte] at hc_eq
      simp only [r₁, Function.update_of_ne hur] at hc₂
      exact hc_eq.trans hc₂
  · have hs_r : ∑ x ∈ D r, x = m₀ / 2 + ∑ x ∈ D₂ r, x := by
      simpa using (hD_spec r hr_I).2
    rw [hs_r, Nat.add_mod, (hD₂ r hr_I).2.1, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · have hs_eq : ∑ x ∈ D u, x = ∑ x ∈ D₂ u, x := by
      simpa [hur] using (hD_spec u hu).2
    rw [hs_eq]
    exact ⟨(hD₂ u hu).2.1, (hD₂ u hu).2.2⟩

private lemma isAntimagic_oneSubdivision_of_even {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    (hm₀_ge : 4 ≤ T.edgeSet.ncard) (hm₀_even : Even T.edgeSet.ncard) :
    T.oneSubdivision.IsAntimagic := by
  classical
  set m₀ := T.edgeSet.ncard
  have hcardV : 5 ≤ Nat.card V := by
    have := hT.ncard_edgeSet_add_one
    omega
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₀⟩ := hT.connected.nonempty
  obtain ⟨ℓ₀, _, hℓ₀_leaf⟩ := exists_isLeaf_ne hT w₀
  obtain ⟨r, hadj_ℓr, _⟩ := id hℓ₀_leaf
  have hr_nl : T.IsNonLeaf r :=
    hT.connected.isNonLeaf_of_adj_isLeaf (by omega) hadj_ℓr.symm hℓ₀_leaf
  have hr_deg : 3 ≤ (T.neighborSet r).ncard := by
    have h1 : 1 < (T.neighborSet r).ncard := (Set.one_lt_ncard_iff_nontrivial).mpr hr_nl
    have h2 := hdeg2 r
    omega
  let I := (Set.toFinite {v : V | 1 ≤ hT.outDegree r v}).toFinset
  have hsum : ∑ u ∈ I, hT.outDegree r u = m₀ := hT.sum_outDegree_eq_ncard_edgeSet r
  have hr_ge2 : ∀ u ∈ I, 2 ≤ hT.outDegree r u :=
    fun _ hu ↦ outDegree_ge_two_of_mem_of_forall_degree_ne_two hT hdeg2 hr_deg hu
  have hr_out : 3 ≤ hT.outDegree r r := by
    rwa [hT.outDegree_root_eq_ncard_neighborSet r]
  have hr_I : r ∈ I := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  obtain ⟨D, hpd, hbi, hout, hD_card, hhalf_mem, hDr_mod, hDu_mod⟩ :=
    exists_even_root_partition I (hT.outDegree r) hr_I hr_out hr_ge2 hsum hm₀_ge hm₀_even
  have hℓ₀_ne : ℓ₀ ≠ r := T.ne_of_adj hadj_ℓr
  have hchild₀ : hT.IsChild r r ℓ₀ := ⟨hadj_ℓr.symm, hT.isAncestor_root r ℓ₀⟩
  have he₀_mem : hT.parentEdge r hℓ₀_ne ∈ hT.outEdgeSet r r :=
    ⟨ℓ₀, hchild₀, by simp [IsTree.parentEdge_coe, hT.isAncestor_treeParent_of_isChild hchild₀]⟩
  obtain ⟨a, ha_bij, himg, ha_pin⟩ :=
    hT.exists_bijectiveEdgeLabeling_of_partition_pin_edge r D hpd hbi hout
      hD_card he₀_mem hhalf_mem
  refine isAntimagic_oneSubdivision_of_root_labeling hT hdeg2 r hr_deg ha_bij ?_ ?_
  · intro u hur hu_pos
    have hu_I : u ∈ I := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hu_pos
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg u) ha_bij]
    exact hDu_mod u hu_I hur
  · intro u hu hu_nl
    rw [hT.sum_outEdgeFinset_eq_sum_of_image_eq (himg r) ha_bij, hDr_mod]
    have hu_ne_ℓ₀ : u ≠ ℓ₀ := fun h ↦ hu_nl (h ▸ hℓ₀_leaf)
    have hp_ne : hT.parentEdge r hu ≠ hT.parentEdge r hℓ₀_ne :=
      fun h ↦ hu_ne_ℓ₀ (hT.parentEdge_injective r hu hℓ₀_ne h)
    have ha_ne : a (hT.parentEdge r hu) ≠ m₀ / 2 := by
      rw [← ha_pin]
      exact fun h ↦ hp_ne (ha_bij.injective h)
    have ha_lo : 1 ≤ a (hT.parentEdge r hu) := ha_bij.one_le _
    have ha_hi : a (hT.parentEdge r hu) ≤ m₀ := ha_bij.le_ncard_edgeSet _
    by_cases ham : a (hT.parentEdge r hu) = m₀
    · rw [ham, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact ha_ne

/-- **Liang–Wong–Zhu Subdivision Theorem** (2014): for every finite tree `T` having no vertex of
degree `2`, its `1`-subdivision `T.oneSubdivision` is antimagic. -/
theorem IsTree.isAntimagic_oneSubdivision_of_forall_degree_ne_two {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) :
    T.oneSubdivision.IsAntimagic := by
  classical
  rcases hm₀ : T.edgeSet.ncard with _ | _ | _ | k
  · have hcardV : Nat.card V = 1 := by
      have := hT.ncard_edgeSet_add_one
      omega
    have _ : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : T.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm₀
    have hnot_edge : ∀ e : T.edgeSet, False := fun e ↦
      Set.notMem_empty e.val (hempty ▸ e.property)
    have hsub : Subsingleton (OneSubdivVertex T) := ⟨fun x y ↦ by
      rcases x with v₁ | e₁ <;> rcases y with v₂ | e₂
      · exact congrArg Sum.inl (Subsingleton.elim v₁ v₂)
      · exact False.elim (hnot_edge e₂)
      · exact False.elim (hnot_edge e₁)
      · exact False.elim (hnot_edge e₁)⟩
    let f₀ : T.oneSubdivision.EdgeLabeling ℕ := fun _ ↦ 0
    refine ⟨f₀, ?_, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    rw [isBijectiveEdgeLabeling_iff, ncard_edgeSet_oneSubdivision, hm₀, mul_zero]
    refine ⟨fun E _ ↦ ?_, fun E₁ _ _ _ _ ↦ ?_, fun _ hx ↦ by simp at hx⟩
    · exact False.elim (hnot_edge (T.oneSubdivisionEdgeEquiv E).1)
    · exact False.elim (hnot_edge (T.oneSubdivisionEdgeEquiv E₁).1)
  · obtain ⟨r⟩ := hT.connected.nonempty
    obtain ⟨q₀, hq₀⟩ := Set.ncard_eq_one.mp hm₀
    have he₀_mem : q₀ ∈ T.edgeSet := hq₀.symm ▸ Set.mem_singleton q₀
    let e₀ : T.edgeSet := ⟨q₀, he₀_mem⟩
    have he_uniq : ∀ e : T.edgeSet, e = e₀ := fun e ↦
      Subtype.ext (Set.mem_singleton_iff.mp (hq₀ ▸ e.property))
    let a : T.EdgeLabeling ℕ := fun _ ↦ 1
    have ha_bij : T.IsBijectiveEdgeLabeling a := by
      rw [isBijectiveEdgeLabeling_iff, hm₀]
      refine ⟨fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun e₁ _ e₂ _ _ ↦ (he_uniq e₁).trans (he_uniq e₂).symm,
        fun x hx ↦ ⟨e₀, Set.mem_univ e₀, ?_⟩⟩
      simp only [Set.mem_Icc] at hx
      change (1 : ℕ) = x
      omega
    let f := subdivEdgeLabeling hT r a
    refine ⟨f, isBijectiveEdgeLabeling_subdivEdgeLabeling hT r ha_bij, fun z₁ z₂ heq ↦ ?_⟩
    have hcardV : Nat.card V = 2 := by
      have := hT.ncard_edgeSet_add_one
      omega
    have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨c, hcr, hc_leaf⟩ := exists_isLeaf_ne hT r
    have hv_or : ∀ v : V, v = r ∨ v = c := fun v ↦ by
      have hpair : ({r, c} : Set V) = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
          (by rw [Set.ncard_pair hcr.symm, Set.ncard_univ, hcardV]) (Set.toFinite _)
      have hmem : v ∈ ({r, c} : Set V) := hpair.symm ▸ Set.mem_univ v
      exact hmem
    have hout_c : hT.outDegree r c = 0 := (hT.outDegree_eq_zero_iff_isLeaf_of_ne hcr).mpr hc_leaf
    have hout_r : hT.outDegree r r = 1 := by
      let _ : Fintype V := Fintype.ofFinite V
      have hsum := hT.sum_univ_outDegree_eq_ncard_edgeSet r
      have hpair_fin : (Finset.univ : Finset V) = {r, c} := by
        ext v
        simp [hv_or v]
      rw [hpair_fin, Finset.sum_pair hcr.symm, hout_c, add_zero, hm₀] at hsum
      exact hsum
    have hwt_c : T.oneSubdivision.inducedWeight f (.inl c) = 1 := by
      have hempty : hT.outEdgeFinset r c = ∅ :=
        Finset.card_eq_zero.mp (by rw [hT.card_outEdgeFinset_eq_outDegree, hout_c])
      rw [inducedWeight_subdivEdgeLabeling_inl_ne_root hT hcr a, hout_c, hempty,
        Finset.sum_empty (f := (a : T.edgeSet → ℕ)), zero_mul, add_zero, add_zero]
    have hwt_r : T.oneSubdivision.inducedWeight f (.inl r) = 2 := by
      rw [inducedWeight_subdivEdgeLabeling_inl_root hT r a, hout_r, hm₀]
      have hsum_a : ∑ e ∈ hT.outEdgeFinset r r, (a : T.edgeSet → ℕ) e = 1 := by
        change ∑ _e ∈ hT.outEdgeFinset r r, (1 : ℕ) = 1
        rw [Finset.sum_const, hT.card_outEdgeFinset_eq_outDegree, hout_r]
        rfl
      rw [hsum_a]
    have hwt_e : ∀ e : T.edgeSet, T.oneSubdivision.inducedWeight f (.inr e) = 3 := fun e ↦ by
      rw [inducedWeight_subdivEdgeLabeling_inr hT r a e, hm₀]
      rfl
    rcases z₁ with v₁ | e₁ <;> rcases z₂ with v₂ | e₂
    · rcases hv_or v₁ with rfl | rfl <;> rcases hv_or v₂ with rfl | rfl
      · rfl
      · rw [hwt_r, hwt_c] at heq; omega
      · rw [hwt_c, hwt_r] at heq; omega
      · rfl
    · rcases hv_or v₁ with rfl | rfl
      · rw [hwt_r, hwt_e e₂] at heq; omega
      · rw [hwt_c, hwt_e e₂] at heq; omega
    · rcases hv_or v₂ with rfl | rfl
      · rw [hwt_e e₁, hwt_r] at heq; omega
      · rw [hwt_e e₁, hwt_c] at heq; omega
    · exact congrArg Sum.inr ((he_uniq e₁).trans (he_uniq e₂).symm)
  · exfalso
    have hcardV : Nat.card V = 3 := by
      have := hT.ncard_edgeSet_add_one
      omega
    obtain ⟨v, hv⟩ := hT.connected.exists_isNonLeaf (by omega)
    have hgt : 1 < (T.neighborSet v).ncard := Set.one_lt_ncard_iff_nontrivial.mpr hv
    have hnot : v ∉ T.neighborSet v := fun h ↦ T.loopless.irrefl v h
    have hle : (insert v (T.neighborSet v)).ncard ≤ (Set.univ : Set V).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_univ, hcardV] at hle
    exact hdeg2 v (by omega)
  · rcases Nat.even_or_odd (k + 3) with heven | hodd
    · obtain ⟨q, hq⟩ := id heven
      exact isAntimagic_oneSubdivision_of_even hT hdeg2 (by omega) (hm₀ ▸ heven)
    · exact isAntimagic_oneSubdivision_of_odd hT hdeg2 (by omega) (hm₀ ▸ hodd)

end LiangWongZhuSubdivision

end SimpleGraph
