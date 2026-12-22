module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.OrderPolytope.Ehrhart

/-!
# Acyclic Orientations of Simple Graphs, Induced Posets, and Rank Labelings

This module develops poset height, greedy height-rank natural labelings, acyclic orientations of
simple graphs, and the induced partial order of an acyclic orientation:

1. **Poset height and greedy rank labelings (`Order.posetHeight`, `Order.rankLabeling`)**:
   For any finite poset `P`, `Order.posetHeight P x` is the maximum cardinality of a strictly
   increasing chain terminating at `x` (so minimal elements have height `1`, strict order strictly
   increases height, and non-minimal elements have a predecessor of height `posetHeight P x - 1`).
   Given any injective key map `key : P ↪ α` into a linear order `α`, `Order.rankLabeling P key`
   produces a canonical natural labeling `P ≃ Fin (Fintype.card P)` ordering elements first by
   `posetHeight` and breaking ties by `key`.
2. **Acyclic orientations (`SimpleGraph.AcyclicOrientation`)**:
   The bundled type of acyclic digraph orientations of a simple graph `G : SimpleGraph V`, equipped
   with subtype equivalence, finiteness/fintype instances, arc reversal `reverse` and
   `reverseEquiv`, and constructions from vertex height maps (`ofHeight`), linear orders
   (`ofLinearOrder`), and vertex numberings (`ofEquivFin`), plus universal existence.
3. **Induced poset (`SimpleGraph.AcyclicOrientation.InducedPoset`)**:
   Every acyclic orientation `ρ` of `G` induces a partial order `ρ.InducedPoset` on `V` via
   reflexive-transitive directed reachability in `ρ.toDigraph`, arc-wise monotonicity criteria,
   duality `ρ.reverse.InducedPoset ≃o (ρ.InducedPoset)ᵒᵈ`, `ρ.rankLabeling`, and witnesses.

## Main declarations

- `Order.posetHeight`, `Order.posetHeight_pos`, `Order.posetHeight_lt_of_lt`,
  `Order.posetHeight_eq_one_iff`, `Order.exists_lt_posetHeight_add_one`,
  `Order.posetHeight_le_card`, `Order.rankLabeling`, `Order.rankLabeling_lt_iff`,
  `Order.isNaturalLabeling_rankLabeling`
- `SimpleGraph.AcyclicOrientation`, `SimpleGraph.AcyclicOrientation.equivSubtype`,
  `SimpleGraph.AcyclicOrientation.reverse`, `SimpleGraph.AcyclicOrientation.reverseEquiv`,
  `SimpleGraph.AcyclicOrientation.ofHeight`, `SimpleGraph.AcyclicOrientation.ofLinearOrder`,
  `SimpleGraph.AcyclicOrientation.ofEquivFin`
- `SimpleGraph.AcyclicOrientation.InducedPoset`,
  `SimpleGraph.AcyclicOrientation.InducedPoset.equivVertex`,
  `SimpleGraph.AcyclicOrientation.InducedPoset.strictMono_of_adj_lt`,
  `SimpleGraph.AcyclicOrientation.InducedPoset.monotone_of_adj_le`,
  `SimpleGraph.AcyclicOrientation.reverseOrderIso`,
  `SimpleGraph.AcyclicOrientation.rankLabeling`,
  `SimpleGraph.AcyclicOrientation.isNaturalLabeling_rankLabeling`

## References

* Hao Pan, Li-Lu Zhao, *Clique Numbers of Graphs and Irreducible Exact m-Covers of Z*,
  arXiv:0804.0901 (2008) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Function Relation

namespace Order

section PosetHeight

/-- The height of an element `x` in a poset `P`: the maximum cardinality of a strictly increasing
chain terminating at `x` (when principal down-sets are finite, minimal elements have height `1`). -/
noncomputable def posetHeight (P : Type*) [PartialOrder P] (x : P) : ℕ :=
  ((Set.Iic x).chainHeight (· < ·)).toNat

/-- Definitional characterization of `Order.posetHeight`. -/
theorem posetHeight_def (P : Type*) [PartialOrder P] (x : P) :
    posetHeight P x = ((Set.Iic x).chainHeight (· < ·)).toNat := rfl

variable {P : Type*} [PartialOrder P]

/-- Casting `Order.posetHeight P x` to `ℕ∞` recovers `Set.chainHeight (· < ·)` on `Set.Iic x`.
-/
theorem posetHeight_cast_eq_chainHeight [Finite P] (x : P) :
    (posetHeight P x : ℕ∞) = (Set.Iic x).chainHeight (· < ·) := by
  have hne : (Set.Iic x).chainHeight (· < ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite (Set.Iic x) (· < ·) (Set.toFinite _)
  simpa only [posetHeight_def] using ENat.natCast_toNat hne

/-- Any strictly increasing chain `t ⊆ Set.Iic x` has cardinality at most `Order.posetHeight P x`.
-/
theorem le_posetHeight_of_isChain [Finite P] {x : P} {t : Set P} (ht : t ⊆ Set.Iic x)
    (hc : IsChain (· < ·) t) : t.ncard ≤ posetHeight P x := by
  have hne : (Set.Iic x).chainHeight (· < ·) ≠ ⊤ :=
    Set.chainHeight_ne_top_of_finite (Set.Iic x) (· < ·) (Set.toFinite _)
  rw [Set.ncard_def, posetHeight_def]
  exact ENat.toNat_le_toNat (Set.encard_le_chainHeight_of_isChain (Set.Iic x) t ht hc) hne

/-- There exists a strictly increasing chain `t ⊆ Set.Iic x` attaining `Order.posetHeight P x`. -/
theorem exists_isChain_eq_posetHeight [Finite P] (x : P) :
    ∃ t ⊆ Set.Iic x, t.ncard = posetHeight P x ∧ IsChain (· < ·) t := by
  obtain ⟨t, ht, henc, hc⟩ :=
    Set.exists_eq_chainHeight_of_finite (Set.Iic x) (· < ·) (Set.toFinite _)
  exact ⟨t, ht, by rw [Set.ncard_def, henc, posetHeight_def], hc⟩

/-- Every element in a finite poset has height at least `1`. -/
theorem posetHeight_pos [Finite P] (x : P) : 1 ≤ posetHeight P x := by
  have h := le_posetHeight_of_isChain (x := x) (t := {x}) (Set.singleton_subset_iff.mpr le_rfl)
    fun _ ha _ hb hab ↦ (hab (ha.trans hb.symm)).elim
  simpa using h

/-- Strictly increasing order strictly increases `Order.posetHeight`. -/
theorem posetHeight_lt_of_lt [Finite P] {x y : P} (hxy : x < y) :
    posetHeight P x < posetHeight P y := by
  obtain ⟨t, ht, hcard, hc⟩ := exists_isChain_eq_posetHeight x
  have hy_not : y ∉ t := fun hy ↦ not_lt_of_ge (ht hy) hxy
  have hsub : insert y t ⊆ Set.Iic y := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzt
    · exact le_rfl
    · exact (ht hzt).trans hxy.le
  have hchain : IsChain (· < ·) (insert y t) :=
    hc.insert fun z hzt _ ↦ Or.inr (lt_of_le_of_lt (ht hzt) hxy)
  have hle := le_posetHeight_of_isChain hsub hchain
  rw [Set.ncard_insert_of_notMem hy_not t.toFinite, hcard] at hle
  exact hle

/-- `Order.posetHeight` is monotone with respect to `≤`. -/
theorem posetHeight_mono [Finite P] {x y : P} (hxy : x ≤ y) :
    posetHeight P x ≤ posetHeight P y :=
  (eq_or_lt_of_le hxy).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (posetHeight_lt_of_lt h).le

/-- An element of a finite poset has height `1` if and only if it is minimal. -/
theorem posetHeight_eq_one_iff [Finite P] {x : P} :
    posetHeight P x = 1 ↔ IsMin x := by
  constructor
  · intro hx y hyx
    by_contra hxy
    have h1 := posetHeight_pos y
    have h2 := posetHeight_lt_of_lt (lt_of_le_of_ne hyx fun heq ↦ hxy (heq ▸ le_rfl))
    omega
  · intro hmin
    have hIic : Set.Iic x = {x} := by
      ext y; exact ⟨fun hy ↦ le_antisymm hy (hmin hy), fun hy ↦ hy ▸ le_rfl⟩
    have hle : (Set.Iic x).chainHeight (· < ·) ≤ 1 :=
      (Set.chainHeight_le_encard _ _).trans_eq (by rw [hIic, Set.encard_singleton])
    rw [← posetHeight_cast_eq_chainHeight] at hle
    have hle' : posetHeight P x ≤ 1 := Nat.cast_le.mp hle
    have hge := posetHeight_pos x
    omega

/-- Any element of height strictly greater than `1` in a finite poset lies strictly above an
element of height one less. -/
theorem exists_lt_posetHeight_add_one [Finite P] {x : P} (hx : 1 < posetHeight P x) :
    ∃ y < x, posetHeight P y + 1 = posetHeight P x := by
  obtain ⟨t, ht, hcard, hc⟩ := exists_isChain_eq_posetHeight x
  have hx_mem : x ∈ t := by
    by_contra hx_not
    have hsub : insert x t ⊆ Set.Iic x := by
      intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hzt; exacts [le_rfl, ht hzt]
    have hle := le_posetHeight_of_isChain hsub
      (hc.insert fun z hzt hne ↦ Or.inr (lt_of_le_of_ne (ht hzt) hne.symm))
    rw [Set.ncard_insert_of_notMem hx_not t.toFinite, hcard] at hle
    omega
  let t' : Set P := t \ {x}
  have ht'_card : t'.ncard = posetHeight P x - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem), Set.ncard_singleton, hcard]
  have ht'_ne : t'.Nonempty := by rw [← Set.ncard_pos t'.toFinite, ht'_card]; omega
  obtain ⟨y, hy_mem, hy_max⟩ := t'.toFinite.exists_maximal ht'_ne
  have hy_lt : y < x := lt_of_le_of_ne (ht hy_mem.1) hy_mem.2
  have hy_great : ∀ z ∈ t', z ≤ y := by
    intro z hz
    rcases eq_or_ne z y with rfl | hne
    · exact le_rfl
    · rcases hc hz.1 hy_mem.1 hne with hzy | hyz
      · exact hzy.le
      · exact (not_le_of_gt hyz (hy_max hz hyz.le)).elim
  have hge : posetHeight P x - 1 ≤ posetHeight P y :=
    ht'_card ▸ le_posetHeight_of_isChain hy_great (hc.mono Set.sdiff_subset)
  have hlt := posetHeight_lt_of_lt hy_lt
  exact ⟨y, hy_lt, by omega⟩

/-- The height of any element in a finite poset is at most `Fintype.card P`. -/
theorem posetHeight_le_card [Fintype P] (x : P) :
    posetHeight P x ≤ Fintype.card P := by
  have hle : (Set.Iic x).chainHeight (· < ·) ≤ (Set.univ : Set P).encard :=
    (Set.chainHeight_le_encard _ _).trans (Set.encard_le_encard (Set.subset_univ _))
  rw [← posetHeight_cast_eq_chainHeight, Set.encard_univ, ENat.card_eq_coe_fintype_card] at hle
  exact Nat.cast_le.mp hle

/-- Order isomorphisms preserve `Order.posetHeight`. -/
theorem posetHeight_orderIso {Q : Type*} [PartialOrder Q] [Finite P] [Finite Q]
    (e : P ≃o Q) (x : P) : posetHeight Q (e x) = posetHeight P x := by
  have him : e '' Set.Iic x = Set.Iic (e x) := by
    ext y
    exact ⟨fun ⟨_, hz, he⟩ ↦ he ▸ e.monotone hz,
      fun hy ↦ ⟨e.symm y, (e.symm.monotone hy).trans (by simp), e.apply_symm_apply y⟩⟩
  let hrel : ((· < · : P → P → Prop) ≃r (· < · : Q → Q → Prop)) :=
    { toEquiv := e.toEquiv, map_rel_iff' := fun {_ _} ↦ e.lt_iff_lt }
  have hch := Set.chainHeight_eq_of_relIso (Set.Iic x) hrel
  have him_rel : hrel '' Set.Iic x = Set.Iic (e x) := him
  rw [him_rel] at hch
  apply Nat.cast_injective (R := ℕ∞)
  rw [posetHeight_cast_eq_chainHeight, posetHeight_cast_eq_chainHeight, hch]

end PosetHeight

section RankLabeling

/-- The greedy height-rank natural labeling `P ≃ Fin (Fintype.card P)` induced by the strict
linear order `x <' y ↔ posetHeight P x < posetHeight P y ∨
(posetHeight P x = posetHeight P y ∧ key x < key y)` for an injective tie-breaking key
`key : P ↪ α`. -/
noncomputable def rankLabeling (P : Type*) [PartialOrder P] [Fintype P]
    {α : Type*} [LinearOrder α] (key : P ↪ α) : P ≃ Fin (Fintype.card P) := by
  classical
  let f : P ↪ ℕ ×ₗ α :=
    ⟨fun x ↦ toLex (posetHeight P x, key x),
      fun _ _ hxy ↦ key.injective (congrArg (fun p : ℕ ×ₗ α ↦ (ofLex p).2) hxy)⟩
  let S : Finset (ℕ ×ₗ α) := Finset.univ.map f
  have hcard : S.card = Fintype.card P := by simp [S]
  let g : P → Fin (Fintype.card P) :=
    fun x ↦ (S.orderIsoOfFin hcard).symm ⟨f x, Finset.mem_map_of_mem f (Finset.mem_univ x)⟩
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x y hxy ↦ ?_, by simp⟩
    exact f.injective (congrArg Subtype.val ((S.orderIsoOfFin hcard).symm.injective hxy))
  exact Equiv.ofBijective g hbij

/-- Definitional characterization of `Order.rankLabeling` via the order isomorphism onto the
lexicographic image of `(posetHeight P x, key x)`. -/
theorem rankLabeling_def (P : Type*) [PartialOrder P] [Fintype P]
    {α : Type*} [LinearOrder α] (key : P ↪ α) :
    (rankLabeling P key : P → Fin (Fintype.card P)) = fun x ↦
      let _ : DecidableEq (ℕ ×ₗ α) := Classical.decEq _
      let f : P ↪ ℕ ×ₗ α :=
        ⟨fun z ↦ toLex (posetHeight P z, key z),
          fun _ _ hxy ↦ key.injective (congrArg (fun p : ℕ ×ₗ α ↦ (ofLex p).2) hxy)⟩
      let S : Finset (ℕ ×ₗ α) := Finset.univ.map f
      (S.orderIsoOfFin (by simp [S])).symm
        ⟨f x, Finset.mem_map_of_mem f (Finset.mem_univ x)⟩ := by
  classical
  rfl

/-- Strict order characterization of `Order.rankLabeling`: `rankLabeling P key x <
rankLabeling P key y` if and only if `posetHeight P x < posetHeight P y` or the heights are equal
and `key x < key y`. -/
@[grind =] theorem rankLabeling_lt_iff (P : Type*) [PartialOrder P] [Fintype P]
    {α : Type*} [LinearOrder α] (key : P ↪ α) {x y : P} :
    rankLabeling P key x < rankLabeling P key y ↔
      posetHeight P x < posetHeight P y ∨
        (posetHeight P x = posetHeight P y ∧ key x < key y) := by
  classical
  let f : P ↪ ℕ ×ₗ α :=
    ⟨fun x ↦ toLex (posetHeight P x, key x),
      fun _ _ hxy ↦ key.injective (congrArg (fun p : ℕ ×ₗ α ↦ (ofLex p).2) hxy)⟩
  let S : Finset (ℕ ×ₗ α) := Finset.univ.map f
  have hcard : S.card = Fintype.card P := by simp [S]
  change (S.orderIsoOfFin hcard).symm ⟨f x, Finset.mem_map_of_mem f (Finset.mem_univ x)⟩ <
    (S.orderIsoOfFin hcard).symm ⟨f y, Finset.mem_map_of_mem f (Finset.mem_univ y)⟩ ↔ _
  rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
  exact Prod.Lex.lt_iff

/-- Weak order characterization of `Order.rankLabeling`. -/
theorem rankLabeling_le_iff (P : Type*) [PartialOrder P] [Fintype P]
    {α : Type*} [LinearOrder α] (key : P ↪ α) {x y : P} :
    rankLabeling P key x ≤ rankLabeling P key y ↔
      posetHeight P x < posetHeight P y ∨
        (posetHeight P x = posetHeight P y ∧ key x ≤ key y) := by
  rw [le_iff_lt_or_eq, rankLabeling_lt_iff, (rankLabeling P key).injective.eq_iff]
  constructor
  · rintro (h | rfl)
    exacts [h.imp id fun ⟨heq, hk⟩ ↦ ⟨heq, hk.le⟩, Or.inr ⟨rfl, le_rfl⟩]
  · rintro (hlt | ⟨heq, hle⟩)
    · exact Or.inl (Or.inl hlt)
    · rcases eq_or_lt_of_le hle with hkeq | hklt
      exacts [Or.inr (key.injective hkeq), Or.inl (Or.inr ⟨heq, hklt⟩)]

/-- `Order.rankLabeling P key` is a natural labeling of the poset `P`. -/
theorem isNaturalLabeling_rankLabeling (P : Type*) [PartialOrder P] [Fintype P]
    {α : Type*} [LinearOrder α] (key : P ↪ α) :
    IsNaturalLabeling (rankLabeling P key) :=
  fun _ _ hxy ↦ (rankLabeling_lt_iff P key).mpr (Or.inl (posetHeight_lt_of_lt hxy))

end RankLabeling

section Witnesses

/-- In the standard chain `Fin n`, `Order.posetHeight (Fin n) x = x.1 + 1`. -/
@[simp] theorem posetHeight_fin {n : ℕ} (x : Fin n) :
    posetHeight (Fin n) x = (x : ℕ) + 1 := by
  have hc : IsChain (· < ·) (Set.Iic x) := fun _ _ _ _ hab ↦ lt_or_gt_of_ne hab
  have hch := Set.encard_eq_chainHeight_of_isChain (Set.Iic x) hc
  have hfin : (Set.Iic x : Set (Fin n)) =
      ((Finset.univ.filter fun y : Fin n ↦ y ≤ x : Finset (Fin n)) : Set (Fin n)) := by
    ext y; simp
  have hcard : (Finset.univ.filter fun y : Fin n ↦ y ≤ x).card = (x : ℕ) + 1 := by
    have hset : (Finset.univ.filter fun y : Fin n ↦ y ≤ x) =
        (Finset.range ((x : ℕ) + 1)).attach.map
          ⟨fun k ↦ ⟨k.val, by have := Finset.mem_range.mp k.property; omega⟩,
            fun _ _ hab ↦ Subtype.ext (Fin.mk.inj hab)⟩ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hy ↦ ⟨y.val, Nat.lt_succ_of_le (Fin.le_def.mp hy), Fin.ext rfl⟩,
        fun ⟨_, hk, h⟩ ↦ h ▸ Fin.le_def.mpr (Nat.lt_succ_iff.mp hk)⟩
    rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]
  apply Nat.cast_injective (R := ℕ∞)
  rw [posetHeight_cast_eq_chainHeight, ← hch, hfin, Set.encard_coe_eq_coe_finsetCard, hcard]

/-- Nontrivial witness on `Fin 2`: `posetHeight (Fin 2) 0 = 1`. -/
theorem posetHeight_fin_two_zero : posetHeight (Fin 2) 0 = 1 := posetHeight_fin (0 : Fin 2)

/-- Nontrivial witness on `Fin 2`: `posetHeight (Fin 2) 1 = 2`. -/
theorem posetHeight_fin_two_one : posetHeight (Fin 2) 1 = 2 := posetHeight_fin (1 : Fin 2)

/-- Nontrivial witness on `Fin 3`: `Order.rankLabeling (Fin 3) (Embedding.refl (Fin 3))` is the
identity labeling. -/
theorem rankLabeling_fin_three (x : Fin 3) :
    rankLabeling (Fin 3) (Embedding.refl (Fin 3)) x = x := by
  let f := rankLabeling (Fin 3) (Embedding.refl (Fin 3))
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have h01 : f 0 < f 1 := isNaturalLabeling_rankLabeling (Fin 3) (Embedding.refl (Fin 3))
    (by decide : (0 : Fin 3) < 1)
  have h12 : f 1 < f 2 := isNaturalLabeling_rankLabeling (Fin 3) (Embedding.refl (Fin 3))
    (by decide : (1 : Fin 3) < 2)
  have hf0 : (f 0 : ℕ) = 0 := by have := (f 2).isLt; omega
  have hf1 : (f 1 : ℕ) = 1 := by have := (f 2).isLt; omega
  have hf2 : (f 2 : ℕ) = 2 := by have := (f 2).isLt; omega
  fin_cases x <;> exact Fin.ext (by assumption)

private lemma posetHeight_bool_pair_le {p : Bool × Bool}
    (hp : Set.Iic p ⊆ {(false, false), p}) : posetHeight (Bool × Bool) p ≤ 2 := by
  have hle : (Set.Iic p).chainHeight (· < ·) ≤ 2 :=
    (Set.chainHeight_le_encard _ _).trans <|
      (Set.encard_le_encard hp).trans <|
        (Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton]; norm_num)
  rw [← posetHeight_cast_eq_chainHeight] at hle
  exact Nat.cast_le.mp hle

/-- Witness on `Bool × Bool`: the incomparable middle elements `(false, true)` and `(true, false)`
both have height `2`. -/
theorem posetHeight_bool_prod_bool_symm :
    posetHeight (Bool × Bool) (false, true) = 2 ∧
      posetHeight (Bool × Bool) (true, false) = 2 := by
  refine ⟨le_antisymm (posetHeight_bool_pair_le ?_) ?_,
    le_antisymm (posetHeight_bool_pair_le ?_) ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩; cases a <;> cases b <;> simp_all [Bool.le_iff_imp]
  · have hlt : ((false, false) : Bool × Bool) < (false, true) :=
      lt_of_le_of_ne (by decide) (by decide)
    have := posetHeight_pos (false, false); have := posetHeight_lt_of_lt hlt; omega
  · rintro ⟨a, b⟩ ⟨ha, hb⟩; cases a <;> cases b <;> simp_all [Bool.le_iff_imp]
  · have hlt : ((false, false) : Bool × Bool) < (true, false) :=
      lt_of_le_of_ne (by decide) (by decide)
    have := posetHeight_pos (false, false); have := posetHeight_lt_of_lt hlt; omega

/-- Tie-breaking witness on `Bool × Bool`: at equal height `2`, `rankLabeling` orders
`(false, true)` before `(true, false)` when `key` puts `(false, true)` first. -/
theorem rankLabeling_bool_prod_bool_tie :
    let key : (Bool × Bool) ↪ Fin 4 :=
      ⟨fun p ↦ match p with
        | (false, false) => 0 | (false, true) => 1 | (true, false) => 2 | (true, true) => 3,
      by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
         cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all⟩
    rankLabeling (Bool × Bool) key (false, true) <
      rankLabeling (Bool × Bool) key (true, false) := by
  intro key; rw [rankLabeling_lt_iff]
  exact Or.inr ⟨posetHeight_bool_prod_bool_symm.1.trans posetHeight_bool_prod_bool_symm.2.symm,
    by decide⟩

end Witnesses
end Order

namespace SimpleGraph
section AcyclicOrientation

/-- An acyclic orientation of a simple graph `G`: a digraph `toDigraph` that orients every edge of
`G` in exactly one direction and contains no directed cycles. -/
@[ext]
structure AcyclicOrientation {V : Type*} (G : SimpleGraph V) where
  /-- The underlying directed graph of the orientation. -/
  toDigraph : Digraph V
  /-- Certification that `toDigraph` is an orientation of `G`. -/
  isOrientationOf : toDigraph.IsOrientationOf G
  /-- Certification that `toDigraph` is acyclic. -/
  isAcyclic : toDigraph.IsAcyclic

namespace AcyclicOrientation
section BasicAPI

variable {V : Type*} {G : SimpleGraph V}

/-- `toDigraph` is injective on `G.AcyclicOrientation`. -/
theorem toDigraph_injective : Injective (toDigraph (G := G)) :=
  fun _ _ h ↦ AcyclicOrientation.ext h

/-- Two acyclic orientations of `G` are equal if and only if their underlying digraphs are equal.
-/
@[simp] theorem toDigraph_inj {ρ₁ ρ₂ : G.AcyclicOrientation} :
    ρ₁.toDigraph = ρ₂.toDigraph ↔ ρ₁ = ρ₂ := toDigraph_injective.eq_iff

variable (G) in
/-- Canonical equivalence between `G.AcyclicOrientation` and the subtype of acyclic digraph
orientations of `G`. -/
def equivSubtype :
    G.AcyclicOrientation ≃ {D : Digraph V // D.IsOrientationOf G ∧ D.IsAcyclic} where
  toFun ρ := ⟨ρ.toDigraph, ρ.isOrientationOf, ρ.isAcyclic⟩
  invFun D := ⟨D.val, D.property.1, D.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSubtype_apply (ρ : G.AcyclicOrientation) :
    (equivSubtype G ρ : Digraph V) = ρ.toDigraph := rfl

@[simp, grind =] theorem equivSubtype_symm_apply
    (D : {D : Digraph V // D.IsOrientationOf G ∧ D.IsAcyclic}) :
    ((equivSubtype G).symm D).toDigraph = D.val := rfl

noncomputable instance instFintype [Fintype V] : Fintype G.AcyclicOrientation := by
  classical exact Fintype.ofEquiv _ (equivSubtype G).symm

instance instFinite [Finite V] : Finite G.AcyclicOrientation := by
  cases nonempty_fintype V; infer_instance

/-- Every directed arc `(u, v)` of `ρ.toDigraph` lies over an undirected edge of `G`. -/
theorem adj_of_toDigraph_adj (ρ : G.AcyclicOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) :
    G.Adj u v := ρ.isOrientationOf.adj_of_adj h

/-- An undirected edge `G.Adj u v` holds if and only if `ρ` directs it from `u` to `v` or from
`v` to `u`. -/
theorem adj_iff_or_rev (ρ : G.AcyclicOrientation) {u v : V} :
    G.Adj u v ↔ ρ.toDigraph.Adj u v ∨ ρ.toDigraph.Adj v u :=
  ⟨ρ.isOrientationOf.adj_or_adj_of_adj,
    fun h ↦ h.elim (ρ.adj_of_toDigraph_adj) fun hvu ↦ (ρ.adj_of_toDigraph_adj hvu).symm⟩

/-- An acyclic orientation never contains both `(u, v)` and `(v, u)`. -/
theorem not_adj_symm (ρ : G.AcyclicOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) :
    ¬ ρ.toDigraph.Adj v u := ρ.isOrientationOf.isOriented.not_adj_symm h

/-- Endpoints of any directed arc in `ρ.toDigraph` are distinct. -/
theorem ne_of_adj (ρ : G.AcyclicOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) : u ≠ v :=
  ρ.isOrientationOf.isLoopless.ne_of_adj h

end BasicAPI

section Reverse

variable {V : Type*} {G : SimpleGraph V}

/-- The converse (arc-reversed) acyclic orientation of `ρ`. -/
def reverse (ρ : G.AcyclicOrientation) : G.AcyclicOrientation where
  toDigraph := ρ.toDigraph.reverse
  isOrientationOf := Digraph.isOrientationOf_reverse_iff.mpr ρ.isOrientationOf
  isAcyclic := ρ.isAcyclic.reverse

/-- The underlying digraph of `ρ.reverse` is `ρ.toDigraph.reverse`. -/
@[simp, grind =] theorem reverse_toDigraph (ρ : G.AcyclicOrientation) :
    ρ.reverse.toDigraph = ρ.toDigraph.reverse := rfl

/-- Reversing an acyclic orientation twice recovers `ρ`. -/
@[simp, grind =] theorem reverse_reverse (ρ : G.AcyclicOrientation) :
    ρ.reverse.reverse = ρ := by ext; simp

/-- Arc reversal is an involution on `G.AcyclicOrientation`. -/
theorem reverse_involutive : Involutive (reverse (G := G)) := reverse_reverse

/-- Arc reversal is injective on `G.AcyclicOrientation`. -/
theorem reverse_injective : Injective (reverse (G := G)) := reverse_involutive.injective

/-- Two acyclic orientations have equal reverses if and only if they are equal. -/
@[simp] theorem reverse_inj {ρ₁ ρ₂ : G.AcyclicOrientation} :
    ρ₁.reverse = ρ₂.reverse ↔ ρ₁ = ρ₂ := reverse_injective.eq_iff

variable (G) in
/-- Arc reversal as an involutive self-equivalence on `G.AcyclicOrientation`. -/
def reverseEquiv : G.AcyclicOrientation ≃ G.AcyclicOrientation where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

@[simp, grind =] theorem reverseEquiv_apply (ρ : G.AcyclicOrientation) :
    reverseEquiv G ρ = ρ.reverse := rfl

@[simp, grind =] theorem reverseEquiv_symm_apply (ρ : G.AcyclicOrientation) :
    (reverseEquiv G).symm ρ = ρ.reverse := rfl

@[simp] theorem reverseEquiv_symm : (reverseEquiv G).symm = reverseEquiv G := rfl

end Reverse

section Constructions

/-- Construct an acyclic orientation of `G` from a vertex height map `h : V → α` into a preorder
`α` that separates endpoints of every edge (`h u < h v ∨ h v < h u`), directing each edge from
smaller to larger height. -/
def ofHeight {V α : Type*} [Preorder α] (G : SimpleGraph V) (h : V → α)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → h u < h v ∨ h v < h u) : G.AcyclicOrientation where
  toDigraph := ⟨fun u v ↦ G.Adj u v ∧ h u < h v⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨-, h1⟩ - h2; exact lt_asymm h1 h2
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      refine ⟨fun hor ↦ hor.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
      rcases hadj huv with hlt | hgt
      exacts [.inl ⟨huv, hlt⟩, .inr ⟨huv.symm, hgt⟩]
  isAcyclic := by
    have htrans : ∀ {u v : V},
        TransGen (fun x y ↦ G.Adj x y ∧ h x < h y) u v → h u < h v := by
      intro u v ht
      induction ht with
      | single huv => exact huv.2
      | tail _ hxy ih => exact ih.trans hxy.2
    exact fun v hvv ↦ lt_irrefl (h v) (htrans hvv)

/-- Adjacency characterization for `SimpleGraph.AcyclicOrientation.ofHeight`. -/
@[simp, grind =] theorem ofHeight_adj_iff {V α : Type*} [Preorder α] (G : SimpleGraph V)
    (h : V → α) (hadj : ∀ ⦃u v : V⦄, G.Adj u v → h u < h v ∨ h v < h u) (u v : V) :
    (ofHeight G h hadj).toDigraph.Adj u v ↔ G.Adj u v ∧ h u < h v := .rfl

/-- The acyclic orientation of `G` induced by a linear order on `V`, directing every edge
`G.Adj u v` with `u < v` from `u` to `v`. -/
def ofLinearOrder {V : Type*} (G : SimpleGraph V) [LinearOrder V] : G.AcyclicOrientation :=
  ofHeight G id fun _ _ h ↦ lt_or_gt_of_ne h.ne

/-- Adjacency characterization for `SimpleGraph.AcyclicOrientation.ofLinearOrder`. -/
@[simp, grind =] theorem ofLinearOrder_adj_iff {V : Type*} (G : SimpleGraph V) [LinearOrder V]
    (u v : V) : (ofLinearOrder G).toDigraph.Adj u v ↔ G.Adj u v ∧ u < v := .rfl

/-- The acyclic orientation of `G` induced by a vertex bijection `σ : V ≃ Fin n`. -/
def ofEquivFin {V : Type*} {n : ℕ} (G : SimpleGraph V) (σ : V ≃ Fin n) :
    G.AcyclicOrientation :=
  ofHeight G σ fun _ _ h ↦ lt_or_gt_of_ne (σ.injective.ne h.ne)

/-- Adjacency characterization for `SimpleGraph.AcyclicOrientation.ofEquivFin`. -/
@[simp, grind =] theorem ofEquivFin_adj_iff {V : Type*} {n : ℕ} (G : SimpleGraph V)
    (σ : V ≃ Fin n) (u v : V) :
    (ofEquivFin G σ).toDigraph.Adj u v ↔ G.Adj u v ∧ σ u < σ v := .rfl

end Constructions

end AcyclicOrientation

/-- Every simple graph on an arbitrary (possibly infinite) vertex type admits an acyclic
orientation. -/
theorem nonempty_acyclicOrientation {V : Type*} (G : SimpleGraph V) :
    Nonempty G.AcyclicOrientation := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact ⟨AcyclicOrientation.ofLinearOrder G⟩

namespace AcyclicOrientation

section InducedPoset

/-- The induced poset `G_ρ` associated to an acyclic orientation `ρ` of `G`, on the vertex carrier
`V` ordered by reflexive-transitive directed reachability in `ρ.toDigraph`. -/
@[ext]
structure InducedPoset {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation) where
  /-- The underlying vertex in `V`. -/
  toVertex : V

namespace InducedPoset

variable {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)

instance instPartialOrder : PartialOrder ρ.InducedPoset where
  le x y := ReflTransGen ρ.toDigraph.Adj x.toVertex y.toVertex
  le_refl _ := .refl
  le_trans _ _ _ := .trans
  le_antisymm _ _ hxy hyx := InducedPoset.ext (ρ.isAcyclic.eq_of_reflTransGen hxy hyx)

/-- Canonical bijection between `ρ.InducedPoset` and the vertex type `V`. -/
def equivVertex : ρ.InducedPoset ≃ V where
  toFun := toVertex
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivVertex_apply (x : ρ.InducedPoset) :
    equivVertex ρ x = x.toVertex := rfl

@[simp, grind =] theorem equivVertex_symm_apply (v : V) :
    (equivVertex ρ).symm v = ⟨v⟩ := rfl

instance instFinite [Finite V] : Finite ρ.InducedPoset :=
  Finite.of_equiv V (equivVertex ρ).symm

instance instFintype [Fintype V] : Fintype ρ.InducedPoset :=
  Fintype.ofEquiv V (equivVertex ρ).symm

instance instDecidableEq [DecidableEq V] : DecidableEq ρ.InducedPoset :=
  fun x y ↦ decidable_of_iff (x.toVertex = y.toVertex) InducedPoset.ext_iff.symm

variable {ρ}

/-- Order characterization in `ρ.InducedPoset` via reflexive-transitive directed reachability. -/
theorem le_iff {x y : ρ.InducedPoset} :
    x ≤ y ↔ ReflTransGen ρ.toDigraph.Adj x.toVertex y.toVertex := .rfl

/-- Strict order characterization in `ρ.InducedPoset` via positive-length directed reachability. -/
theorem lt_iff {x y : ρ.InducedPoset} :
    x < y ↔ TransGen ρ.toDigraph.Adj x.toVertex y.toVertex := by
  constructor
  · rintro ⟨hxy, hnot⟩
    rcases reflTransGen_iff_eq_or_transGen.mp (le_iff.mp hxy) with heq | ht
    · exact absurd (le_iff.mpr (heq ▸ .refl)) hnot
    · exact ht
  · intro ht
    refine ⟨le_iff.mpr ht.to_reflTransGen, fun hyx ↦ ?_⟩
    exact ρ.isAcyclic.ne_of_transGen ht (ρ.isAcyclic.eq_of_reflTransGen ht.to_reflTransGen hyx)

/-- Every directed arc of `ρ.toDigraph` yields a strict inequality in `ρ.InducedPoset`. -/
theorem lt_of_adj {x y : ρ.InducedPoset} (h : ρ.toDigraph.Adj x.toVertex y.toVertex) : x < y :=
  lt_iff.mpr (.single h)

/-- Every directed arc `(u, v)` of `ρ.toDigraph` gives `(⟨u⟩ : ρ.InducedPoset) < ⟨v⟩`. -/
theorem mk_lt_mk_of_adj {u v : V} (h : ρ.toDigraph.Adj u v) :
    (⟨u⟩ : ρ.InducedPoset) < ⟨v⟩ := lt_of_adj h

/-- A map `f : ρ.InducedPoset → α` into a preorder is strictly monotone whenever it strictly
increases along every directed arc of `ρ`. -/
theorem strictMono_of_adj_lt {α : Type*} [Preorder α] {f : ρ.InducedPoset → α}
    (hf : ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → f ⟨u⟩ < f ⟨v⟩) : StrictMono f := by
  have haux : ∀ {u v : V}, TransGen ρ.toDigraph.Adj u v → f ⟨u⟩ < f ⟨v⟩ := by
    intro u v huv
    induction huv with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun _ _ hxy ↦ haux (lt_iff.mp hxy)

/-- A map `f : ρ.InducedPoset → α` into a preorder is monotone whenever it is nondecreasing
along every directed arc of `ρ`. -/
theorem monotone_of_adj_le {α : Type*} [Preorder α] {f : ρ.InducedPoset → α}
    (hf : ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → f ⟨u⟩ ≤ f ⟨v⟩) : Monotone f := by
  have haux : ∀ {u v : V}, ReflTransGen ρ.toDigraph.Adj u v → f ⟨u⟩ ≤ f ⟨v⟩ := by
    intro u v huv
    induction huv with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (hf h)
  exact fun _ _ hxy ↦ haux (le_iff.mp hxy)

end InducedPoset

/-- Canonical order isomorphism identifying the induced poset of `ρ.reverse` with the order dual
`(ρ.InducedPoset)ᵒᵈ`. -/
def reverseOrderIso {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation) :
    ρ.reverse.InducedPoset ≃o (ρ.InducedPoset)ᵒᵈ where
  toFun x := OrderDual.toDual ⟨x.toVertex⟩
  invFun x := ⟨(OrderDual.ofDual x).toVertex⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    change OrderDual.toDual (⟨x.toVertex⟩ : ρ.InducedPoset) ≤
      OrderDual.toDual ⟨y.toVertex⟩ ↔ _
    simp only [OrderDual.toDual_le_toDual, InducedPoset.le_iff, reverse_toDigraph,
      Digraph.reflTransGen_reverse_iff]

@[simp, grind =] theorem reverseOrderIso_apply {V : Type*} {G : SimpleGraph V}
    (ρ : G.AcyclicOrientation) (x : ρ.reverse.InducedPoset) :
    ρ.reverseOrderIso x = OrderDual.toDual ⟨x.toVertex⟩ := rfl

@[simp, grind =] theorem reverseOrderIso_symm_apply {V : Type*} {G : SimpleGraph V}
    (ρ : G.AcyclicOrientation) (x : (ρ.InducedPoset)ᵒᵈ) :
    ρ.reverseOrderIso.symm x = ⟨(OrderDual.ofDual x).toVertex⟩ := rfl

/-- The canonical rank natural labeling `ρ.InducedPoset ≃ Fin (Fintype.card V)` of the induced
poset of an acyclic orientation `ρ` on a finite linearly ordered vertex type `V`, ordering vertices
by `Order.posetHeight` in `ρ.InducedPoset` and breaking ties by the linear order on `V`. -/
noncomputable def rankLabeling {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    [LinearOrder V] [Fintype V] : ρ.InducedPoset ≃ Fin (Fintype.card V) :=
  (Order.rankLabeling ρ.InducedPoset (InducedPoset.equivVertex ρ).toEmbedding).trans
    (finCongr (Fintype.card_congr (InducedPoset.equivVertex ρ)))

/-- Definitional characterization of `SimpleGraph.AcyclicOrientation.rankLabeling`. -/
theorem rankLabeling_def {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    [LinearOrder V] [Fintype V] :
    ρ.rankLabeling =
      (Order.rankLabeling ρ.InducedPoset (InducedPoset.equivVertex ρ).toEmbedding).trans
        (finCongr (Fintype.card_congr (InducedPoset.equivVertex ρ))) := rfl

/-- Strict order characterization of `SimpleGraph.AcyclicOrientation.rankLabeling`. -/
@[grind =] theorem rankLabeling_lt_iff {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    [LinearOrder V] [Fintype V] {x y : ρ.InducedPoset} :
    ρ.rankLabeling x < ρ.rankLabeling y ↔
      Order.posetHeight ρ.InducedPoset x < Order.posetHeight ρ.InducedPoset y ∨
        (Order.posetHeight ρ.InducedPoset x = Order.posetHeight ρ.InducedPoset y ∧
          x.toVertex < y.toVertex) := by
  rw [rankLabeling_def, Equiv.trans_apply, Equiv.trans_apply, finCongr_apply, finCongr_apply,
    Fin.lt_def, Fin.val_cast, Fin.val_cast, ← Fin.lt_def]
  exact Order.rankLabeling_lt_iff ρ.InducedPoset (InducedPoset.equivVertex ρ).toEmbedding

/-- `ρ.rankLabeling` is a natural labeling of `ρ.InducedPoset`. -/
theorem isNaturalLabeling_rankLabeling {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    [LinearOrder V] [Fintype V] : Order.IsNaturalLabeling ρ.rankLabeling := by
  intro x y hxy; rw [rankLabeling_lt_iff]; exact Or.inl (Order.posetHeight_lt_of_lt hxy)

/-- Every directed arc `(u, v)` of `ρ.toDigraph` strictly increases `ρ.rankLabeling`. -/
theorem rankLabeling_lt_of_adj {V : Type*} {G : SimpleGraph V} (ρ : G.AcyclicOrientation)
    [LinearOrder V] [Fintype V] {u v : V} (h : ρ.toDigraph.Adj u v) :
    ρ.rankLabeling ⟨u⟩ < ρ.rankLabeling ⟨v⟩ :=
  isNaturalLabeling_rankLabeling ρ (InducedPoset.mk_lt_mk_of_adj h)

end InducedPoset

end AcyclicOrientation

end AcyclicOrientation

section Witnesses

/-- Positive nontrivial witness on `⊤ : SimpleGraph (Fin 2)`: the linear-order acyclic
orientation is distinct from its reverse. -/
theorem exists_acyclicOrientation_ne_reverse_top_fin_two :
    ∃ ρ : (⊤ : SimpleGraph (Fin 2)).AcyclicOrientation, ρ ≠ ρ.reverse := by
  refine ⟨AcyclicOrientation.ofLinearOrder (⊤ : SimpleGraph (Fin 2)), fun h ↦ ?_⟩
  have hadj : (AcyclicOrientation.ofLinearOrder (⊤ : SimpleGraph (Fin 2))).toDigraph.Adj 0 1 :=
    ⟨by decide, by decide⟩
  have hrev := congrArg (fun ρ : (⊤ : SimpleGraph (Fin 2)).AcyclicOrientation ↦
    ρ.toDigraph.Adj 0 1) h
  exact AcyclicOrientation.not_adj_symm _ (hrev.mp hadj) hadj

/-- Positive witness on `⊤ : SimpleGraph (Fin 3)`: in the induced poset of
`AcyclicOrientation.ofLinearOrder (⊤ : SimpleGraph (Fin 3))`, the vertices `0`, `1`, `2` have
heights `1`, `2`, `3` respectively. -/
theorem posetHeight_ofLinearOrder_top_fin_three :
    let ρ := AcyclicOrientation.ofLinearOrder (⊤ : SimpleGraph (Fin 3))
    Order.posetHeight ρ.InducedPoset ⟨0⟩ = 1 ∧
      Order.posetHeight ρ.InducedPoset ⟨1⟩ = 2 ∧
      Order.posetHeight ρ.InducedPoset ⟨2⟩ = 3 := by
  intro ρ
  have hle_imp : ∀ {u v : Fin 3}, ReflTransGen ρ.toDigraph.Adj u v → u ≤ v := by
    intro u v huv; induction huv with | refl => exact le_rfl | tail _ h ih => exact ih.trans h.2.le
  let e : Fin 3 ≃o ρ.InducedPoset :=
    { toFun := fun i ↦ ⟨i⟩, invFun := fun x ↦ x.toVertex, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl,
      map_rel_iff' := by
        intro a b; change (⟨a⟩ : ρ.InducedPoset) ≤ ⟨b⟩ ↔ a ≤ b
        refine ⟨fun hab ↦ hle_imp (AcyclicOrientation.InducedPoset.le_iff.mp hab),
          fun hab ↦ ?_⟩
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj
            ((AcyclicOrientation.ofLinearOrder_adj_iff (⊤ : SimpleGraph (Fin 3)) a b).mpr
              ⟨hlt.ne, hlt⟩)).le }
  refine ⟨?_, ?_, ?_⟩
  · rw [show (⟨0⟩ : ρ.InducedPoset) = e 0 from rfl, Order.posetHeight_orderIso,
      Order.posetHeight_fin]; rfl
  · rw [show (⟨1⟩ : ρ.InducedPoset) = e 1 from rfl, Order.posetHeight_orderIso,
      Order.posetHeight_fin]; rfl
  · rw [show (⟨2⟩ : ρ.InducedPoset) = e 2 from rfl, Order.posetHeight_orderIso,
      Order.posetHeight_fin]; rfl

/-- Negative witness on `⊤ : SimpleGraph (Fin 3)`: the cyclic `3`-tournament `0 → 1 → 2 → 0`
is an orientation of `⊤ : SimpleGraph (Fin 3)` that is not acyclic. -/
theorem exists_isOrientationOf_not_isAcyclic_top_fin_three :
    ∃ D : Digraph (Fin 3),
      D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧ ¬ D.IsAcyclic := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  refine ⟨D, ?_, ?_⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      change v = u + 1 → u ≠ v + 1; fin_cases u <;> fin_cases v <;> decide
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, top_adj]
      change (v = u + 1 ∨ u = v + 1) ↔ u ≠ v; fin_cases u <;> fin_cases v <;> decide
  · intro h
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h20 : D.Adj 2 0 := rfl
    exact h 0 (((TransGen.single h01).tail h12).tail h20)

end Witnesses

end SimpleGraph
