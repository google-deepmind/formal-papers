module

public import PaperLib.Order.Lattice.HomogeneousSemilattice.Defs
public import PaperLib.Order.TransferLattice.Defs
public import PaperLib.Order.TransferLattice.Duality
public import Mathlib.Logic.Relation
public import Mathlib.Order.Sublattice

/-!
# Poset Restriction, Minimal-Fibrant Decomposition, and Bottom Removal for Transfer Orders

This module develops the structural decomposition theory of transfer orders (`Order.TransferOrder`)
on partial orders, meet-semilattices, and lattices:
1. **Maximal-lower-bound poset characterization and separation**: `Order.IsPosetTransferRel`
   axiomatizes binary relations closed under pullbacks along maximal lower bounds, linked to
   `Maximal` via `Order.TransferOrder.isMax_iff_maximal`. While `IsPosetTransferRel` implies
   `Order.IsTransferRel` on every partial order (`Order.IsPosetTransferRel.isTransferRel`) and
   coincides with `IsTransferRel` both on every meet-semilattice
   (`Order.isPosetTransferRel_iff_isTransferRel`) and on `Set.Ioi (⊥ : L)` for any bounded-below
   meet-semilattice (`Order.isPosetTransferRel_ioi_iff_isTransferRel`), adjoining a top element to
   the four-element bowtie poset `Order.BowtieFour` separates the two notions on general partial
   orders (`Order.exists_isTransferRel_not_isPosetTransferRel_withTop_bowtieFour`).
2. **Fibrant elements, sub-structures, and duality**: `Order.TransferOrder.IsFibrant`, closure of
   fibrant elements under binary meets, sublattice structure on `Set.Ici x`
   (`Order.TransferOrder.iciSublattice`), sub-meet-semilattice structure on the complement
   `Order.TransferOrder.IciCompl x` (`Order.TransferOrder.iciComplSubsemilatticeInf`), the unique
   minimal fibrant element `Order.TransferOrder.minFibrant` on finite meet-semilattices with `⊤`,
   and compatibility with `Order.TransferOrder.dualMap` (`Order.TransferOrder.minFibrant_dualMap`).
3. **Minimal-fibrant decomposition and bottom removal**: restrictions `restrictIci` and
   `restrictIciCompl`, absence of cross-relations across `(IciCompl R.minFibrant, Set.Ici
   R.minFibrant)` (`rel_iff_restrict_of_eq_minFibrant`), restriction-closed pairs
   (`IsRestrictionClosedPair`), disjoint-union reconstruction (`disjUnion`, `decompEquiv`),
   undirected-connectedness characterization of `IsFibrant ⊥` (`isFibrant_bot_iff_connected`),
   bottom-removal order isomorphism `removeBotOrderIso` onto `TransferOrder (Set.Ioi (⊥ : L))`,
   and concrete witnesses on `Fin 2 × Fin 2`.

All declarations in this module rely only on standard Lean axioms.

## Main declarations

- `Order.IsPosetTransferRel`, `Order.IsPosetTransferRel.isTransferRel`,
  `Order.TransferOrder.isMax_iff_maximal`, `Order.isPosetTransferRel_iff_isTransferRel`,
  `Order.isPosetTransferRel_ioi_iff_isTransferRel`, `Order.TransferOrder.rel_of_le_of_rel`.
- `Order.BowtieFour`, `Order.bowtieTopRel`, `Order.isTransferRel_bowtieTopRel`,
  `Order.not_isPosetTransferRel_bowtieTopRel`,
  `Order.exists_isTransferRel_not_isPosetTransferRel_withTop_bowtieFour`,
  `Order.exists_isTransferRel_not_isPosetTransferRel`.
- `Order.TransferOrder.IsFibrant`, `Order.TransferOrder.iciSublattice`,
  `Order.TransferOrder.iciComplSubsemilatticeInf`, `Order.TransferOrder.IciCompl`,
  `Order.TransferOrder.minFibrant`, `Order.TransferOrder.minFibrant_dualMap`.
- `Order.TransferOrder.restrictIci`, `Order.TransferOrder.restrictIciCompl`,
  `Order.TransferOrder.rel_iff_restrict_of_eq_minFibrant`,
  `Order.TransferOrder.IsRestrictionClosedPair`, `Order.TransferOrder.disjUnion`,
  `Order.TransferOrder.decompEquiv`.
- `Order.TransferOrder.isFibrant_bot_iff_connected`, `Order.TransferOrder.restrictIoi`,
  `Order.TransferOrder.addBot`, `Order.TransferOrder.removeBotOrderIso`,
  `Order.TransferOrder.removeBotEquiv`.
- `Order.TransferOrder.exists_not_isFibrant_bot_fin_two_prod`,
  `Order.TransferOrder.exists_nontrivial_minFibrant_fin_two_prod`,
  `Order.TransferOrder.exists_no_inf_in_Ioi_bot_fin_two_prod`.

## References

* Scott Balchin, Ethan MacBrough, Kyle Ormsby, *The combinatorics of $N_\infty$ operads for
  $C_{qp^n}$ and $D_{p^n}$*, arXiv:2209.06992 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section PosetTransferRel

/-! ### Maximal-lower-bound poset transfer relations and separation -/

/-- A binary relation `R` on a partial order `P` is a *poset transfer relation* if it is a
reflexive, transitive subrelation of `≤` closed under restriction along maximal lower bounds:
whenever `R x y`, `z ≤ y`, `w ≤ x`, `w ≤ z`, and `w` is maximal among common lower bounds of `x`
and `z`, one has `R w z`. -/
def IsPosetTransferRel {P : Type*} [PartialOrder P] (R : P → P → Prop) : Prop :=
  (∀ x : P, R x x) ∧
    (∀ {x y z : P}, R x y → R y z → R x z) ∧
    (∀ {x y : P}, R x y → x ≤ y) ∧
    ∀ {x y z w : P}, R x y → z ≤ y → w ≤ x → w ≤ z →
      (∀ u : P, u ≤ x → u ≤ z → w ≤ u → u = w) → R w z

/-- Definitional unfolding of `Order.IsPosetTransferRel`. -/
theorem isPosetTransferRel_def {P : Type*} [PartialOrder P] (R : P → P → Prop) :
    IsPosetTransferRel R =
      ((∀ x : P, R x x) ∧
        (∀ {x y z : P}, R x y → R y z → R x z) ∧
        (∀ {x y : P}, R x y → x ≤ y) ∧
        ∀ {x y z w : P}, R x y → z ≤ y → w ≤ x → w ≤ z →
          (∀ u : P, u ≤ x → u ≤ z → w ≤ u → u = w) → R w z) := rfl

/-- Equivalence characterization of `Order.IsPosetTransferRel`. -/
theorem isPosetTransferRel_iff {P : Type*} [PartialOrder P] (R : P → P → Prop) :
    IsPosetTransferRel R ↔
      (∀ x : P, R x x) ∧
        (∀ {x y z : P}, R x y → R y z → R x z) ∧
        (∀ {x y : P}, R x y → x ≤ y) ∧
        ∀ {x y z w : P}, R x y → z ≤ y → w ≤ x → w ≤ z →
          (∀ u : P, u ≤ x → u ≤ z → w ≤ u → u = w) → R w z := Iff.rfl

/-- Every maximal-lower-bound poset transfer relation is a greatest-lower-bound transfer relation
(`Order.IsTransferRel`), since any greatest lower bound of `{x, z}` is in particular a maximal
lower bound of `x` and `z`. -/
theorem IsPosetTransferRel.isTransferRel {P : Type*} [PartialOrder P] {R : P → P → Prop}
    (h : IsPosetTransferRel R) : IsTransferRel R := by
  rw [isPosetTransferRel_iff] at h
  rcases h with ⟨hrefl, htrans, hle, hrest⟩
  refine { le_of_rel := hle, refl' := hrefl, trans' := htrans, glb_closed := ?_ }
  intro x y z w hxy hzy hglb
  have hwx : w ≤ x := hglb.1 (Set.mem_insert x {z})
  have hwz : w ≤ z := hglb.1 (Set.mem_insert_of_mem x rfl)
  refine hrest hxy hzy hwx hwz fun u hux huz hwu ↦ le_antisymm ?_ hwu
  refine hglb.2 fun a ha ↦ ?_
  rcases ha with rfl | rfl
  · exact hux
  · exact huz

/-- On any meet-semilattice `L`, the maximal-lower-bound condition `Order.IsPosetTransferRel`
coincides with `Order.IsTransferRel`. -/
theorem isPosetTransferRel_iff_isTransferRel {L : Type*} [SemilatticeInf L]
    (R : L → L → Prop) : IsPosetTransferRel R ↔ IsTransferRel R := by
  refine ⟨IsPosetTransferRel.isTransferRel, fun h ↦ ?_⟩
  have _ : IsTransferRel R := h
  rw [isPosetTransferRel_iff]
  refine ⟨IsTransferRel.refl R, fun hxy hyz ↦ IsTransferRel.trans hxy hyz,
    fun hxy ↦ IsTransferRel.le_of_rel hxy, fun {x y z w} hxy hzy hwx hwz hmax ↦ ?_⟩
  have heq : x ⊓ z = w := hmax (x ⊓ z) inf_le_left inf_le_right (le_inf hwx hwz)
  exact heq ▸ IsTransferRel.inf_closed hxy hzy

/-- On the strict upper interval `Set.Ioi (⊥ : L)` of any meet-semilattice `L` with bottom `⊥`,
`Order.IsPosetTransferRel` coincides with `Order.IsTransferRel`, even though `Set.Ioi (⊥ : L)`
need not admit all binary meets. -/
theorem isPosetTransferRel_ioi_iff_isTransferRel {L : Type*} [SemilatticeInf L] [OrderBot L]
    (R : Set.Ioi (⊥ : L) → Set.Ioi (⊥ : L) → Prop) :
    IsPosetTransferRel R ↔ IsTransferRel R := by
  refine ⟨IsPosetTransferRel.isTransferRel, fun h ↦ ?_⟩
  have _ : IsTransferRel R := h
  rw [isPosetTransferRel_iff]
  refine ⟨IsTransferRel.refl R, fun hxy hyz ↦ IsTransferRel.trans hxy hyz,
    fun hxy ↦ IsTransferRel.le_of_rel hxy, fun {x y z w} hxy hzy hwx hwz hmax ↦ ?_⟩
  let m : Set.Ioi (⊥ : L) := ⟨x.val ⊓ z.val, w.property.trans_le (le_inf hwx hwz)⟩
  have hm_eq : m = w := hmax m inf_le_left inf_le_right (le_inf hwx hwz)
  have hglb : IsGLB {x, z} m := by
    refine ⟨fun a ha ↦ ?_, fun u hu ↦ le_inf (hu (Set.mem_insert x {z}))
      (hu (Set.mem_insert_of_mem x rfl))⟩
    rcases ha with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  exact hm_eq ▸ IsTransferRel.glb_closed hxy hzy hglb

/-- The four-element bowtie poset `{b0, b1, t0, t1}` in which minimal elements `b0`, `b1` lie
strictly below maximal elements `t0`, `t1` and no other strict comparabilities hold. -/
inductive BowtieFour : Type
  /-- First minimal element of the bowtie poset. -/
  | b0 : BowtieFour
  /-- Second minimal element of the bowtie poset. -/
  | b1 : BowtieFour
  /-- First maximal element of the bowtie poset. -/
  | t0 : BowtieFour
  /-- Second maximal element of the bowtie poset. -/
  | t1 : BowtieFour

/-- Computable decidable equality on `Order.BowtieFour`. -/
@[instance_reducible]
def instDecidableEqBowtieFour : DecidableEq BowtieFour
  | .b0, .b0 => isTrue rfl
  | .b0, .b1 => isFalse (fun h ↦ nomatch h)
  | .b0, .t0 => isFalse (fun h ↦ nomatch h)
  | .b0, .t1 => isFalse (fun h ↦ nomatch h)
  | .b1, .b0 => isFalse (fun h ↦ nomatch h)
  | .b1, .b1 => isTrue rfl
  | .b1, .t0 => isFalse (fun h ↦ nomatch h)
  | .b1, .t1 => isFalse (fun h ↦ nomatch h)
  | .t0, .b0 => isFalse (fun h ↦ nomatch h)
  | .t0, .b1 => isFalse (fun h ↦ nomatch h)
  | .t0, .t0 => isTrue rfl
  | .t0, .t1 => isFalse (fun h ↦ nomatch h)
  | .t1, .b0 => isFalse (fun h ↦ nomatch h)
  | .t1, .b1 => isFalse (fun h ↦ nomatch h)
  | .t1, .t0 => isFalse (fun h ↦ nomatch h)
  | .t1, .t1 => isTrue rfl

attribute [instance] instDecidableEqBowtieFour

namespace BowtieFour

/-- Explicit `Fintype` enumeration of `Order.BowtieFour`. -/
instance instFintype : Fintype BowtieFour where
  elems := {.b0, .b1, .t0, .t1}
  complete x := by cases x <;> decide

/-- `Order.BowtieFour` is nontrivial (`b0 ≠ b1`). -/
instance instNontrivial : Nontrivial BowtieFour := ⟨⟨.b0, .b1, fun h ↦ nomatch h⟩⟩

/-- Partial order on `Order.BowtieFour` with `b0, b1 ≤ t0, t1`. -/
instance instPartialOrder : PartialOrder BowtieFour where
  le x y := x = y ∨ (x = .b0 ∨ x = .b1) ∧ (y = .t0 ∨ y = .t1)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', _⟩
      · exact Or.inr ⟨hx, hy⟩
      · rcases hy with rfl | rfl <;> rcases hy' with h | h <;> cases h
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · rcases hyx with rfl | ⟨hy', _⟩
      · rfl
      · rcases hy with rfl | rfl <;> rcases hy' with h | h <;> cases h

/-- Characterization of `≤` on `Order.BowtieFour`. -/
@[simp, grind =]
theorem le_iff {x y : BowtieFour} :
    x ≤ y ↔ x = y ∨ (x = .b0 ∨ x = .b1) ∧ (y = .t0 ∨ y = .t1) := Iff.rfl

/-- In `Order.BowtieFour`, `{t0, t1}` has two incomparable maximal lower bounds `b0` and `b1`,
hence admits no greatest lower bound. -/
theorem not_exists_isGLB_pair : ¬ ∃ w : BowtieFour, IsGLB {.t0, .t1} w := by
  rintro ⟨w, hw1, hw2⟩
  have ht0 : w ≤ BowtieFour.t0 := hw1 (Set.mem_insert _ _)
  have ht1 : w ≤ BowtieFour.t1 := hw1 (Set.mem_insert_of_mem _ rfl)
  have hb0 : BowtieFour.b0 ≤ w := hw2 fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  have hb1 : BowtieFour.b1 ≤ w := hw2 fun x hx ↦ by rcases hx with rfl | rfl <;> simp
  cases w <;> simp at ht0 ht1 hb0 hb1

end BowtieFour

/-- Binary relation on `WithTop BowtieFour` generated as a reflexive relation by the single
strict arrow `(↑BowtieFour.t0, ⊤)`. -/
def bowtieTopRel (x y : WithTop BowtieFour) : Prop :=
  x = y ∨ x = (BowtieFour.t0 : WithTop BowtieFour) ∧ y = ⊤

/-- Definitional unfolding of `Order.bowtieTopRel`. -/
theorem bowtieTopRel_def :
    bowtieTopRel = fun x y : WithTop BowtieFour ↦
      x = y ∨ x = (BowtieFour.t0 : WithTop BowtieFour) ∧ y = ⊤ := rfl

/-- Pointwise characterization of `Order.bowtieTopRel`. -/
@[simp, grind =]
theorem bowtieTopRel_iff (x y : WithTop BowtieFour) :
    bowtieTopRel x y ↔ x = y ∨ x = (BowtieFour.t0 : WithTop BowtieFour) ∧ y = ⊤ := Iff.rfl

/-- `Order.bowtieTopRel` satisfies `Order.IsTransferRel` because `{↑t0, ↑t1}` has no greatest
lower bound in `WithTop BowtieFour`. -/
theorem isTransferRel_bowtieTopRel : IsTransferRel bowtieTopRel where
  le_of_rel {x y} h := by
    rcases h with rfl | ⟨_, rfl⟩
    · exact le_rfl
    · exact le_top
  refl' _ := Or.inl rfl
  trans' {x y z} hxy hyz := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · exact hyz
    · rcases hyz with rfl | ⟨h, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (WithTop.top_ne_coe h).elim
  glb_closed {x y z w} hxy hzy hglb := by
    rcases hxy with rfl | ⟨rfl, rfl⟩
    · have hzw : z ≤ w := hglb.2 fun a ha ↦ by
        rcases ha with rfl | rfl
        · exact hzy
        · exact le_rfl
      exact Or.inl (le_antisymm (hglb.1 (Set.mem_insert_of_mem x rfl)) hzw)
    · cases z with
      | top =>
        have htw : (BowtieFour.t0 : WithTop BowtieFour) ≤ w := hglb.2 fun a ha ↦ by
          rcases ha with rfl | rfl
          · exact le_rfl
          · exact le_top
        exact Or.inr ⟨le_antisymm (hglb.1 (Set.mem_insert _ _)) htw, rfl⟩
      | coe z₀ =>
        cases z₀ with
        | b0 =>
          have hzw : (BowtieFour.b0 : WithTop BowtieFour) ≤ w := hglb.2 fun a ha ↦ by
            rcases ha with rfl | rfl
            · exact WithTop.coe_le_coe.mpr (by simp)
            · exact le_rfl
          exact Or.inl (le_antisymm (hglb.1 (Set.mem_insert_of_mem _ rfl)) hzw)
        | b1 =>
          have hzw : (BowtieFour.b1 : WithTop BowtieFour) ≤ w := hglb.2 fun a ha ↦ by
            rcases ha with rfl | rfl
            · exact WithTop.coe_le_coe.mpr (by simp)
            · exact le_rfl
          exact Or.inl (le_antisymm (hglb.1 (Set.mem_insert_of_mem _ rfl)) hzw)
        | t0 =>
          have hzw : (BowtieFour.t0 : WithTop BowtieFour) ≤ w := hglb.2 fun a ha ↦ by
            rcases ha with rfl | rfl <;> exact le_rfl
          exact Or.inl (le_antisymm (hglb.1 (Set.mem_insert_of_mem _ rfl)) hzw)
        | t1 =>
          exfalso
          have hwt0 : w ≤ (BowtieFour.t0 : WithTop BowtieFour) := hglb.1 (Set.mem_insert _ _)
          cases w with
          | top => exact WithTop.coe_lt_top _ |>.not_ge hwt0
          | coe w₀ =>
            refine BowtieFour.not_exists_isGLB_pair ⟨w₀, ?_, ?_⟩
            · rintro a (rfl | rfl)
              · exact WithTop.coe_le_coe.mp hwt0
              · exact WithTop.coe_le_coe.mp (hglb.1 (Set.mem_insert_of_mem _ rfl))
            · intro b hb
              refine WithTop.coe_le_coe.mp (hglb.2 fun a ha ↦ ?_)
              rcases ha with rfl | rfl
              · exact WithTop.coe_le_coe.mpr (hb (Set.mem_insert _ _))
              · exact WithTop.coe_le_coe.mpr (hb (Set.mem_insert_of_mem _ rfl))

/-- `Order.bowtieTopRel` fails `Order.IsPosetTransferRel` because `↑BowtieFour.b0` is a maximal
lower bound of `↑BowtieFour.t0` and `↑BowtieFour.t1` in `WithTop BowtieFour`, yet
`¬ bowtieTopRel ↑BowtieFour.b0 ↑BowtieFour.t1`. -/
theorem not_isPosetTransferRel_bowtieTopRel : ¬ IsPosetTransferRel bowtieTopRel := by
  intro h
  rw [isPosetTransferRel_iff] at h
  have hrel : bowtieTopRel (BowtieFour.b0 : WithTop BowtieFour)
      (BowtieFour.t1 : WithTop BowtieFour) := by
    refine h.2.2.2 (x := (BowtieFour.t0 : WithTop BowtieFour)) (y := ⊤)
      (Or.inr ⟨rfl, rfl⟩) le_top
      (WithTop.coe_le_coe.mpr (by simp)) (WithTop.coe_le_coe.mpr (by simp)) ?_
    intro u hut0 hut1 hb0u
    cases u with
    | top => exact (WithTop.coe_lt_top _ |>.not_ge hut0).elim
    | coe u₀ =>
      have h0 := WithTop.coe_le_coe.mp hut0
      have h1 := WithTop.coe_le_coe.mp hut1
      have h2 := WithTop.coe_le_coe.mp hb0u
      cases u₀ <;> simp at h0 h1 h2
      rfl
  rw [bowtieTopRel_iff] at hrel
  rcases hrel with heq | ⟨heq, _⟩ <;> exact nomatch WithTop.coe_inj.mp heq

/-- Concrete witness on `WithTop BowtieFour` separating `Order.IsTransferRel` from the strictly
stronger maximal-lower-bound axiom `Order.IsPosetTransferRel`. -/
theorem exists_isTransferRel_not_isPosetTransferRel_withTop_bowtieFour :
    ∃ R : WithTop BowtieFour → WithTop BowtieFour → Prop,
      IsTransferRel R ∧ ¬ IsPosetTransferRel R :=
  ⟨bowtieTopRel, isTransferRel_bowtieTopRel, not_isPosetTransferRel_bowtieTopRel⟩

/-- Finite partial-order separation witness showing `Order.IsPosetTransferRel` is strictly
stronger than `Order.IsTransferRel` outside meet-semilattices. -/
theorem exists_isTransferRel_not_isPosetTransferRel :
    ∃ (P : Type) (instPO : PartialOrder P) (_ : Finite P) (R : P → P → Prop),
      @IsTransferRel P instPO R ∧ ¬ @IsPosetTransferRel P instPO R :=
  ⟨WithTop BowtieFour, inferInstance, show Finite (Option BowtieFour) from inferInstance,
    bowtieTopRel, isTransferRel_bowtieTopRel, not_isPosetTransferRel_bowtieTopRel⟩

end PosetTransferRel

namespace TransferOrder

section PosetHelpers

/-- On any partial order `P`, `w` is a maximal lower bound of `x` and `z` if and only if
`Maximal (fun u ↦ u ∈ Set.Iic x ∩ Set.Iic z) w`. -/
theorem isMax_iff_maximal {P : Type*} [PartialOrder P] (x z w : P) :
    (w ≤ x ∧ w ≤ z ∧ ∀ u, u ≤ x → u ≤ z → w ≤ u → u = w) ↔
      Maximal (fun u ↦ u ∈ Set.Iic x ∩ Set.Iic z) w :=
  ⟨fun ⟨hx, hz, hm⟩ ↦ ⟨⟨hx, hz⟩, fun u ⟨hux, huz⟩ hwu ↦ (hm u hux huz hwu).le⟩,
    fun ⟨⟨hx, hz⟩, hm⟩ ↦ ⟨hx, hz, fun _ hux huz hwu ↦ le_antisymm (hm ⟨hux, huz⟩ hwu) hwu⟩⟩

/-- Downward interval restriction: in any transfer order `R` on a partial order `P`, if
`x ≤ y ≤ z` and `R.rel x z`, then `R.rel x y`. -/
theorem rel_of_le_of_rel {P : Type*} [PartialOrder P] (R : TransferOrder P) {x y z : P}
    (hxy : x ≤ y) (hyz : y ≤ z) (hxz : R.rel x z) : R.rel x y := by
  refine R.glb_closed hxz hyz ⟨fun a ha ↦ ?_, fun _ hu ↦ hu (Set.mem_insert x {y})⟩
  rcases ha with rfl | rfl
  · exact le_rfl
  · exact hxy

end PosetHelpers

section FibrantAndSubstructures

/-! ### Fibrant elements, sub-structures, and minimal fibrant element -/

/-- An element `x` of a poset `P` with greatest element `⊤` is *fibrant* for `R : TransferOrder P`
if `R.rel x ⊤`. -/
def IsFibrant {P : Type*} [PartialOrder P] [OrderTop P] (R : TransferOrder P) (x : P) : Prop :=
  R.rel x ⊤

/-- Definitional unfolding of `Order.TransferOrder.IsFibrant`. -/
theorem isFibrant_def {P : Type*} [PartialOrder P] [OrderTop P] (R : TransferOrder P) (x : P) :
    R.IsFibrant x = R.rel x ⊤ := rfl

/-- Equivalence characterization of `Order.TransferOrder.IsFibrant`. -/
@[simp, grind =]
theorem isFibrant_iff {P : Type*} [PartialOrder P] [OrderTop P] (R : TransferOrder P) (x : P) :
    R.IsFibrant x ↔ R.rel x ⊤ := Iff.rfl

/-- The greatest element `⊤` is fibrant in every transfer order. -/
theorem isFibrant_top {P : Type*} [PartialOrder P] [OrderTop P] (R : TransferOrder P) :
    R.IsFibrant ⊤ := R.rel_refl ⊤

/-- On a meet-semilattice with `⊤`, fibrant elements of any transfer order are closed under
binary meets. -/
theorem IsFibrant.inf {L : Type*} [SemilatticeInf L] [OrderTop L] {R : TransferOrder L} {x y : L}
    (hx : R.IsFibrant x) (hy : R.IsFibrant y) : R.IsFibrant (x ⊓ y) :=
  R.rel_trans (R.inf_closed hx le_top) hy

/-- On a bounded poset, if `⊥` is `R`-fibrant then `⊥` is `R`-related to every element. -/
theorem IsFibrant.bot_rel {P : Type*} [PartialOrder P] [BoundedOrder P] {R : TransferOrder P}
    (hbot : R.IsFibrant ⊥) (b : P) : R.rel ⊥ b := by
  refine R.glb_closed hbot le_top ⟨fun a ha ↦ ?_, fun _ hu ↦ hu (Set.mem_insert ⊥ {b})⟩
  rcases ha with rfl | rfl
  · exact le_rfl
  · exact bot_le

/-- On a lattice `L`, the principal filter `Set.Ici x` forms a `Sublattice L`. -/
def iciSublattice {L : Type*} [Lattice L] (x : L) : Sublattice L where
  carrier := Set.Ici x
  supClosed' _ ha _ _ := le_sup_of_le_left ha
  infClosed' _ ha _ hb := le_inf ha hb

/-- Underlying carrier of `Order.TransferOrder.iciSublattice`. -/
@[simp]
theorem coe_iciSublattice {L : Type*} [Lattice L] (x : L) :
    (iciSublattice x : Set L) = Set.Ici x := rfl

/-- Membership characterization of `Order.TransferOrder.iciSublattice`. -/
@[simp, grind =]
theorem mem_iciSublattice_iff {L : Type*} [Lattice L] (x y : L) :
    y ∈ iciSublattice x ↔ x ≤ y := Iff.rfl

/-- On a meet-semilattice `L`, the complement `{y : L | ¬ x ≤ y}` of `Set.Ici x` forms a
sub-meet-semilattice (`SubsemilatticeInf L`). -/
def iciComplSubsemilatticeInf {L : Type*} [SemilatticeInf L] (x : L) : SubsemilatticeInf L where
  carrier := {y : L | ¬ x ≤ y}
  infClosed' _ ha _ _ h := ha (h.trans inf_le_left)

/-- Underlying carrier of `Order.TransferOrder.iciComplSubsemilatticeInf`. -/
@[simp]
theorem coe_iciComplSubsemilatticeInf {L : Type*} [SemilatticeInf L] (x : L) :
    (iciComplSubsemilatticeInf x : Set L) = {y : L | ¬ x ≤ y} := rfl

/-- Membership characterization of `Order.TransferOrder.iciComplSubsemilatticeInf`. -/
@[simp, grind =]
theorem mem_iciComplSubsemilatticeInf_iff {L : Type*} [SemilatticeInf L] (x y : L) :
    y ∈ iciComplSubsemilatticeInf x ↔ ¬ x ≤ y := Iff.rfl

/-- Complement `{ y : L // ¬ x ≤ y }` of the principal upper set `Set.Ici x`. -/
def IciCompl {L : Type*} [LE L] (x : L) : Type _ :=
  { y : L // ¬ x ≤ y }

namespace IciCompl

/-- Construct an element of `IciCompl x` from `val : L` and a proof of `¬ x ≤ val`. -/
def mk {L : Type*} [LE L] {x : L} (val : L) (not_le : ¬ x ≤ val) : IciCompl x :=
  ⟨val, not_le⟩

/-- Underlying ambient element of `y : IciCompl x`. -/
def val {L : Type*} [LE L] {x : L} (y : IciCompl x) : L := Subtype.val y

/-- Defining non-membership property `¬ x ≤ y.val` for `y : IciCompl x`. -/
theorem not_le {L : Type*} [LE L] {x : L} (y : IciCompl x) : ¬ x ≤ y.val := y.property

/-- Underlying element of `IciCompl.mk y hy`. -/
@[simp, grind =]
theorem val_mk {L : Type*} [LE L] {x : L} (y : L) (hy : ¬ x ≤ y) : (mk y hy).val = y := rfl

/-- Extensionality for `IciCompl x`. -/
@[ext]
theorem ext {L : Type*} [LE L] {x : L} {y z : IciCompl x} (h : y.val = z.val) : y = z :=
  Subtype.ext h

/-- Coercion from `IciCompl x` to the ambient type `L`. -/
instance instCoeOut {L : Type*} [LE L] (x : L) : CoeOut (IciCompl x) L := ⟨val⟩

/-- Coercion of `IciCompl.mk y hy` to `L` evaluates to `y`. -/
@[simp, grind =]
theorem coe_mk {L : Type*} [LE L] {x : L} (y : L) (hy : ¬ x ≤ y) :
    ((mk y hy : IciCompl x) : L) = y := rfl

/-- Induced partial order on `IciCompl x`. -/
instance instPartialOrder {L : Type*} [PartialOrder L] (x : L) : PartialOrder (IciCompl x) :=
  PartialOrder.lift val Subtype.coe_injective

/-- Characterization of `≤` in `IciCompl x`. -/
theorem le_def {L : Type*} [PartialOrder L] {x : L} {y z : IciCompl x} :
    y ≤ z ↔ y.val ≤ z.val := Iff.rfl

/-- Characterization of `<` in `IciCompl x`. -/
theorem lt_def {L : Type*} [PartialOrder L] {x : L} {y z : IciCompl x} :
    y < z ↔ y.val < z.val := Iff.rfl

/-- Induced `SemilatticeInf` structure on `IciCompl x` when `L` is a meet-semilattice. -/
instance instSemilatticeInf {L : Type*} [SemilatticeInf L] (x : L) :
    SemilatticeInf (IciCompl x) where
  __ := instPartialOrder x
  inf y z := mk (y.val ⊓ z.val) fun h ↦ y.not_le (h.trans inf_le_left)
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ hwy hwz := le_inf hwy hwz

/-- Binary meet in `IciCompl x` agrees with binary meet in `L`. -/
@[simp, grind =]
theorem val_inf {L : Type*} [SemilatticeInf L] {x : L} (y z : IciCompl x) :
    (y ⊓ z).val = y.val ⊓ z.val := rfl

/-- Finiteness of `IciCompl x` when `L` is finite. -/
instance instFinite {L : Type*} [LE L] [Finite L] (x : L) : Finite (IciCompl x) :=
  Subtype.finite

/-- Computable `DecidableEq` on `IciCompl x` when `L` has `DecidableEq`. -/
instance instDecidableEq {L : Type*} [LE L] [DecidableEq L] (x : L) : DecidableEq (IciCompl x) :=
  inferInstanceAs (DecidableEq { y : L // ¬ x ≤ y })

/-- Order isomorphism identifying `IciCompl x` with `iciComplSubsemilatticeInf x`. -/
def orderIsoSubsemilatticeInf {L : Type*} [SemilatticeInf L] (x : L) :
    IciCompl x ≃o iciComplSubsemilatticeInf x where
  toFun y := ⟨y.val, y.not_le⟩
  invFun y := mk y.val y.property
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end IciCompl

section MinFibrant

/-- The unique minimal fibrant element of `R : TransferOrder L` on a finite meet-semilattice with
`⊤`, defined as the meet of all `R`-fibrant elements. -/
noncomputable def minFibrant {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) : L :=
  let _ : Fintype L := Fintype.ofFinite L
  let _ : DecidablePred R.IsFibrant := Classical.decPred _
  (Finset.univ.filter R.IsFibrant).inf'
    ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.isFibrant_top⟩⟩ id

/-- `R.minFibrant` is itself fibrant in `R`. -/
theorem isFibrant_minFibrant {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) : R.IsFibrant R.minFibrant := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset L := Finset.univ.filter R.IsFibrant
  have hne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.isFibrant_top⟩⟩
  change R.IsFibrant (S.inf' hne id)
  refine Finset.inf'_induction hne (f := id) (p := R.IsFibrant)
    (fun _ ha _ hb ↦ IsFibrant.inf ha hb) fun y hy ↦ (Finset.mem_filter.mp hy).2

/-- Every fibrant element of `R` lies above `R.minFibrant`. -/
theorem minFibrant_le {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) {x : L} (hx : R.IsFibrant x) : R.minFibrant ≤ x := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Characterization of `R.minFibrant` as the unique least `R`-fibrant element. -/
theorem eq_minFibrant_iff {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) (x : L) :
    x = R.minFibrant ↔ R.IsFibrant x ∧ ∀ y, R.IsFibrant y → x ≤ y :=
  ⟨fun h ↦ h ▸ ⟨R.isFibrant_minFibrant, fun _ hy ↦ R.minFibrant_le hy⟩,
    fun ⟨hx, hmin⟩ ↦ le_antisymm (hmin R.minFibrant R.isFibrant_minFibrant) (R.minFibrant_le hx)⟩

/-- In the discrete bottom transfer order `⊥`, the minimal fibrant element is `⊤`. -/
@[simp]
theorem minFibrant_bot {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L] :
    (⊥ : TransferOrder L).minFibrant = ⊤ := by
  symm
  rw [eq_minFibrant_iff]
  exact ⟨(⊥ : TransferOrder L).isFibrant_top, fun y hy ↦ ((bot_rel y ⊤).mp hy).ge⟩

/-- In the complete top transfer order `⊤` on a finite bounded meet-semilattice, the minimal
fibrant element is `⊥`. -/
@[simp]
theorem minFibrant_top {L : Type*} [SemilatticeInf L] [BoundedOrder L] [Finite L] :
    (⊤ : TransferOrder L).minFibrant = ⊥ := by
  symm
  rw [eq_minFibrant_iff]
  exact ⟨(top_rel ⊥ ⊤).mpr bot_le, fun _ _ ↦ bot_le⟩

/-- On any finite bounded lattice equipped with an order anti-isomorphism `e : L ≃o Lᵒᵈ`, the
minimal fibrant element of `R.dualMap e` is `OrderDual.ofDual (e R.minFibrant)`. -/
@[simp]
theorem minFibrant_dualMap {L : Type*} [Lattice L] [Finite L] [BoundedOrder L]
    (e : L ≃o Lᵒᵈ) (R : TransferOrder L) :
    (R.dualMap e).minFibrant = OrderDual.ofDual (e R.minFibrant) := by
  symm
  rw [eq_minFibrant_iff]
  have htop_symm : e.symm (OrderDual.toDual (⊤ : L)) = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← e.symm.apply_symm_apply ⊥, e.symm.map_rel_iff]
    exact le_top
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [isFibrant_iff, dualMap_rel_iff, htop_symm, OrderDual.toDual_ofDual,
      e.symm_apply_apply, downwardExtRel_iff]
    exact ⟨le_top, fun ⟨z, _, hz_lt, hrz⟩ ↦
      not_le_of_gt hz_lt (R.minFibrant_le (R.rel_trans hrz R.isFibrant_minFibrant))⟩
  · rw [isFibrant_iff, dualMap_rel_iff, htop_symm, downwardExtRel_iff] at hy
    have hle_min : e.symm (OrderDual.toDual y) ≤ R.minFibrant :=
      inf_eq_right.mp (eq_of_le_of_not_lt inf_le_right fun hlt ↦
        hy.2 ⟨R.minFibrant ⊓ e.symm (OrderDual.toDual y), bot_le, hlt,
          R.inf_closed R.isFibrant_minFibrant le_top⟩)
    have hdual : OrderDual.toDual y ≤ e R.minFibrant := by
      simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr hle_min
    exact OrderDual.toDual_le_toDual.mp (by simpa only [OrderDual.toDual_ofDual] using hdual)

/-- Involutive form of `Order.TransferOrder.minFibrant_dualMap`: when `e : L ≃o Lᵒᵈ` satisfies
`e.symm (OrderDual.toDual x) = OrderDual.ofDual (e x)`, `(R.dualMap e).minFibrant` agrees with
`e.symm (OrderDual.toDual R.minFibrant)`. -/
theorem minFibrant_dualMap_eq_symm_of_involutive {L : Type*} [Lattice L] [Finite L]
    [BoundedOrder L] {e : L ≃o Lᵒᵈ}
    (hinv : ∀ x, e.symm (OrderDual.toDual x) = OrderDual.ofDual (e x))
    (R : TransferOrder L) :
    (R.dualMap e).minFibrant = e.symm (OrderDual.toDual R.minFibrant) := by
  rw [minFibrant_dualMap, hinv]

end MinFibrant

end FibrantAndSubstructures

section DecompositionAndRemoveBot

/-! ### Minimal-fibrant decomposition and bottom removal -/

/-- Restriction of a transfer order `R : TransferOrder L` on a meet-semilattice `L` to the
principal upper set `Set.Ici x`. -/
def restrictIci {L : Type*} [SemilatticeInf L] (R : TransferOrder L) (x : L) :
    TransferOrder (Set.Ici x) :=
  mkOfInf (fun a b ↦ R.rel a.val b.val)
    (fun hab ↦ R.le_of_rel hab)
    (fun a ↦ R.rel_refl a.val)
    (fun hab hbc ↦ R.rel_trans hab hbc)
    (fun hab hcb ↦ R.inf_closed hab hcb)

/-- Definitional unfolding of `Order.TransferOrder.restrictIci`. -/
theorem restrictIci_def {L : Type*} [SemilatticeInf L] (R : TransferOrder L) (x : L) :
    (R.restrictIci x).rel = fun a b : Set.Ici x ↦ R.rel a.val b.val := rfl

/-- Pointwise relation characterization of `Order.TransferOrder.restrictIci`. -/
@[simp, grind =]
theorem restrictIci_rel {L : Type*} [SemilatticeInf L] (R : TransferOrder L) (x : L)
    (a b : Set.Ici x) : (R.restrictIci x).rel a b ↔ R.rel a.val b.val := Iff.rfl

/-- Restriction of a transfer order `R : TransferOrder L` on a partial order `L` to the downward
closed complement `IciCompl x`. -/
def restrictIciCompl {L : Type*} [PartialOrder L] (R : TransferOrder L) (x : L) :
    TransferOrder (IciCompl x) where
  rel a b := R.rel a.val b.val
  le_of_rel' hab := R.le_of_rel hab
  refl' a := R.rel_refl a.val
  trans' hab hbc := R.rel_trans hab hbc
  glb_closed' {a _ c d} hab hcb hglb := by
    refine R.glb_closed hab hcb ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases hu with rfl | rfl
      · exact hglb.1 (Set.mem_insert a {c})
      · exact hglb.1 (Set.mem_insert_of_mem a rfl)
    · have hua : u ≤ a.val := hu (Set.mem_insert a.val {c.val})
      have huc : u ≤ c.val := hu (Set.mem_insert_of_mem a.val rfl)
      have hux : ¬ x ≤ u := fun hxu ↦ a.not_le (hxu.trans hua)
      have hmem : IciCompl.mk u hux ∈ lowerBounds ({a, c} : Set (IciCompl x)) := by
        intro v hv
        rcases hv with rfl | rfl
        · exact hua
        · exact huc
      exact hglb.2 hmem

/-- Definitional unfolding of `Order.TransferOrder.restrictIciCompl`. -/
theorem restrictIciCompl_def {L : Type*} [PartialOrder L] (R : TransferOrder L) (x : L) :
    (R.restrictIciCompl x).rel = fun a b : IciCompl x ↦ R.rel a.val b.val := rfl

/-- Pointwise relation characterization of `Order.TransferOrder.restrictIciCompl`. -/
@[simp, grind =]
theorem restrictIciCompl_rel {L : Type*} [PartialOrder L] (R : TransferOrder L) (x : L)
    (a b : IciCompl x) : (R.restrictIciCompl x).rel a b ↔ R.rel a.val b.val := Iff.rfl

/-- No transfer relation goes from `IciCompl R.minFibrant` into `Set.Ici R.minFibrant`. -/
theorem not_rel_of_not_le_of_le {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) {x y z : L} (hx : x = R.minFibrant) (hy : ¬ x ≤ y) (hz : x ≤ z) :
    ¬ R.rel y z := by
  intro hyz
  have hfib : R.IsFibrant (y ⊓ x) :=
    R.rel_trans (R.inf_closed hyz hz) (hx ▸ R.isFibrant_minFibrant)
  exact hy ((hx.symm ▸ R.minFibrant_le hfib).trans inf_le_left)

/-- No transfer relation goes from `Set.Ici x` into `IciCompl x`. -/
theorem not_rel_of_le_of_not_le {L : Type*} [PartialOrder L] (R : TransferOrder L) {x y z : L}
    (hy : x ≤ y) (hz : ¬ x ≤ z) : ¬ R.rel y z :=
  fun hyz ↦ hz (hy.trans (R.le_of_rel hyz))

/-- At `x = R.minFibrant`, `R` decomposes with zero cross-relations into `R.restrictIciCompl x`
and `R.restrictIci x`. -/
theorem rel_iff_restrict_of_eq_minFibrant {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) {x : L} (hx : x = R.minFibrant) (y z : L) :
    R.rel y z ↔
      (∃ hy : ¬ x ≤ y, ∃ hz : ¬ x ≤ z,
        (R.restrictIciCompl x).rel (IciCompl.mk y hy) (IciCompl.mk z hz)) ∨
      (∃ hy : x ≤ y, ∃ hz : x ≤ z, (R.restrictIci x).rel ⟨y, hy⟩ ⟨z, hz⟩) := by
  refine ⟨fun hyz ↦ ?_, fun h ↦ h.elim (fun ⟨_, _, h⟩ ↦ h) (fun ⟨_, _, h⟩ ↦ h)⟩
  by_cases hy : x ≤ y
  · exact Or.inr ⟨hy, hy.trans (R.le_of_rel hyz), hyz⟩
  · exact Or.inl ⟨hy, fun hxz ↦ R.not_rel_of_not_le_of_le hx hy hxz hyz, hyz⟩

/-- A pair `(R₁, R₂)` on `(IciCompl x, Set.Ici x)` is *restriction-closed* over `x` if pulling
back any `R₂`-relation `a R₂ b` along `c ≤ b` with `c : IciCompl x` produces an `R₁`-relation
`(a ⊓ c) R₁ c`. -/
def IsRestrictionClosedPair {L : Type*} [SemilatticeInf L] (x : L)
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x)) : Prop :=
  ∀ (a b : Set.Ici x) (c : IciCompl x), R₂.rel a b → c.val ≤ b.val →
    R₁.rel (IciCompl.mk (a.val ⊓ c.val) fun h ↦ c.not_le (h.trans inf_le_right)) c

/-- Definitional unfolding of `Order.TransferOrder.IsRestrictionClosedPair`. -/
theorem isRestrictionClosedPair_def {L : Type*} [SemilatticeInf L] (x : L)
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x)) :
    IsRestrictionClosedPair x R₁ R₂ =
      ∀ (a b : Set.Ici x) (c : IciCompl x), R₂.rel a b → c.val ≤ b.val →
        R₁.rel (IciCompl.mk (a.val ⊓ c.val) fun h ↦ c.not_le (h.trans inf_le_right)) c := rfl

/-- Equivalence characterization of `Order.TransferOrder.IsRestrictionClosedPair`. -/
theorem isRestrictionClosedPair_iff {L : Type*} [SemilatticeInf L] (x : L)
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x)) :
    IsRestrictionClosedPair x R₁ R₂ ↔
      ∀ (a b : Set.Ici x) (c : IciCompl x), R₂.rel a b → c.val ≤ b.val →
        R₁.rel (IciCompl.mk (a.val ⊓ c.val) fun h ↦ c.not_le (h.trans inf_le_right)) c := Iff.rfl

/-- Disjoint union of a restriction-closed pair `(R₁, R₂)` on `(IciCompl x, Set.Ici x)`. -/
def disjUnion {L : Type*} [SemilatticeInf L] {x : L}
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x))
    (hrc : IsRestrictionClosedPair x R₁ R₂) : TransferOrder L :=
  mkOfInf
    (fun a b ↦
      (∃ ha : ¬ x ≤ a, ∃ hb : ¬ x ≤ b, R₁.rel (IciCompl.mk a ha) (IciCompl.mk b hb)) ∨
      (∃ ha : x ≤ a, ∃ hb : x ≤ b, R₂.rel ⟨a, ha⟩ ⟨b, hb⟩))
    (by rintro a b (⟨_, _, h⟩ | ⟨_, _, h⟩); exacts [R₁.le_of_rel h, R₂.le_of_rel h])
    (fun a ↦ by
      classical
      by_cases ha : x ≤ a
      · exact Or.inr ⟨ha, ha, R₂.rel_refl ⟨a, ha⟩⟩
      · exact Or.inl ⟨ha, ha, R₁.rel_refl (IciCompl.mk a ha)⟩)
    (by
      rintro a b c (⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩) (⟨hb', hc, hbc⟩ | ⟨hb', hc, hbc⟩)
      · exact Or.inl ⟨ha, hc, R₁.rel_trans hab hbc⟩
      · exact (hb hb').elim
      · exact (hb' hb).elim
      · exact Or.inr ⟨ha, hc, R₂.rel_trans hab hbc⟩)
    (by
      rintro a b c (⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩) hcb
      · have hc : ¬ x ≤ c := fun hxc ↦ hb (hxc.trans hcb)
        have hac : ¬ x ≤ a ⊓ c := fun hxac ↦ ha (hxac.trans inf_le_left)
        exact Or.inl ⟨hac, hc,
          R₁.inf_closed (x := IciCompl.mk a ha) (y := IciCompl.mk b hb)
            (z := IciCompl.mk c hc) hab hcb⟩
      · classical
        by_cases hc : x ≤ c
        · exact Or.inr ⟨le_inf ha hc, hc, R₂.inf_closed (z := ⟨c, hc⟩) hab hcb⟩
        · have hac : ¬ x ≤ a ⊓ c := fun hxac ↦ hc (hxac.trans inf_le_right)
          exact Or.inl ⟨hac, hc, hrc ⟨a, ha⟩ ⟨b, hb⟩ (IciCompl.mk c hc) hab hcb⟩)

/-- Definitional unfolding of `Order.TransferOrder.disjUnion`. -/
theorem disjUnion_def {L : Type*} [SemilatticeInf L] {x : L}
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x))
    (hrc : IsRestrictionClosedPair x R₁ R₂) :
    (disjUnion R₁ R₂ hrc).rel = fun a b ↦
      (∃ ha : ¬ x ≤ a, ∃ hb : ¬ x ≤ b, R₁.rel (IciCompl.mk a ha) (IciCompl.mk b hb)) ∨
      (∃ ha : x ≤ a, ∃ hb : x ≤ b, R₂.rel ⟨a, ha⟩ ⟨b, hb⟩) := rfl

/-- Pointwise relation characterization of `Order.TransferOrder.disjUnion`. -/
@[simp, grind =]
theorem disjUnion_rel {L : Type*} [SemilatticeInf L] {x : L}
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x))
    (hrc : IsRestrictionClosedPair x R₁ R₂) (a b : L) :
    (disjUnion R₁ R₂ hrc).rel a b ↔
      (∃ ha : ¬ x ≤ a, ∃ hb : ¬ x ≤ b, R₁.rel (IciCompl.mk a ha) (IciCompl.mk b hb)) ∨
      (∃ ha : x ≤ a, ∃ hb : x ≤ b, R₂.rel ⟨a, ha⟩ ⟨b, hb⟩) := Iff.rfl

/-- When `⟨x, le_rfl⟩` is fibrant in `R₂`, `x` is the minimal fibrant element of
`disjUnion R₁ R₂ hrc`. -/
theorem minFibrant_disjUnion {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L] {x : L}
    (R₁ : TransferOrder (IciCompl x)) (R₂ : TransferOrder (Set.Ici x))
    (hfib : R₂.IsFibrant ⟨x, le_rfl⟩) (hrc : IsRestrictionClosedPair x R₁ R₂) :
    (disjUnion R₁ R₂ hrc).minFibrant = x := by
  symm
  rw [eq_minFibrant_iff]
  refine ⟨Or.inr ⟨le_rfl, le_top, hfib⟩, fun y hy ↦ ?_⟩
  rcases hy with ⟨_, htop, _⟩ | ⟨hyx, _, _⟩
  · exact (htop le_top).elim
  · exact hyx

/-- Bijection decomposing transfer orders on a finite meet-semilattice with `⊤` into triples
`(x, R₁, R₂)` where `x = R.minFibrant`, `⟨x, le_rfl⟩` is fibrant in `R₂`, and `(R₁, R₂)` is
restriction-closed over `x`. -/
noncomputable def decompEquiv (L : Type*) [SemilatticeInf L] [OrderTop L] [Finite L] :
    TransferOrder L ≃
      Σ x : L, { p : TransferOrder (IciCompl x) × TransferOrder (Set.Ici x) //
        p.2.IsFibrant ⟨x, le_rfl⟩ ∧ IsRestrictionClosedPair x p.1 p.2 } where
  toFun R :=
    ⟨R.minFibrant,
      ⟨(R.restrictIciCompl R.minFibrant, R.restrictIci R.minFibrant),
        R.isFibrant_minFibrant, fun _ _ _ hab hcb ↦ R.inf_closed hab hcb⟩⟩
  invFun s := disjUnion s.2.val.1 s.2.val.2 s.2.property.2
  left_inv R := ext_rel_iff.mpr fun y z ↦ (R.rel_iff_restrict_of_eq_minFibrant rfl y z).symm
  right_inv := by
    rintro ⟨x, ⟨⟨R₁, R₂⟩, hfib, hrc⟩⟩
    have hmin : (disjUnion R₁ R₂ hrc).minFibrant = x :=
      minFibrant_disjUnion R₁ R₂ hfib hrc
    have hpair : ∀ {y : L} (hy : y = x)
        (h1 : ((disjUnion R₁ R₂ hrc).restrictIci y).IsFibrant ⟨y, le_rfl⟩)
        (h2 : IsRestrictionClosedPair y ((disjUnion R₁ R₂ hrc).restrictIciCompl y)
          ((disjUnion R₁ R₂ hrc).restrictIci y)),
        (⟨y, ⟨((disjUnion R₁ R₂ hrc).restrictIciCompl y, (disjUnion R₁ R₂ hrc).restrictIci y),
            h1, h2⟩⟩ :
          Σ z : L, { p : TransferOrder (IciCompl z) × TransferOrder (Set.Ici z) //
            p.2.IsFibrant ⟨z, le_rfl⟩ ∧ IsRestrictionClosedPair z p.1 p.2 }) =
          ⟨x, ⟨(R₁, R₂), hfib, hrc⟩⟩ := by
      rintro y rfl _ _
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext (ext_rel_iff.mpr fun a b ↦ ?_)
        (ext_rel_iff.mpr fun a b ↦ ?_))))
      · rw [restrictIciCompl_rel, disjUnion_rel]
        exact ⟨fun h ↦ h.elim (fun ⟨_, _, h⟩ ↦ h) (fun ⟨ha, _, _⟩ ↦ (a.not_le ha).elim),
          fun h ↦ Or.inl ⟨a.not_le, b.not_le, h⟩⟩
      · rw [restrictIci_rel, disjUnion_rel]
        exact ⟨fun h ↦ h.elim (fun ⟨ha, _, _⟩ ↦ (ha a.property).elim) (fun ⟨_, _, h⟩ ↦ h),
          fun h ↦ Or.inr ⟨a.property, b.property, h⟩⟩
    exact hpair hmin (disjUnion R₁ R₂ hrc).isFibrant_minFibrant
      (fun _ _ _ hab hcb ↦ (disjUnion R₁ R₂ hrc).inf_closed hab hcb)

/-- First projection of `Order.TransferOrder.decompEquiv`. -/
@[simp]
theorem decompEquiv_apply_fst {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (R : TransferOrder L) : (decompEquiv L R).1 = R.minFibrant := rfl

/-- Inverse evaluation of `Order.TransferOrder.decompEquiv`. -/
@[simp]
theorem decompEquiv_symm_apply {L : Type*} [SemilatticeInf L] [OrderTop L] [Finite L]
    (s : Σ x : L, { p : TransferOrder (IciCompl x) × TransferOrder (Set.Ici x) //
      p.2.IsFibrant ⟨x, le_rfl⟩ ∧ IsRestrictionClosedPair x p.1 p.2 }) :
    (decompEquiv L).symm s = disjUnion s.2.val.1 s.2.val.2 s.2.property.2 := rfl

/-- Undirected connectedness characterization of `⊥` being fibrant on a finite bounded
meet-semilattice: `R.IsFibrant ⊥` holds if and only if the symmetric-transitive-reflexive closure
of `R.rel` relates every pair of elements of `L`. -/
theorem isFibrant_bot_iff_connected {L : Type*} [SemilatticeInf L] [BoundedOrder L] [Finite L]
    (R : TransferOrder L) :
    R.IsFibrant ⊥ ↔ ∀ a b : L, Relation.EqvGen (fun u v ↦ R.rel u v ∨ R.rel v u) a b := by
  refine ⟨fun hbot a b ↦ ?_, fun hconn ↦ ?_⟩
  · exact Relation.EqvGen.trans a ⊥ b
      (Relation.EqvGen.symm ⊥ a (Relation.EqvGen.rel ⊥ a (Or.inl (hbot.bot_rel a))))
      (Relation.EqvGen.rel ⊥ b (Or.inl (hbot.bot_rel b)))
  · have hcomp : ∀ a b : L,
        Relation.EqvGen (fun u v ↦ R.rel u v ∨ R.rel v u) a b →
          (R.minFibrant ≤ a ↔ R.minFibrant ≤ b) := by
      intro a b hab
      induction hab with
      | rel u v huv =>
        rcases huv with huv | hvu
        · refine ⟨fun hu ↦ hu.trans (R.le_of_rel huv), fun hv ↦ ?_⟩
          by_contra hu
          exact R.not_rel_of_not_le_of_le rfl hu hv huv
        · refine ⟨fun hu ↦ ?_, fun hv ↦ hv.trans (R.le_of_rel hvu)⟩
          by_contra hv
          exact R.not_rel_of_not_le_of_le rfl hv hu hvu
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hle : R.minFibrant ≤ ⊥ := (hcomp ⊥ ⊤ (hconn ⊥ ⊤)).mpr le_top
    simpa only [le_bot_iff.mp hle] using R.isFibrant_minFibrant

/-- Restriction of a transfer order `R : TransferOrder L` on a poset with bottom `⊥` to the strict
upper interval `Set.Ioi (⊥ : L)`. -/
def restrictIoi {L : Type*} [PartialOrder L] [OrderBot L] (R : TransferOrder L) :
    TransferOrder (Set.Ioi (⊥ : L)) where
  rel a b := R.rel a.val b.val
  le_of_rel' hab := R.le_of_rel hab
  refl' a := R.rel_refl a.val
  trans' hab hbc := R.rel_trans hab hbc
  glb_closed' {a _ c d} hab hcb hglb := by
    refine R.glb_closed hab hcb ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases hu with rfl | rfl
      · exact hglb.1 (Set.mem_insert a {c})
      · exact hglb.1 (Set.mem_insert_of_mem a rfl)
    · rcases eq_bot_or_bot_lt u with rfl | hu_pos
      · exact bot_le
      · have hmem :
            (⟨u, hu_pos⟩ : Set.Ioi (⊥ : L)) ∈ lowerBounds ({a, c} : Set (Set.Ioi (⊥ : L))) := by
          intro v hv
          rcases hv with rfl | rfl
          · exact hu (Set.mem_insert v.val {c.val})
          · exact hu (Set.mem_insert_of_mem a.val rfl)
        exact hglb.2 hmem

/-- Definitional unfolding of `Order.TransferOrder.restrictIoi`. -/
theorem restrictIoi_def {L : Type*} [PartialOrder L] [OrderBot L] (R : TransferOrder L) :
    R.restrictIoi.rel = fun a b : Set.Ioi (⊥ : L) ↦ R.rel a.val b.val := rfl

/-- Pointwise relation characterization of `Order.TransferOrder.restrictIoi`. -/
@[simp, grind =]
theorem restrictIoi_rel {L : Type*} [PartialOrder L] [OrderBot L] (R : TransferOrder L)
    (a b : Set.Ioi (⊥ : L)) : R.restrictIoi.rel a b ↔ R.rel a.val b.val := Iff.rfl

/-- Extension of a transfer order `R'` on `Set.Ioi (⊥ : L)` to a transfer order on a bounded poset
`L` by adjoining `⊥` as a universally related initial element. -/
def addBot {L : Type*} [PartialOrder L] [BoundedOrder L] (R' : TransferOrder (Set.Ioi (⊥ : L))) :
    TransferOrder L where
  rel a b := a = ⊥ ∨ ∃ ha : (⊥ : L) < a, ∃ hb : (⊥ : L) < b, R'.rel ⟨a, ha⟩ ⟨b, hb⟩
  le_of_rel' hab := hab.elim (fun h ↦ h ▸ bot_le) (fun ⟨_, _, hab'⟩ ↦ R'.le_of_rel hab')
  refl' a := by
    rcases eq_bot_or_bot_lt a with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr ⟨ha, ha, R'.rel_refl ⟨a, ha⟩⟩
  trans' {a b c} hab hbc := by
    rcases hab with rfl | ⟨ha, hb, hab'⟩
    · exact Or.inl rfl
    · rcases hbc with rfl | ⟨_, hc, hbc'⟩
      · exact (lt_irrefl _ hb).elim
      · exact Or.inr ⟨ha, hc, R'.rel_trans hab' hbc'⟩
  glb_closed' {a b c d} hab hcb hglb := by
    rcases eq_bot_or_bot_lt d with rfl | hd
    · exact Or.inl rfl
    · have hda : d ≤ a := hglb.1 (Set.mem_insert a {c})
      have hdc : d ≤ c := hglb.1 (Set.mem_insert_of_mem a rfl)
      have ha : (⊥ : L) < a := hd.trans_le hda
      have hc : (⊥ : L) < c := hd.trans_le hdc
      rcases hab with rfl | ⟨_, _, hab'⟩
      · exact (lt_irrefl _ ha).elim
      · have hglb' : IsGLB ({(⟨a, ha⟩ : Set.Ioi (⊥ : L)), ⟨c, hc⟩} : Set (Set.Ioi (⊥ : L)))
            ⟨d, hd⟩ := by
          refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
          · rcases hu with rfl | rfl
            · exact hda
            · exact hdc
          · refine hglb.2 fun v hv ↦ ?_
            rcases hv with rfl | rfl
            · exact hu (Set.mem_insert (⟨v, ha⟩ : Set.Ioi (⊥ : L)) {⟨c, hc⟩})
            · exact hu (Set.mem_insert_of_mem (⟨a, ha⟩ : Set.Ioi (⊥ : L)) rfl)
        exact Or.inr ⟨hd, hc, R'.glb_closed hab' hcb hglb'⟩

/-- Definitional unfolding of `Order.TransferOrder.addBot`. -/
theorem addBot_def {L : Type*} [PartialOrder L] [BoundedOrder L]
    (R' : TransferOrder (Set.Ioi (⊥ : L))) :
    (addBot R').rel = fun a b ↦
      a = ⊥ ∨ ∃ ha : (⊥ : L) < a, ∃ hb : (⊥ : L) < b, R'.rel ⟨a, ha⟩ ⟨b, hb⟩ := rfl

/-- Pointwise relation characterization of `Order.TransferOrder.addBot`. -/
@[simp, grind =]
theorem addBot_rel {L : Type*} [PartialOrder L] [BoundedOrder L]
    (R' : TransferOrder (Set.Ioi (⊥ : L))) (a b : L) :
    (addBot R').rel a b ↔
      a = ⊥ ∨ ∃ ha : (⊥ : L) < a, ∃ hb : (⊥ : L) < b, R'.rel ⟨a, ha⟩ ⟨b, hb⟩ := Iff.rfl

/-- `⊥` is fibrant in `Order.TransferOrder.addBot R'`. -/
theorem isFibrant_bot_addBot {L : Type*} [PartialOrder L] [BoundedOrder L]
    (R' : TransferOrder (Set.Ioi (⊥ : L))) : (addBot R').IsFibrant ⊥ := Or.inl rfl

/-- Order isomorphism identifying transfer orders on a bounded poset `L` in which `⊥` is fibrant
with transfer orders on `Set.Ioi (⊥ : L)`. -/
def removeBotOrderIso {L : Type*} [PartialOrder L] [BoundedOrder L] :
    { R : TransferOrder L // R.IsFibrant ⊥ } ≃o TransferOrder (Set.Ioi (⊥ : L)) where
  toFun R := R.val.restrictIoi
  invFun R' := ⟨addBot R', isFibrant_bot_addBot R'⟩
  left_inv R := Subtype.ext <| ext_rel_iff.mpr fun a b ↦ by
    rw [addBot_rel]
    rcases eq_bot_or_bot_lt a with rfl | ha
    · exact ⟨fun _ ↦ R.property.bot_rel b, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun h ↦ h.elim (fun hbot ↦ (ha.ne' hbot).elim) (fun ⟨_, _, h⟩ ↦ h),
        fun h ↦ Or.inr ⟨ha, ha.trans_le (R.val.le_of_rel h), h⟩⟩
  right_inv R' := ext_rel_iff.mpr fun a b ↦ by
    rw [restrictIoi_rel, addBot_rel]
    exact ⟨fun h ↦ h.elim (fun ha ↦ (a.property.ne' ha).elim) fun ⟨_, _, h⟩ ↦ h,
      fun h ↦ Or.inr ⟨a.property, b.property, h⟩⟩
  map_rel_iff' {R S} := by
    refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h hab⟩
    rcases eq_bot_or_bot_lt a with rfl | ha
    · exact S.property.bot_rel b
    · have hb : (⊥ : L) < b := ha.trans_le (R.val.le_of_rel hab)
      exact @h ⟨a, ha⟩ ⟨b, hb⟩ hab

/-- Equivalence identifying transfer orders on `L` in which `⊥` is fibrant with transfer orders on
`Set.Ioi (⊥ : L)`. -/
def removeBotEquiv {L : Type*} [PartialOrder L] [BoundedOrder L] :
    { R : TransferOrder L // R.IsFibrant ⊥ } ≃ TransferOrder (Set.Ioi (⊥ : L)) :=
  removeBotOrderIso.toEquiv

/-- Forward evaluation of `Order.TransferOrder.removeBotEquiv`. -/
@[simp, grind =]
theorem removeBotEquiv_apply {L : Type*} [PartialOrder L] [BoundedOrder L]
    (R : { R : TransferOrder L // R.IsFibrant ⊥ }) :
    removeBotEquiv R = R.val.restrictIoi := rfl

/-- Inverse evaluation of `Order.TransferOrder.removeBotEquiv`. -/
@[simp, grind =]
theorem removeBotEquiv_symm_apply {L : Type*} [PartialOrder L] [BoundedOrder L]
    (R' : TransferOrder (Set.Ioi (⊥ : L))) :
    (removeBotEquiv.symm R').val = addBot R' := rfl

end DecompositionAndRemoveBot

section FinTwoProdWitnesses

/-! ### Concrete witnesses on `Fin 2 × Fin 2` -/

/-- Witness of a transfer order on `Fin 2 × Fin 2` whose bottom `(0, 0)` is not fibrant. -/
theorem exists_not_isFibrant_bot_fin_two_prod :
    ∃ R : TransferOrder (Fin 2 × Fin 2), ¬ R.IsFibrant ⊥ :=
  ⟨⊥, fun h ↦ by simp [IsFibrant] at h⟩

/-- Witness of an intermediate transfer order on `Fin 2 × Fin 2` with `minFibrant = (0, 1)`. -/
theorem exists_nontrivial_minFibrant_fin_two_prod :
    ∃ R : TransferOrder (Fin 2 × Fin 2), R ≠ ⊥ ∧ R ≠ ⊤ ∧ R.minFibrant = (0, 1) := by
  let R : TransferOrder (Fin 2 × Fin 2) :=
    mkOfInf (fun x y ↦ x.1 ≤ y.1 ∧ x.2 = y.2)
      (fun h ↦ ⟨h.1, h.2.le⟩)
      (fun _ ↦ ⟨le_rfl, rfl⟩)
      (fun hxy hyz ↦ ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩)
      (fun hxy hzy ↦ ⟨inf_le_right, min_eq_right (hxy.2.symm ▸ hzy.2)⟩)
  refine ⟨R, fun hbot ↦ ?_, fun htop ↦ ?_, ?_⟩
  · have hrel : R.rel (0, 0) (1, 0) := ⟨by decide, rfl⟩
    rw [hbot, bot_rel] at hrel
    simp at hrel
  · have hrel : R.rel (0, 0) (0, 1) := htop.symm ▸ (top_rel (0, 0) (0, 1)).mpr (by decide)
    exact Fin.zero_ne_one hrel.2
  · symm
    rw [eq_minFibrant_iff]
    refine ⟨⟨by decide, rfl⟩, fun y hy ↦ ⟨Fin.zero_le _, ?_⟩⟩
    have hy2 : (1 : Fin 2) = y.2 := hy.2.symm
    exact hy2 ▸ le_rfl

/-- Witness that `Set.Ioi (⊥ : Fin 2 × Fin 2)` lacks binary meets (`(0, 1)` and `(1, 0)` have no
common lower bound inside `Set.Ioi ⊥`), illustrating `removeBotOrderIso` and
`isPosetTransferRel_ioi_iff_isTransferRel` outside meet-semilattices. -/
theorem exists_no_inf_in_Ioi_bot_fin_two_prod :
    ∃ a b : Set.Ioi (⊥ : Fin 2 × Fin 2), ¬ ∃ c, c ≤ a ∧ c ≤ b := by
  have h01 : (⊥ : Fin 2 × Fin 2) < (0, 1) := lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩
  have h10 : (⊥ : Fin 2 × Fin 2) < (1, 0) := lt_iff_le_not_ge.mpr ⟨by decide, by decide⟩
  refine ⟨⟨(0, 1), h01⟩, ⟨(1, 0), h10⟩, fun ⟨c, hca, hcb⟩ ↦ ?_⟩
  exact c.property.ne' (show c.val = ⊥ from Prod.ext (le_bot_iff.mp hca.1) (le_bot_iff.mp hcb.2))

end FinTwoProdWitnesses

end TransferOrder

end Order
