/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Finite.Powerset
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Irreducible
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Principal

/-!
# Finite Order Ideals (Finite Lower Sets) of a Poset

This module develops the bundled carrier `Order.FiniteLowerSet P` of finite order ideals
(finite lower sets $J_f(P)$) of a partially ordered set $P$:

1. **Carrier, `SetLike` interface, and distributive lattice structure**:
   `Order.FiniteLowerSet P` packages a `LowerSet P` together with finiteness of its underlying
   carrier set, equipped with `SetLike`, inclusion partial order, binary joins and meets via union
   and intersection (`DistribLattice`), least element `⊥` (`OrderBot`), finite joins (`Finset.sup`),
   local finiteness (`LocallyFiniteOrder`), well-founded strict inclusion (`WellFoundedLT`),
   and canonical order isomorphisms onto `{I : LowerSet P // (I : Set P).Finite}` and onto
   `LowerSet P` when `P` is finite.
2. **Functorial transport and principal finite order ideals**:
   Order isomorphisms $e : P \simeq_{\mathrm{o}} Q$ induce order isomorphisms
   `Order.FiniteLowerSet.map e : Order.FiniteLowerSet P ≃o Order.FiniteLowerSet Q`. Under
   `[LocallyFiniteOrderBot P]`, principal lower sets `Order.FiniteLowerSet.Iic p` form finite
   order ideals embedding order-isomorphically into `Order.FiniteLowerSet P`.
3. **Join-irreducible characterization and poset recovery**:
   In any poset $P$ with `[LocallyFiniteOrderBot P]`, the join-irreducible elements (`SupIrred`)
   of `Order.FiniteLowerSet P` are precisely the principal finite lower sets `Iic p`
   (`Order.FiniteLowerSet.supIrred_iff_exists_Iic`), yielding the canonical poset recovery
   isomorphism `Order.FiniteLowerSet.supIrredFiniteLowerSetOrderIso : P ≃o {I // SupIrred I}`.
4. **Nontriviality, infinitude, and the `ℕ` example**:
   Under `[LocallyFiniteOrderBot P]`, `Order.FiniteLowerSet P` is nontrivial whenever `P` is
   nonempty (`Order.FiniteLowerSet.instNontrivial`) and infinite whenever `P` is an infinite poset
   (`Order.FiniteLowerSet.instInfinite`). On `ℕ`,
   `Order.FiniteLowerSet.exists_nontrivial_finiteLowerSet_nat` records that `[Iic 0, Iic 1]` has
   cardinality `2` and `SupIrred (Iic 1)`.

## Main definitions

- `Order.FiniteLowerSet`, `Order.FiniteLowerSet.ofSet`, `Order.FiniteLowerSet.orderIsoSubtype`,
  `Order.FiniteLowerSet.orderIsoLowerSetOfFinite`, `Order.FiniteLowerSet.map`,
  `Order.FiniteLowerSet.IicOfFinite`, `Order.FiniteLowerSet.Iic`,
  `Order.FiniteLowerSet.eraseMaximal`, `Order.FiniteLowerSet.supIrredOrderEmbedding`,
  `Order.FiniteLowerSet.supIrredFiniteLowerSetOrderIso`

## Main results

- `Order.FiniteLowerSet.instSetLike`, `Order.FiniteLowerSet.instPartialOrder`,
  `Order.FiniteLowerSet.instDistribLattice`, `Order.FiniteLowerSet.instOrderBot`,
  `Order.FiniteLowerSet.instLocallyFiniteOrder`, `Order.FiniteLowerSet.instWellFoundedLT`,
  `Order.FiniteLowerSet.instNontrivial`, `Order.FiniteLowerSet.instInfinite`
- `Order.FiniteLowerSet.supIrred_Iic`, `Order.FiniteLowerSet.supIrred_iff_exists_Iic`,
  `Order.FiniteLowerSet.supIrredOrderEmbedding_surjective`,
  `Order.FiniteLowerSet.exists_nontrivial_finiteLowerSet_nat`

## References

- Garrett Birkhoff, *Rings of sets*, Duke Mathematical Journal 3 (1937), 443–454,
  `doi:10.1215/s0012-7094-37-00334-x`
- Sergey Fomin, *Duality of Graded Graphs*, Journal of Algebraic Combinatorics 3 (1994), 357–404,
  `doi:10.1023/a:1022412010826`
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN `0-521-78451-4`, `doi:10.1017/cbo9780511809088`
- George Grätzer, *Lattice Theory: Foundation*, Springer, 2011, ISBN `978-3-0348-0018-1`,
  `doi:10.1007/978-3-0348-0018-1`
- Richard P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, ISBN `978-1-107-60262-5`
* Dale R. Worley, *An extension of Birkhoff's representation theorem to infinite distributive
  lattices*, arXiv:2303.04267 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-- A **finite order ideal** (finite lower set) of a type $P$ equipped with a relation `≤`,
consisting of a `LowerSet P` whose underlying carrier set is finite (`Set.Finite`). -/
@[ext]
structure FiniteLowerSet (P : Type*) [LE P] where
  /-- Underlying lower set in `LowerSet P`. -/
  toLowerSet : LowerSet P
  /-- Finiteness of the underlying set of elements. -/
  finite' : (toLowerSet : Set P).Finite

namespace FiniteLowerSet

section LE

variable {P : Type*} [LE P]

/-- `SetLike` membership of elements of $P$ in a `FiniteLowerSet P`. -/
instance instSetLike : SetLike (FiniteLowerSet P) P where
  coe I := (I.toLowerSet : Set P)
  coe_injective _ _ h := FiniteLowerSet.ext (SetLike.coe_injective h)

/-- Injectivity of `FiniteLowerSet.toLowerSet`. -/
theorem toLowerSet_injective : Function.Injective (toLowerSet (P := P)) :=
  fun _ _ h ↦ FiniteLowerSet.ext h

@[simp] theorem coe_toLowerSet (I : FiniteLowerSet P) :
    (I.toLowerSet : Set P) = (I : Set P) := rfl

@[simp, grind =] theorem mem_toLowerSet {I : FiniteLowerSet P} {x : P} :
    x ∈ I.toLowerSet ↔ x ∈ I := Iff.rfl

/-- Every `FiniteLowerSet P` has a finite carrier set. -/
theorem finite_coe (I : FiniteLowerSet P) : (I : Set P).Finite := I.finite'

/-- Every `FiniteLowerSet P` is downward-closed (`IsLowerSet`). -/
theorem lower (I : FiniteLowerSet P) : IsLowerSet (I : Set P) := I.toLowerSet.lower

/-- Construct a `FiniteLowerSet P` directly from a subset $s \subseteq P$, a proof that $s$ is a
lower set, and a proof that $s$ is finite. -/
def ofSet (s : Set P) (hl : IsLowerSet s) (hf : s.Finite) : FiniteLowerSet P :=
  ⟨⟨s, hl⟩, hf⟩

/-- Definitional unfolding of `FiniteLowerSet.ofSet`. -/
theorem ofSet_def (s : Set P) (hl : IsLowerSet s) (hf : s.Finite) :
    ofSet s hl hf = ⟨⟨s, hl⟩, hf⟩ := by rfl

@[simp, norm_cast] theorem coe_ofSet (s : Set P) (hl : IsLowerSet s) (hf : s.Finite) :
    (ofSet s hl hf : Set P) = s := by rfl

@[simp, grind =] theorem mem_ofSet {s : Set P} {hl : IsLowerSet s} {hf : s.Finite} {x : P} :
    x ∈ ofSet s hl hf ↔ x ∈ s := by rfl

@[simp] theorem toLowerSet_ofSet (s : Set P) (hl : IsLowerSet s) (hf : s.Finite) :
    (ofSet s hl hf).toLowerSet = ⟨s, hl⟩ := by rfl

/-- Inclusion partial order on `FiniteLowerSet P`. -/
instance instPartialOrder : PartialOrder (FiniteLowerSet P) :=
  PartialOrder.ofSetLike (FiniteLowerSet P)

@[simp] theorem toLowerSet_le_toLowerSet {I J : FiniteLowerSet P} :
    I.toLowerSet ≤ J.toLowerSet ↔ I ≤ J := Iff.rfl

@[simp] theorem toLowerSet_lt_toLowerSet {I J : FiniteLowerSet P} :
    I.toLowerSet < J.toLowerSet ↔ I < J := Iff.rfl

/-- Binary join (set union) of finite lower sets. -/
instance instMax : Max (FiniteLowerSet P) where
  max I J := ⟨I.toLowerSet ⊔ J.toLowerSet, I.finite'.union J.finite'⟩

/-- Binary meet (set intersection) of finite lower sets. -/
instance instMin : Min (FiniteLowerSet P) where
  min I J := ⟨I.toLowerSet ⊓ J.toLowerSet, I.finite'.subset Set.inter_subset_left⟩

@[simp] theorem toLowerSet_sup (I J : FiniteLowerSet P) :
    (I ⊔ J).toLowerSet = I.toLowerSet ⊔ J.toLowerSet := rfl

@[simp] theorem toLowerSet_inf (I J : FiniteLowerSet P) :
    (I ⊓ J).toLowerSet = I.toLowerSet ⊓ J.toLowerSet := rfl

@[simp, norm_cast] theorem coe_sup (I J : FiniteLowerSet P) :
    ((I ⊔ J : FiniteLowerSet P) : Set P) = (I : Set P) ∪ J := rfl

@[simp, norm_cast] theorem coe_inf (I J : FiniteLowerSet P) :
    ((I ⊓ J : FiniteLowerSet P) : Set P) = (I : Set P) ∩ J := rfl

@[simp, grind =] theorem mem_sup {I J : FiniteLowerSet P} {x : P} :
    x ∈ I ⊔ J ↔ x ∈ I ∨ x ∈ J := Iff.rfl

@[simp, grind =] theorem mem_inf {I J : FiniteLowerSet P} {x : P} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- `FiniteLowerSet P` forms a distributive lattice under inclusion, union, and intersection. -/
instance instDistribLattice : DistribLattice (FiniteLowerSet P) where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ hx := hx.elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  le_sup_inf _ _ _ _ hx :=
    hx.1.elim Or.inl fun h₁ ↦ hx.2.elim Or.inl fun h₂ ↦ Or.inr ⟨h₁, h₂⟩

/-- The empty lower set is the least element $\bot$ of `FiniteLowerSet P`. -/
instance instOrderBot : OrderBot (FiniteLowerSet P) where
  bot := ⟨⊥, Set.finite_empty⟩
  bot_le _ := Set.empty_subset _

instance instInhabited : Inhabited (FiniteLowerSet P) := ⟨⊥⟩

@[simp] theorem toLowerSet_bot : (⊥ : FiniteLowerSet P).toLowerSet = ⊥ := rfl

@[simp, norm_cast] theorem coe_bot : ((⊥ : FiniteLowerSet P) : Set P) = ∅ := rfl

@[simp] theorem notMem_bot {x : P} : x ∉ (⊥ : FiniteLowerSet P) := id

@[simp] theorem coe_eq_empty {I : FiniteLowerSet P} : (I : Set P) = ∅ ↔ I = ⊥ :=
  SetLike.coe_injective.eq_iff' coe_bot

@[simp] theorem coe_nonempty {I : FiniteLowerSet P} : (I : Set P).Nonempty ↔ I ≠ ⊥ :=
  Set.ne_empty_iff_nonempty.symm.trans coe_eq_empty.not

/-- Commutation of `toLowerSet` with finite joins (`Finset.sup`). -/
@[simp] theorem toLowerSet_finsetSup {ι : Type*} (s : Finset ι) (f : ι → FiniteLowerSet P) :
    (s.sup f).toLowerSet = s.sup (fun i ↦ (f i).toLowerSet) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih => simp [ih]

/-- Membership in a finite join of `FiniteLowerSet`s. -/
@[simp] theorem mem_finsetSup {ι : Type*} {s : Finset ι} {f : ι → FiniteLowerSet P}
    {x : P} : x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, mem_sup, ih, Finset.exists_mem_insert]

/-- Every closed interval $[I, J]$ in `FiniteLowerSet P` is finite because every $K \le J$ is
determined by its underlying subset $K \subseteq J$ and $J$ is finite. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (FiniteLowerSet P) :=
  LocallyFiniteOrder.ofFiniteIcc fun _ J ↦
    ((Set.Finite.finite_subsets J.finite').preimage SetLike.coe_injective.injOn).subset
      fun _ hK ↦ hK.2

/-- Strict inclusion on `FiniteLowerSet P` is well-founded via the finite cardinality of the
underlying sets. -/
instance instWellFoundedLT : WellFoundedLT (FiniteLowerSet P) :=
  Subrelation.wf
    (r := InvImage (· < ·) (fun I : FiniteLowerSet P ↦ I.finite'.toFinset.card))
    (fun {I J} hIJ ↦ Finset.card_lt_card <| by
      rw [← Finset.coe_ssubset, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
      exact hIJ)
    (InvImage.wf _ Nat.lt_wfRel.wf)

/-- Canonical order isomorphism between `FiniteLowerSet P` and the Mathlib subtype
`{I : LowerSet P // (I : Set P).Finite}`. -/
def orderIsoSubtype (P : Type*) [LE P] :
    FiniteLowerSet P ≃o {I : LowerSet P // (I : Set P).Finite} where
  toFun I := ⟨I.toLowerSet, I.finite'⟩
  invFun I := ⟨I.val, I.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `FiniteLowerSet.orderIsoSubtype`. -/
theorem orderIsoSubtype_def (P : Type*) [LE P] :
    orderIsoSubtype P =
      ⟨⟨fun I ↦ ⟨I.toLowerSet, I.finite'⟩, fun I ↦ ⟨I.val, I.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Iff.rfl⟩ := by rfl

@[simp, grind =] theorem coe_orderIsoSubtype_apply (I : FiniteLowerSet P) :
    (orderIsoSubtype P I).val = I.toLowerSet := by rfl

@[simp, grind =] theorem toLowerSet_orderIsoSubtype_symm_apply
    (I : {I : LowerSet P // (I : Set P).Finite}) :
    ((orderIsoSubtype P).symm I).toLowerSet = I.val := by rfl

@[simp, grind =] theorem mem_orderIsoSubtype_symm_iff
    {I : {I : LowerSet P // (I : Set P).Finite}} {x : P} :
    x ∈ (orderIsoSubtype P).symm I ↔ x ∈ I.val := by rfl

/-- When $P$ is finite, `FiniteLowerSet P` is canonically order-isomorphic to `LowerSet P`. -/
def orderIsoLowerSetOfFinite (P : Type*) [LE P] [Finite P] :
    FiniteLowerSet P ≃o LowerSet P where
  toFun I := I.toLowerSet
  invFun I := ⟨I, I.carrier.toFinite⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `FiniteLowerSet.orderIsoLowerSetOfFinite`. -/
theorem orderIsoLowerSetOfFinite_def (P : Type*) [LE P] [Finite P] :
    orderIsoLowerSetOfFinite P =
      ⟨⟨fun I ↦ I.toLowerSet, fun I ↦ ⟨I, I.carrier.toFinite⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        Iff.rfl⟩ := by rfl

@[simp, grind =] theorem orderIsoLowerSetOfFinite_apply [Finite P] (I : FiniteLowerSet P) :
    orderIsoLowerSetOfFinite P I = I.toLowerSet := by rfl

@[simp, grind =] theorem mem_orderIsoLowerSetOfFinite_symm_iff [Finite P]
    {I : LowerSet P} {x : P} :
    x ∈ (orderIsoLowerSetOfFinite P).symm I ↔ x ∈ I := by rfl

end LE

section Preorder

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- Functorial transport of finite lower sets along an order isomorphism
$e : P \simeq_{\mathrm{o}} Q$. -/
def map (e : P ≃o Q) : FiniteLowerSet P ≃o FiniteLowerSet Q where
  toFun I := ⟨LowerSet.map e I.toLowerSet, I.finite'.image e⟩
  invFun J := ⟨(LowerSet.map e).symm J.toLowerSet, J.finite'.preimage e.injective.injOn⟩
  left_inv I := FiniteLowerSet.ext ((LowerSet.map e).left_inv I.toLowerSet)
  right_inv J := FiniteLowerSet.ext ((LowerSet.map e).right_inv J.toLowerSet)
  map_rel_iff' := (LowerSet.map e).le_iff_le

/-- Definitional unfolding of `FiniteLowerSet.map`. -/
theorem map_def (e : P ≃o Q) :
    map e =
      ⟨⟨fun I ↦ ⟨LowerSet.map e I.toLowerSet, I.finite'.image e⟩,
        fun J ↦ ⟨(LowerSet.map e).symm J.toLowerSet, J.finite'.preimage e.injective.injOn⟩,
        fun I ↦ FiniteLowerSet.ext ((LowerSet.map e).left_inv I.toLowerSet),
        fun J ↦ FiniteLowerSet.ext ((LowerSet.map e).right_inv J.toLowerSet)⟩,
      (LowerSet.map e).le_iff_le⟩ := by rfl

@[simp] theorem toLowerSet_map (e : P ≃o Q) (I : FiniteLowerSet P) :
    (map e I).toLowerSet = LowerSet.map e I.toLowerSet := by rfl

@[simp, norm_cast] theorem coe_map (e : P ≃o Q) (I : FiniteLowerSet P) :
    (map e I : Set Q) = e '' (I : Set P) := by rfl

@[simp, grind =] theorem mem_map {e : P ≃o Q} {I : FiniteLowerSet P} {q : Q} :
    q ∈ map e I ↔ e.symm q ∈ I := by
  change q ∈ LowerSet.map e I.toLowerSet ↔ e.symm q ∈ I.toLowerSet
  exact LowerSet.mem_map

@[simp] theorem symm_map (e : P ≃o Q) : (map e).symm = map e.symm := by
  ext J p
  change e p ∈ J ↔ p ∈ map e.symm J
  rw [mem_map, OrderIso.symm_symm]

@[simp] theorem map_refl : map (OrderIso.refl P) = OrderIso.refl (FiniteLowerSet P) := by
  ext I p
  simp

@[simp] theorem map_trans (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    map (e₁.trans e₂) = (map e₁).trans (map e₂) := by
  ext I r
  simp

/-- Principal finite lower set $\mathrm{Iic}(p) = \{q \in P \mid q \le p\}$ under an explicit
finiteness witness `(Set.Iic p).Finite`. -/
def IicOfFinite (p : P) (hp : (Set.Iic p).Finite) : FiniteLowerSet P :=
  ⟨LowerSet.Iic p, hp⟩

@[simp] theorem mem_IicOfFinite {p q : P} {hp : (Set.Iic p).Finite} :
    q ∈ IicOfFinite p hp ↔ q ≤ p := by rfl

/-- Principal finite lower set $\mathrm{Iic}(p) = \{q \in P \mid q \le p\}$ when every principal
ideal in $P$ is finite (`[LocallyFiniteOrderBot P]`). -/
def Iic [LocallyFiniteOrderBot P] (p : P) : FiniteLowerSet P :=
  ⟨LowerSet.Iic p, Set.finite_Iic p⟩

/-- Definitional unfolding of `FiniteLowerSet.Iic`. -/
theorem Iic_def [LocallyFiniteOrderBot P] (p : P) :
    Iic p = ⟨LowerSet.Iic p, Set.finite_Iic p⟩ := by rfl

@[simp] theorem toLowerSet_Iic [LocallyFiniteOrderBot P] (p : P) :
    (Iic p).toLowerSet = LowerSet.Iic p := by rfl

@[simp, norm_cast] theorem coe_Iic [LocallyFiniteOrderBot P] (p : P) :
    (Iic p : Set P) = Set.Iic p := by rfl

@[simp, grind =] theorem mem_Iic [LocallyFiniteOrderBot P] {p q : P} :
    q ∈ Iic p ↔ q ≤ p := by rfl

@[simp] theorem Iic_ne_bot [LocallyFiniteOrderBot P] (p : P) : Iic p ≠ ⊥ := by
  intro h
  have hp : p ∈ (⊥ : FiniteLowerSet P) := h ▸ mem_Iic.mpr le_rfl
  exact notMem_bot hp

@[simp] theorem Iic_le_iff [LocallyFiniteOrderBot P] {p : P} {I : FiniteLowerSet P} :
    Iic p ≤ I ↔ p ∈ I := by
  rw [← toLowerSet_le_toLowerSet, toLowerSet_Iic, LowerSet.Iic_le, mem_toLowerSet]

/-- Inclusion of principal finite lower sets characterizes the underlying order on $P$. -/
theorem Iic_le_Iic_iff [LocallyFiniteOrderBot P] {p q : P} :
    Iic p ≤ Iic q ↔ p ≤ q := by
  rw [Iic_le_iff, mem_Iic]

/-- If `P` is nonempty and every principal lower set is finite, then `FiniteLowerSet P` is
nontrivial (witnessed by `⊥` and `Iic p`). -/
instance instNontrivial [LocallyFiniteOrderBot P] [Nonempty P] :
    Nontrivial (FiniteLowerSet P) :=
  Nonempty.elim ‹Nonempty P› fun p ↦ ⟨⟨⊥, Iic p, (Iic_ne_bot p).symm⟩⟩

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- Injectivity of `FiniteLowerSet.Iic` on a partial order with finite principal ideals. -/
theorem Iic_injective [LocallyFiniteOrderBot P] : Function.Injective (Iic (P := P)) :=
  fun _ _ h ↦ LowerSet.Iic_injective (congrArg toLowerSet h)

@[simp] theorem Iic_inj [LocallyFiniteOrderBot P] {p q : P} :
    Iic p = Iic q ↔ p = q := Iic_injective.eq_iff

/-- If `P` is an infinite poset with finite principal lower sets, then `FiniteLowerSet P` is
infinite. -/
instance instInfinite [LocallyFiniteOrderBot P] [Infinite P] :
    Infinite (FiniteLowerSet P) :=
  Infinite.of_injective (Iic (P := P)) Iic_injective

/-- Removing a maximal element $p \in I$ from a finite lower set $I$ yields a strictly smaller
finite lower set $I \setminus \{p\}$. -/
def eraseMaximal (I : FiniteLowerSet P) (p : P) (hp : Maximal (· ∈ I) p) :
    FiniteLowerSet P where
  toLowerSet := ⟨(I : Set P) \ {p}, I.lower.erase fun _ hb hpb ↦ le_antisymm (hp.2 hb hpb) hpb⟩
  finite' := I.finite'.sdiff

@[simp, grind =] theorem mem_eraseMaximal {I : FiniteLowerSet P} {p x : P}
    (hp : Maximal (· ∈ I) p) :
    x ∈ I.eraseMaximal p hp ↔ x ∈ I ∧ x ≠ p := by rfl

/-- Erasing a maximal element $p \in I$ produces a strictly smaller finite lower set. -/
theorem eraseMaximal_lt {I : FiniteLowerSet P} {p : P} (hp : Maximal (· ∈ I) p) :
    I.eraseMaximal p hp < I := by
  have hle : I.eraseMaximal p hp ≤ I := fun _ hx ↦ hx.1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : p ∈ I.eraseMaximal p hp := heq.symm ▸ hp.prop
  exact ((mem_eraseMaximal hp).mp hmem).2 rfl

/-- Every principal finite lower set `Iic p` is join-irreducible in `FiniteLowerSet P`. -/
@[simp] theorem supIrred_Iic [LocallyFiniteOrderBot P] (p : P) : SupIrred (Iic p) := by
  refine ⟨not_isMin_iff_ne_bot.mpr (Iic_ne_bot p), fun J K hJK ↦ ?_⟩
  have hp : p ∈ J ⊔ K := hJK ▸ mem_Iic.mpr le_rfl
  rcases mem_sup.mp hp with hpJ | hpK
  · exact Or.inl (le_antisymm (le_sup_left.trans_eq hJK) (Iic_le_iff.mpr hpJ))
  · exact Or.inr (le_antisymm (le_sup_right.trans_eq hJK) (Iic_le_iff.mpr hpK))

/-- In any poset $P$ whose principal lower sets are finite (`[LocallyFiniteOrderBot P]`), a finite
order ideal $I \in \mathrm{FiniteLowerSet}\, P$ is join-irreducible (`SupIrred I`) if and only if
$I$ is a principal lower set `Iic p` for some $p \in P$. -/
theorem supIrred_iff_exists_Iic [LocallyFiniteOrderBot P] {I : FiniteLowerSet P} :
    SupIrred I ↔ ∃ p : P, Iic p = I := by
  refine ⟨fun hI ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ supIrred_Iic p⟩
  obtain ⟨p, hp⟩ := I.finite'.exists_maximal (coe_nonempty.mpr hI.ne_bot)
  have hsup : I.eraseMaximal p hp ⊔ Iic p = I := by
    apply SetLike.ext
    intro x
    rw [mem_sup, mem_eraseMaximal, mem_Iic]
    refine ⟨fun hx ↦ hx.elim And.left fun hxp ↦ I.lower hxp hp.prop, fun hxI ↦ ?_⟩
    by_cases hxp : x = p
    · exact Or.inr hxp.le
    · exact Or.inl ⟨hxI, hxp⟩
  exact ⟨p, (hI.2 hsup).resolve_left (eraseMaximal_lt hp).ne⟩

end PartialOrder

/-- Order embedding of a poset $P$ with finite principal lower sets into the join-irreducible
elements of `FiniteLowerSet P`. -/
def supIrredOrderEmbedding (P : Type*) [PartialOrder P] [LocallyFiniteOrderBot P] :
    P ↪o {I : FiniteLowerSet P // SupIrred I} where
  toFun p := ⟨Iic p, supIrred_Iic p⟩
  inj' _ _ h := Iic_injective (congrArg Subtype.val h)
  map_rel_iff' := Iic_le_Iic_iff

/-- Surjectivity of `FiniteLowerSet.supIrredOrderEmbedding`. -/
theorem supIrredOrderEmbedding_surjective (P : Type*) [PartialOrder P]
    [LocallyFiniteOrderBot P] :
    Function.Surjective (supIrredOrderEmbedding P) := by
  rintro ⟨I, hI⟩
  obtain ⟨p, rfl⟩ := supIrred_iff_exists_Iic.mp hI
  exact ⟨p, rfl⟩

/-- Poset recovery for `FiniteLowerSet P`: any poset $P$ whose principal lower sets are finite is
canonically order-isomorphic to the poset of join-irreducible elements of `FiniteLowerSet P`. -/
noncomputable def supIrredFiniteLowerSetOrderIso (P : Type*) [PartialOrder P]
    [LocallyFiniteOrderBot P] :
    P ≃o {I : FiniteLowerSet P // SupIrred I} :=
  RelIso.ofSurjective (supIrredOrderEmbedding P) (supIrredOrderEmbedding_surjective P)

/-- Definitional unfolding of `FiniteLowerSet.supIrredFiniteLowerSetOrderIso`. -/
theorem supIrredFiniteLowerSetOrderIso_def (P : Type*) [PartialOrder P]
    [LocallyFiniteOrderBot P] :
    supIrredFiniteLowerSetOrderIso P =
      RelIso.ofSurjective (supIrredOrderEmbedding P) (supIrredOrderEmbedding_surjective P) := by
  rfl

@[simp, grind =] theorem coe_supIrredFiniteLowerSetOrderIso_apply {P : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] (p : P) :
    (supIrredFiniteLowerSetOrderIso P p).val = Iic p := by rfl

@[simp, grind =] theorem supIrredFiniteLowerSetOrderIso_symm_Iic {P : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] (p : P) :
    (supIrredFiniteLowerSetOrderIso P).symm ⟨Iic p, supIrred_Iic p⟩ = p :=
  (supIrredFiniteLowerSetOrderIso P).symm_apply_apply p

/-- Concrete example on `ℕ`: `FiniteLowerSet ℕ` is infinite and nontrivial, with the closed
interval `[Iic 0, Iic 1]` having cardinality `2`, `Iic 0 < Iic 1`, and `SupIrred (Iic 1)`. -/
theorem exists_nontrivial_finiteLowerSet_nat :
    Infinite (FiniteLowerSet ℕ) ∧
      Nontrivial (FiniteLowerSet ℕ) ∧
      (Finset.Icc (Iic (0 : ℕ)) (Iic (1 : ℕ))).card = 2 ∧
      (Iic (0 : ℕ) < Iic (1 : ℕ)) ∧
      SupIrred (Iic (1 : ℕ)) := by
  classical
  have hne : Iic (0 : ℕ) ≠ Iic (1 : ℕ) := fun h ↦ by simpa using Iic_inj.mp h
  have hlt : Iic (0 : ℕ) < Iic (1 : ℕ) :=
    lt_of_le_of_ne (Iic_le_Iic_iff.mpr (Nat.zero_le 1)) hne
  have hIcc : Finset.Icc (Iic (0 : ℕ)) (Iic (1 : ℕ)) = {Iic (0 : ℕ), Iic (1 : ℕ)} := by
    ext K
    rw [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, ?_⟩
    · by_cases hmem1 : (1 : ℕ) ∈ K
      · exact Or.inr (le_antisymm h1 (Iic_le_iff.mpr hmem1))
      · refine Or.inl (le_antisymm (fun n hn ↦ ?_) h0)
        have hn1 : n ≤ 1 := mem_Iic.mp (h1 hn)
        have hn_ne : n ≠ 1 := fun h ↦ hmem1 (h ▸ hn)
        exact Nat.le_of_lt_succ (lt_of_le_of_ne hn1 hn_ne)
    · rintro (rfl | rfl)
      · exact ⟨le_rfl, hlt.le⟩
      · exact ⟨hlt.le, le_rfl⟩
  refine ⟨inferInstance, inferInstance, ?_, hlt, supIrred_Iic 1⟩
  rw [hIcc, Finset.card_pair hne]

end FiniteLowerSet

end Order

end
