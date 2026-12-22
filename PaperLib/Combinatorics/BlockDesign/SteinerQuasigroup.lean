module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple

/-!
# Steiner Quasigroups, Equivalence with Steiner Triple Designs, Direct Products, and Hall's Theorem

Steiner quasigroup operations (`IsSteinerQuasigroupOp`), cancellation, distinctness, and
triple-generation laws, bundled equivalences between Steiner triple designs and Steiner quasigroups
(`SteinerTriple.equivSteinerQuasigroupOp`) and between their isomorphisms
(`SteinerTriple.Iso.equivQuasigroupIso`), isomorphism equivariance of subsystem closure
(`SteinerTriple.Iso.image_closure`), subsystem restrictions
(`SteinerTriple.instIsSteinerTripleRestrictBlocks`, `SteinerTriple.coe_third_restrictBlocks`),
binary and finite indexed direct products (`SteinerTriple.prodBlocks`, `SteinerTriple.piBlocks`),
self-distributive Steiner quasigroups (`IsDistributiveSteinerOp`), midpoint reflections
`fun x y : M ↦ -x - y` on `ZMod 3`-modules (`SteinerQuasigroup.affineMidpointOp`), and Hall's
theorem (`IsHallTriple`, `SteinerTriple.isHallTriple_iff_third_distrib`) with positive witness on
`ZMod 3 × ZMod 3` (order `9`) and negative witness on `SteinerTriple.fanoBlocks` (order `7`).

## Main declarations

- `IsSteinerQuasigroupOp`, `isSteinerQuasigroupOp_iff`,
  `SteinerTriple.instIsSteinerQuasigroupOpThird`, `SteinerQuasigroup.card_triple_op_eq_three`,
  `SteinerQuasigroup.set_triple_op_eq_of_mem`: `Prop`-valued mixin class for Steiner quasigroup
  operations, cancellation and distinctness laws, `#({op a b, op b c, op c a}) = 3`, and
  `3`-element triple generation `{a, b, op a b} = {x, y, op x y}`.
- `SteinerQuasigroup.toBlocks`, `SteinerQuasigroup.instIsSteinerTripleToBlocks`,
  `SteinerQuasigroup.third_toBlocks`, `SteinerTriple.toBlocks_third`,
  `SteinerTriple.equivSteinerQuasigroupOp`: bundled equivalence between
  `{blocks : Finset (Finset X) // IsSteinerTriple blocks}` and
  `{op : X → X → X // IsSteinerQuasigroupOp op}` on finite `X`.
- `SteinerQuasigroup.Iso`, `SteinerTriple.Iso.map_third`, `SteinerTriple.Iso.image_closure`,
  `SteinerTriple.Iso.equivQuasigroupIso`, `SteinerTriple.instIsSteinerTripleRestrictBlocks`,
  `SteinerTriple.coe_third_restrictBlocks`: operation-preserving bijections, canonical equivalence
  with `SteinerTriple.Iso`, closure commutation, and subsystem restriction.
- `SteinerQuasigroup.prodOp`, `SteinerTriple.prodBlocks`,
  `SteinerTriple.instIsSteinerTripleProdBlocks`, `SteinerTriple.third_prodBlocks`,
  `SteinerQuasigroup.piOp`, `SteinerTriple.piBlocks`, `SteinerTriple.instIsSteinerTriplePiBlocks`,
  `SteinerTriple.third_piBlocks`: binary and finite indexed direct products of Steiner quasigroups
  and Steiner triple designs.
- `IsDistributiveSteinerOp`, `SteinerQuasigroup.affineMidpointOp`,
  `SteinerQuasigroup.instIsDistributiveSteinerOpAffineMidpoint`,
  `SteinerTriple.exists_aut_toEquiv_eq_iff_map_third`, `IsHallTriple`,
  `SteinerTriple.isHallTriple_iff_third_distrib`, `SteinerTriple.affineMidpointBlocks`,
  `SteinerTriple.instIsHallTripleZModThreeProd`, `SteinerTriple.not_isHallTriple_fanoBlocks`:
  self-distributive Steiner quasigroups, `ZMod 3` midpoint reflections, automorphism
  characterization via `third`, Hall's theorem, and `[Nontrivial]` witnesses of orders `9` and
  `7`.
-/

@[expose] public section

open Finset

section SteinerQuasigroupLaws

/-- Mixin class for a Steiner quasigroup operation `op : X → X → X`: idempotent (`op a a = a`),
commutative (`op a b = op b a`), and left self-cancelling (`op a (op a b) = b`). -/
class IsSteinerQuasigroupOp {X : Type*} (op : X → X → X) : Prop where
  /-- Idempotence: `op a a = a`. -/
  idem : ∀ a : X, op a a = a
  /-- Commutativity: `op a b = op b a`. -/
  comm : ∀ a b : X, op a b = op b a
  /-- Left self-cancellation: `op a (op a b) = b`. -/
  left_cancel : ∀ a b : X, op a (op a b) = b

/-- Explicit characterization of `IsSteinerQuasigroupOp`. -/
@[simp, grind =] lemma isSteinerQuasigroupOp_iff {X : Type*} (op : X → X → X) :
    IsSteinerQuasigroupOp op ↔
      (∀ a : X, op a a = a) ∧ (∀ a b : X, op a b = op b a) ∧
        ∀ a b : X, op a (op a b) = b :=
  ⟨fun h ↦ ⟨h.idem, h.comm, h.left_cancel⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace SteinerTriple

/-- For any Steiner triple design `blocks` on `X`, `SteinerTriple.third blocks` satisfies
`IsSteinerQuasigroupOp`. -/
instance instIsSteinerQuasigroupOpThird {X : Type*} [DecidableEq X]
    (blocks : Finset (Finset X)) [IsSteinerTriple blocks] :
    IsSteinerQuasigroupOp (third blocks) where
  idem := third_self blocks
  comm := third_comm blocks
  left_cancel := third_third_left blocks

end SteinerTriple

namespace SteinerQuasigroup

section Laws

variable {X : Type*} (op : X → X → X) [hQ : IsSteinerQuasigroupOp op]

/-- Idempotence `op a a = a`. -/
lemma op_idem (a : X) : op a a = a := hQ.idem a

/-- Commutativity `op a b = op b a`. -/
lemma op_comm (a b : X) : op a b = op b a := hQ.comm a b

/-- Left self-cancellation `op a (op a b) = b`. -/
lemma op_left_cancel (a b : X) : op a (op a b) = b := hQ.left_cancel a b

/-- Right cancellation on the left factor `op (op a b) a = b`. -/
lemma op_right_cancel_left (a b : X) : op (op a b) a = b := by
  rw [op_comm op (op a b) a, op_left_cancel op]

/-- Left cancellation on the right factor `op b (op a b) = a`. -/
lemma op_left_cancel_right (a b : X) : op b (op a b) = a := by
  rw [op_comm op a b, op_left_cancel op]

/-- Right self-cancellation `op (op a b) b = a`. -/
lemma op_right_cancel_self (a b : X) : op (op a b) b = a := by
  rw [op_comm op (op a b) b, op_left_cancel_right op]

/-- Equivalence `op a b = c ↔ op a c = b`. -/
lemma op_eq_iff {a b c : X} : op a b = c ↔ op a c = b :=
  ⟨fun h ↦ h ▸ op_left_cancel op a b, fun h ↦ h ▸ op_left_cancel op a c⟩

/-- Equivalence `op a b = c ↔ op c b = a`. -/
lemma op_eq_iff_right {a b c : X} : op a b = c ↔ op c b = a :=
  ⟨fun h ↦ h ▸ op_right_cancel_self op a b, fun h ↦ h ▸ op_right_cancel_self op c b⟩

/-- Cyclic equivalence `op a b = c ↔ op b c = a`. -/
lemma op_eq_iff_cyclic {a b c : X} : op a b = c ↔ op b c = a := by
  rw [op_comm op a b, op_eq_iff op]

/-- Left cancellation `op a b = op a c ↔ b = c`. -/
lemma op_left_inj {a b c : X} : op a b = op a c ↔ b = c :=
  (Function.Involutive.injective (op_left_cancel op a)).eq_iff

/-- Right cancellation `op a c = op b c ↔ a = b`. -/
lemma op_right_inj {a b c : X} : op a c = op b c ↔ a = b := by
  have hinv : Function.Involutive (fun x ↦ op x c) := fun x ↦ op_right_cancel_self op x c
  exact hinv.injective.eq_iff

/-- Fixed-point characterization `op a b = a ↔ a = b`. -/
lemma op_eq_left_iff {a b : X} : op a b = a ↔ a = b := by
  rw [op_eq_iff op, op_idem op, eq_comm]

/-- Fixed-point characterization `op a b = b ↔ a = b`. -/
lemma op_eq_right_iff {a b : X} : op a b = b ↔ a = b := by
  rw [op_comm op a b, op_eq_left_iff op, eq_comm]

/-- If `a ≠ b`, then `op a b ≠ a`. -/
lemma op_ne_left_of_ne {a b : X} (hab : a ≠ b) : op a b ≠ a := mt (op_eq_left_iff op).mp hab

/-- If `a ≠ b`, then `op a b ≠ b`. -/
lemma op_ne_right_of_ne {a b : X} (hab : a ≠ b) : op a b ≠ b := mt (op_eq_right_iff op).mp hab

/-- If `a ≠ c`, then `op a b ≠ op b c`. -/
lemma op_ne_op_right_left {a b c : X} (hac : a ≠ c) : op a b ≠ op b c := by
  rw [op_comm op a b, Ne, op_left_inj op]; exact hac

/-- If `b ≠ c`, then `op a b ≠ op c a`. -/
lemma op_ne_op_left_right {a b c : X} (hbc : b ≠ c) : op a b ≠ op c a :=
  (op_ne_op_right_left op hbc.symm).symm

/-- For pairwise distinct `a, b, c`, the finset `{op a b, op b c, op c a}` has cardinality `3`. -/
theorem card_triple_op_eq_three [DecidableEq X] {a b c : X}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    #({op a b, op b c, op c a} : Finset X) = 3 :=
  card_eq_three.mpr ⟨op a b, op b c, op c a,
    op_ne_op_right_left op hac,
    op_ne_op_left_right op hbc,
    op_ne_op_right_left op hab.symm, rfl⟩

/-- Any two distinct elements `a ≠ b` of `{x, y, op x y}` generate the same `3`-element set
`{a, b, op a b} = {x, y, op x y}`. -/
theorem set_triple_op_eq_of_mem {x y a b : X} (hab : a ≠ b)
    (ha : a ∈ ({x, y, op x y} : Set X)) (hb : b ∈ ({x, y, op x y} : Set X)) :
    ({a, b, op a b} : Set X) = {x, y, op x y} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact False.elim (hab rfl)
  · rfl
  · rw [op_left_cancel op]; ext z; simp; tauto
  · rw [op_comm op]; ext z; simp; tauto
  · exact False.elim (hab rfl)
  · rw [op_left_cancel_right op]; ext z; simp; tauto
  · rw [op_right_cancel_left op]; ext z; simp; tauto
  · rw [op_right_cancel_self op]; ext z; simp; tauto
  · exact False.elim (hab rfl)

end Laws

variable {X Y Z : Type*}

/-- Bundled isomorphism between two binary operations `op₁` on `X` and `op₂` on `Y`. -/
structure Iso (op₁ : X → X → X) (op₂ : Y → Y → Y) where
  /-- The underlying equivalence of carrier types. -/
  toEquiv : X ≃ Y
  /-- Preservation of the binary operation. -/
  map_op : ∀ a b : X, toEquiv (op₁ a b) = op₂ (toEquiv a) (toEquiv b)

namespace Iso

/-- Extensionality for `SteinerQuasigroup.Iso`: two isomorphisms are equal if their `toEquiv`
fields agree. -/
@[ext (iff := false)]
theorem ext {op₁ : X → X → X} {op₂ : Y → Y → Y} {x y : Iso op₁ op₂} (h : x.toEquiv = y.toEquiv) :
    x = y := by
  cases x; cases y; congr

/-- Two `SteinerQuasigroup.Iso` values are equal iff their `toEquiv` fields are equal. -/
theorem ext_iff {op₁ : X → X → X} {op₂ : Y → Y → Y} {x y : Iso op₁ op₂} :
    x = y ↔ x.toEquiv = y.toEquiv :=
  ⟨congrArg toEquiv, ext⟩

/-- `EquivLike` instance for `SteinerQuasigroup.Iso`. -/
instance instEquivLike {op₁ : X → X → X} {op₂ : Y → Y → Y} :
    EquivLike (Iso op₁ op₂) X Y where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' _ _ h _ := ext (Equiv.coe_fn_injective h)

/-- Identity isomorphism of a binary operation. -/
def refl (op : X → X → X) : Iso op op := ⟨Equiv.refl X, fun _ _ ↦ rfl⟩

/-- The underlying equivalence of `Iso.refl op` is `Equiv.refl X`. -/
@[simp] lemma refl_toEquiv (op : X → X → X) : (refl op).toEquiv = Equiv.refl X := rfl

/-- Inverse of an operation isomorphism. -/
def symm {op₁ : X → X → X} {op₂ : Y → Y → Y} (f : Iso op₁ op₂) : Iso op₂ op₁ where
  toEquiv := f.toEquiv.symm
  map_op a b := f.toEquiv.injective (by simp [f.map_op])

/-- The underlying equivalence of `f.symm` is `f.toEquiv.symm`. -/
@[simp] lemma symm_toEquiv {op₁ : X → X → X} {op₂ : Y → Y → Y} (f : Iso op₁ op₂) :
    f.symm.toEquiv = f.toEquiv.symm := rfl

/-- Composition of operation isomorphisms. -/
def trans {op₁ : X → X → X} {op₂ : Y → Y → Y} {op₃ : Z → Z → Z}
    (f : Iso op₁ op₂) (g : Iso op₂ op₃) : Iso op₁ op₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_op a b := by simp [f.map_op, g.map_op]

/-- The underlying equivalence of `f.trans g` is `f.toEquiv.trans g.toEquiv`. -/
@[simp] lemma trans_toEquiv {op₁ : X → X → X} {op₂ : Y → Y → Y} {op₃ : Z → Z → Z}
    (f : Iso op₁ op₂) (g : Iso op₂ op₃) :
    (f.trans g).toEquiv = f.toEquiv.trans g.toEquiv := rfl

end Iso

/-- Finite family of `3`-element blocks `{a, b, op a b}` (`a ≠ b`) associated to `op`. -/
def toBlocks [Fintype X] [DecidableEq X] (op : X → X → X) : Finset (Finset X) :=
  univ.offDiag.image (fun p ↦ {p.1, p.2, op p.1 p.2})

/-- Definitional unfolding of `SteinerQuasigroup.toBlocks`. -/
lemma toBlocks_def [Fintype X] [DecidableEq X] (op : X → X → X) :
    toBlocks op = univ.offDiag.image (fun p ↦ {p.1, p.2, op p.1 p.2}) := rfl

/-- Membership characterization for `SteinerQuasigroup.toBlocks op`. -/
@[simp, grind =] lemma mem_toBlocks_iff [Fintype X] [DecidableEq X] (op : X → X → X)
    {B : Finset X} : B ∈ toBlocks op ↔ ∃ a b : X, a ≠ b ∧ B = {a, b, op a b} := by
  rw [toBlocks_def]
  simp only [mem_image, mem_offDiag, mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨a, b, hab, hB⟩ ↦ ⟨a, b, hab, hB.symm⟩,
    fun ⟨a, b, hab, hB⟩ ↦ ⟨a, b, hab, hB.symm⟩⟩

/-- For any Steiner quasigroup operation `op` on `X`, `toBlocks op` is a Steiner triple design. -/
instance instIsSteinerTripleToBlocks [Fintype X] [DecidableEq X] (op : X → X → X)
    [IsSteinerQuasigroupOp op] : IsSteinerTriple (toBlocks op) where
  card_eq_three B hB := by
    obtain ⟨a, b, hab, rfl⟩ := (mem_toBlocks_iff op).mp hB
    exact card_eq_three.mpr ⟨a, b, op a b, hab, (op_ne_left_of_ne op hab).symm,
      (op_ne_right_of_ne op hab).symm, rfl⟩
  existsUnique_block {a b} hab := by
    refine ⟨{a, b, op a b},
      ⟨(mem_toBlocks_iff op).mpr ⟨a, b, hab, rfl⟩, by simp, by simp⟩, ?_⟩
    rintro B ⟨hB, ha, hb⟩
    obtain ⟨x, y, _, rfl⟩ := (mem_toBlocks_iff op).mp hB
    have hset := (set_triple_op_eq_of_mem op hab (by simpa using ha) (by simpa using hb)).symm
    exact coe_inj.mp (by simpa using hset)

/-- Componentwise binary product operation of `op₁` on `X` and `op₂` on `Y`. -/
def prodOp (op₁ : X → X → X) (op₂ : Y → Y → Y) (p q : X × Y) : X × Y :=
  (op₁ p.1 q.1, op₂ p.2 q.2)

/-- Definitional unfolding of `SteinerQuasigroup.prodOp`. -/
lemma prodOp_def (op₁ : X → X → X) (op₂ : Y → Y → Y) :
    prodOp op₁ op₂ = fun p q : X × Y ↦ (op₁ p.1 q.1, op₂ p.2 q.2) := rfl

/-- Evaluation of `SteinerQuasigroup.prodOp` on pairs `p, q : X × Y`. -/
@[simp, grind =] lemma prodOp_apply (op₁ : X → X → X) (op₂ : Y → Y → Y) (p q : X × Y) :
    prodOp op₁ op₂ p q = (op₁ p.1 q.1, op₂ p.2 q.2) := rfl

/-- Product of two Steiner quasigroup operations is a Steiner quasigroup operation. -/
instance instIsSteinerQuasigroupOpProdOp (op₁ : X → X → X) (op₂ : Y → Y → Y)
    [h₁ : IsSteinerQuasigroupOp op₁] [h₂ : IsSteinerQuasigroupOp op₂] :
    IsSteinerQuasigroupOp (prodOp op₁ op₂) where
  idem p := Prod.ext (h₁.idem p.1) (h₂.idem p.2)
  comm p q := Prod.ext (h₁.comm p.1 q.1) (h₂.comm p.2 q.2)
  left_cancel p q := Prod.ext (h₁.left_cancel p.1 q.1) (h₂.left_cancel p.2 q.2)

/-- Coordinatewise indexed product of binary operations `op i : X i → X i → X i`. -/
def piOp {ι : Type*} {X : ι → Type*}
    (op : ∀ i : ι, X i → X i → X i) (f g : ∀ i : ι, X i) (i : ι) : X i :=
  op i (f i) (g i)

/-- Definitional unfolding of `SteinerQuasigroup.piOp`. -/
lemma piOp_def {ι : Type*} {X : ι → Type*}
    (op : ∀ i : ι, X i → X i → X i) :
    piOp op = fun f g i ↦ op i (f i) (g i) := rfl

/-- Evaluation of `SteinerQuasigroup.piOp` at coordinate `i`. -/
@[simp, grind =] lemma piOp_apply {ι : Type*} {X : ι → Type*}
    (op : ∀ i : ι, X i → X i → X i) (f g : ∀ i : ι, X i) (i : ι) :
    piOp op f g i = op i (f i) (g i) := rfl

/-- Indexed product of Steiner quasigroup operations is a Steiner quasigroup operation. -/
instance instIsSteinerQuasigroupOpPi {ι : Type*} {X : ι → Type*}
    (op : ∀ i : ι, X i → X i → X i) [h : ∀ i : ι, IsSteinerQuasigroupOp (op i)] :
    IsSteinerQuasigroupOp (piOp op) where
  idem f := funext fun i ↦ (h i).idem (f i)
  comm f g := funext fun i ↦ (h i).comm (f i) (g i)
  left_cancel f g := funext fun i ↦ (h i).left_cancel (f i) (g i)

/-- Negative `[Nontrivial]` witness: standard addition on `ZMod 3` is not a Steiner quasigroup
operation. -/
theorem exists_nontrivial_not_isSteinerQuasigroupOp :
    ∃ (X : Type) (_ : Nontrivial X) (op : X → X → X), ¬ IsSteinerQuasigroupOp op := by
  refine ⟨ZMod 3, inferInstance, (· + ·), fun h ↦ ?_⟩
  have h1 := h.idem (1 : ZMod 3)
  revert h1; decide

end SteinerQuasigroup

end SteinerQuasigroupLaws

section EquivalenceAndProducts

namespace SteinerTriple

variable {X Y : Type*}

private lemma fst_ne_snd_of_coe_eq_triple {blocks : Finset (Finset X)} [IsSteinerTriple blocks]
    {B : Finset X} (hB : B ∈ blocks) {a b c : X} (hcoe : (B : Set X) = {a, b, c}) : a ≠ b := by
  classical
  have hfin : B = {a, b, c} := coe_inj.mp (by simpa using hcoe)
  have hcard : #({a, b, c} : Finset X) = 3 := hfin ▸ card_of_mem hB
  rintro rfl
  have hle : #({a, a, c} : Finset X) ≤ 2 := by rw [insert_idem]; exact card_le_two
  omega

private lemma existsUnique_coe_eq_triple_or_eq (blocks : Finset (Finset X)) [IsSteinerTriple blocks]
    (a b : X) : ∃! c : X, (∃ B ∈ blocks, (B : Set X) = {a, b, c}) ∨ (a = b ∧ b = c) := by
  by_cases hab : a = b
  · subst hab
    refine ⟨a, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rintro c (⟨B, hB, hcoe⟩ | ⟨_, hEq⟩)
    · exact False.elim (fst_ne_snd_of_coe_eq_triple hB hcoe rfl)
    · exact hEq.symm
  · obtain ⟨c, _, _, hcoe⟩ := exists_eq_triple_of_mem (blockOfPair_mem blocks hab) hab
      (fst_mem_blockOfPair blocks hab) (snd_mem_blockOfPair blocks hab)
    refine ⟨c, Or.inl ⟨blockOfPair blocks hab, blockOfPair_mem blocks hab, hcoe⟩, ?_⟩
    rintro c' (⟨B', hB', hcoe'⟩ | ⟨hab', _⟩)
    · have ha' : a ∈ B' := by rw [← mem_coe, hcoe']; simp
      have hb' : b ∈ B' := by rw [← mem_coe, hcoe']; simp
      have hset : ({a, b, c'} : Set X) = {a, b, c} :=
        hcoe'.symm.trans (eq_blockOfPair hab hB' ha' hb' ▸ hcoe)
      have hc'mem : c' ∈ ({a, b, c} : Set X) := by rw [← hset]; simp
      have hac' : a ≠ c' := fst_ne_snd_of_coe_eq_triple (c := b) hB'
        (by rw [hcoe']; ext u; simp; tauto)
      have hbc' : b ≠ c' := fst_ne_snd_of_coe_eq_triple (c := a) hB'
        (by rw [hcoe']; ext u; simp; tauto)
      rcases hc'mem with rfl | rfl | h
      · exact False.elim (hac' rfl)
      · exact False.elim (hbc' rfl)
      · exact h
    · exact False.elim (hab hab')

variable [DecidableEq X]

/-- Specification of `SteinerTriple.third`: either `{a, b, third blocks a b}` is a coerced block or
`a = b = third blocks a b`. -/
lemma third_spec (blocks : Finset (Finset X)) [IsSteinerTriple blocks] (a b : X) :
    (∃ B ∈ blocks, (B : Set X) = {a, b, third blocks a b}) ∨
      (a = b ∧ b = third blocks a b) := by
  by_cases hab : a = b
  · subst hab; exact Or.inr ⟨rfl, (third_self blocks a).symm⟩
  · exact Or.inl ⟨blockOfPair blocks hab, blockOfPair_mem blocks hab,
      coe_blockOfPair_eq_insert_third blocks hab⟩

/-- Characterization of `third blocks a b = c` by block membership or diagonal coincidence. -/
lemma third_eq_iff_mem_or_eq {blocks : Finset (Finset X)} [IsSteinerTriple blocks] {a b c : X} :
    third blocks a b = c ↔ (∃ B ∈ blocks, (B : Set X) = {a, b, c}) ∨ (a = b ∧ b = c) :=
  ⟨fun h ↦ h ▸ third_spec blocks a b,
    fun h ↦ (existsUnique_coe_eq_triple_or_eq blocks a b).unique (third_spec blocks a b) h⟩

/-- For `(B : Set X) = {a, b, c}` with `a ≠ b`, `B ∈ blocks ↔ third blocks a b = c`. -/
lemma mem_iff_third_eq_of_coe_eq {blocks : Finset (Finset X)} [IsSteinerTriple blocks]
    {B : Finset X} {a b c : X} (hab : a ≠ b) (hB : (B : Set X) = {a, b, c}) :
    B ∈ blocks ↔ third blocks a b = c := by
  rw [third_eq_iff_mem_or_eq]
  refine ⟨fun hmem ↦ Or.inl ⟨B, hmem, hB⟩, ?_⟩
  rintro (⟨B', hB', hB'coe⟩ | ⟨hab', _⟩)
  · exact (coe_inj.mp (hB.trans hB'coe.symm)) ▸ hB'
  · exact False.elim (hab hab')

/-- For `a ≠ b`, `{a, b, c} ∈ blocks ↔ third blocks a b = c`. -/
lemma triple_mem_iff_third_eq {blocks : Finset (Finset X)} [IsSteinerTriple blocks]
    {a b c : X} (hab : a ≠ b) : {a, b, c} ∈ blocks ↔ third blocks a b = c :=
  mem_iff_third_eq_of_coe_eq hab (by simp)

/-- `B ∈ blocks` iff `(B : Set X) = {a, b, third blocks a b}` for some `a ≠ b`. -/
lemma mem_iff_exists_coe_third {blocks : Finset (Finset X)} [IsSteinerTriple blocks]
    {B : Finset X} :
    B ∈ blocks ↔ ∃ a b : X, a ≠ b ∧ (B : Set X) = {a, b, third blocks a b} := by
  refine ⟨fun hB ↦ ?_,
    fun ⟨a, b, hab, hcoe⟩ ↦ (mem_iff_third_eq_of_coe_eq hab hcoe).mpr rfl⟩
  obtain ⟨a, ha⟩ := nonempty_of_mem hB
  obtain ⟨b, _, _, hbe⟩ := card_eq_two.mp
    (by rw [card_erase_of_mem ha, card_of_mem hB] : #(B.erase a) = 2)
  have hb := mem_erase.mp (hbe ▸ mem_insert_self b _)
  exact ⟨a, b, hb.1.symm, by
    rw [eq_blockOfPair hb.1.symm hB ha hb.2, coe_blockOfPair_eq_insert_third blocks hb.1.symm]⟩

/-- `B ∈ blocks` iff `B = {a, b, third blocks a b}` for some `a ≠ b`. -/
lemma mem_iff_exists_third {blocks : Finset (Finset X)} [IsSteinerTriple blocks] {B : Finset X} :
    B ∈ blocks ↔ ∃ a b : X, a ≠ b ∧ B = {a, b, third blocks a b} := by
  rw [mem_iff_exists_coe_third]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ coe_inj.mp (by simpa using h), fun h ↦ by rw [h]; simp⟩

/-- `SteinerTriple.third` of `SteinerQuasigroup.toBlocks op` recovers `op`. -/
@[simp, grind =] theorem _root_.SteinerQuasigroup.third_toBlocks [Fintype X] (op : X → X → X)
    [IsSteinerQuasigroupOp op] (a b : X) :
    third (SteinerQuasigroup.toBlocks op) a b = op a b := by
  rw [third_eq_iff_mem_or_eq]
  by_cases hab : a = b
  · subst hab; exact Or.inr ⟨rfl, (SteinerQuasigroup.op_idem op a).symm⟩
  · exact Or.inl ⟨{a, b, op a b},
      (SteinerQuasigroup.mem_toBlocks_iff op).mpr ⟨a, b, hab, rfl⟩, by simp⟩

/-- `SteinerQuasigroup.toBlocks (third blocks)` recovers `blocks`. -/
@[simp, grind =] theorem toBlocks_third [Fintype X] (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] : SteinerQuasigroup.toBlocks (third blocks) = blocks := by
  ext B; rw [SteinerQuasigroup.mem_toBlocks_iff, mem_iff_exists_third]

omit [DecidableEq X] in
/-- Underlying `IsSteinerTriple` instance on `{blocks // IsSteinerTriple blocks}`. -/
instance instIsSteinerTripleCoe (B : {blocks : Finset (Finset X) // IsSteinerTriple blocks}) :
    IsSteinerTriple B.val := B.property

omit [DecidableEq X] in
variable (X) in
/-- **Steiner triple design / Steiner quasigroup equivalence** on a finite type `X`. -/
noncomputable def equivSteinerQuasigroupOp [Fintype X] :
    {blocks : Finset (Finset X) // IsSteinerTriple blocks} ≃
      {op : X → X → X // IsSteinerQuasigroupOp op} := by
  classical
  exact
    { toFun := fun B ↦ ⟨third B.val, inferInstance⟩
      invFun := fun op ↦ ⟨@SteinerQuasigroup.toBlocks X _ _ op.val,
        @SteinerQuasigroup.instIsSteinerTripleToBlocks X _ _ op.val op.property⟩
      left_inv := fun B ↦ Subtype.ext (toBlocks_third B.val)
      right_inv := fun op ↦ Subtype.ext (funext fun a ↦ funext fun b ↦
        @SteinerQuasigroup.third_toBlocks X _ _ op.val op.property a b) }

/-- Forward map of `equivSteinerQuasigroupOp` sends a Steiner triple design to `third`. -/
@[simp, grind =] lemma equivSteinerQuasigroupOp_apply [Fintype X]
    (B : {blocks : Finset (Finset X) // IsSteinerTriple blocks}) :
    (equivSteinerQuasigroupOp X B).val = third B.val := by
  dsimp [equivSteinerQuasigroupOp]

/-- Inverse map of `equivSteinerQuasigroupOp` sends a Steiner quasigroup to `toBlocks`. -/
@[simp, grind =] lemma equivSteinerQuasigroupOp_symm_apply_coe [Fintype X]
    (op : {op : X → X → X // IsSteinerQuasigroupOp op}) :
    ((equivSteinerQuasigroupOp X).symm op : Finset (Finset X)) =
      SteinerQuasigroup.toBlocks op.val := by
  dsimp [equivSteinerQuasigroupOp]

/-- An isomorphism of Steiner triple designs preserves `SteinerTriple.third`. -/
theorem Iso.map_third [DecidableEq Y] {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (f : Iso blocks₁ blocks₂) (a b : X) :
    f.toEquiv (third blocks₁ a b) = third blocks₂ (f.toEquiv a) (f.toEquiv b) := by
  symm; rw [third_eq_iff_mem_or_eq]
  rcases third_spec blocks₁ a b with ⟨B, hB, hcoe⟩ | ⟨hab, hb⟩
  · refine Or.inl ⟨B.map f.toEquiv.toEmbedding, f.map_mem.mpr hB, ?_⟩
    ext y
    simp only [mem_coe, mem_map, Equiv.toEmbedding_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ ({a, b, third blocks₁ a b} : Set X) := hcoe ▸ hx
      rcases hx' with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, by rw [← mem_coe, hcoe]; simp, rfl⟩
      · exact ⟨b, by rw [← mem_coe, hcoe]; simp, rfl⟩
      · exact ⟨third blocks₁ a b, by rw [← mem_coe, hcoe]; simp, rfl⟩
  · exact Or.inr ⟨congrArg f.toEquiv hab, congrArg f.toEquiv hb⟩

/-- An isomorphism of Steiner triple designs maps subsystems to subsystems. -/
lemma Iso.isSubsystem_image [DecidableEq Y] {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (f : Iso blocks₁ blocks₂) {Z : Set X} (hZ : IsSubsystem blocks₁ Z) :
    IsSubsystem blocks₂ (f '' Z) := by
  rw [isSubsystem_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hmap : f (third blocks₁ x y) = third blocks₂ (f x) (f y) := f.map_third x y
  exact hmap ▸ ⟨third blocks₁ x y, hZ.third_mem hx hy, rfl⟩

/-- An isomorphism of Steiner triple designs pulls back subsystems to subsystems. -/
lemma Iso.isSubsystem_preimage [DecidableEq Y] {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (f : Iso blocks₁ blocks₂) {W : Set Y} (hW : IsSubsystem blocks₂ W) :
    IsSubsystem blocks₁ (f ⁻¹' W) := by
  rw [isSubsystem_iff]
  intro x hx y hy
  change f (third blocks₁ x y) ∈ W
  have hmap : f (third blocks₁ x y) = third blocks₂ (f x) (f y) := f.map_third x y
  rw [hmap]
  exact hW.third_mem hx hy

/-- Block isomorphisms commute with subsystem closure `SteinerTriple.closure`. -/
theorem Iso.image_closure [DecidableEq Y] {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (f : Iso blocks₁ blocks₂) (A : Set X) :
    f '' closure blocks₁ A = closure blocks₂ (f '' A) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [Set.image_subset_iff]
    exact SteinerTriple.closure_minimal blocks₁
      ((Set.subset_preimage_image f A).trans
        (Set.preimage_mono (SteinerTriple.subset_closure blocks₂ (f '' A))))
      (Iso.isSubsystem_preimage f (SteinerTriple.isSubsystem_closure blocks₂ (f '' A)))
  · exact SteinerTriple.closure_minimal blocks₂
      (Set.image_mono (SteinerTriple.subset_closure blocks₁ A))
      (Iso.isSubsystem_image f (SteinerTriple.isSubsystem_closure blocks₁ A))

/-- For any subsystem `Z : Set X` of a Steiner triple design `blocks`, the restricted block
family `restrictBlocks blocks Z` is a Steiner triple design on `Z`. -/
instance instIsSteinerTripleRestrictBlocks (blocks : Finset (Finset X)) [IsSteinerTriple blocks]
    (Z : Set X) [hZ : IsSubsystem blocks Z] : IsSteinerTriple (restrictBlocks blocks Z) where
  card_eq_three B hB := by
    rw [mem_restrictBlocks_iff] at hB
    simpa using card_of_mem hB
  existsUnique_block {x y} hxy := by
    have hxy' : (x : X) ≠ (y : X) := fun h ↦ hxy (Subtype.ext h)
    let z : Z := ⟨third blocks x.val y.val, hZ.third_mem x.property y.property⟩
    have hmap : ({x, y, z} : Finset Z).map (Function.Embedding.subtype (· ∈ Z)) =
        {x.val, y.val, third blocks x.val y.val} := by
      ext u; simp [z]
    refine ⟨{x, y, z}, ⟨mem_restrictBlocks_iff.mpr
      (hmap ▸ (triple_mem_iff_third_eq hxy').mpr rfl), by simp, by simp⟩, ?_⟩
    rintro B ⟨hB, hxB, hyB⟩
    rw [mem_restrictBlocks_iff] at hB
    have hx' : x.val ∈ B.map (Function.Embedding.subtype (· ∈ Z)) :=
      mem_map.mpr ⟨x, hxB, rfl⟩
    have hy' : y.val ∈ B.map (Function.Embedding.subtype (· ∈ Z)) :=
      mem_map.mpr ⟨y, hyB, rfl⟩
    have hEq : B.map (Function.Embedding.subtype (· ∈ Z)) =
        {x.val, y.val, third blocks x.val y.val} :=
      eq_of_mem_of_mem hB ((triple_mem_iff_third_eq hxy').mpr rfl) hxy' hx' hy' (by simp) (by simp)
    exact (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ Z))).injective
      (hEq.trans hmap.symm)

/-- Restriction of `SteinerTriple.third` to a subsystem `Z` agrees with the ambient `third`. -/
@[simp, grind =] theorem coe_third_restrictBlocks (blocks : Finset (Finset X))
    [IsSteinerTriple blocks] (Z : Set X) [hZ : IsSubsystem blocks Z] (x y : Z) :
    (third (V := Z) (restrictBlocks blocks Z) x y : X) = third blocks x.val y.val := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hxy' : (x : X) ≠ (y : X) := fun h ↦ hxy (Subtype.ext h)
    let z : Z := ⟨third blocks x.val y.val, hZ.third_mem x.property y.property⟩
    have hmap : ({x, y, z} : Finset Z).map (Function.Embedding.subtype (· ∈ Z)) =
        {x.val, y.val, third blocks x.val y.val} := by
      ext u; simp [z]
    have hmem : ({x, y, z} : Finset Z) ∈ restrictBlocks blocks Z :=
      mem_restrictBlocks_iff.mpr (hmap ▸ (triple_mem_iff_third_eq hxy').mpr rfl)
    have hthird : third (V := Z) (restrictBlocks blocks Z) x y = z :=
      (triple_mem_iff_third_eq (X := Z) hxy).mp hmem
    exact congrArg Subtype.val hthird

/-- Construct `SteinerTriple.Iso` from `SteinerQuasigroup.Iso` on `third` operations. -/
def Iso.ofQuasigroupIso [DecidableEq Y] {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (g : SteinerQuasigroup.Iso (third blocks₁) (third blocks₂)) : Iso blocks₁ blocks₂ where
  toEquiv := g.toEquiv
  map_mem_iff {B} := by
    rw [mem_iff_exists_coe_third, mem_iff_exists_coe_third]
    refine ⟨?_, ?_⟩
    · rintro ⟨y₁, y₂, hy, hcoe⟩
      have hop : g.toEquiv.symm (third blocks₂ y₁ y₂) =
          third blocks₁ (g.toEquiv.symm y₁) (g.toEquiv.symm y₂) := g.symm.map_op y₁ y₂
      refine ⟨g.toEquiv.symm y₁, g.toEquiv.symm y₂, g.toEquiv.symm.injective.ne hy, ?_⟩
      rw [← hop]; ext x
      have hmem : g.toEquiv x ∈ (B.map g.toEquiv.toEmbedding : Set Y) ↔ x ∈ B := by simp
      rw [mem_coe, ← hmem, hcoe]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rcases h with h | h | h <;> simp [← h],
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    · rintro ⟨x₁, x₂, hx, hcoe⟩
      refine ⟨g.toEquiv x₁, g.toEquiv x₂, g.toEquiv.injective.ne hx, ?_⟩
      rw [← g.map_op x₁ x₂]; ext y
      have hmem : y ∈ (B.map g.toEquiv.toEmbedding : Set Y) ↔
          g.toEquiv.symm y ∈ (B : Set X) := by
        simp
      rw [hmem, hcoe]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rcases h with h | h | h <;> simp [← h],
        fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

/-- The underlying equivalence of `Iso.ofQuasigroupIso g` is `g.toEquiv`. -/
@[simp] lemma Iso.ofQuasigroupIso_toEquiv [DecidableEq Y] {blocks₁ : Finset (Finset X)}
    {blocks₂ : Finset (Finset Y)} [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (g : SteinerQuasigroup.Iso (third blocks₁) (third blocks₂)) :
    (Iso.ofQuasigroupIso g).toEquiv = g.toEquiv := rfl

/-- Equivalence between `SteinerTriple.Iso` and `SteinerQuasigroup.Iso` of `third` operations. -/
def Iso.equivQuasigroupIso [DecidableEq Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂] :
    Iso blocks₁ blocks₂ ≃ SteinerQuasigroup.Iso (third blocks₁) (third blocks₂) where
  toFun f := ⟨f.toEquiv, f.map_third⟩
  invFun := Iso.ofQuasigroupIso
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl

/-- The underlying equivalence of `Iso.equivQuasigroupIso blocks₁ blocks₂ f` is `f.toEquiv`. -/
@[simp] lemma Iso.equivQuasigroupIso_apply_toEquiv [DecidableEq Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (f : Iso blocks₁ blocks₂) :
    (Iso.equivQuasigroupIso blocks₁ blocks₂ f).toEquiv = f.toEquiv := rfl

/-- The inverse of `Iso.equivQuasigroupIso` is `Iso.ofQuasigroupIso`. -/
@[simp] lemma Iso.equivQuasigroupIso_symm_apply [DecidableEq Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂]
    (g : SteinerQuasigroup.Iso (third blocks₁) (third blocks₂)) :
    (Iso.equivQuasigroupIso blocks₁ blocks₂).symm g = Iso.ofQuasigroupIso g := rfl

/-- Binary direct product `SteinerTriple.prodBlocks` of two block families. -/
def prodBlocks [Fintype X] [Fintype Y] [DecidableEq Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) : Finset (Finset (X × Y)) :=
  SteinerQuasigroup.toBlocks (SteinerQuasigroup.prodOp (third blocks₁) (third blocks₂))

/-- Definitional unfolding of `SteinerTriple.prodBlocks`. -/
lemma prodBlocks_def [Fintype X] [Fintype Y] [DecidableEq Y] (blocks₁ : Finset (Finset X))
    (blocks₂ : Finset (Finset Y)) :
    prodBlocks blocks₁ blocks₂ =
      SteinerQuasigroup.toBlocks (SteinerQuasigroup.prodOp (third blocks₁) (third blocks₂)) :=
  rfl

/-- Direct product `prodBlocks` of two Steiner triple designs is a Steiner triple design. -/
instance instIsSteinerTripleProdBlocks [Fintype X] [Fintype Y] [DecidableEq Y]
    (blocks₁ : Finset (Finset X)) (blocks₂ : Finset (Finset Y))
    [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂] :
    IsSteinerTriple (prodBlocks blocks₁ blocks₂) := by rw [prodBlocks_def]; infer_instance

/-- The `third` operation on `prodBlocks blocks₁ blocks₂` acts componentwise. -/
@[simp, grind =] theorem third_prodBlocks [Fintype X] [Fintype Y] [DecidableEq Y]
    (blocks₁ : Finset (Finset X)) (blocks₂ : Finset (Finset Y))
    [IsSteinerTriple blocks₁] [IsSteinerTriple blocks₂] (p q : X × Y) :
    third (prodBlocks blocks₁ blocks₂) p q =
      (third blocks₁ p.1 q.1, third blocks₂ p.2 q.2) := by
  rw [prodBlocks_def, SteinerQuasigroup.third_toBlocks]; rfl

omit [DecidableEq X] in
/-- Finite indexed direct product `SteinerTriple.piBlocks` of a family of block families. -/
noncomputable def piBlocks {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (blocks : ∀ i : ι, Finset (Finset (A i))) : Finset (Finset (∀ i : ι, A i)) :=
  let _ : DecidableEq ι := Classical.decEq ι
  SteinerQuasigroup.toBlocks (SteinerQuasigroup.piOp (fun i ↦ third (blocks i)))

omit [DecidableEq X] in
/-- Definitional unfolding of `SteinerTriple.piBlocks` using an explicit `[DecidableEq ι]`. -/
lemma piBlocks_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (blocks : ∀ i : ι, Finset (Finset (A i))) :
    piBlocks blocks =
      SteinerQuasigroup.toBlocks (SteinerQuasigroup.piOp (fun i ↦ third (blocks i))) := by
  dsimp only [piBlocks]
  congr!

omit [DecidableEq X] in
/-- Finite indexed direct product `piBlocks` of Steiner triple designs is a Steiner triple
design. -/
instance instIsSteinerTriplePiBlocks {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (blocks : ∀ i : ι, Finset (Finset (A i))) [∀ i, IsSteinerTriple (blocks i)] :
    IsSteinerTriple (piBlocks blocks) := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [piBlocks_def]; infer_instance

omit [DecidableEq X] in
/-- The `third` operation on `piBlocks blocks` acts coordinatewise. -/
@[simp, grind =] theorem third_piBlocks {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (blocks : ∀ i : ι, Finset (Finset (A i))) [∀ i, IsSteinerTriple (blocks i)]
    (f g : ∀ i : ι, A i) (i : ι) :
    third (piBlocks blocks) f g i = third (blocks i) (f i) (g i) := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [piBlocks_def, SteinerQuasigroup.third_toBlocks]; rfl

/-- The `third` operation of `finThreeBlocks` on `Fin 3` is `-(a + b)`. -/
@[simp, grind =] lemma third_finThreeBlocks (a b : Fin 3) :
    third finThreeBlocks a b = -(a + b) := by
  by_cases hab : a = b
  · subst hab; revert a; decide
  · exact (triple_mem_iff_third_eq hab).mp (mem_finThreeBlocks.mpr
      ((by decide : ∀ x y : Fin 3, x ≠ y → ({x, y, -(x + y)} : Finset (Fin 3)) = {0, 1, 2})
        a b hab))

end SteinerTriple

end EquivalenceAndProducts

section HallTripleAndAffineMidpoint

/-- Mixin class for a self-distributive Steiner quasigroup operation `op : X → X → X`. -/
class IsDistributiveSteinerOp {X : Type*} (op : X → X → X) : Prop extends
    IsSteinerQuasigroupOp op where
  /-- Left self-distributivity: `op x (op y z) = op (op x y) (op x z)`. -/
  left_distrib : ∀ x y z : X, op x (op y z) = op (op x y) (op x z)

/-- Explicit characterization of `IsDistributiveSteinerOp`. -/
@[simp, grind =] lemma isDistributiveSteinerOp_iff {X : Type*} (op : X → X → X) :
    IsDistributiveSteinerOp op ↔
      IsSteinerQuasigroupOp op ∧ ∀ x y z : X, op x (op y z) = op (op x y) (op x z) :=
  ⟨fun h ↦ ⟨h.toIsSteinerQuasigroupOp, h.left_distrib⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with left_distrib := h₂ }⟩

/-- Right self-distributivity `op (op x y) z = op (op x z) (op y z)`. -/
lemma IsDistributiveSteinerOp.right_distrib {X : Type*} {op : X → X → X}
    [h : IsDistributiveSteinerOp op] (x y z : X) :
    op (op x y) z = op (op x z) (op y z) := by
  rw [h.comm (op x y) z, h.left_distrib z x y, h.comm z x, h.comm z y]

namespace SteinerQuasigroup

/-- Midpoint reflection `fun x y : M ↦ -x - y` on an additive commutative group `M`. -/
def affineMidpointOp (M : Type*) [AddCommGroup M] (x y : M) : M := -x - y

/-- Definitional unfolding of `SteinerQuasigroup.affineMidpointOp`. -/
lemma affineMidpointOp_def (M : Type*) [AddCommGroup M] :
    affineMidpointOp M = fun x y : M ↦ -x - y := rfl

/-- Evaluation of `SteinerQuasigroup.affineMidpointOp M` on a pair `x, y : M`. -/
@[simp, grind =] lemma affineMidpointOp_apply {M : Type*} [AddCommGroup M]
    (x y : M) : affineMidpointOp M x y = -x - y := rfl

private lemma neg_sub_self_of_module_zmod_three {M : Type*} [AddCommGroup M] [Module (ZMod 3) M]
    (x : M) : -x - x = x := by
  have h111 : (1 : ZMod 3) + 1 + 1 = 0 := rfl
  have h0 : ((1 : ZMod 3) + 1 + 1) • x = 0 := by rw [h111, zero_smul]
  rw [add_smul, add_smul, one_smul] at h0
  calc -x - x = -x - x + (x + x + x) := by rw [h0, add_zero]
    _ = x := by abel

/-- On `Module (ZMod 3) M`, `affineMidpointOp M` is a self-distributive Steiner quasigroup op. -/
instance instIsDistributiveSteinerOpAffineMidpoint (M : Type*) [AddCommGroup M]
    [Module (ZMod 3) M] : IsDistributiveSteinerOp (affineMidpointOp M) where
  idem := neg_sub_self_of_module_zmod_three
  comm x y := by dsimp [affineMidpointOp]; abel
  left_cancel x y := by dsimp [affineMidpointOp]; abel
  left_distrib x y z := by
    dsimp [affineMidpointOp]
    calc -x - (-y - z) = -(-x - x) - (-y - z) := by rw [neg_sub_self_of_module_zmod_three x]
      _ = -(-x - y) - (-x - z) := by abel

end SteinerQuasigroup

namespace SteinerTriple

variable {V : Type*} [DecidableEq V]

/-- A permutation `σ : V ≃ V` is the underlying equivalence of an automorphism `f : Aut blocks`
iff it preserves `SteinerTriple.third`. -/
theorem exists_aut_toEquiv_eq_iff_map_third (blocks : Finset (Finset V)) [IsSteinerTriple blocks]
    (σ : V ≃ V) :
    (∃ f : Aut blocks, f.toEquiv = σ) ↔
      ∀ x y : V, σ (third blocks x y) = third blocks (σ x) (σ y) :=
  ⟨fun ⟨f, hf⟩ x y ↦ hf ▸ f.map_third x y,
    fun h ↦ ⟨Iso.ofQuasigroupIso ⟨σ, h⟩, rfl⟩⟩

end SteinerTriple

/-- A Steiner triple design `blocks` is a *Hall triple design* (`IsHallTriple`) if every point
`x : V` is the unique fixed point of an involutory automorphism in `SteinerTriple.Aut blocks`. -/
class IsHallTriple {V : Type*} (blocks : Finset (Finset V)) : Prop extends
    IsSteinerTriple blocks where
  /-- Existence of an involutory automorphism with unique fixed point `x`. -/
  exists_involutive_aut :
    ∀ x : V, ∃ σ : SteinerTriple.Aut blocks,
      Function.Involutive σ.toEquiv ∧ ∀ y : V, σ.toEquiv y = y ↔ y = x

/-- Explicit characterization of `IsHallTriple`. -/
@[simp, grind =] lemma isHallTriple_iff {V : Type*} (blocks : Finset (Finset V)) :
    IsHallTriple blocks ↔
      IsSteinerTriple blocks ∧
        ∀ x : V, ∃ σ : SteinerTriple.Aut blocks,
          Function.Involutive σ.toEquiv ∧ ∀ y : V, σ.toEquiv y = y ↔ y = x :=
  ⟨fun h ↦ ⟨h.toIsSteinerTriple, h.exists_involutive_aut⟩,
    fun ⟨h₁, h₂⟩ ↦ { h₁ with exists_involutive_aut := h₂ }⟩

namespace SteinerTriple

variable {V : Type*} [DecidableEq V]

/-- **Hall's theorem**: `IsHallTriple blocks` iff `third blocks` is left self-distributive:
`∀ x y z, third blocks x (third blocks y z) = third blocks (third blocks x y) (third blocks x z)`.
-/
theorem isHallTriple_iff_third_distrib (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    IsHallTriple blocks ↔
      ∀ x y z : V,
        third blocks x (third blocks y z) = third blocks (third blocks x y) (third blocks x z) := by
  rw [isHallTriple_iff, and_iff_right ‹IsSteinerTriple blocks›]
  refine ⟨fun hHall x u v ↦ ?_, fun hDist x ↦ ?_⟩
  · obtain ⟨σ, hInv, hFix⟩ := hHall x
    have hmap := σ.map_third
    have hσy : ∀ y : V, σ.toEquiv y = third blocks x y := fun y ↦ by
      have hfixed : σ.toEquiv (third blocks y (σ.toEquiv y)) = third blocks y (σ.toEquiv y) := by
        rw [hmap y (σ.toEquiv y), hInv y, third_comm blocks (σ.toEquiv y) y]
      rw [← third_third_left blocks y (σ.toEquiv y), (hFix _).mp hfixed, third_comm blocks y x]
    rw [← hσy (third blocks u v), hmap u v, hσy u, hσy v]
  · let e : V ≃ V := ⟨fun y ↦ third blocks x y, fun y ↦ third blocks x y,
      third_third_left blocks x, third_third_left blocks x⟩
    exact ⟨Iso.ofQuasigroupIso ⟨e, fun u v ↦ hDist x u v⟩,
      third_third_left blocks x, fun _ ↦
        (SteinerQuasigroup.op_eq_right_iff (third blocks)).trans eq_comm⟩

/-- Affine midpoint block family on a finite additive commutative group `M` (forming an affine
Steiner and Hall triple design when `M` is a `ZMod 3`-module). -/
def affineMidpointBlocks (M : Type*) [AddCommGroup M] [Fintype M] [DecidableEq M] :
    Finset (Finset M) :=
  SteinerQuasigroup.toBlocks (SteinerQuasigroup.affineMidpointOp M)

/-- Definitional unfolding of `SteinerTriple.affineMidpointBlocks`. -/
lemma affineMidpointBlocks_def (M : Type*) [AddCommGroup M] [Fintype M] [DecidableEq M] :
    affineMidpointBlocks M = SteinerQuasigroup.toBlocks (SteinerQuasigroup.affineMidpointOp M) :=
  rfl

/-- `affineMidpointBlocks M` is a Steiner triple design. -/
instance instIsSteinerTripleAffineMidpointBlocks (M : Type*) [AddCommGroup M] [Module (ZMod 3) M]
    [Fintype M] [DecidableEq M] : IsSteinerTriple (affineMidpointBlocks M) := by
  rw [affineMidpointBlocks_def]; infer_instance

/-- The `third` operation of `affineMidpointBlocks M` is the midpoint reflection `-x - y`. -/
@[simp, grind =] lemma third_affineMidpointBlocks (M : Type*) [AddCommGroup M] [Module (ZMod 3) M]
    [Fintype M] [DecidableEq M] (x y : M) : third (affineMidpointBlocks M) x y = -x - y := by
  rw [affineMidpointBlocks_def, SteinerQuasigroup.third_toBlocks]; rfl

/-- For any finite `ZMod 3`-module `M`, `affineMidpointBlocks M` is a Hall triple design. -/
instance instIsHallTripleAffineMidpointBlocks (M : Type*) [AddCommGroup M] [Module (ZMod 3) M]
    [Fintype M] [DecidableEq M] : IsHallTriple (affineMidpointBlocks M) := by
  rw [isHallTriple_iff_third_distrib]; intro x y z
  simpa [third_affineMidpointBlocks] using
    (SteinerQuasigroup.instIsDistributiveSteinerOpAffineMidpoint M).left_distrib x y z

/-- Order-`9` positive Hall witness on `ZMod 3 × ZMod 3`. -/
instance instIsHallTripleZModThreeProd :
    IsHallTriple (affineMidpointBlocks (ZMod 3 × ZMod 3)) := inferInstance

/-- Order-`7` negative Hall witness: the Fano STS `fanoBlocks` is NOT a Hall triple design. -/
theorem not_isHallTriple_fanoBlocks : ¬ IsHallTriple fanoBlocks := by
  rw [isHallTriple_iff_third_distrib]; intro h
  have h012 := h 0 1 2
  have h12 : third fanoBlocks 1 2 = 4 :=
    (triple_mem_iff_third_eq (by decide)).mp (by rw [fanoBlocks_def]; decide)
  have h04 : third fanoBlocks 0 4 = 5 :=
    (triple_mem_iff_third_eq (by decide)).mp (by rw [fanoBlocks_def]; decide)
  have h01 : third fanoBlocks 0 1 = 3 :=
    (triple_mem_iff_third_eq (by decide)).mp (by rw [fanoBlocks_def]; decide)
  have h02 : third fanoBlocks 0 2 = 6 :=
    (triple_mem_iff_third_eq (by decide)).mp (by rw [fanoBlocks_def]; decide)
  have h36 : third fanoBlocks 3 6 = 4 :=
    (triple_mem_iff_third_eq (by decide)).mp (by rw [fanoBlocks_def]; decide)
  rw [h12, h04, h01, h02, h36] at h012; revert h012; decide

/-- Positive `[Nontrivial]` witness for `IsHallTriple` on `ZMod 3 × ZMod 3`. -/
theorem exists_nontrivial_isHallTriple :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (blocks : Finset (Finset V)),
      IsHallTriple blocks :=
  ⟨ZMod 3 × ZMod 3, inferInstance, inferInstance,
    affineMidpointBlocks (ZMod 3 × ZMod 3), inferInstance⟩

/-- Negative `[Nontrivial]` witness separating `IsHallTriple` from `IsSteinerTriple` on `Fin 7`. -/
theorem exists_nontrivial_not_isHallTriple :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (blocks : Finset (Finset V)),
      IsSteinerTriple blocks ∧ ¬ IsHallTriple blocks :=
  ⟨Fin 7, inferInstance, inferInstance, fanoBlocks, inferInstance, not_isHallTriple_fanoBlocks⟩

end SteinerTriple

end HallTripleAndAffineMidpoint
