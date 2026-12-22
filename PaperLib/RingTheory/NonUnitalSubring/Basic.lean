module

public import Mathlib.Algebra.Algebra.Subalgebra.Unitization
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.MulOpposite

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Morphisms, Opposite Subrings, Finite-Support Direct Sums, and Unital Closures

Foundational functorial, lattice-theoretic, product/direct-sum, and unitization API for bundled
non-unital subrings `NonUnitalSubring R`:

- Ambient subtype inclusions `NonUnitalSubring.subtype`, functorial subring inclusions
  `NonUnitalSubring.inclusion`, domain restrictions `NonUnitalRingHom.domRestrict`, and subring
  restrictions `NonUnitalRingHom.restrict` over arbitrary `NonUnitalNonAssocRing`s.
- Multiplicative opposite non-unital subrings `NonUnitalSubring.op` and `NonUnitalSubring.unop`,
  complete-lattice order isomorphism `NonUnitalSubring.opEquiv`, center/centralizer/closure/unital
  subring compatibility, and explicit carrier equivalences `NonUnitalSubring.addEquivOp`,
  `NonUnitalSubring.ringEquivOpMop`, and `NonUnitalSubring.mopRingEquivOp`.
- Dependent coordinate products `NonUnitalSubring.pi` and finite-support direct sum subrings
  `NonUnitalSubring.finiteSupport` inside `∀ i, R i` without decidability or finiteness assumptions,
  two-sided ambient absorption, and the `List.TFAE` unitality dichotomy over nontrivial factors.
- Additive decomposition `x = n + a` of `Subring.closure (A : Set R)`, integer-multiple avoidance
  exactness of `NonUnitalSubring.unitization`, induced isomorphisms
  `NonUnitalSubring.unitizationIntAlgEquiv` and `NonUnitalSubring.unitizationRingEquiv`, and
  separation witnesses `NonUnitalSubring.evenInt` and `NonUnitalSubring.zeroConstIntPoly`.

## Main declarations

- `NonUnitalSubring.subtype`, `NonUnitalRingHom.domRestrict`, `NonUnitalRingHom.restrict`
- `NonUnitalSubring.op`, `NonUnitalSubring.unop`, `NonUnitalSubring.opEquiv`,
  `NonUnitalSubring.addEquivOp`, `NonUnitalSubring.ringEquivOpMop`,
  `NonUnitalSubring.mopRingEquivOp`
- `NonUnitalSubring.pi`, `NonUnitalSubring.piUnivEquiv`, `NonUnitalSubring.finiteSupport`,
  `NonUnitalSubring.one_mem_finiteSupport_top_iff`, `NonUnitalSubring.finiteSupport_top_eq_top_iff`,
  `NonUnitalSubring.finiteSupport_eq_top_tfae`
- `NonUnitalSubring.mem_subringClosure_iff`, `NonUnitalSubring.unitization_injective_iff`,
  `NonUnitalSubring.unitizationIntAlgEquiv`, `NonUnitalSubring.unitizationRingEquiv`,
  `NonUnitalSubring.evenInt`, `NonUnitalSubring.zeroConstIntPoly`,
  `NonUnitalSubring.zeroConstIntPolyUnitizationEquiv`
-/

@[expose] public section

/-! ### Ambient inclusions, functorial subring inclusions, and subring restrictions -/

namespace NonUnitalSubring

section Morphisms

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- The canonical ambient non-unital ring homomorphism `A →ₙ+* R` from a non-unital subring `A`
of a non-associative non-unital ring `R` into `R`. -/
def subtype (A : NonUnitalSubring R) : A →ₙ+* R := NonUnitalSubringClass.subtype A

/-- Unfolding equation expressing `A.subtype` for a non-unital subring `A` of a non-associative
non-unital ring `R` as `NonUnitalSubringClass.subtype A`. -/
theorem subtype_def (A : NonUnitalSubring R) : A.subtype = NonUnitalSubringClass.subtype A := rfl

/-- Evaluating `A.subtype` at `x : A` returns the underlying element `(x : R)`. -/
@[simp, grind =]
theorem subtype_apply {A : NonUnitalSubring R} (x : A) : A.subtype x = (x : R) := rfl

/-- The underlying function of `A.subtype : A →ₙ+* R` is `Subtype.val`. -/
@[simp] theorem coe_subtype (A : NonUnitalSubring R) : (A.subtype : A → R) = Subtype.val := rfl

/-- The ambient inclusion `A.subtype : A →ₙ+* R` is injective for any non-unital subring `A`. -/
theorem subtype_injective (A : NonUnitalSubring R) : Function.Injective A.subtype :=
  Subtype.coe_injective

/-- The range of the ambient inclusion `A.subtype : A →ₙ+* R` is `A` itself. -/
@[simp] theorem subtype_range (A : NonUnitalSubring R) : A.subtype.range = A := range_subtype A

/-- Unfolding equation expressing `NonUnitalSubring.inclusion` as the codomain restriction of
`NonUnitalSubring.subtype`. -/
theorem inclusion_def {A B : NonUnitalSubring R} (h : A ≤ B) :
    A.inclusion h = NonUnitalRingHom.codRestrict A.subtype B fun x ↦ h x.property := rfl

/-- Coercing `A.inclusion h x : B` into the ambient ring `R` recovers `(x : R)`. -/
@[simp, grind =]
theorem coe_inclusion_apply {A B : NonUnitalSubring R} (h : A ≤ B) (x : A) :
    (A.inclusion h x : R) = (x : R) := rfl

/-- Coercing the subring inclusion `A.inclusion h : A →ₙ+* B` of non-unital subrings `A ≤ B` of a
non-associative non-unital ring `R` to a function recovers `Set.inclusion h`. -/
theorem coe_inclusion {A B : NonUnitalSubring R} (h : A ≤ B) :
    (A.inclusion h : A → B) = Set.inclusion h := rfl

/-- For `A ≤ B`, the inclusion `A.inclusion h : A →ₙ+* B` is injective. -/
theorem inclusion_injective {A B : NonUnitalSubring R} (h : A ≤ B) :
    Function.Injective (A.inclusion h) := Set.inclusion_injective h

/-- Any self-inclusion `A.inclusion h` equals `NonUnitalRingHom.id A`. -/
theorem inclusion_self {A : NonUnitalSubring R} (h : A ≤ A) :
    A.inclusion h = NonUnitalRingHom.id A := by ext; rfl

/-- The reflexive inclusion `A.inclusion le_rfl` is `NonUnitalRingHom.id A`. -/
@[simp] theorem inclusion_rfl (A : NonUnitalSubring R) :
    A.inclusion le_rfl = NonUnitalRingHom.id A := inclusion_self le_rfl

/-- Composing subring inclusions along `A ≤ B ≤ C` yields the composite inclusion `A ≤ C`. -/
@[simp] theorem inclusion_comp {A B C : NonUnitalSubring R} (hAB : A ≤ B) (hBC : B ≤ C) :
    (B.inclusion hBC).comp (A.inclusion hAB) = A.inclusion (hAB.trans hBC) := by ext; rfl

/-- Composing `B.subtype` with `A.inclusion h` recovers the ambient inclusion `A.subtype`. -/
@[simp] theorem subtype_comp_inclusion {A B : NonUnitalSubring R} (h : A ≤ B) :
    B.subtype.comp (A.inclusion h) = A.subtype := by ext; rfl

/-- For `A ≤ B`, `A.inclusion h` is surjective if and only if `B ≤ A`. -/
theorem inclusion_surjective_iff {A B : NonUnitalSubring R} (h : A ≤ B) :
    Function.Surjective (A.inclusion h) ↔ B ≤ A :=
  ⟨fun hsurj b hb ↦ by
    obtain ⟨a, ha⟩ := hsurj ⟨b, hb⟩
    have hba : (a : R) = b := congr_arg Subtype.val ha
    exact hba ▸ a.property,
  fun hBA ⟨b, hb⟩ ↦ ⟨⟨b, hBA hb⟩, rfl⟩⟩

/-- For `A ≤ B`, `A.inclusion h` is surjective if and only if `A = B`. -/
theorem inclusion_surjective_iff_eq {A B : NonUnitalSubring R} (h : A ≤ B) :
    Function.Surjective (A.inclusion h) ↔ A = B := by
  rw [inclusion_surjective_iff h]
  exact ⟨fun hBA ↦ le_antisymm h hBA, fun hAB ↦ hAB.ge⟩

end Morphisms

end NonUnitalSubring

namespace NonUnitalRingHom

section Restrict

variable {R R' R'' : Type*}
  [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing R'] [NonUnitalNonAssocRing R'']

/-- Domain restriction `f|_A : A →ₙ+* R'` of `f : R →ₙ+* R'` to a non-unital subring `A` of `R`. -/
def domRestrict (f : R →ₙ+* R') (A : NonUnitalSubring R) : A →ₙ+* R' := f.comp A.subtype

/-- Unfolding equation expressing `f.domRestrict A` as `f.comp A.subtype` over non-associative
non-unital rings. -/
theorem domRestrict_def (f : R →ₙ+* R') (A : NonUnitalSubring R) :
    f.domRestrict A = f.comp A.subtype := rfl

/-- Evaluating the domain restriction `f.domRestrict A` at `x : A` returns `f x`. -/
@[simp, grind =]
theorem domRestrict_apply (f : R →ₙ+* R') (A : NonUnitalSubring R) (x : A) :
    f.domRestrict A x = f x := rfl

/-- Restricting the identity non-unital ring homomorphism of `R` to `A` yields `A.subtype`. -/
@[simp] theorem domRestrict_id (A : NonUnitalSubring R) :
    (NonUnitalRingHom.id R).domRestrict A = A.subtype := by ext; rfl

/-- Domain restriction commutes with composition of non-unital ring homomorphisms. -/
theorem domRestrict_comp (g : R' →ₙ+* R'') (f : R →ₙ+* R') (A : NonUnitalSubring R) :
    (g.comp f).domRestrict A = g.comp (f.domRestrict A) := rfl

/-- Subring restriction `f|_{A, B} : A →ₙ+* B` of `f : R →ₙ+* R'` sending `A` into `B`. -/
def restrict (f : R →ₙ+* R') (A : NonUnitalSubring R) (B : NonUnitalSubring R')
    (h : ∀ x ∈ A, f x ∈ B) : A →ₙ+* B :=
  NonUnitalRingHom.codRestrict (f.domRestrict A) B fun x ↦ h x.val x.property

/-- Unfolding equation expressing `f.restrict A B h` as a codomain restriction of
`f.domRestrict A` over non-associative non-unital rings. -/
theorem restrict_def (f : R →ₙ+* R') (A : NonUnitalSubring R) (B : NonUnitalSubring R')
    (h : ∀ x ∈ A, f x ∈ B) :
    f.restrict A B h = NonUnitalRingHom.codRestrict (f.domRestrict A) B fun x ↦
      h x.val x.property :=
      rfl

/-- Coercing `f.restrict A B h x : B` into `R'` recovers `f x`. -/
@[simp, grind =]
theorem coe_restrict_apply (f : R →ₙ+* R') (A : NonUnitalSubring R) (B : NonUnitalSubring R')
    (h : ∀ x ∈ A, f x ∈ B) (x : A) : (f.restrict A B h x : R') = f x := rfl

/-- Composing `B.subtype` with `f.restrict A B h` recovers `f.domRestrict A`. -/
@[simp] theorem subtype_comp_restrict (f : R →ₙ+* R') (A : NonUnitalSubring R)
    (B : NonUnitalSubring R') (h : ∀ x ∈ A, f x ∈ B) :
    B.subtype.comp (f.restrict A B h) = f.domRestrict A := by ext x; rfl

/-- Restricting `NonUnitalRingHom.id R` from `A` to itself gives `NonUnitalRingHom.id A`. -/
@[simp] theorem restrict_id (A : NonUnitalSubring R)
    (h : ∀ x ∈ A, NonUnitalRingHom.id R x ∈ A := fun _ hx ↦ hx) :
    (NonUnitalRingHom.id R).restrict A A h = NonUnitalRingHom.id A := by ext x; rfl

/-- Functoriality of subring restrictions under composition: restricting `f` to `A → B` and `g` to
`B → C` and composing yields the subring restriction of `g.comp f` to `A → C`. -/
theorem restrict_comp (g : R' →ₙ+* R'') (f : R →ₙ+* R') (A : NonUnitalSubring R)
    (B : NonUnitalSubring R') (C : NonUnitalSubring R'') (hf : ∀ x ∈ A, f x ∈ B)
    (hg : ∀ y ∈ B, g y ∈ C)
    (hgf : ∀ x ∈ A, (g.comp f) x ∈ C := fun x hx ↦ hg (f x) (hf x hx)) :
    (g.restrict B C hg).comp (f.restrict A B hf) = (g.comp f).restrict A C hgf := by ext x; rfl

end Restrict

end NonUnitalRingHom

/-! ### Multiplicative opposite non-unital subrings and lattice duality -/

namespace NonUnitalSubring

section MulOpposite

variable {ι : Sort*} {R : Type*} [NonUnitalNonAssocRing R]

/-- Pull a non-unital subring `A` of `R` to its opposite non-unital subring `A.op` in `Rᵐᵒᵖ`
along `MulOpposite.unop`. -/
protected def op (A : NonUnitalSubring R) : NonUnitalSubring Rᵐᵒᵖ where
  toSubsemigroup := A.toSubsemigroup.op
  add_mem' hx hy := A.add_mem hx hy
  zero_mem' := A.zero_mem
  neg_mem' hx := A.neg_mem hx

/-- Unfolding equation for `NonUnitalSubring.op` over a non-associative non-unital ring `R`. -/
theorem op_def (A : NonUnitalSubring R) :
    A.op =
      { toSubsemigroup := A.toSubsemigroup.op
        add_mem' := fun hx hy ↦ A.add_mem hx hy
        zero_mem' := A.zero_mem
        neg_mem' := fun hx ↦ A.neg_mem hx } := rfl

/-- The carrier set of `A.op` is the preimage of `(A : Set R)` under `MulOpposite.unop`. -/
@[simp, norm_cast] theorem coe_op (A : NonUnitalSubring R) :
    ((A.op : NonUnitalSubring Rᵐᵒᵖ) : Set Rᵐᵒᵖ) = MulOpposite.unop ⁻¹' (A : Set R) := rfl

/-- An element `x : Rᵐᵒᵖ` belongs to the opposite non-unital subring `A.op` of a non-associative
non-unital ring `R` if and only if `x.unop ∈ A`. -/
@[simp, grind =]
theorem mem_op {A : NonUnitalSubring R} {x : Rᵐᵒᵖ} : x ∈ A.op ↔ x.unop ∈ A := Iff.rfl

/-- Pull a non-unital subring `B` of `Rᵐᵒᵖ` back to a non-unital subring `B.unop` of `R` along
`MulOpposite.op`. -/
protected def unop (B : NonUnitalSubring Rᵐᵒᵖ) : NonUnitalSubring R where
  toSubsemigroup := B.toSubsemigroup.unop
  add_mem' hx hy := B.add_mem hx hy
  zero_mem' := B.zero_mem
  neg_mem' hx := B.neg_mem hx

/-- Unfolding equation for `NonUnitalSubring.unop` over a non-associative non-unital ring `R`. -/
theorem unop_def (B : NonUnitalSubring Rᵐᵒᵖ) :
    B.unop =
      { toSubsemigroup := B.toSubsemigroup.unop
        add_mem' := fun hx hy ↦ B.add_mem hx hy
        zero_mem' := B.zero_mem
        neg_mem' := fun hx ↦ B.neg_mem hx } := rfl

/-- The carrier set of `B.unop` is the preimage of `(B : Set Rᵐᵒᵖ)` under `MulOpposite.op`. -/
@[simp, norm_cast] theorem coe_unop (B : NonUnitalSubring Rᵐᵒᵖ) :
    ((B.unop : NonUnitalSubring R) : Set R) = MulOpposite.op ⁻¹' (B : Set Rᵐᵒᵖ) := rfl

/-- An element `x : R` of a non-associative non-unital ring `R` belongs to `B.unop` if and only if
`MulOpposite.op x ∈ B`. -/
@[simp, grind =]
theorem mem_unop {B : NonUnitalSubring Rᵐᵒᵖ} {x : R} :
    x ∈ B.unop ↔ MulOpposite.op x ∈ B := Iff.rfl

/-- Applying `unop` after `op` recovers the original non-unital subring `A`. -/
@[simp] theorem unop_op (A : NonUnitalSubring R) : A.op.unop = A := rfl

/-- Applying `op` after `unop` recovers the original non-unital subring `B` of `Rᵐᵒᵖ`. -/
@[simp] theorem op_unop (B : NonUnitalSubring Rᵐᵒᵖ) : B.unop.op = B := rfl

/-- Adjunction rule `A.op ≤ B ↔ A ≤ B.unop` between `op` and `unop`. -/
theorem op_le_iff {A : NonUnitalSubring R} {B : NonUnitalSubring Rᵐᵒᵖ} :
    A.op ≤ B ↔ A ≤ B.unop := MulOpposite.op_surjective.forall

/-- Adjunction rule `B ≤ A.op ↔ B.unop ≤ A` between `unop` and `op`. -/
theorem le_op_iff {B : NonUnitalSubring Rᵐᵒᵖ} {A : NonUnitalSubring R} :
    B ≤ A.op ↔ B.unop ≤ A := MulOpposite.op_surjective.forall

/-- `NonUnitalSubring.op` reflects and preserves inclusion: `A₁.op ≤ A₂.op ↔ A₁ ≤ A₂`. -/
@[simp] theorem op_le_op_iff {A₁ A₂ : NonUnitalSubring R} : A₁.op ≤ A₂.op ↔ A₁ ≤ A₂ :=
  MulOpposite.op_surjective.forall

/-- `NonUnitalSubring.unop` reflects and preserves inclusion: `B₁.unop ≤ B₂.unop ↔ B₁ ≤ B₂`. -/
@[simp] theorem unop_le_unop_iff {B₁ B₂ : NonUnitalSubring Rᵐᵒᵖ} :
    B₁.unop ≤ B₂.unop ↔ B₁ ≤ B₂ := MulOpposite.unop_surjective.forall

/-- Complete-lattice order isomorphism between non-unital subrings of `R` and non-unital subrings
of the multiplicative opposite ring `Rᵐᵒᵖ`. -/
def opEquiv : NonUnitalSubring R ≃o NonUnitalSubring Rᵐᵒᵖ where
  toFun := NonUnitalSubring.op
  invFun := NonUnitalSubring.unop
  left_inv := unop_op
  right_inv := op_unop
  map_rel_iff' := op_le_op_iff

/-- Unfolding equation for `NonUnitalSubring.opEquiv` over a non-associative non-unital ring
`R`. -/
theorem opEquiv_def :
    (opEquiv : NonUnitalSubring R ≃o NonUnitalSubring Rᵐᵒᵖ) =
      { toFun := NonUnitalSubring.op
        invFun := NonUnitalSubring.unop
        left_inv := unop_op
        right_inv := op_unop
        map_rel_iff' := op_le_op_iff } := rfl

/-- Evaluating `opEquiv` at `A` yields `A.op`. -/
@[simp] theorem opEquiv_apply (A : NonUnitalSubring R) : opEquiv A = A.op := rfl

/-- Evaluating `opEquiv.symm` at `B` yields `B.unop`. -/
@[simp] theorem opEquiv_symm_apply (B : NonUnitalSubring Rᵐᵒᵖ) :
    opEquiv.symm B = B.unop := rfl

/-- `NonUnitalSubring.op` is injective. -/
theorem op_injective : Function.Injective (@NonUnitalSubring.op R _) := opEquiv.injective

/-- `NonUnitalSubring.unop` is injective. -/
theorem unop_injective : Function.Injective (@NonUnitalSubring.unop R _) := opEquiv.symm.injective

/-- Two non-unital subrings of `R` have equal opposites if and only if they are equal. -/
@[simp] theorem op_inj {A₁ A₂ : NonUnitalSubring R} :
    A₁.op = A₂.op ↔ A₁ = A₂ := opEquiv.eq_iff_eq

/-- Two non-unital subrings of `Rᵐᵒᵖ` have equal unopposites if and only if they are equal. -/
@[simp] theorem unop_inj {B₁ B₂ : NonUnitalSubring Rᵐᵒᵖ} :
    B₁.unop = B₂.unop ↔ B₁ = B₂ := opEquiv.symm.eq_iff_eq

/-- The opposite of the bottom non-unital subring `⊥` is `⊥`. -/
@[simp] theorem op_bot : (⊥ : NonUnitalSubring R).op = ⊥ := opEquiv.map_bot

/-- `A.op` equals `⊥` if and only if `A` equals `⊥`. -/
@[simp] theorem op_eq_bot {A : NonUnitalSubring R} : A.op = ⊥ ↔ A = ⊥ :=
  op_injective.eq_iff' op_bot

/-- The unopposite of the bottom non-unital subring `⊥` of `Rᵐᵒᵖ` is `⊥`. -/
@[simp] theorem unop_bot : (⊥ : NonUnitalSubring Rᵐᵒᵖ).unop = ⊥ := opEquiv.symm.map_bot

/-- `B.unop` equals `⊥` if and only if `B` equals `⊥`. -/
@[simp] theorem unop_eq_bot {B : NonUnitalSubring Rᵐᵒᵖ} : B.unop = ⊥ ↔ B = ⊥ :=
  unop_injective.eq_iff' unop_bot

/-- The opposite of the top non-unital subring `⊤` is `⊤`. -/
@[simp] theorem op_top : (⊤ : NonUnitalSubring R).op = ⊤ := rfl

/-- `A.op` equals `⊤` if and only if `A` equals `⊤`. -/
@[simp] theorem op_eq_top {A : NonUnitalSubring R} : A.op = ⊤ ↔ A = ⊤ :=
  op_injective.eq_iff' op_top

/-- The unopposite of the top non-unital subring `⊤` of `Rᵐᵒᵖ` is `⊤`. -/
@[simp] theorem unop_top : (⊤ : NonUnitalSubring Rᵐᵒᵖ).unop = ⊤ := rfl

/-- `B.unop` equals `⊤` if and only if `B` equals `⊤`. -/
@[simp] theorem unop_eq_top {B : NonUnitalSubring Rᵐᵒᵖ} : B.unop = ⊤ ↔ B = ⊤ :=
  unop_injective.eq_iff' unop_top

/-- `NonUnitalSubring.op` preserves binary joins. -/
theorem op_sup (A₁ A₂ : NonUnitalSubring R) : (A₁ ⊔ A₂).op = A₁.op ⊔ A₂.op := opEquiv.map_sup _ _

/-- `NonUnitalSubring.unop` preserves binary joins. -/
theorem unop_sup (B₁ B₂ : NonUnitalSubring Rᵐᵒᵖ) :
    (B₁ ⊔ B₂).unop = B₁.unop ⊔ B₂.unop := opEquiv.symm.map_sup _ _

/-- `NonUnitalSubring.op` preserves binary meets. -/
theorem op_inf (A₁ A₂ : NonUnitalSubring R) : (A₁ ⊓ A₂).op = A₁.op ⊓ A₂.op := rfl

/-- `NonUnitalSubring.unop` preserves binary meets. -/
theorem unop_inf (B₁ B₂ : NonUnitalSubring Rᵐᵒᵖ) : (B₁ ⊓ B₂).unop = B₁.unop ⊓ B₂.unop := rfl

/-- `NonUnitalSubring.op` commutes with arbitrary set suprema via preimage under `unop`. -/
theorem op_sSup (S : Set (NonUnitalSubring R)) : (sSup S).op = sSup (.unop ⁻¹' S) :=
  opEquiv.map_sSup_eq_sSup_symm_preimage _

/-- `NonUnitalSubring.unop` commutes with arbitrary set suprema via preimage under `op`. -/
theorem unop_sSup (S : Set (NonUnitalSubring Rᵐᵒᵖ)) : (sSup S).unop = sSup (.op ⁻¹' S) :=
  opEquiv.symm.map_sSup_eq_sSup_symm_preimage _

/-- `NonUnitalSubring.op` commutes with arbitrary set infima via preimage under `unop`. -/
theorem op_sInf (S : Set (NonUnitalSubring R)) : (sInf S).op = sInf (.unop ⁻¹' S) :=
  opEquiv.map_sInf_eq_sInf_symm_preimage _

/-- `NonUnitalSubring.unop` commutes with arbitrary set infima via preimage under `op`. -/
theorem unop_sInf (S : Set (NonUnitalSubring Rᵐᵒᵖ)) : (sInf S).unop = sInf (.op ⁻¹' S) :=
  opEquiv.symm.map_sInf_eq_sInf_symm_preimage _

/-- `NonUnitalSubring.op` preserves indexed suprema. -/
theorem op_iSup (A : ι → NonUnitalSubring R) : (⨆ i, A i).op = ⨆ i, (A i).op := opEquiv.map_iSup _

/-- `NonUnitalSubring.unop` preserves indexed suprema. -/
theorem unop_iSup (B : ι → NonUnitalSubring Rᵐᵒᵖ) :
    (⨆ i, B i).unop = ⨆ i, (B i).unop := opEquiv.symm.map_iSup _

/-- `NonUnitalSubring.op` preserves indexed infima. -/
theorem op_iInf (A : ι → NonUnitalSubring R) : (⨅ i, A i).op = ⨅ i, (A i).op := opEquiv.map_iInf _

/-- `NonUnitalSubring.unop` preserves indexed infima. -/
theorem unop_iInf (B : ι → NonUnitalSubring Rᵐᵒᵖ) :
    (⨅ i, B i).unop = ⨅ i, (B i).unop := opEquiv.symm.map_iInf _

/-- The opposite of the non-unital subring generated by `s ⊆ R` is the non-unital subring of
`Rᵐᵒᵖ` generated by `MulOpposite.unop ⁻¹' s`. -/
theorem op_closure (s : Set R) : (closure s).op = closure (MulOpposite.unop ⁻¹' s) := by
  simp_rw [closure, op_sInf, Set.preimage_ofPred_eq, coe_unop]
  congr with B
  exact MulOpposite.unop_surjective.forall

/-- The unopposite of `closure s` in `Rᵐᵒᵖ` is `closure (MulOpposite.op ⁻¹' s)` in `R`. -/
theorem unop_closure (s : Set Rᵐᵒᵖ) : (closure s).unop = closure (MulOpposite.op ⁻¹' s) := by
  rw [← op_inj, op_unop, op_closure]
  simp_rw [Set.preimage_preimage, MulOpposite.op_unop, Set.preimage_id']

/-- Taking opposites sends the center of a non-associative non-unital ring `R` to `center Rᵐᵒᵖ`. -/
@[simp] theorem op_center : (center R).op = center Rᵐᵒᵖ := by
  ext x; exact MulOpposite.unop_mem_center_iff

/-- Taking unopposites sends `center Rᵐᵒᵖ` to the center of a non-associative non-unital ring
`R`. -/
@[simp] theorem unop_center : (center Rᵐᵒᵖ).unop = center R := by
  rw [← op_inj, op_unop, op_center]

/-- Canonical additive group isomorphism `A ≃+ A.op` sending `a ↦ MulOpposite.op a`. -/
def addEquivOp (A : NonUnitalSubring R) : A ≃+ A.op where
  toEquiv := A.toSubsemigroup.equivOp
  map_add' _ _ := rfl

/-- Unfolding equation for `NonUnitalSubring.addEquivOp` over a non-associative non-unital ring
`R`. -/
theorem addEquivOp_def (A : NonUnitalSubring R) :
    A.addEquivOp = { toEquiv := A.toSubsemigroup.equivOp, map_add' := fun _ _ ↦ rfl } := rfl

/-- Coercing `A.addEquivOp x : A.op` into `Rᵐᵒᵖ` gives `MulOpposite.op (x : R)`. -/
@[simp] theorem coe_addEquivOp_apply (A : NonUnitalSubring R) (x : A) :
    (A.addEquivOp x : Rᵐᵒᵖ) = MulOpposite.op (x : R) := rfl

/-- Coercing `A.addEquivOp.symm x : A` into `R` gives `MulOpposite.unop (x : Rᵐᵒᵖ)`. -/
@[simp] theorem coe_addEquivOp_symm_apply (A : NonUnitalSubring R) (x : A.op) :
    (A.addEquivOp.symm x : R) = MulOpposite.unop (x : Rᵐᵒᵖ) := rfl

/-- Canonical ring isomorphism `A ≃+* (A.op)ᵐᵒᵖ` between `A` and the opposite ring of `A.op`. -/
def ringEquivOpMop (A : NonUnitalSubring R) : A ≃+* (A.op)ᵐᵒᵖ where
  __ := A.addEquivOp.trans MulOpposite.opAddEquiv
  map_mul' _ _ := rfl

/-- Unfolding equation for `NonUnitalSubring.ringEquivOpMop` over a non-associative non-unital
ring `R`. -/
theorem ringEquivOpMop_def (A : NonUnitalSubring R) :
    A.ringEquivOpMop =
      { A.addEquivOp.trans MulOpposite.opAddEquiv with map_mul' := fun _ _ ↦ rfl } := rfl

/-- Evaluating `A.ringEquivOpMop` at `x : A` yields `MulOpposite.op (A.addEquivOp x)`. -/
@[simp] theorem ringEquivOpMop_apply (A : NonUnitalSubring R) (x : A) :
    A.ringEquivOpMop x = MulOpposite.op (A.addEquivOp x) := rfl

/-- Evaluating `A.ringEquivOpMop.symm` at `x : (A.op)ᵐᵒᵖ` yields
`A.addEquivOp.symm (MulOpposite.unop x)`. -/
@[simp] theorem ringEquivOpMop_symm_apply (A : NonUnitalSubring R) (x : (A.op)ᵐᵒᵖ) :
    A.ringEquivOpMop.symm x = A.addEquivOp.symm (MulOpposite.unop x) := rfl

/-- Canonical ring isomorphism `Aᵐᵒᵖ ≃+* A.op` between the opposite ring of `A` and `A.op`. -/
def mopRingEquivOp (A : NonUnitalSubring R) : Aᵐᵒᵖ ≃+* A.op where
  __ := MulOpposite.opAddEquiv.symm.trans A.addEquivOp
  map_mul' _ _ := rfl

/-- Unfolding equation for `NonUnitalSubring.mopRingEquivOp` over a non-associative non-unital
ring `R`. -/
theorem mopRingEquivOp_def (A : NonUnitalSubring R) :
    A.mopRingEquivOp =
      { MulOpposite.opAddEquiv.symm.trans A.addEquivOp with map_mul' := fun _ _ ↦ rfl } := rfl

/-- Evaluating `A.mopRingEquivOp` at `x : Aᵐᵒᵖ` yields `A.addEquivOp (MulOpposite.unop x)`. -/
@[simp] theorem mopRingEquivOp_apply (A : NonUnitalSubring R) (x : Aᵐᵒᵖ) :
    A.mopRingEquivOp x = A.addEquivOp (MulOpposite.unop x) := rfl

/-- Evaluating `A.mopRingEquivOp.symm` at `x : A.op` yields
`MulOpposite.op (A.addEquivOp.symm x)`. -/
@[simp] theorem mopRingEquivOp_symm_apply (A : NonUnitalSubring R) (x : A.op) :
    A.mopRingEquivOp.symm x = MulOpposite.op (A.addEquivOp.symm x) := rfl

end MulOpposite

section MulOppositeCentralizer

variable {R : Type*} [NonUnitalRing R]

/-- Over an associative non-unital ring `R`, the opposite of `centralizer s` equals
`centralizer (MulOpposite.unop ⁻¹' s)` in `Rᵐᵒᵖ`. -/
theorem op_centralizer (s : Set R) :
    (centralizer s).op = centralizer (MulOpposite.unop ⁻¹' s) := by
  ext x
  simp only [mem_op, mem_centralizer_iff, Set.mem_preimage]
  exact ⟨fun h g hg ↦ MulOpposite.unop_injective (h g.unop hg).symm,
    fun h g hg ↦ MulOpposite.op_injective (h (MulOpposite.op g) hg).symm⟩

/-- Over an associative non-unital ring `R`, the unopposite of `centralizer s` in `Rᵐᵒᵖ` equals
`centralizer (MulOpposite.op ⁻¹' s)` in `R`. -/
theorem unop_centralizer (s : Set Rᵐᵒᵖ) :
    (centralizer s).unop = centralizer (MulOpposite.op ⁻¹' s) := by
  rw [← op_inj, op_unop, op_centralizer]
  simp_rw [Set.preimage_preimage, MulOpposite.op_unop, Set.preimage_id']

end MulOppositeCentralizer

section MulOppositeSubring

variable {R : Type*} [NonAssocRing R]

/-- Forgetting the multiplicative identity commutes with taking opposite subrings:
`S.op.toNonUnitalSubring = S.toNonUnitalSubring.op`. -/
@[simp] theorem _root_.Subring.toNonUnitalSubring_op (S : Subring R) :
    S.op.toNonUnitalSubring = S.toNonUnitalSubring.op := rfl

/-- Over a unital non-associative ring `R`, forgetting the multiplicative identity commutes with
`Subring.unop`: `S.unop.toNonUnitalSubring = S.toNonUnitalSubring.unop`. -/
@[simp] theorem _root_.Subring.toNonUnitalSubring_unop (S : Subring Rᵐᵒᵖ) :
    S.unop.toNonUnitalSubring = S.toNonUnitalSubring.unop := rfl

end MulOppositeSubring

/-! ### Dependent coordinate products and finite-support direct sum subrings -/

section PiAndFiniteSupport

variable {ι : Type*} {R : ι → Type*} [∀ i, NonUnitalNonAssocRing (R i)]

/-- Restricted coordinate product of a family `A : ∀ i, NonUnitalSubring (R i)`, consisting of
dependent tuples `f : ∀ i, R i` such that `f i ∈ A i` for every `i ∈ J`. -/
def pi (J : Set ι) (A : ∀ i, NonUnitalSubring (R i)) : NonUnitalSubring (∀ i, R i) where
  carrier := Set.pi J fun i ↦ (A i : Set (R i))
  mul_mem' hf hg i hi := (A i).mul_mem (hf i hi) (hg i hi)
  zero_mem' i _ := (A i).zero_mem
  add_mem' hf hg i hi := (A i).add_mem (hf i hi) (hg i hi)
  neg_mem' hf i hi := (A i).neg_mem (hf i hi)

/-- Unfolding equation for `NonUnitalSubring.pi` over a family of non-associative non-unital
rings `R i`. -/
theorem pi_def (J : Set ι) (A : ∀ i, NonUnitalSubring (R i)) :
    pi J A = { carrier := Set.pi J fun i ↦ (A i : Set (R i))
               mul_mem' := fun hf hg i hi ↦ (A i).mul_mem (hf i hi) (hg i hi)
               zero_mem' := fun i _ ↦ (A i).zero_mem
               add_mem' := fun hf hg i hi ↦ (A i).add_mem (hf i hi) (hg i hi)
               neg_mem' := fun hf i hi ↦ (A i).neg_mem (hf i hi) } := rfl

/-- The carrier set of `pi J A` is `Set.pi J fun i ↦ (A i : Set (R i))`. -/
@[simp, norm_cast] theorem coe_pi (J : Set ι) (A : ∀ i, NonUnitalSubring (R i)) :
    (pi J A : Set (∀ i, R i)) = Set.pi J fun i ↦ (A i : Set (R i)) := rfl

/-- A dependent tuple `f : ∀ i, R i` in a product of non-associative non-unital rings belongs to
`pi J A` if and only if `f i ∈ A i` for every `i ∈ J`. -/
@[simp, grind =]
theorem mem_pi {J : Set ι} {A : ∀ i, NonUnitalSubring (R i)} {f : ∀ i, R i} :
    f ∈ pi J A ↔ ∀ i ∈ J, f i ∈ A i := Iff.rfl

/-- Over the empty index subset `∅`, the restricted coordinate product `pi ∅ A` is `⊤`. -/
@[simp] theorem pi_empty (A : ∀ i, NonUnitalSubring (R i)) : pi ∅ A = ⊤ := by ext; simp

/-- For any index subset `J`, the coordinate product of the top subrings `⊤` is `⊤`. -/
theorem pi_top (J : Set ι) : pi J (fun i ↦ (⊤ : NonUnitalSubring (R i))) = ⊤ := by ext; simp

/-- Over `Set.univ`, the coordinate product of the top non-unital subrings `⊤` of non-associative
non-unital rings `R i` is `⊤`. -/
@[simp] theorem pi_univ_top :
    pi (Set.univ : Set ι) (fun i ↦ (⊤ : NonUnitalSubring (R i))) = ⊤ := pi_top Set.univ

/-- `NonUnitalSubring.pi` distributes over coordinatewise binary meets. -/
theorem pi_inf (J : Set ι) (A B : ∀ i, NonUnitalSubring (R i)) :
    pi J (fun i ↦ A i ⊓ B i) = pi J A ⊓ pi J B := by ext f; simp [forall_and]

/-- `NonUnitalSubring.pi J` is monotone in the family of coordinate non-unital subrings on `J`. -/
theorem pi_mono {J : Set ι} {A B : ∀ i, NonUnitalSubring (R i)} (h : ∀ i ∈ J, A i ≤ B i) :
    pi J A ≤ pi J B := fun _ hf i hi ↦ h i hi (hf i hi)

/-- `NonUnitalSubring.pi` is antitone with respect to the constraining index set `J`. -/
theorem pi_anti_set {J₁ J₂ : Set ι} (h : J₁ ⊆ J₂) (A : ∀ i, NonUnitalSubring (R i)) :
    pi J₂ A ≤ pi J₁ A := fun _ hf i hi ↦ hf i (h hi)

/-- Canonical ring isomorphism `pi Set.univ A ≃+* ∀ i, A i` given by coordinatewise subtype
restriction. -/
def piUnivEquiv (A : ∀ i, NonUnitalSubring (R i)) : pi Set.univ A ≃+* ∀ i, A i where
  toFun f i := ⟨f.val i, f.property i (Set.mem_univ i)⟩
  invFun g := ⟨fun i ↦ (g i).val, fun i _ ↦ (g i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Unfolding equation for `NonUnitalSubring.piUnivEquiv` over a family of non-associative
non-unital rings `R i`. -/
theorem piUnivEquiv_def (A : ∀ i, NonUnitalSubring (R i)) :
    piUnivEquiv A =
      { toFun := fun f i ↦ ⟨f.val i, f.property i (Set.mem_univ i)⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).val, fun i _ ↦ (g i).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl } := rfl

/-- The `i`-th coordinate of `piUnivEquiv A f` coerces to `(f : ∀ j, R j) i`. -/
@[simp] theorem coe_piUnivEquiv_apply (A : ∀ i, NonUnitalSubring (R i)) (f : pi Set.univ A)
    (i : ι) : ((piUnivEquiv A f i : A i) : R i) = (f : ∀ j, R j) i := rfl

/-- The `i`-th coordinate of `(piUnivEquiv A).symm g` coerces to `(g i : R i)`. -/
@[simp] theorem coe_piUnivEquiv_symm_apply (A : ∀ i, NonUnitalSubring (R i)) (g : ∀ i, A i)
    (i : ι) : (((piUnivEquiv A).symm g : pi Set.univ A) : ∀ j, R j) i = (g i : R i) := rfl

/-- Finite-support direct sum subring inside `∀ i, R i`, consisting of dependent tuples
`f : ∀ i, R i` with `f i ∈ A i` for all `i` and `{i : ι | f i ≠ 0}.Finite`. -/
def finiteSupport (A : ∀ i, NonUnitalSubring (R i)) : NonUnitalSubring (∀ i, R i) where
  carrier := {f : ∀ i, R i | (∀ i, f i ∈ A i) ∧ {i : ι | f i ≠ 0}.Finite}
  mul_mem' {f g} hf hg :=
    ⟨fun i ↦ (A i).mul_mem (hf.1 i) (hg.1 i),
      hf.2.subset fun i hi hfi ↦ hi (by change f i * g i = 0; rw [hfi, zero_mul])⟩
  zero_mem' := ⟨fun i ↦ (A i).zero_mem, by simp⟩
  add_mem' {f g} hf hg :=
    ⟨fun i ↦ (A i).add_mem (hf.1 i) (hg.1 i),
      (hf.2.union hg.2).subset fun i hi ↦ by
        by_cases hfi : f i = 0
        · exact Or.inr fun hgi ↦ hi (by change f i + g i = 0; rw [hfi, hgi, add_zero])
        · exact Or.inl hfi⟩
  neg_mem' {f} hf :=
    ⟨fun i ↦ (A i).neg_mem (hf.1 i),
      hf.2.subset fun i hi hfi ↦ hi (by change -(f i) = 0; rw [hfi, neg_zero])⟩

/-- The carrier set of `finiteSupport A` consists of tuples in `∀ i, R i` with coordinatewise
membership in `A i` and finite support. -/
@[simp, norm_cast] theorem coe_finiteSupport (A : ∀ i, NonUnitalSubring (R i)) :
    (finiteSupport A : Set (∀ i, R i)) =
      {f : ∀ i, R i | (∀ i, f i ∈ A i) ∧ {i : ι | f i ≠ 0}.Finite} := rfl

/-- A dependent tuple `f : ∀ i, R i` in a product of non-associative non-unital rings belongs to
`finiteSupport A` if and only if `f i ∈ A i` for all `i` and `{i : ι | f i ≠ 0}` is finite. -/
@[grind =]
theorem mem_finiteSupport_iff {A : ∀ i, NonUnitalSubring (R i)} {f : ∀ i, R i} :
    f ∈ finiteSupport A ↔ (∀ i, f i ∈ A i) ∧ {i : ι | f i ≠ 0}.Finite := Iff.rfl

/-- For non-dependent functions `f : ι → S`, membership in `finiteSupport` is equivalently
expressed via `(Function.support f).Finite`. -/
theorem mem_finiteSupport_const_iff {S : Type*} [NonUnitalNonAssocRing S]
    {A : ι → NonUnitalSubring S} {f : ι → S} :
    f ∈ finiteSupport A ↔ (∀ i, f i ∈ A i) ∧ (Function.support f).Finite := Iff.rfl

/-- Every finite-support direct sum subring `finiteSupport A` is contained in `pi Set.univ A`. -/
theorem finiteSupport_le_pi_univ (A : ∀ i, NonUnitalSubring (R i)) :
    finiteSupport A ≤ pi Set.univ A := fun _ hf i _ ↦ hf.1 i

/-- `NonUnitalSubring.finiteSupport` is monotone in the coordinate subring family `A`. -/
theorem finiteSupport_mono {A B : ∀ i, NonUnitalSubring (R i)} (h : ∀ i, A i ≤ B i) :
    finiteSupport A ≤ finiteSupport B := fun _ hf ↦ ⟨fun i ↦ h i (hf.1 i), hf.2⟩

/-- When the index type `ι` is finite, `finiteSupport A` coincides with `pi Set.univ A`. -/
theorem finiteSupport_eq_pi_univ_of_finite [Finite ι] (A : ∀ i, NonUnitalSubring (R i)) :
    finiteSupport A = pi Set.univ A :=
  le_antisymm (finiteSupport_le_pi_univ A) fun f hf ↦
    ⟨fun i ↦ hf i (Set.mem_univ i), Set.toFinite {i : ι | f i ≠ 0}⟩

/-- Left absorption of the full finite-support direct sum `finiteSupport (fun i ↦ ⊤)` under
arbitrary elements `g : ∀ i, R i` of the Cartesian product ring. -/
theorem mul_left_mem_finiteSupport_top (g : ∀ i, R i) {f : ∀ i, R i}
    (hf : f ∈ finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i)))) :
    g * f ∈ finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i))) :=
  ⟨fun _ ↦ mem_top _,
    hf.2.subset fun i hi hfi ↦ hi (by change g i * f i = 0; rw [hfi, mul_zero])⟩

/-- Right absorption of the full finite-support direct sum `finiteSupport (fun i ↦ ⊤)` under
arbitrary elements `g : ∀ i, R i` of the Cartesian product ring. -/
theorem mul_right_mem_finiteSupport_top {f : ∀ i, R i}
    (hf : f ∈ finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i)))) (g : ∀ i, R i) :
    f * g ∈ finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i))) :=
  ⟨fun _ ↦ mem_top _,
    hf.2.subset fun i hi hfi ↦ hi (by change f i * g i = 0; rw [hfi, zero_mul])⟩

end PiAndFiniteSupport

section FiniteSupportDichotomy

variable {ι : Type*} {R : ι → Type*} [∀ i, NonAssocRing (R i)] [∀ i, Nontrivial (R i)]

/-- For a family of nontrivial unital non-associative rings `R i`, `(1 : ∀ i, R i)` belongs to
`finiteSupport (fun i ↦ ⊤)` if and only if `ι` is finite. -/
theorem one_mem_finiteSupport_top_iff :
    (1 : ∀ i, R i) ∈ finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i))) ↔ Finite ι := by
  rw [mem_finiteSupport_iff]
  have hsupp : {i : ι | (1 : ∀ j, R j) i ≠ 0} = Set.univ := by ext i; simp [one_ne_zero]
  rw [hsupp, Set.finite_univ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ mem_top _, h⟩⟩

/-- For a family of nontrivial unital non-associative rings `R i`, the full finite-support direct
sum `finiteSupport (fun i ↦ ⊤)` equals `⊤` if and only if `ι` is finite. -/
theorem finiteSupport_top_eq_top_iff :
    finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i))) = ⊤ ↔ Finite ι := by
  refine ⟨fun h ↦ one_mem_finiteSupport_top_iff.mp (h ▸ mem_top (1 : ∀ i, R i)), fun h ↦ ?_⟩
  rw [finiteSupport_eq_pi_univ_of_finite, pi_univ_top]

/-- Three-way unitality dichotomy for the finite-support direct sum of nontrivial unital
non-associative rings `R i`: containing `1`, equaling the full product `⊤`, and finiteness of `ι`
are equivalent. -/
theorem finiteSupport_eq_top_tfae :
    List.TFAE
      [(1 : ∀ i, R i) ∈ finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i))),
        finiteSupport (fun i ↦ (⊤ : NonUnitalSubring (R i))) = ⊤,
        Finite ι] := by
  tfae_have 1 ↔ 3 := one_mem_finiteSupport_top_iff
  tfae_have 2 ↔ 3 := finiteSupport_top_eq_top_iff
  tfae_finish

end FiniteSupportDichotomy

/-! ### Unital closure decomposition and exactness of Dorroh `ℤ`-unitization -/

section UnitalClosureAndUnitization

variable {R : Type*} [Ring R]

/-- Additive decomposition of the unital subring closure of a non-unital subring `A` of an
associative unital ring `R`: `x ∈ Subring.closure (A : Set R)` if and only if `x = n + a` for
some `n : ℤ` and `a ∈ A`. -/
theorem mem_subringClosure_iff {A : NonUnitalSubring R} {x : R} :
    x ∈ Subring.closure (A : Set R) ↔ ∃ (n : ℤ) (a : R), a ∈ A ∧ x = n + a := by
  rw [← mem_subalgebraOfSubring, ← NonUnitalSubring.unitization_range A, AlgHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u.fst, u.snd.val, u.snd.property, ?_⟩, fun ⟨n, a, ha, hx⟩ ↦ ?_⟩
  · simpa [NonUnitalSubring.unitization_apply] using hu.symm
  · exact ⟨Unitization.mk (n, ⟨a, ha⟩), hx.symm⟩

/-- When `(1 : R) ∈ A`, `Subring.closure (A : Set R)` coincides with `A.toSubring h1`. -/
theorem subringClosure_eq_toSubring {A : NonUnitalSubring R} (h1 : (1 : R) ∈ A) :
    Subring.closure (A : Set R) = A.toSubring h1 :=
  Subring.closure_eq (A.toSubring h1)

/-- For a non-unital subring `A` of an associative unital ring `R`, `(1 : R) ∈ A` if and only if
the underlying non-unital subring of `Subring.closure (A : Set R)` equals `A`. -/
theorem one_mem_iff_subringClosure_toNonUnitalSubring_eq (A : NonUnitalSubring R) :
    (1 : R) ∈ A ↔ (Subring.closure (A : Set R)).toNonUnitalSubring = A := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ h ▸ (Subring.closure (A : Set R)).one_mem⟩
  rw [subringClosure_eq_toSubring h1, A.toSubring_toNonUnitalSubring h1]

/-- Set-level form of `one_mem_iff_subringClosure_toNonUnitalSubring_eq`: `(1 : R) ∈ A` if and
only if `(Subring.closure (A : Set R) : Set R) = (A : Set R)`. -/
theorem one_mem_iff_coe_subringClosure_eq (A : NonUnitalSubring R) :
    (1 : R) ∈ A ↔ (Subring.closure (A : Set R) : Set R) = (A : Set R) := by
  rw [one_mem_iff_subringClosure_toNonUnitalSubring_eq, ← SetLike.coe_set_eq]; rfl

/-- Necessary and sufficient integer-multiple avoidance criterion for `NonUnitalSubring.unitization`
to be injective: `Function.Injective (NonUnitalSubring.unitization A)` holds if and only if
`(n : R) ∉ A` for every nonzero integer `n : ℤ`. -/
theorem unitization_injective_iff (A : NonUnitalSubring R) :
    Function.Injective (NonUnitalSubring.unitization A) ↔
      ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A := by
  refine ⟨fun hinj n hn hnA ↦ ?_, fun hA ↦ ?_⟩
  · have hu :
        NonUnitalSubring.unitization A (Unitization.mk (n, ⟨-(n : R), A.neg_mem hnA⟩)) =
          NonUnitalSubring.unitization A 0 := by simp [NonUnitalSubring.unitization_apply]
    exact hn (congr_arg (fun z : Unitization ℤ A ↦ z.fst) (hinj hu))
  · have hzsmul := AddSubgroupClass.zsmulMemClass (S := NonUnitalSubring R) (M := R)
    refine AlgHomClass.unitization_injective' (hSRA := hzsmul) A (fun n hn ↦ ?_)
      (NonUnitalSubring.unitization A) (fun x ↦ by simp)
    simpa using hA n hn

/-- When `A` omits every nonzero integer multiple of `1`, corestricting
`NonUnitalSubring.unitization A` onto its image defines a canonical `ℤ`-algebra isomorphism
`Unitization ℤ A ≃ₐ[ℤ] subalgebraOfSubring (Subring.closure (A : Set R))`. -/
noncomputable def unitizationIntAlgEquiv (A : NonUnitalSubring R)
    (hA : ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A) :
    Unitization ℤ A ≃ₐ[ℤ] subalgebraOfSubring (Subring.closure (A : Set R)) :=
  AlgEquiv.ofBijective
    ((NonUnitalSubring.unitization A).codRestrict
      (subalgebraOfSubring (Subring.closure (A : Set R))) fun x ↦
      (NonUnitalSubring.unitization_range A).le (AlgHom.mem_range_self _ x))
    ⟨fun x y hxy ↦
      (unitization_injective_iff A).mpr hA (congr_arg Subtype.val hxy),
      fun y ↦ by
        obtain ⟨u, hu⟩ := (NonUnitalSubring.unitization_range A).ge y.property
        exact ⟨u, Subtype.ext hu⟩⟩

/-- Coercing `unitizationIntAlgEquiv A hA x` into `R` equals `(x.fst : R) + (x.snd : R)`. -/
@[simp] theorem coe_unitizationIntAlgEquiv_apply (A : NonUnitalSubring R)
    (hA : ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A) (x : Unitization ℤ A) :
    (unitizationIntAlgEquiv A hA x : R) = (x.fst : R) + (x.snd : R) := rfl

/-- Applying `(unitizationIntAlgEquiv A hA).symm` to `(n : R) + (a : R)` recovers
`Unitization.mk (n, a)`. -/
@[simp] theorem unitizationIntAlgEquiv_symm_intCast_add (A : NonUnitalSubring R)
    (hA : ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A) (n : ℤ) (a : A)
    (hy : (n : R) + (a : R) ∈ subalgebraOfSubring (Subring.closure (A : Set R))) :
    (unitizationIntAlgEquiv A hA).symm ⟨(n : R) + (a : R), hy⟩ = Unitization.mk (n, a) :=
  (unitizationIntAlgEquiv A hA).symm_apply_eq.mpr (Subtype.ext rfl)

/-- When `A` omits every nonzero integer multiple of `1`, corestricting
`NonUnitalSubring.unitization A` onto `Subring.closure (A : Set R)` defines a canonical ring
isomorphism `Unitization ℤ A ≃+* Subring.closure (A : Set R)`. -/
noncomputable def unitizationRingEquiv (A : NonUnitalSubring R)
    (hA : ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A) :
    Unitization ℤ A ≃+* Subring.closure (A : Set R) :=
  (unitizationIntAlgEquiv A hA).toRingEquiv.trans
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- Coercing `unitizationRingEquiv A hA x` into `R` equals `(x.fst : R) + (x.snd : R)`. -/
@[simp] theorem coe_unitizationRingEquiv_apply (A : NonUnitalSubring R)
    (hA : ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A) (x : Unitization ℤ A) :
    (unitizationRingEquiv A hA x : R) = (x.fst : R) + (x.snd : R) := rfl

/-- Applying `(unitizationRingEquiv A hA).symm` to `(n : R) + (a : R)` recovers
`Unitization.mk (n, a)`. -/
@[simp] theorem unitizationRingEquiv_symm_intCast_add (A : NonUnitalSubring R)
    (hA : ∀ n : ℤ, n ≠ 0 → (n : R) ∉ A) (n : ℤ) (a : A)
    (hy : (n : R) + (a : R) ∈ Subring.closure (A : Set R)) :
    (unitizationRingEquiv A hA).symm ⟨(n : R) + (a : R), hy⟩ = Unitization.mk (n, a) :=
  (unitizationRingEquiv A hA).symm_apply_eq.mpr (Subtype.ext rfl)

end UnitalClosureAndUnitization

/-! ### Separation witnesses: integer-multiple obstruction in `ℤ` vs. polynomial exactness -/

section UnitizationWitnesses

/-- The non-unital subring `2ℤ = {k : ℤ | Even k}` of even integers inside `ℤ`. -/
def evenInt : NonUnitalSubring ℤ where
  carrier := {k : ℤ | Even k}
  mul_mem' hk _ := hk.mul_right _
  zero_mem' := ⟨0, rfl⟩
  add_mem' hk hl := hk.add hl
  neg_mem' hk := hk.neg

/-- The carrier set of `NonUnitalSubring.evenInt` is `{k : ℤ | Even k}`. -/
@[simp, norm_cast] theorem coe_evenInt : (evenInt : Set ℤ) = {k : ℤ | Even k} := rfl

/-- An integer `k : ℤ` belongs to `NonUnitalSubring.evenInt` if and only if `Even k`. -/
@[simp, grind =] theorem mem_evenInt_iff {k : ℤ} : k ∈ evenInt ↔ Even k := Iff.rfl

/-- The nonzero integer `2` belongs to `NonUnitalSubring.evenInt`. -/
theorem two_mem_evenInt : (2 : ℤ) ∈ evenInt := ⟨1, rfl⟩

/-- `NonUnitalSubring.evenInt` is a nonzero non-unital subring of `ℤ`. -/
theorem evenInt_ne_bot : evenInt ≠ ⊥ := by
  intro h
  have h2 : (2 : ℤ) = 0 := mem_bot.mp (h ▸ two_mem_evenInt)
  omega

/-- The multiplicative identity `1 : ℤ` does not belong to `NonUnitalSubring.evenInt`. -/
theorem one_notMem_evenInt : (1 : ℤ) ∉ evenInt := by rintro ⟨k, hk⟩; omega

/-- `NonUnitalSubring.evenInt` is a proper non-unital subring of `ℤ`. -/
theorem evenInt_ne_top : evenInt ≠ ⊤ := fun h ↦ one_notMem_evenInt (h.symm ▸ mem_top 1)

/-- The unital subring closure of `2ℤ` inside `ℤ` is the entire ring `ℤ`. -/
theorem evenInt_subringClosure : Subring.closure (evenInt : Set ℤ) = ⊤ :=
  eq_top_iff.mpr fun m _ ↦ mem_subringClosure_iff.mpr ⟨m, 0, evenInt.zero_mem, by simp⟩

/-- Although `(1 : ℤ) ∉ evenInt`, the Dorroh `ℤ`-unitization homomorphism
`NonUnitalSubring.unitization evenInt` is not injective because `2 ∈ evenInt`. -/
theorem not_injective_unitization_evenInt :
    ¬ Function.Injective (NonUnitalSubring.unitization evenInt) := by
  rw [unitization_injective_iff]; push Not; exact ⟨2, by decide, two_mem_evenInt⟩

/-- The non-unital subring `A₀ = {P : Polynomial ℤ | P.eval 0 = 0}` of integer polynomials with
zero constant term inside `Polynomial ℤ`. -/
noncomputable def zeroConstIntPoly : NonUnitalSubring (Polynomial ℤ) where
  carrier := {P : Polynomial ℤ | P.eval 0 = 0}
  mul_mem' {P Q} hP _ := by change (P * Q).eval 0 = 0; rw [Polynomial.eval_mul, hP, zero_mul]
  zero_mem' := Polynomial.eval_zero
  add_mem' {P Q} hP hQ := by change (P + Q).eval 0 = 0; rw [Polynomial.eval_add, hP, hQ, add_zero]
  neg_mem' {P} hP := by change (-P).eval 0 = 0; rw [Polynomial.eval_neg, hP, neg_zero]

/-- The carrier set of `zeroConstIntPoly` is `{P : Polynomial ℤ | P.eval 0 = 0}`. -/
@[simp, norm_cast] theorem coe_zeroConstIntPoly :
    (zeroConstIntPoly : Set (Polynomial ℤ)) = {P : Polynomial ℤ | P.eval 0 = 0} := rfl

/-- An integer polynomial `P : Polynomial ℤ` belongs to `zeroConstIntPoly` if and only if
`P.eval 0 = 0`. -/
@[simp, grind =] theorem mem_zeroConstIntPoly_iff {P : Polynomial ℤ} :
    P ∈ zeroConstIntPoly ↔ P.eval 0 = 0 := Iff.rfl

/-- Coefficient characterization of `zeroConstIntPoly`: `P ∈ zeroConstIntPoly` if and only if its
constant coefficient `P.coeff 0` vanishes. -/
theorem mem_zeroConstIntPoly_iff_coeff_zero {P : Polynomial ℤ} :
    P ∈ zeroConstIntPoly ↔ P.coeff 0 = 0 := by
  rw [mem_zeroConstIntPoly_iff, Polynomial.coeff_zero_eq_eval_zero]

/-- The indeterminate `Polynomial.X` belongs to `NonUnitalSubring.zeroConstIntPoly`. -/
theorem X_mem_zeroConstIntPoly : (Polynomial.X : Polynomial ℤ) ∈ zeroConstIntPoly :=
  Polynomial.eval_X

/-- `NonUnitalSubring.zeroConstIntPoly` is a nonzero non-unital subring of `Polynomial ℤ`. -/
theorem zeroConstIntPoly_ne_bot : zeroConstIntPoly ≠ ⊥ :=
  fun h ↦ Polynomial.X_ne_zero (mem_bot.mp (h ▸ X_mem_zeroConstIntPoly))

/-- Every nonzero integer constant polynomial `(n : Polynomial ℤ)` (`n ≠ 0`) is omitted from
`NonUnitalSubring.zeroConstIntPoly`. -/
theorem intCast_notMem_zeroConstIntPoly {n : ℤ} (hn : n ≠ 0) :
    (n : Polynomial ℤ) ∉ zeroConstIntPoly := by
  rw [mem_zeroConstIntPoly_iff, Polynomial.eval_intCast]; exact hn

/-- The identity `1 : Polynomial ℤ` does not belong to `zeroConstIntPoly`. -/
theorem one_notMem_zeroConstIntPoly : (1 : Polynomial ℤ) ∉ zeroConstIntPoly := by simp

/-- `NonUnitalSubring.zeroConstIntPoly` is a proper non-unital subring of `Polynomial ℤ`. -/
theorem zeroConstIntPoly_ne_top : zeroConstIntPoly ≠ ⊤ :=
  fun h ↦ one_notMem_zeroConstIntPoly (h.symm ▸ mem_top 1)

/-- Subtracting `P.eval 0` sends every `P : Polynomial ℤ` into `zeroConstIntPoly`. -/
theorem sub_eval_zero_mem_zeroConstIntPoly (P : Polynomial ℤ) :
    P - ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ) ∈ zeroConstIntPoly := by simp

/-- The unital subring closure of `zeroConstIntPoly` inside `Polynomial ℤ` is `⊤`. -/
theorem zeroConstIntPoly_subringClosure :
    Subring.closure (zeroConstIntPoly : Set (Polynomial ℤ)) = ⊤ :=
  eq_top_iff.mpr fun P _ ↦
    mem_subringClosure_iff.mpr
      ⟨P.eval (0 : ℤ), P - ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ),
        sub_eval_zero_mem_zeroConstIntPoly P,
        (add_sub_cancel ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ) P).symm⟩

/-- `NonUnitalSubring.unitization zeroConstIntPoly` is injective. -/
theorem injective_unitization_zeroConstIntPoly :
    Function.Injective (NonUnitalSubring.unitization zeroConstIntPoly) :=
  (unitization_injective_iff zeroConstIntPoly).mpr fun _ hn ↦ intCast_notMem_zeroConstIntPoly hn

/-- Explicit ring isomorphism `Unitization ℤ zeroConstIntPoly ≃+* Polynomial ℤ` sending `(n, Q)`
to `n + Q` and decomposing `P : Polynomial ℤ` into `(P.eval 0, P - P.eval 0)`. -/
noncomputable def zeroConstIntPolyUnitizationEquiv :
    Unitization ℤ zeroConstIntPoly ≃+* Polynomial ℤ where
  __ := (NonUnitalSubring.unitization zeroConstIntPoly).toRingHom
  invFun P := Unitization.mk (P.eval (0 : ℤ), ⟨P - ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ),
    sub_eval_zero_mem_zeroConstIntPoly P⟩)
  left_inv u := by
    have hfst : ((u.fst : Polynomial ℤ) + (u.snd : Polynomial ℤ)).eval (0 : ℤ) = u.fst := by
      simp [mem_zeroConstIntPoly_iff.mp u.snd.property]
    refine Unitization.ext hfst (Subtype.ext ?_)
    change (u.fst : Polynomial ℤ) + (u.snd : Polynomial ℤ) -
        ((((u.fst : Polynomial ℤ) + (u.snd : Polynomial ℤ)).eval (0 : ℤ) : ℤ) : Polynomial ℤ) =
        (u.snd : Polynomial ℤ)
    rw [hfst, add_sub_cancel_left]
  right_inv P := add_sub_cancel ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ) P

/-- Evaluating `zeroConstIntPolyUnitizationEquiv` at `u` returns
`(u.fst : Polynomial ℤ) + u.snd`. -/
@[simp] theorem zeroConstIntPolyUnitizationEquiv_apply (u : Unitization ℤ zeroConstIntPoly) :
    zeroConstIntPolyUnitizationEquiv u = (u.fst : Polynomial ℤ) + (u.snd : Polynomial ℤ) := rfl

/-- Inverse formula for `zeroConstIntPolyUnitizationEquiv` decomposing `P` into its constant term
and zero-constant-term remainder. -/
theorem zeroConstIntPolyUnitizationEquiv_symm_apply (P : Polynomial ℤ) :
    zeroConstIntPolyUnitizationEquiv.symm P =
      Unitization.mk (P.eval (0 : ℤ), ⟨P - ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ),
        sub_eval_zero_mem_zeroConstIntPoly P⟩) := rfl

/-- The scalar component of `zeroConstIntPolyUnitizationEquiv.symm P` is `P.eval 0`. -/
@[simp] theorem fst_zeroConstIntPolyUnitizationEquiv_symm_apply (P : Polynomial ℤ) :
    (zeroConstIntPolyUnitizationEquiv.symm P).fst = P.eval (0 : ℤ) := rfl

/-- Coercing the `zeroConstIntPoly` component of `zeroConstIntPolyUnitizationEquiv.symm P` into
`Polynomial ℤ` gives `P - P.eval 0`. -/
@[simp] theorem coe_snd_zeroConstIntPolyUnitizationEquiv_symm_apply (P : Polynomial ℤ) :
    ((zeroConstIntPolyUnitizationEquiv.symm P).snd : Polynomial ℤ) =
      P - ((P.eval (0 : ℤ) : ℤ) : Polynomial ℤ) := rfl

end UnitizationWitnesses

end NonUnitalSubring
