module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Order.ModularLattice

/-!
# Linear Morphisms of Bounded Lattices

This file defines linear morphisms between bounded lattices, constructs their canonical kernels
and interval order isomorphisms, proves unconditional join preservation, establishes composition
and the `MonoidWithZero` structure over modular targets, analyzes idempotent endomorphisms, and
characterizes Boolean lattices among bounded modular lattices via `IsLinearMorphism`.

## Main declarations

- `PaperLib.Order.IsLinearMorphism`, `PaperLib.Order.isLinearMorphism_def`,
  `PaperLib.Order.isLinearMorphism_iff`:
  predicate characterizing functions `f : L → L'` admitting a kernel `k : L` and an order
  isomorphism `Set.Ici k ≃o Set.Iic a'` such that `f (x ⊔ k) = f x` and `e x = f x` on `Set.Ici k`.
- `PaperLib.Order.LinearMorphism`, `PaperLib.Order.LinearMorphism.mk'`,
  `PaperLib.Order.LinearMorphism.ofOrderIso`, `PaperLib.Order.LinearMorphism.ofOrderIsoTop`:
  bundled linear morphisms with `FunLike`, `@[ext]`, and canonical constructors.
- `PaperLib.Order.LinearMorphism.ker`, `PaperLib.Order.LinearMorphism.ker_spec`,
  `PaperLib.Order.LinearMorphism.apply_eq_bot_iff`,
  `PaperLib.Order.LinearMorphism.map_sup_ker`, `PaperLib.Order.LinearMorphism.eq_ker_of_iff`,
  `PaperLib.Order.LinearMorphism.ker_mk'`, `PaperLib.Order.LinearMorphism.map_bot`,
  `PaperLib.Order.LinearMorphism.monotone`, `PaperLib.Order.LinearMorphism.map_le_apply_top`,
  `PaperLib.Order.LinearMorphism.eq_zero_iff_ker_eq_top`,
  `PaperLib.Order.LinearMorphism.apply_top_eq_bot_iff_ker_eq_top`: canonical kernel API.
- `PaperLib.Order.LinearMorphism.overline`,
  `PaperLib.Order.LinearMorphism.coe_overline_apply`,
  `PaperLib.Order.LinearMorphism.apply_overline_symm`,
  `PaperLib.Order.LinearMorphism.overline_symm_mem`,
  `PaperLib.Order.LinearMorphism.overline_symm_bot`,
  `PaperLib.Order.LinearMorphism.overline_symm_top`:
  canonical interval order isomorphism `Set.Ici φ.ker ≃o Set.Iic (φ ⊤)`.
- `PaperLib.Order.LinearMorphism.map_sup`, `PaperLib.Order.LinearMorphism.map_sSup`,
  `PaperLib.Order.LinearMorphism.map_iSup`: unconditional binary and arbitrary join preservation.
- `PaperLib.Order.LinearMorphism.id`, `PaperLib.Order.LinearMorphism.comp`,
  `PaperLib.Order.LinearMorphism.ker_comp`, `PaperLib.Order.LinearMorphism.instZero`,
  `PaperLib.Order.LinearMorphism.instOne`, `PaperLib.Order.LinearMorphism.instMul`,
  `PaperLib.Order.LinearMorphism.instMonoidWithZero`:
  identity, zero, modular composition, and `MonoidWithZero` structure on endomorphisms.
- `PaperLib.Order.IsIdempotentElem.isCompl_ker_apply_top`: kernel-range splitting for idempotent
  endomorphisms on bounded modular lattices.
- `PaperLib.Order.LinearMorphism.inclusion`, `PaperLib.Order.LinearMorphism.joinProj`,
  `PaperLib.Order.LinearMorphism.ofIntervalIso`: canonical inclusion, join projection, and
  interval-iso linear morphisms.
- `PaperLib.Order.IsBooleanLattice`, `PaperLib.Order.isBooleanLattice_def`,
  `PaperLib.Order.isBooleanLattice_iff`, `PaperLib.Order.IsBooleanLattice.booleanAlgebra`,
  `PaperLib.Order.BooleanAlgebra.isBooleanLattice`,
  `PaperLib.Order.IsModularLattice.isBooleanLattice_iff_unique_isCompl`,
  `PaperLib.Order.IsModularLattice.isBooleanLattice_iff_forall_isLinearMorphism_inf`:
  Boolean lattice predicate and characterizations in bounded modular lattices.

## References

* G. Călugăreanu, *Lattice Concepts of Module Theory*, Kluwer Academic Publishers, Dordrecht,
  2000, `doi:10.1007/978-94-015-9588-9`.
* P. Crawley and R. P. Dilworth, *Algebraic Theory of Lattices*, Prentice-Hall, Englewood Cliffs,
  NJ, 1973.
* G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
* Mauricio Medina-Bárcenas, Hugo Rincón Mejía, *$\mathfrak{m}$-Baer and $\mathfrak{m}$-Rickart
  lattices*, arXiv:2204.11800 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

/-- A map `f : L → L'` between bounded lattices is a *linear morphism* if there exist a kernel
`k : L`, an upper bound `a' : L'`, and an order isomorphism `e : Set.Ici k ≃o Set.Iic a'` such
that `f (x ⊔ k) = f x` for all `x : L`, `(e x : L') = f x` on `Set.Ici k`, and `f ⊥ = ⊥`. -/
@[expose]
def IsLinearMorphism {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L']
    (f : L → L') : Prop :=
  (∃ (k : L) (a' : L'), (∀ x : L, f (x ⊔ k) = f x) ∧
    ∃ e : Set.Ici k ≃o Set.Iic a', ∀ x : Set.Ici k, (e x : L') = f x) ∧
    f ⊥ = ⊥

private theorem apply_eq_bot_iff_of_witness {L L' : Type*} [Lattice L] [Lattice L']
    [BoundedOrder L'] {f : L → L'} {k : L} {a' : L'}
    (hsup : ∀ x : L, f (x ⊔ k) = f x) (e : Set.Ici k ≃o Set.Iic a')
    (he : ∀ x : Set.Ici k, (e x : L') = f x) (x : L) :
    f x = ⊥ ↔ x ≤ k := by
  rw [← hsup x, ← he ⟨x ⊔ k, le_sup_right⟩, ← Set.Iic.coe_bot a', Subtype.coe_inj, ← map_bot e,
    e.injective.eq_iff, Subtype.ext_iff, Set.Ici.coe_bot]
  exact sup_eq_right

/-- Definitional equality for `PaperLib.Order.IsLinearMorphism`. -/
theorem isLinearMorphism_def {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L']
    [BoundedOrder L'] (f : L → L') :
    IsLinearMorphism f =
      ((∃ (k : L) (a' : L'), (∀ x : L, f (x ⊔ k) = f x) ∧
        ∃ e : Set.Ici k ≃o Set.Iic a', ∀ x : Set.Ici k, (e x : L') = f x) ∧
        f ⊥ = ⊥) :=
  rfl

/-- Characterization of `PaperLib.Order.IsLinearMorphism`. -/
@[grind =]
theorem isLinearMorphism_iff {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L']
    [BoundedOrder L'] (f : L → L') :
    IsLinearMorphism f ↔
      ∃ (k : L) (a' : L'), (∀ x : L, f (x ⊔ k) = f x) ∧
        ∃ e : Set.Ici k ≃o Set.Iic a', ∀ x : Set.Ici k, (e x : L') = f x :=
  ⟨And.left, fun ⟨k, a', hsup, e, he⟩ ↦
    ⟨⟨k, a', hsup, e, he⟩, (apply_eq_bot_iff_of_witness hsup e he ⊥).mpr bot_le⟩⟩

/-- Bundled linear morphism between bounded lattices `L` and `L'`. -/
structure LinearMorphism (L L' : Type*) [Lattice L] [BoundedOrder L]
    [Lattice L'] [BoundedOrder L'] where
  /-- The underlying function of a linear morphism. -/
  toFun : L → L'
  /-- Witness that the underlying function is a linear morphism. -/
  isLinearMorphism' : IsLinearMorphism toFun

namespace LinearMorphism

section Basic

variable {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L']

instance instFunLike : FunLike (LinearMorphism L L') L L' where
  coe := LinearMorphism.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[simp]
theorem toFun_eq_coe (φ : LinearMorphism L L') : φ.toFun = φ := rfl

@[simp, norm_cast]
theorem coe_mk (f : L → L') (hf : IsLinearMorphism f) : ⇑(mk f hf) = f := rfl

@[ext]
theorem ext {φ ψ : LinearMorphism L L'} (h : ∀ x : L, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- The coercion from `PaperLib.Order.LinearMorphism L L'` to functions `L → L'` is injective. -/
theorem coe_injective : Function.Injective (DFunLike.coe : LinearMorphism L L' → L → L') :=
  DFunLike.coe_injective

/-- Every bundled `PaperLib.Order.LinearMorphism` satisfies `PaperLib.Order.IsLinearMorphism`. -/
protected theorem isLinearMorphism (φ : LinearMorphism L L') : IsLinearMorphism φ :=
  φ.isLinearMorphism'

/-- Construct a `PaperLib.Order.LinearMorphism` from explicit kernel `k`, upper bound `a'`, join
invariance `∀ x, f (x ⊔ k) = f x`, and interval isomorphism `e : Set.Ici k ≃o Set.Iic a'`. -/
@[expose]
def mk' (f : L → L') (k : L) (a' : L') (hsup : ∀ x : L, f (x ⊔ k) = f x)
    (e : Set.Ici k ≃o Set.Iic a') (he : ∀ x : Set.Ici k, (e x : L') = f x) :
    LinearMorphism L L' where
  toFun := f
  isLinearMorphism' := (isLinearMorphism_iff f).mpr ⟨k, a', hsup, e, he⟩

@[simp, grind =]
theorem coe_mk' (f : L → L') (k : L) (a' : L') (hsup : ∀ x : L, f (x ⊔ k) = f x)
    (e : Set.Ici k ≃o Set.Iic a') (he : ∀ x : Set.Ici k, (e x : L') = f x) :
    ⇑(mk' f k a' hsup e he) = f := rfl

@[simp, grind =]
theorem mk'_apply (f : L → L') (k : L) (a' : L') (hsup : ∀ x : L, f (x ⊔ k) = f x)
    (e : Set.Ici k ≃o Set.Iic a') (he : ∀ x : Set.Ici k, (e x : L') = f x) (x : L) :
    mk' f k a' hsup e he x = f x := rfl

/-- View an order isomorphism `e : L ≃o L'` as a linear morphism with kernel `⊥`. -/
@[expose]
def ofOrderIso (e : L ≃o L') : LinearMorphism L L' :=
  mk' e ⊥ ⊤ (fun x ↦ by simp)
    { toFun := fun x ↦ ⟨e x, le_top⟩
      invFun := fun y ↦ ⟨e.symm y, bot_le⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_rel_iff' := e.map_rel_iff }
    (fun _ ↦ rfl)

@[simp, grind =]
theorem coe_ofOrderIso (e : L ≃o L') : ⇑(ofOrderIso e) = e := rfl

@[simp, grind =]
theorem ofOrderIso_apply (e : L ≃o L') (x : L) : ofOrderIso e x = e x := rfl

/-- View an order isomorphism `e : L ≃o Set.Iic a'` onto a principal lower interval as a linear
morphism `L → L'` with kernel `⊥`. -/
@[expose]
def ofOrderIsoTop (a' : L') (e : L ≃o Set.Iic a') : LinearMorphism L L' :=
  mk' (fun x ↦ (e x : L')) ⊥ a' (fun x ↦ by simp)
    { toFun := fun x ↦ e x.val
      invFun := fun y ↦ ⟨e.symm y, bot_le⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ e.apply_symm_apply y
      map_rel_iff' := e.map_rel_iff }
    (fun _ ↦ rfl)

@[simp, grind =]
theorem coe_ofOrderIsoTop (a' : L') (e : L ≃o Set.Iic a') :
    ⇑(ofOrderIsoTop a' e) = fun x ↦ (e x : L') := rfl

@[simp, grind =]
theorem ofOrderIsoTop_apply (a' : L') (e : L ≃o Set.Iic a') (x : L) :
    ofOrderIsoTop a' e x = (e x : L') := rfl

end Basic

section KernelAndOverline

variable {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L']

/-- The canonical kernel of a linear morphism `φ : LinearMorphism L L'`, characterized as the
maximum element of `{x : L | φ x = ⊥}`. -/
@[expose]
noncomputable def ker (φ : LinearMorphism L L') : L :=
  Classical.choose φ.isLinearMorphism.1

/-- Specification of the canonical kernel `PaperLib.Order.LinearMorphism.ker`. -/
theorem ker_spec (φ : LinearMorphism L L') :
    ∃ a' : L', (∀ x : L, φ (x ⊔ φ.ker) = φ x) ∧
      ∃ e : Set.Ici φ.ker ≃o Set.Iic a', ∀ x : Set.Ici φ.ker, (e x : L') = φ x :=
  Classical.choose_spec φ.isLinearMorphism.1

/-- Joining any element with `φ.ker` leaves `φ` unchanged. -/
@[grind =]
theorem map_sup_ker (φ : LinearMorphism L L') (x : L) : φ (x ⊔ φ.ker) = φ x :=
  φ.ker_spec.choose_spec.1 x

/-- Joining `φ.ker` on the left leaves `φ` unchanged. -/
theorem map_ker_sup (φ : LinearMorphism L L') (x : L) : φ (φ.ker ⊔ x) = φ x := by
  rw [sup_comm, φ.map_sup_ker]

/-- An element maps to `⊥` under `φ` if and only if it lies below `φ.ker`. -/
@[simp, grind =]
theorem apply_eq_bot_iff (φ : LinearMorphism L L') {x : L} : φ x = ⊥ ↔ x ≤ φ.ker := by
  obtain ⟨a', hsup, e, he⟩ := φ.ker_spec
  exact apply_eq_bot_iff_of_witness hsup e he x

/-- Uniqueness of the kernel: any `k` satisfying `φ x = ⊥ ↔ x ≤ k` equals `φ.ker`. -/
theorem eq_ker_of_iff (φ : LinearMorphism L L') {k : L} (hk : ∀ x : L, φ x = ⊥ ↔ x ≤ k) :
    k = φ.ker :=
  le_antisymm (φ.apply_eq_bot_iff.mp ((hk k).mpr le_rfl))
    ((hk φ.ker).mp (φ.apply_eq_bot_iff.mpr le_rfl))

/-- The kernel of `LinearMorphism.mk'` is the supplied element `k`. -/
@[simp, grind =]
theorem ker_mk' (f : L → L') (k : L) (a' : L') (hsup : ∀ x : L, f (x ⊔ k) = f x)
    (e : Set.Ici k ≃o Set.Iic a') (he : ∀ x : Set.Ici k, (e x : L') = f x) :
    (mk' f k a' hsup e he).ker = k :=
  (eq_ker_of_iff (mk' f k a' hsup e he) (apply_eq_bot_iff_of_witness hsup e he)).symm

@[simp, grind =]
theorem ker_ofOrderIso (e : L ≃o L') : (ofOrderIso e).ker = ⊥ :=
  ker_mk' _ _ _ _ _ _

@[simp, grind =]
theorem ker_ofOrderIsoTop (a' : L') (e : L ≃o Set.Iic a') :
    (ofOrderIsoTop a' e).ker = ⊥ :=
  ker_mk' _ _ _ _ _ _

/-- Every linear morphism maps its kernel to `⊥`. -/
@[simp, grind =]
theorem map_ker (φ : LinearMorphism L L') : φ φ.ker = ⊥ :=
  φ.apply_eq_bot_iff.mpr le_rfl

/-- Every linear morphism preserves the bottom element `⊥`. -/
@[grind =]
protected theorem map_bot (φ : LinearMorphism L L') : φ ⊥ = ⊥ :=
  φ.apply_eq_bot_iff.mpr bot_le

/-- Every linear morphism is monotone. -/
protected theorem monotone (φ : LinearMorphism L L') : Monotone φ := by
  obtain ⟨a', hsup, e, he⟩ := φ.ker_spec
  intro x y hxy
  rw [← hsup x, ← hsup y, ← he ⟨x ⊔ φ.ker, le_sup_right⟩, ← he ⟨y ⊔ φ.ker, le_sup_right⟩]
  exact Subtype.coe_le_coe.mpr (e.monotone (Subtype.mk_le_mk.mpr (sup_le_sup_right hxy φ.ker)))

/-- Every value `φ x` is bounded above by `φ ⊤`. -/
theorem map_le_apply_top (φ : LinearMorphism L L') (x : L) : φ x ≤ φ ⊤ :=
  φ.monotone le_top

/-- A linear morphism vanishes at `⊤` if and only if its kernel equals `⊤`. -/
theorem apply_top_eq_bot_iff_ker_eq_top (φ : LinearMorphism L L') : φ ⊤ = ⊥ ↔ φ.ker = ⊤ := by
  rw [φ.apply_eq_bot_iff, top_le_iff]

/-- The zero linear morphism sending every element to `⊥`, with kernel `⊤`. -/
instance instZero : Zero (LinearMorphism L L') where
  zero :=
    mk' (fun _ ↦ ⊥) ⊤ ⊥ (fun _ ↦ rfl)
      { toFun := fun _ ↦ ⟨⊥, le_rfl⟩
        invFun := fun _ ↦ ⟨⊤, le_rfl⟩
        left_inv := fun x ↦ Subtype.ext (top_unique x.property).symm
        right_inv := fun y ↦ Subtype.ext (bot_unique y.property).symm
        map_rel_iff' := fun {x₁ x₂} ↦
          iff_of_true le_rfl ((top_unique x₁.property).le.trans (top_unique x₂.property).ge) }
      (fun _ ↦ rfl)

@[simp]
theorem coe_zero : ⇑(0 : LinearMorphism L L') = fun _ ↦ ⊥ := rfl

@[simp]
theorem zero_apply (x : L) : (0 : LinearMorphism L L') x = ⊥ := rfl

@[simp, grind =]
theorem ker_zero : (0 : LinearMorphism L L').ker = ⊤ := by
  apply (eq_ker_of_iff (0 : LinearMorphism L L') _).symm
  intro x
  simp

/-- A linear morphism equals `0` if and only if its kernel is `⊤`. -/
theorem eq_zero_iff_ker_eq_top (φ : LinearMorphism L L') : φ = 0 ↔ φ.ker = ⊤ := by
  refine ⟨fun h ↦ by subst h; exact ker_zero, fun hk ↦ ext fun x ↦ ?_⟩
  rw [zero_apply, φ.apply_eq_bot_iff, hk]
  exact le_top

/-- Canonical order isomorphism `Set.Ici φ.ker ≃o Set.Iic (φ ⊤)` induced by `φ`. -/
@[expose]
noncomputable def overline (φ : LinearMorphism L L') : Set.Ici φ.ker ≃o Set.Iic (φ ⊤) :=
  let e := Classical.choose φ.ker_spec.choose_spec.2
  let he := Classical.choose_spec φ.ker_spec.choose_spec.2
  have ha' : φ.ker_spec.choose = φ ⊤ := by
    have hetop : (e (⊤ : Set.Ici φ.ker) : L') = φ.ker_spec.choose :=
      congrArg Subtype.val (map_top e : e (⊤ : Set.Ici φ.ker) = ⊤)
    rw [← hetop, he ⊤, Set.Ici.coe_top]
  { toFun := fun x ↦ ⟨φ x, φ.map_le_apply_top x⟩
    invFun := fun y ↦ e.symm ⟨y.val, ha'.symm ▸ y.property⟩
    left_inv := fun x ↦ by
      change e.symm ⟨φ x, ha'.symm ▸ φ.map_le_apply_top x⟩ = x
      have hx : (⟨φ x, ha'.symm ▸ φ.map_le_apply_top x⟩ : Set.Iic φ.ker_spec.choose) = e x :=
        Subtype.ext (he x).symm
      rw [hx, e.symm_apply_apply]
    right_inv := fun y ↦ by
      refine Subtype.ext ?_
      change φ (e.symm ⟨y.val, ha'.symm ▸ y.property⟩) = y.val
      rw [← he (e.symm ⟨y.val, ha'.symm ▸ y.property⟩)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y.val, ha'.symm ▸ y.property⟩)
    map_rel_iff' := fun {x₁ x₂} ↦ by
      change φ x₁ ≤ φ x₂ ↔ x₁ ≤ x₂
      rw [← he x₁, ← he x₂]
      exact e.map_rel_iff }

@[simp, grind =]
theorem coe_overline_apply (φ : LinearMorphism L L') (x : Set.Ici φ.ker) :
    (φ.overline x : L') = φ x := rfl

/-- Applying `φ` to `φ.overline.symm y` recovers the underlying element `(y : L')`. -/
@[simp, grind =]
theorem apply_overline_symm (φ : LinearMorphism L L') (y : Set.Iic (φ ⊤)) :
    φ (φ.overline.symm y) = y := by
  rw [← coe_overline_apply, φ.overline.apply_symm_apply]

/-- Every preimage `φ.overline.symm y` lies in `Set.Ici φ.ker`. -/
theorem overline_symm_mem (φ : LinearMorphism L L') (y : Set.Iic (φ ⊤)) :
    φ.ker ≤ (φ.overline.symm y : L) :=
  (φ.overline.symm y).property

/-- The inverse interval isomorphism sends `⊥` to `φ.ker`. -/
@[grind =]
theorem overline_symm_bot (φ : LinearMorphism L L') : (φ.overline.symm ⊥ : L) = φ.ker := by
  simp [map_bot]

/-- The inverse interval isomorphism sends `⊤` to `⊤`. -/
@[grind =]
theorem overline_symm_top (φ : LinearMorphism L L') : (φ.overline.symm ⊤ : L) = ⊤ := by
  simp [map_top]

end KernelAndOverline

section Joins

variable {L L' : Type*} [Lattice L] [BoundedOrder L] [Lattice L'] [BoundedOrder L']

/-- Every linear morphism preserves binary joins `⊔`. -/
@[grind =]
protected theorem map_sup (φ : LinearMorphism L L') (x y : L) : φ (x ⊔ y) = φ x ⊔ φ y := by
  let x₀ : Set.Ici φ.ker := ⟨x ⊔ φ.ker, le_sup_right⟩
  let y₀ : Set.Ici φ.ker := ⟨y ⊔ φ.ker, le_sup_right⟩
  have hxy : ((x₀ ⊔ y₀ : Set.Ici φ.ker) : L) = (x ⊔ y) ⊔ φ.ker := by
    change (x ⊔ φ.ker) ⊔ (y ⊔ φ.ker) = (x ⊔ y) ⊔ φ.ker
    ac_rfl
  calc
    φ (x ⊔ y) = φ ((x ⊔ y) ⊔ φ.ker) := (φ.map_sup_ker (x ⊔ y)).symm
    _ = φ (x₀ ⊔ y₀ : Set.Ici φ.ker) := by rw [← hxy]
    _ = (φ.overline (x₀ ⊔ y₀) : L') := (coe_overline_apply φ (x₀ ⊔ y₀)).symm
    _ = ((φ.overline x₀ ⊔ φ.overline y₀ : Set.Iic (φ ⊤)) : L') := by
      rw [SupHomClass.map_sup φ.overline x₀ y₀]
    _ = φ x ⊔ φ y := by simp [x₀, y₀, φ.map_sup_ker]

@[expose]
instance instSupBotHomClass : SupBotHomClass (LinearMorphism L L') L L' where
  map_sup φ := φ.map_sup
  map_bot φ := φ.map_bot

end Joins

section CompleteJoins

variable {L L' : Type*} [CompleteLattice L] [CompleteLattice L']

/-- Every linear morphism between complete lattices preserves arbitrary suprema `sSup`. -/
@[grind =]
protected theorem map_sSup (φ : LinearMorphism L L') (s : Set L) :
    φ (sSup s) = sSup (φ '' s) := by
  have hs_le : sSup (φ '' s) ≤ φ ⊤ :=
    sSup_le fun _ ⟨x, _, hx⟩ ↦ hx ▸ φ.map_le_apply_top x
  refine le_antisymm ?_ (sSup_le fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ φ.monotone (le_sSup hx))
  let u : Set.Iic (φ ⊤) := ⟨sSup (φ '' s), hs_le⟩
  have hs_le_v : sSup s ≤ (φ.overline.symm u : L) := by
    refine sSup_le fun x hx ↦ ?_
    have hmem : (⟨x ⊔ φ.ker, le_sup_right⟩ : Set.Ici φ.ker) ≤ φ.overline.symm u := by
      rw [OrderIso.le_symm_apply]
      refine Subtype.mk_le_mk.mpr ?_
      change φ (x ⊔ φ.ker) ≤ sSup (φ '' s)
      rw [φ.map_sup_ker]
      exact le_sSup ⟨x, hx, rfl⟩
    exact le_sup_left.trans (Subtype.coe_le_coe.mpr hmem)
  calc
    φ (sSup s) ≤ φ (φ.overline.symm u) := φ.monotone hs_le_v
    _ = sSup (φ '' s) := φ.apply_overline_symm u

/-- Every linear morphism between complete lattices preserves indexed suprema `⨆`. -/
@[grind =]
protected theorem map_iSup {ι : Sort*} (φ : LinearMorphism L L') (f : ι → L) :
    φ (⨆ i, f i) = ⨆ i, φ (f i) := by
  rw [iSup, φ.map_sSup, ← Set.range_comp]
  rfl

@[expose]
instance instsSupHomClass : sSupHomClass (LinearMorphism L L') L L' where
  map_sSup φ := φ.map_sSup

end CompleteJoins

section IdAndComp

/-- The identity linear morphism on a bounded lattice `L`. -/
@[expose]
protected def id (L : Type*) [Lattice L] [BoundedOrder L] : LinearMorphism L L :=
  ofOrderIso (OrderIso.refl L)

@[simp]
theorem coe_id (L : Type*) [Lattice L] [BoundedOrder L] :
    ⇑(LinearMorphism.id L) = _root_.id := rfl

@[simp]
theorem id_apply {L : Type*} [Lattice L] [BoundedOrder L] (x : L) :
    LinearMorphism.id L x = x := rfl

@[simp, grind =]
theorem ker_id (L : Type*) [Lattice L] [BoundedOrder L] :
    (LinearMorphism.id L).ker = ⊥ := by
  apply (eq_ker_of_iff (LinearMorphism.id L) _).symm
  intro x
  simp

section Comp

variable {L L' L'' : Type*} [Lattice L] [BoundedOrder L]
  [Lattice L'] [BoundedOrder L'] [IsModularLattice L']
  [Lattice L''] [BoundedOrder L'']

/-- Composition of linear morphisms across a modular intermediate lattice `L'` preserves the
`PaperLib.Order.IsLinearMorphism` property. -/
theorem isLinearMorphism_comp (ψ : LinearMorphism L' L'') (φ : LinearMorphism L L') :
    IsLinearMorphism (ψ ∘ φ) := by
  let k : L := (φ.overline.symm ⟨ψ.ker ⊓ φ ⊤, inf_le_right⟩ : L)
  let e₁ : Set.Ici k ≃o Set.Icc (φ ⊤ ⊓ ψ.ker) (φ ⊤) :=
    { toFun := fun x ↦ ⟨φ x, by
        have hk : φ.ker ≤ k := φ.overline_symm_mem _
        have hle : (⟨k, hk⟩ : Set.Ici φ.ker) ≤ ⟨x.val, hk.trans x.property⟩ :=
          Subtype.mk_le_mk.mpr x.property
        have hfa : ψ.ker ⊓ φ ⊤ ≤ φ x := by
          have h := φ.overline.monotone hle
          change (φ.overline ⟨k, hk⟩ : L') ≤ (φ.overline ⟨x.val, hk.trans x.property⟩ : L') at h
          rw [coe_overline_apply, coe_overline_apply, φ.apply_overline_symm] at h
          exact h
        exact ⟨inf_comm (φ ⊤) ψ.ker ▸ hfa, φ.map_le_apply_top x.val⟩⟩
      invFun := fun y ↦ ⟨φ.overline.symm ⟨y.val, y.property.2⟩, by
        have hle : (⟨ψ.ker ⊓ φ ⊤, inf_le_right⟩ : Set.Iic (φ ⊤)) ≤ ⟨y.val, y.property.2⟩ :=
          Subtype.mk_le_mk.mpr (inf_comm (φ ⊤) ψ.ker ▸ y.property.1)
        exact φ.overline.symm.monotone hle⟩
      left_inv := fun x ↦ by
        refine Subtype.ext ?_
        have hk : φ.ker ≤ k := φ.overline_symm_mem _
        have hx : (⟨φ x, φ.map_le_apply_top x.val⟩ : Set.Iic (φ ⊤)) =
            φ.overline ⟨x.val, hk.trans x.property⟩ := rfl
        change (φ.overline.symm ⟨φ x, φ.map_le_apply_top x.val⟩ : L) = x.val
        rw [hx]
        exact congrArg Subtype.val (φ.overline.symm_apply_apply ⟨x.val, hk.trans x.property⟩)
      right_inv := fun y ↦ Subtype.ext (φ.apply_overline_symm ⟨y.val, y.property.2⟩)
      map_rel_iff' := fun {x₁ x₂} ↦ by
        have hk : φ.ker ≤ k := φ.overline_symm_mem _
        exact φ.overline.map_rel_iff (a := (⟨x₁.val, hk.trans x₁.property⟩ : Set.Ici φ.ker))
          (b := ⟨x₂.val, hk.trans x₂.property⟩) }
  let e₂ : Set.Icc (φ ⊤ ⊓ ψ.ker) (φ ⊤) ≃o Set.Icc ψ.ker (φ ⊤ ⊔ ψ.ker) :=
    infIccOrderIsoIccSup (φ ⊤) ψ.ker
  let e₃ : Set.Icc ψ.ker (φ ⊤ ⊔ ψ.ker) ≃o Set.Iic (ψ (φ ⊤)) :=
    { toFun := fun z ↦ ⟨ψ z.val, by
        rw [← ψ.map_sup_ker (φ ⊤)]
        exact ψ.monotone z.property.2⟩
      invFun := fun w ↦
        ⟨ψ.overline.symm ⟨w.val, w.property.trans (ψ.map_le_apply_top (φ ⊤))⟩,
          ψ.overline_symm_mem _, by
          have hw : (⟨w.val, w.property.trans (ψ.map_le_apply_top (φ ⊤))⟩ : Set.Iic (ψ ⊤)) ≤
              ψ.overline ⟨φ ⊤ ⊔ ψ.ker, le_sup_right⟩ := by
            refine Subtype.mk_le_mk.mpr ?_
            change w.val ≤ (ψ.overline ⟨φ ⊤ ⊔ ψ.ker, le_sup_right⟩ : L'')
            rw [coe_overline_apply, ψ.map_sup_ker]
            exact w.property
          exact (OrderIso.symm_apply_le ψ.overline).mpr hw⟩
      left_inv := fun z ↦ by
        refine Subtype.ext ?_
        have hz : (⟨ψ z.val, (ψ.monotone (z.property.2.trans_eq (by rfl))).trans_eq
            (ψ.map_sup_ker (φ ⊤)) |>.trans (ψ.map_le_apply_top (φ ⊤))⟩ : Set.Iic (ψ ⊤)) =
            ψ.overline ⟨z.val, z.property.1⟩ := rfl
        change (ψ.overline.symm ⟨ψ z.val, _⟩ : L') = z.val
        rw [hz]
        exact congrArg Subtype.val (ψ.overline.symm_apply_apply ⟨z.val, z.property.1⟩)
      right_inv := fun w ↦ Subtype.ext (ψ.apply_overline_symm _)
      map_rel_iff' := fun {z₁ z₂} ↦
        ψ.overline.map_rel_iff (a := (⟨z₁.val, z₁.property.1⟩ : Set.Ici ψ.ker)) (b :=
          ⟨z₂.val, z₂.property.1⟩) }
  refine (isLinearMorphism_iff (ψ ∘ φ)).mpr
    ⟨k, ψ (φ ⊤), fun x ↦ ?_, (e₁.trans e₂).trans e₃, fun x ↦ ?_⟩
  · change ψ (φ (x ⊔ k)) = ψ (φ x)
    rw [φ.map_sup, φ.apply_overline_symm, ψ.map_sup,
      ψ.apply_eq_bot_iff.mpr inf_le_left, sup_bot_eq]
  · change ψ (φ x ⊔ ψ.ker) = ψ (φ x)
    exact ψ.map_sup_ker (φ x)

/-- Composition of linear morphisms across a modular intermediate lattice `L'`. -/
@[expose]
def comp (ψ : LinearMorphism L' L'') (φ : LinearMorphism L L') :
    LinearMorphism L L'' where
  toFun := ψ ∘ φ
  isLinearMorphism' := isLinearMorphism_comp ψ φ

@[simp]
theorem coe_comp (ψ : LinearMorphism L' L'') (φ : LinearMorphism L L') :
    ⇑(ψ.comp φ) = ψ ∘ φ := rfl

@[simp]
theorem comp_apply (ψ : LinearMorphism L' L'') (φ : LinearMorphism L L') (x : L) :
    (ψ.comp φ) x = ψ (φ x) := rfl

@[simp, grind =]
theorem ker_comp (ψ : LinearMorphism L' L'') (φ : LinearMorphism L L') :
    (ψ.comp φ).ker = (φ.overline.symm ⟨ψ.ker ⊓ φ ⊤, inf_le_right⟩ : L) := by
  apply (eq_ker_of_iff (ψ.comp φ) _).symm
  intro x
  rw [comp_apply, ψ.apply_eq_bot_iff, ← φ.map_sup_ker x]
  have htop : φ (x ⊔ φ.ker) ≤ φ ⊤ := φ.map_le_apply_top _
  have hsub : φ (x ⊔ φ.ker) ≤ ψ.ker ↔
      (⟨φ (x ⊔ φ.ker), htop⟩ : Set.Iic (φ ⊤)) ≤ ⟨ψ.ker ⊓ φ ⊤, inf_le_right⟩ := by
    change φ (x ⊔ φ.ker) ≤ ψ.ker ↔ φ (x ⊔ φ.ker) ≤ ψ.ker ⊓ φ ⊤
    rw [le_inf_iff, and_iff_left htop]
  have hbar : (⟨φ (x ⊔ φ.ker), htop⟩ : Set.Iic (φ ⊤)) =
      φ.overline ⟨x ⊔ φ.ker, le_sup_right⟩ := rfl
  rw [hsub, hbar, ← OrderIso.le_symm_apply]
  refine ⟨fun h ↦ le_sup_left.trans (Subtype.coe_le_coe.mpr h), fun h ↦ ?_⟩
  exact Subtype.mk_le_mk.mpr (sup_le h (φ.overline_symm_mem _))

@[simp]
theorem id_comp (φ : LinearMorphism L L') : (LinearMorphism.id L').comp φ = φ :=
  ext fun _ ↦ rfl

@[simp]
theorem zero_comp (φ : LinearMorphism L L') : (0 : LinearMorphism L' L'').comp φ = 0 :=
  ext fun _ ↦ rfl

@[simp]
theorem comp_zero (ψ : LinearMorphism L' L'') : ψ.comp (0 : LinearMorphism L L') = 0 :=
  ext fun _ ↦ ψ.map_bot

end Comp

@[simp]
theorem comp_id {L L' : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [Lattice L'] [BoundedOrder L'] (φ : LinearMorphism L L') :
    φ.comp (LinearMorphism.id L) = φ :=
  ext fun _ ↦ rfl

theorem comp_assoc {L L' L'' L''' : Type*}
    [Lattice L] [BoundedOrder L]
    [Lattice L'] [BoundedOrder L'] [IsModularLattice L']
    [Lattice L''] [BoundedOrder L''] [IsModularLattice L'']
    [Lattice L'''] [BoundedOrder L''']
    (χ : LinearMorphism L'' L''') (ψ : LinearMorphism L' L'') (φ : LinearMorphism L L') :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  ext fun _ ↦ rfl

end IdAndComp

section EndMonoid

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance instOne : One (LinearMorphism L L) where
  one := LinearMorphism.id L

/-- Definitional equality for `1 : LinearMorphism L L`. -/
theorem one_def : (1 : LinearMorphism L L) = LinearMorphism.id L := rfl

@[simp]
theorem coe_one : ⇑(1 : LinearMorphism L L) = _root_.id := rfl

@[simp]
theorem one_apply (x : L) : (1 : LinearMorphism L L) x = x := rfl

@[simp, grind =]
theorem ker_one : (1 : LinearMorphism L L).ker = ⊥ :=
  ker_id L

variable [IsModularLattice L]

instance instMul : Mul (LinearMorphism L L) where
  mul := LinearMorphism.comp

/-- Definitional equality for multiplication on `LinearMorphism L L`. -/
theorem mul_def (ψ φ : LinearMorphism L L) : ψ * φ = ψ.comp φ := rfl

@[simp]
theorem coe_mul (ψ φ : LinearMorphism L L) : ⇑(ψ * φ) = ψ ∘ φ := rfl

@[simp]
theorem mul_apply (ψ φ : LinearMorphism L L) (x : L) : (ψ * φ) x = ψ (φ x) := rfl

@[simp, grind =]
theorem ker_mul (ψ φ : LinearMorphism L L) :
    (ψ * φ).ker = (φ.overline.symm ⟨ψ.ker ⊓ φ ⊤, inf_le_right⟩ : L) :=
  ker_comp ψ φ

instance instMonoidWithZero : MonoidWithZero (LinearMorphism L L) where
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  zero_mul _ := ext fun _ ↦ rfl
  mul_zero φ := ext fun x ↦ by simp

end EndMonoid

end LinearMorphism

section Idempotent

/-- For an idempotent linear endomorphism `φ` of a bounded modular lattice `L`, the kernel
`φ.ker` and range top `φ ⊤` are complementary. -/
theorem IsIdempotentElem.isCompl_ker_apply_top {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {φ : LinearMorphism L L} (hφ : IsIdempotentElem φ) :
    IsCompl φ.ker (φ ⊤) := by
  have hidem : ∀ x : L, φ (φ x) = φ x := fun x ↦ by
    change (φ * φ) x = φ x
    rw [hφ.eq]
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · let z : L := φ.ker ⊓ φ ⊤
    let w : L := (φ.overline.symm ⟨z, inf_le_right⟩ : L)
    have hzw : φ w = z := φ.apply_overline_symm ⟨z, inf_le_right⟩
    calc
      φ.ker ⊓ φ ⊤ = z := rfl
      _ = φ w := hzw.symm
      _ = φ (φ w) := (hidem w).symm
      _ = φ z := by rw [hzw]
      _ = ⊥ := φ.apply_eq_bot_iff.mpr inf_le_left
  · have heq : φ.overline ⟨φ.ker ⊔ φ ⊤, le_sup_left⟩ = φ.overline ⟨⊤, le_top⟩ := by
      refine Subtype.ext ?_
      simp [φ.map_ker_sup, hidem ⊤]
    exact congrArg Subtype.val (φ.overline.injective heq)

end Idempotent

namespace LinearMorphism

section Canonical

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The canonical inclusion `Set.Iic x → L` as a linear morphism with kernel `⊥`. -/
@[expose]
def inclusion (x : L) : LinearMorphism (Set.Iic x) L :=
  mk' Subtype.val ⊥ x (fun _ ↦ by simp)
    { toFun := fun u ↦ ⟨u.val.val, u.val.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property⟩, bot_le⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
    (fun _ ↦ rfl)

@[simp, grind =]
theorem inclusion_apply (x : L) (u : Set.Iic x) : inclusion x u = u := rfl

@[simp, grind =]
theorem ker_inclusion (x : L) : (inclusion x).ker = ⊥ :=
  ker_mk' _ _ _ _ _ _

@[grind =]
theorem inclusion_apply_top (x : L) : inclusion x ⊤ = x := rfl

/-- The canonical join projection `y ↦ a ⊔ y` from `L` onto `Set.Ici a` as a linear morphism with
kernel `a`. -/
@[expose]
def joinProj (a : L) : LinearMorphism L (Set.Ici a) :=
  mk' (fun y ↦ ⟨a ⊔ y, le_sup_left⟩) a ⊤
    (fun y ↦ Subtype.ext (by simp; ac_rfl))
    { toFun := fun u ↦ ⟨u, le_top⟩
      invFun := fun v ↦ v.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
    (fun u ↦ Subtype.ext (sup_eq_right.mpr u.property).symm)

@[simp, grind =]
theorem joinProj_apply (a y : L) : joinProj a y = ⟨a ⊔ y, le_sup_left⟩ := rfl

@[simp, grind =]
theorem ker_joinProj (a : L) : (joinProj a).ker = a :=
  ker_mk' _ _ _ _ _ _

@[grind =]
theorem joinProj_apply_top (a : L) : joinProj a ⊤ = ⊤ := by
  simp

/-- The linear endomorphism `L → L` induced by an interval isomorphism
`θ : Set.Ici a ≃o Set.Iic x`, sending `y ↦ θ ⟨a ⊔ y, le_sup_left⟩`. -/
@[expose]
def ofIntervalIso (a x : L) (θ : Set.Ici a ≃o Set.Iic x) : LinearMorphism L L :=
  mk' (fun y ↦ (θ ⟨a ⊔ y, le_sup_left⟩ : L)) a x
    (fun y ↦ congrArg (fun z ↦ (θ z : L)) (Subtype.ext (by
      change a ⊔ (y ⊔ a) = a ⊔ y
      rw [sup_left_comm, sup_idem, sup_comm])))
    θ
    (fun u ↦ congrArg (fun z ↦ (θ z : L)) (Subtype.ext (sup_eq_right.mpr u.property).symm))

@[simp, grind =]
theorem ofIntervalIso_apply (a x : L) (θ : Set.Ici a ≃o Set.Iic x) (y : L) :
    ofIntervalIso a x θ y = θ ⟨a ⊔ y, le_sup_left⟩ := rfl

@[simp, grind =]
theorem ker_ofIntervalIso (a x : L) (θ : Set.Ici a ≃o Set.Iic x) :
    (ofIntervalIso a x θ).ker = a :=
  ker_mk' _ _ _ _ _ _

@[grind =]
theorem ofIntervalIso_apply_top (a x : L) (θ : Set.Ici a ≃o Set.Iic x) :
    ofIntervalIso a x θ ⊤ = x := by
  have htop : (⟨a ⊔ ⊤, le_sup_left⟩ : Set.Ici a) = ⊤ := Subtype.ext (sup_top_eq a)
  rw [ofIntervalIso_apply, htop, map_top θ]
  rfl

end Canonical

end LinearMorphism

section BooleanCharacterization

/-- A bounded lattice `L` is *Boolean* if it is complemented and satisfies the meet-over-join
distributive law `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
@[expose]
def IsBooleanLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  ComplementedLattice L ∧ ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

/-- Definitional equality for `PaperLib.Order.IsBooleanLattice`. -/
theorem isBooleanLattice_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsBooleanLattice L =
      (ComplementedLattice L ∧ ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) :=
  rfl

/-- Characterization of `PaperLib.Order.IsBooleanLattice`. -/
@[grind =]
theorem isBooleanLattice_iff (L : Type*) [Lattice L] [BoundedOrder L] :
    IsBooleanLattice L ↔
      ComplementedLattice L ∧ ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  Iff.rfl

/-- Construct a `BooleanAlgebra` structure from `PaperLib.Order.IsBooleanLattice` via
`DistribLattice.booleanAlgebraOfComplemented`. -/
@[expose, instance_reducible]
noncomputable def IsBooleanLattice.booleanAlgebra {L : Type*} [Lattice L] [BoundedOrder L]
    (hL : IsBooleanLattice L) : BooleanAlgebra L :=
  let dl : DistribLattice L :=
    { ‹Lattice L› with
      le_sup_inf := fun x y z ↦ le_of_eq <| by
        have hzx : z ⊓ x ≤ x := inf_le_right
        rw [hL.2 (x ⊔ y) x z, inf_eq_right.mpr le_sup_left, inf_comm (x ⊔ y) z, hL.2 z x y,
          ← sup_assoc, sup_eq_left.mpr hzx, inf_comm z y] }
  let _ : ComplementedLattice L := hL.1
  @DistribLattice.booleanAlgebraOfComplemented L dl _ hL.1

/-- Every `BooleanAlgebra` satisfies `PaperLib.Order.IsBooleanLattice`. -/
theorem BooleanAlgebra.isBooleanLattice (L : Type*) [BooleanAlgebra L] :
    IsBooleanLattice L :=
  ⟨inferInstance, fun x y z ↦ inf_sup_left x y z⟩

/-- A complemented bounded modular lattice is Boolean if and only if every element has a unique
complement. -/
theorem IsModularLattice.isBooleanLattice_iff_unique_isCompl {L : Type*} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] :
    IsBooleanLattice L ↔ ComplementedLattice L ∧ ∀ a : L, ∃! b : L, IsCompl a b := by
  constructor
  · intro hL
    refine ⟨hL.1, fun a ↦ ?_⟩
    let _ : ComplementedLattice L := hL.1
    obtain ⟨b, hb⟩ := exists_isCompl a
    refine ⟨b, hb, fun b' hb' ↦ ?_⟩
    have h1 : b' = b' ⊓ b := by
      calc
        b' = b' ⊓ (a ⊔ b) := by rw [hb.sup_eq_top, inf_top_eq]
        _ = (b' ⊓ a) ⊔ (b' ⊓ b) := hL.2 b' a b
        _ = b' ⊓ b := by rw [hb'.symm.inf_eq_bot, bot_sup_eq]
    have h2 : b = b' ⊓ b := by
      calc
        b = b ⊓ (a ⊔ b') := by rw [hb'.sup_eq_top, inf_top_eq]
        _ = (b ⊓ a) ⊔ (b ⊓ b') := hL.2 b a b'
        _ = b' ⊓ b := by rw [hb.symm.inf_eq_bot, bot_sup_eq, inf_comm]
    exact h1.trans h2.symm
  · rintro ⟨hcomp, huniq⟩
    refine ⟨hcomp, fun x y z ↦ le_antisymm ?_ (le_inf (sup_le inf_le_left inf_le_left)
      (sup_le_sup inf_le_right inf_le_right))⟩
    let u := x ⊓ (y ⊔ z)
    let v := (x ⊓ y) ⊔ (x ⊓ z)
    have hvu : v ≤ u :=
      le_inf (sup_le inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
    obtain ⟨w, hvw, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq hvu
    have hwu : w ≤ u := le_sup_right.trans_eq hsup
    have hdisj (a a' : L) (ha : IsCompl a a') (b : L) (hab : Disjoint a b) : b ≤ a' := by
      obtain ⟨b', hb', hcomp'⟩ := hab.symm.exists_isCompl
      exact ((huniq a).unique hcomp'.symm ha) ▸ hb'
    have hwy : Disjoint w y := disjoint_iff.mpr <| le_bot_iff.mp <| by
      calc
        w ⊓ y ≤ w ⊓ v := le_inf inf_le_left (le_sup_of_le_left (le_inf (inf_le_left.trans
          (hwu.trans inf_le_left)) inf_le_right))
        _ = ⊥ := hvw.symm.eq_bot
    have hwz : Disjoint w z := disjoint_iff.mpr <| le_bot_iff.mp <| by
      calc
        w ⊓ z ≤ w ⊓ v := le_inf inf_le_left (le_sup_of_le_right (le_inf (inf_le_left.trans
          (hwu.trans inf_le_left)) inf_le_right))
        _ = ⊥ := hvw.symm.eq_bot
    obtain ⟨w', hw'⟩ := exists_isCompl w
    have hle_w' : y ⊔ z ≤ w' := sup_le (hdisj w w' hw' y hwy) (hdisj w w' hw' z hwz)
    have hw_bot : w = ⊥ := le_bot_iff.mp <| by
      calc
        w = w ⊓ (y ⊔ z) := (inf_eq_left.mpr (hwu.trans inf_le_right)).symm
        _ ≤ w ⊓ w' := inf_le_inf_left w hle_w'
        _ = ⊥ := hw'.inf_eq_bot
    exact le_of_eq <| calc
      x ⊓ (y ⊔ z) = u := rfl
      _ = v ⊔ w := hsup.symm
      _ = (x ⊓ y) ⊔ (x ⊓ z) := by rw [hw_bot, sup_bot_eq]

/-- A bounded modular lattice `L` is Boolean if and only if every meet translation `x ↦ a ⊓ x` is
a linear morphism. -/
theorem IsModularLattice.isBooleanLattice_iff_forall_isLinearMorphism_inf {L : Type*}
    [Lattice L] [BoundedOrder L] [IsModularLattice L] :
    IsBooleanLattice L ↔ ∀ a : L, IsLinearMorphism (fun x : L ↦ a ⊓ x) := by
  constructor
  · intro hL a
    let _ : ComplementedLattice L := hL.1
    obtain ⟨b, hb⟩ := exists_isCompl a
    refine (isLinearMorphism_iff _).mpr ⟨b, a, fun x ↦ ?_, hb.IicOrderIsoIci.symm, fun x ↦ rfl⟩
    rw [hL.2 a x b, hb.inf_eq_bot, sup_bot_eq]
  · intro hmorph
    refine ⟨⟨fun a ↦ ?_⟩, fun x y z ↦ ?_⟩
    · let φ : LinearMorphism L L := ⟨fun x ↦ a ⊓ x, hmorph a⟩
      refine ⟨φ.ker, disjoint_iff.mpr φ.map_ker, codisjoint_iff.mpr ?_⟩
      have heq : φ.overline ⟨a ⊔ φ.ker, le_sup_right⟩ = φ.overline ⟨⊤, le_top⟩ := by
        rw [Subtype.ext_iff, LinearMorphism.coe_overline_apply, LinearMorphism.coe_overline_apply]
        change a ⊓ (a ⊔ φ.ker) = a ⊓ ⊤
        rw [inf_sup_self, inf_top_eq]
      exact congrArg Subtype.val (φ.overline.injective heq)
    · let φ : LinearMorphism L L := ⟨fun w ↦ x ⊓ w, hmorph x⟩
      exact φ.map_sup y z

end BooleanCharacterization

end PaperLib.Order
