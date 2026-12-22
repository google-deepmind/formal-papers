module

public import PaperLib.Algebra.NonAssociative.Truss.Basic
public import PaperLib.Algebra.NonAssociative.Truss.Heap
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Ring.Equiv

import Mathlib.Tactic.Abel

/-!
# Truss Absorbers, Morphism Utilities, and Ring–Truss Correspondence

Extensions to the foundational truss theory in `PaperLib.Algebra.NonAssociative.Truss.Basic`:
unbundled truss multiplications (`PaperLib.IsTrussMul`, `PaperLib.Truss.ofMul`,
`PaperLib.Truss.isTrussMul`), canonical product and terminal truss realizations (`Empty`, `PUnit`,
`Prod`, `Pi`), unbundled homomorphisms and categorical product/graph constructions
(`PaperLib.IsTrussHom`, `PaperLib.TrussHom.fst`, `PaperLib.TrussHom.snd`,
`PaperLib.TrussHom.prod`, `PaperLib.TrussHom.diag`, `PaperLib.TrussHom.eval`,
`PaperLib.TrussHom.pi`, `PaperLib.TrussHom.toPUnit`, `PaperLib.TrussHom.range`,
`PaperLib.TrussHom.graph`, `PaperLib.TrussHom.graphEquiv`), left/right/two-sided absorbers
(`PaperLib.Truss.IsLeftAbsorber`, `PaperLib.Truss.IsRightAbsorber`, `PaperLib.Truss.IsAbsorber`)
with uniqueness, surjective transport, and sharpness counterexamples, and the correspondence between
non-unital rings and trusses with a two-sided absorber (`PaperLib.RingTruss`,
`PaperLib.AbsorberRing`, `PaperLib.AbsorberRing.trussEquiv`, `PaperLib.RingTruss.ringEquiv`).

## Main declarations

- `PaperLib.IsTrussMul`, `PaperLib.isTrussMul_def`, `PaperLib.isTrussMul_iff`,
  `PaperLib.IsTrussMul.op`, `PaperLib.Truss.ofMul`, `PaperLib.Truss.ofMul_mul`,
  `PaperLib.Truss.isTrussMul`, `PaperLib.Truss.mul_bracket`, `PaperLib.Truss.bracket_mul`:
  unbundled heap-distributive multiplications and bracket-notation distributivity lemmas.
- `PaperLib.Empty.instTruss`, `PaperLib.PUnit.instTruss`, `PaperLib.Prod.instTruss`,
  `PaperLib.Pi.instTruss`: canonical trusses on empty, singleton, binary product, and indexed
  product types.
- `PaperLib.IsTrussHom`, `PaperLib.isTrussHom_def`, `PaperLib.isTrussHom_iff`,
  `PaperLib.IsTrussHom.comp`, `PaperLib.IsTrussHom.toTrussHom`, `PaperLib.TrussHom.toHeapHom`,
  `PaperLib.TrussHom.fst`, `PaperLib.TrussHom.snd`, `PaperLib.TrussHom.prod`,
  `PaperLib.TrussHom.diag`, `PaperLib.TrussHom.eval`, `PaperLib.TrussHom.pi`,
  `PaperLib.TrussHom.toPUnit`, `PaperLib.TrussHom.toPUnit_unique`,
  `PaperLib.TrussHom.toTrussEquiv`, `PaperLib.TrussHom.range`, `PaperLib.TrussHom.graph`,
  `PaperLib.TrussHom.graphEquiv`: morphism utilities, universal products, ranges, and graphs.
- `PaperLib.Truss.IsLeftAbsorber`, `PaperLib.Truss.IsRightAbsorber`, `PaperLib.Truss.IsAbsorber`,
  `PaperLib.Truss.IsLeftAbsorber.eq_of_isRightAbsorber`, `PaperLib.Truss.IsAbsorber.unique`,
  `PaperLib.Truss.IsAbsorber.map_of_surjective`, `PaperLib.Truss.IsAbsorber.map_equiv`: absorbers,
  uniqueness, and transport along surjections.
- `PaperLib.RingTruss`, `PaperLib.RingTruss.instTruss`, `PaperLib.RingTruss.isAbsorber_zero`,
  `PaperLib.NonUnitalRingHom.toTrussHom`, `PaperLib.RingEquiv.toRingTrussEquiv`,
  `PaperLib.AbsorberRing`, `PaperLib.AbsorberRing.instNonUnitalRing`,
  `PaperLib.TrussHom.toNonUnitalRingHom`, `PaperLib.TrussEquiv.toRingEquiv`,
  `PaperLib.AbsorberRing.trussEquiv`, `PaperLib.RingTruss.ringEquiv`: canonical correspondence
  between non-unital rings and trusses with a two-sided absorber.
- `PaperLib.Truss.not_isAbsorber_one_ringTruss_int`, `PaperLib.Truss.isLeftAbsorber_leftZeroInt`,
  `PaperLib.Truss.not_exists_isRightAbsorber_leftZeroInt`,
  `PaperLib.Truss.not_exists_isLeftOrRightAbsorber_shiftedInt`: realizations and counterexamples for
  absorber behavior.

## References

* T. Chtioui, M. Elhamdadi, S. Mabrouk, A. Makhlouf, *Rota-Baxter type operators on trusses and
  derived structures*, arXiv:2504.19293 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped AbelianHeap

section TrussDefs
/-- A binary operation `mul` on an abelian heap `T` is a **truss multiplication** if it is
associative and distributes on both sides over the ternary heap bracket. -/
@[expose] def IsTrussMul {T : Type*} [AbelianHeap T] (mul : T → T → T) : Prop :=
  (∀ a b c : T, mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b c d : T, mul a ⦃b, c, d⦄ = ⦃mul a b, mul a c, mul a d⦄) ∧
    (∀ a b c d : T, mul ⦃a, b, c⦄ d = ⦃mul a d, mul b d, mul c d⦄)

/-- Definitional equality for `IsTrussMul`. -/
theorem isTrussMul_def {T : Type*} [AbelianHeap T] (mul : T → T → T) :
    IsTrussMul mul =
      ((∀ a b c : T, mul (mul a b) c = mul a (mul b c)) ∧
        (∀ a b c d : T, mul a ⦃b, c, d⦄ = ⦃mul a b, mul a c, mul a d⦄) ∧
        (∀ a b c d : T, mul ⦃a, b, c⦄ d = ⦃mul a d, mul b d, mul c d⦄)) := rfl

@[grind =] theorem isTrussMul_iff {T : Type*} [AbelianHeap T] (mul : T → T → T) :
    IsTrussMul mul ↔
      (∀ a b c : T, mul (mul a b) c = mul a (mul b c)) ∧
        (∀ a b c d : T, mul a ⦃b, c, d⦄ = ⦃mul a b, mul a c, mul a d⦄) ∧
        (∀ a b c d : T, mul ⦃a, b, c⦄ d = ⦃mul a d, mul b d, mul c d⦄) := Iff.rfl

namespace IsTrussMul
variable {T : Type*} [AbelianHeap T] {mul : T → T → T}
/-- Associativity extracted from `IsTrussMul`. -/
theorem mul_assoc (h : IsTrussMul mul) (a b c : T) : mul (mul a b) c = mul a (mul b c) := h.1 a b c

/-- Left distributivity over the heap bracket extracted from `IsTrussMul`. -/
theorem mul_bracket (h : IsTrussMul mul) (a b c d : T) :
    mul a ⦃b, c, d⦄ = ⦃mul a b, mul a c, mul a d⦄ := h.2.1 a b c d

/-- Right distributivity over the heap bracket extracted from `IsTrussMul`. -/
theorem bracket_mul (h : IsTrussMul mul) (a b c d : T) :
    mul ⦃a, b, c⦄ d = ⦃mul a d, mul b d, mul c d⦄ := h.2.2 a b c d

/-- Opposite multiplication of a truss multiplication is a truss multiplication. -/
theorem op (h : IsTrussMul mul) : IsTrussMul (fun a b : T ↦ mul b a) :=
  ⟨fun a b c ↦ (h.mul_assoc c b a).symm,
    fun a b c d ↦ h.bracket_mul b c d a, fun a b c d ↦ h.mul_bracket d a b c⟩
end IsTrussMul

namespace Truss
/-- Left distributivity of truss multiplication over `⦃-, -, -⦄`. -/
theorem mul_bracket {T : Type*} [Truss T] (a b c d : T) :
    a * ⦃b, c, d⦄ = ⦃a * b, a * c, a * d⦄ := Truss.mul_heapOp a b c d

/-- Right distributivity of truss multiplication over `⦃-, -, -⦄`. -/
theorem bracket_mul {T : Type*} [Truss T] (a b c d : T) :
    ⦃a, b, c⦄ * d = ⦃a * d, b * d, c * d⦄ := Truss.heapOp_mul a b c d

/-- Construct a `Truss` structure on an abelian heap from a binary operation satisfying
`IsTrussMul`. Kept as an explicit definition rather than an instance. -/
@[expose, instance_reducible] def ofMul {T : Type*} [inst : AbelianHeap T] (mul : T → T → T)
    (h : IsTrussMul mul) : Truss T where
  toAbelianHeap := inst; mul := mul
  mul_assoc := h.mul_assoc; mul_heapOp := h.mul_bracket; heapOp_mul := h.bracket_mul

/-- Unfolding formula for multiplication on `Truss.ofMul`. -/
theorem ofMul_mul {T : Type*} [AbelianHeap T] (mul : T → T → T) (h : IsTrussMul mul)
    (a b : T) : @HMul.hMul T T T (@instHMul T (ofMul mul h).toMul) a b = mul a b := rfl

/-- The multiplication of any `Truss` satisfies `IsTrussMul`. -/
theorem isTrussMul (T : Type*) [Truss T] : IsTrussMul ((· * ·) : T → T → T) :=
  ⟨mul_assoc, mul_heapOp, heapOp_mul⟩
end Truss
end TrussDefs

section Realizations
universe v
/-- The empty type carries a vacuous truss instance. -/
instance Empty.instTruss : Truss _root_.Empty where
  mul a _ := a.elim; mul_assoc a := a.elim; mul_heapOp a := a.elim; heapOp_mul a := a.elim

/-- Any singleton type `PUnit` carries a unique truss instance. -/
instance PUnit.instTruss : Truss _root_.PUnit.{v + 1} where
  mul_heapOp _ _ _ _ := rfl; heapOp_mul _ _ _ _ := rfl

/-- Coordinatewise truss structure on a binary Cartesian product $T_1 \times T_2$. -/
instance Prod.instTruss {T₁ T₂ : Type*} [Truss T₁] [Truss T₂] : Truss (T₁ × T₂) where
  mul_heapOp a b c d :=
    _root_.Prod.ext (Truss.mul_heapOp a.1 b.1 c.1 d.1) (Truss.mul_heapOp a.2 b.2 c.2 d.2)
  heapOp_mul a b c d :=
    _root_.Prod.ext (Truss.heapOp_mul a.1 b.1 c.1 d.1) (Truss.heapOp_mul a.2 b.2 c.2 d.2)

/-- Coordinatewise truss structure on an indexed product $\prod_i T_i$. -/
instance Pi.instTruss {ι : Type*} {T : ι → Type*} [∀ i, Truss (T i)] : Truss (∀ i, T i) where
  mul_heapOp a b c d := funext fun i ↦ Truss.mul_heapOp (a i) (b i) (c i) (d i)
  heapOp_mul a b c d := funext fun i ↦ Truss.heapOp_mul (a i) (b i) (c i) (d i)
end Realizations

section Morphisms
/-- A map $f : T_1 \to T_2$ between trusses is a **truss homomorphism** (`IsTrussHom` $f$) if
it preserves both the ternary heap bracket and multiplication. -/
@[expose] def IsTrussHom {T₁ T₂ : Type*} [Truss T₁] [Truss T₂] (f : T₁ → T₂) : Prop :=
  (∀ a b c : T₁, f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄) ∧ ∀ a b : T₁, f (a * b) = f a * f b

/-- Definitional equality for `IsTrussHom`. -/
theorem isTrussHom_def {T₁ T₂ : Type*} [Truss T₁] [Truss T₂] (f : T₁ → T₂) :
    IsTrussHom f =
      ((∀ a b c : T₁, f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄) ∧ ∀ a b : T₁, f (a * b) = f a * f b) := rfl

@[grind =] theorem isTrussHom_iff {T₁ T₂ : Type*} [Truss T₁] [Truss T₂] (f : T₁ → T₂) :
    IsTrussHom f ↔
      (∀ a b c : T₁, f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄) ∧ ∀ a b : T₁, f (a * b) = f a * f b := Iff.rfl

/-- The identity map on any truss satisfies `IsTrussHom`. -/
theorem isTrussHom_id (T : Type*) [Truss T] : IsTrussHom (_root_.id : T → T) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

namespace IsTrussHom
variable {T₁ T₂ T₃ : Type*} [Truss T₁] [Truss T₂] [Truss T₃]
/-- Any map satisfying `IsTrussHom` satisfies `IsHeapHom`. -/
theorem isHeapHom {f : T₁ → T₂} (hf : IsTrussHom f) : IsHeapHom f := hf.1

/-- Preservation of the ternary heap bracket extracted from `IsTrussHom`. -/
theorem map_bracket {f : T₁ → T₂} (hf : IsTrussHom f) (a b c : T₁) :
    f ⦃a, b, c⦄ = ⦃f a, f b, f c⦄ := hf.1 a b c

/-- Preservation of multiplication extracted from `IsTrussHom`. -/
theorem map_mul {f : T₁ → T₂} (hf : IsTrussHom f) (a b : T₁) : f (a * b) = f a * f b := hf.2 a b

/-- Composition of maps satisfying `IsTrussHom` satisfies `IsTrussHom`. -/
theorem comp {g : T₂ → T₃} {f : T₁ → T₂} (hg : IsTrussHom g) (hf : IsTrussHom f) :
    IsTrussHom (g ∘ f) :=
  ⟨fun a b c ↦ by simp only [Function.comp_apply, hf.map_bracket, hg.map_bracket],
    fun a b ↦ by simp only [Function.comp_apply, hf.map_mul, hg.map_mul]⟩

/-- Bundle a map satisfying `IsTrussHom` into a `TrussHom`. -/
@[expose] def toTrussHom {f : T₁ → T₂} (hf : IsTrussHom f) : TrussHom T₁ T₂ :=
  ⟨f, hf.1, hf.2⟩

@[simp, grind =] theorem toTrussHom_apply {f : T₁ → T₂} (hf : IsTrussHom f) (x : T₁) :
    hf.toTrussHom x = f x := rfl
end IsTrussHom

namespace TrussHom
variable {T₁ T₂ T₃ : Type*} [Truss T₁] [Truss T₂] [Truss T₃]
/-- Underlying `HeapHom` of a `TrussHom`. -/
@[expose] def toHeapHom (f : TrussHom T₁ T₂) : HeapHom T₁ T₂ := ⟨f, f.map_heapOp'⟩

@[simp, grind =] theorem coe_toHeapHom (f : TrussHom T₁ T₂) : ⇑f.toHeapHom = f := rfl

/-- Every `TrussHom` satisfies `IsHeapHom`. -/
theorem isHeapHom (f : TrussHom T₁ T₂) : IsHeapHom f := f.map_heapOp'

/-- Every `TrussHom` satisfies `IsTrussHom`. -/
theorem isTrussHom (f : TrussHom T₁ T₂) : IsTrussHom f := ⟨f.map_heapOp', f.map_mul'⟩

/-- First coordinate projection $T_1 \times T_2 \to T_1$ as a `TrussHom`. -/
@[expose] def fst : TrussHom (T₁ × T₂) T₁ where
  toFun := _root_.Prod.fst; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

/-- Second coordinate projection $T_1 \times T_2 \to T_2$ as a `TrussHom`. -/
@[expose] def snd : TrussHom (T₁ × T₂) T₂ where
  toFun := _root_.Prod.snd; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem fst_apply (p : T₁ × T₂) : (fst : TrussHom (T₁ × T₂) T₁) p = p.1 := rfl

@[simp, grind =] theorem snd_apply (p : T₁ × T₂) : (snd : TrussHom (T₁ × T₂) T₂) p = p.2 := rfl

/-- Product pairing of two truss homomorphisms $T_1 \to T_2$ and $T_1 \to T_3$. -/
@[expose] def prod (f : TrussHom T₁ T₂) (g : TrussHom T₁ T₃) : TrussHom T₁ (T₂ × T₃) where
  toFun x := (f x, g x)
  map_heapOp' a b c := _root_.Prod.ext (f.map_heapOp a b c) (g.map_heapOp a b c)
  map_mul' a b := _root_.Prod.ext (map_mul f a b) (map_mul g a b)

@[simp, grind =] theorem prod_apply (f : TrussHom T₁ T₂) (g : TrussHom T₁ T₃) (x : T₁) :
    f.prod g x = (f x, g x) := rfl

@[simp] theorem fst_comp_prod (f : TrussHom T₁ T₂) (g : TrussHom T₁ T₃) :
    fst.comp (f.prod g) = f := DFunLike.ext _ _ fun _ ↦ rfl

@[simp] theorem snd_comp_prod (f : TrussHom T₁ T₂) (g : TrussHom T₁ T₃) :
    snd.comp (f.prod g) = g := DFunLike.ext _ _ fun _ ↦ rfl

/-- Uniqueness of product pairing in the category of trusses. -/
theorem prod_unique (f : TrussHom T₁ (T₂ × T₃)) : (fst.comp f).prod (snd.comp f) = f :=
  DFunLike.ext _ _ fun _ ↦ rfl

variable (T₁) in
/-- Diagonal embedding $T_1 \to T_1 \times T_1$ sending $a \mapsto (a, a)$ as a `TrussHom`. -/
@[expose] def diag : TrussHom T₁ (T₁ × T₁) := (id T₁).prod (id T₁)

@[simp, grind =] theorem diag_apply (a : T₁) : diag T₁ a = (a, a) := rfl

@[simp] theorem fst_comp_diag : fst.comp (diag T₁) = id T₁ := DFunLike.ext _ _ fun _ ↦ rfl

@[simp] theorem snd_comp_diag : snd.comp (diag T₁) = id T₁ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Coordinate evaluation homomorphism $\mathrm{ev}_i : (\prod_j T_j) \to T_i$. -/
@[expose] def eval {ι : Type*} (T : ι → Type*) [∀ i, Truss (T i)] (i : ι) :
    TrussHom (∀ j, T j) (T i) where toFun f := f i; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem eval_apply {ι : Type*} (T : ι → Type*) [∀ i, Truss (T i)] (i : ι)
    (f : ∀ j, T j) : eval T i f = f i := rfl

/-- Universal product morphism $K \to \prod_i T_i$ induced by a family of truss homomorphisms. -/
@[expose] def pi {ι : Type*} {T : ι → Type*} [∀ i, Truss (T i)] (f : ∀ i, TrussHom T₁ (T i)) :
    TrussHom T₁ (∀ i, T i) where
  toFun x i := f i x
  map_heapOp' a b c := funext fun i ↦ (f i).map_heapOp a b c
  map_mul' a b := funext fun i ↦ map_mul (f i) a b

@[simp, grind =] theorem pi_apply {ι : Type*} {T : ι → Type*} [∀ i, Truss (T i)]
    (f : ∀ i, TrussHom T₁ (T i)) (x : T₁) (i : ι) : pi f x i = f i x := rfl

@[simp] theorem eval_comp_pi {ι : Type*} {T : ι → Type*} [∀ i, Truss (T i)]
    (f : ∀ i, TrussHom T₁ (T i)) (i : ι) : (eval T i).comp (pi f) = f i := rfl

/-- Uniqueness of the universal morphism into an indexed product truss. -/
theorem pi_unique {ι : Type*} {T : ι → Type*} [∀ i, Truss (T i)]
    (g : TrussHom T₁ (∀ i, T i)) : pi (fun i ↦ (eval T i).comp g) = g :=
  DFunLike.ext _ _ fun _ ↦ rfl
universe u v
/-- The unique truss homomorphism from any truss $T$ to `PUnit` (`PUnit` is terminal). -/
@[expose] def toPUnit (T : Type u) [Truss T] : TrussHom T _root_.PUnit.{v + 1} where
  toFun _ := _root_.PUnit.unit; map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem toPUnit_apply (T : Type u) [Truss T] (x : T) :
    (toPUnit T : TrussHom T _root_.PUnit.{v + 1}) x = _root_.PUnit.unit := rfl

/-- Uniqueness of the truss homomorphism $T \to \mathrm{PUnit}$. -/
theorem toPUnit_unique {T : Type u} [Truss T] (f : TrussHom T _root_.PUnit.{v + 1}) :
    f = toPUnit T := DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _

/-- Construct a `TrussEquiv` from a pair of mutually inverse `TrussHom`s. -/
@[expose] def toTrussEquiv (f : TrussHom T₁ T₂) (g : TrussHom T₂ T₁)
    (h₁ : g.comp f = TrussHom.id T₁) (h₂ : f.comp g = TrussHom.id T₂) : TrussEquiv T₁ T₂ where
  toFun := f; invFun := g; left_inv := DFunLike.congr_fun h₁; right_inv := DFunLike.congr_fun h₂
  map_heapOp' := f.map_heapOp'; map_mul' := f.map_mul'

@[simp, grind =] theorem toTrussEquiv_apply (f : TrussHom T₁ T₂) (g : TrussHom T₂ T₁)
    (h₁ : g.comp f = TrussHom.id T₁) (h₂ : f.comp g = TrussHom.id T₂) (x : T₁) :
    f.toTrussEquiv g h₁ h₂ x = f x := rfl

@[simp, grind =] theorem toTrussEquiv_symm_apply (f : TrussHom T₁ T₂) (g : TrussHom T₂ T₁)
    (h₁ : g.comp f = TrussHom.id T₁) (h₂ : f.comp g = TrussHom.id T₂) (y : T₂) :
    (f.toTrussEquiv g h₁ h₂).symm y = g y := rfl

/-- Range subtruss $\mathrm{Im}(f) \le T_2$ of a truss homomorphism $f : T_1 \to T_2$. -/
@[expose] def range (f : TrussHom T₁ T₂) : Subtruss T₂ where
  carrier := Set.range f
  heapOp_mem' := by
    rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩; exact ⟨⦃a, b, c⦄, f.map_heapOp a b c⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul f a b⟩

@[simp, grind =] theorem mem_range {f : TrussHom T₁ T₂} {y : T₂} :
    y ∈ f.range ↔ ∃ x : T₁, f x = y := Iff.rfl

@[simp] theorem coe_range (f : TrussHom T₁ T₂) : (f.range : Set T₂) = Set.range f := rfl

/-- The **graph subtruss** of a truss homomorphism $f : T_1 \to T_2$ inside the product truss
$T_2 \times T_1$, consisting of pairs $(f(x), x)$ for $x \in T_1$. -/
@[expose] def graph (f : TrussHom T₁ T₂) : Subtruss (T₂ × T₁) where
  carrier := {p : T₂ × T₁ | p.1 = f p.2}
  heapOp_mem' {a b c} ha hb hc := by
    change ⦃a.1, b.1, c.1⦄ = f ⦃a.2, b.2, c.2⦄; rw [f.map_heapOp, ha, hb, hc]
  mul_mem' {a b} ha hb := by
    change a.1 * b.1 = f (a.2 * b.2); rw [map_mul f]; exact congrArg₂ (· * ·) ha hb

@[simp, grind =] theorem mem_graph {f : TrussHom T₁ T₂} {p : T₂ × T₁} :
    p ∈ f.graph ↔ p.1 = f p.2 := Iff.rfl

/-- Every pair $(f(x), x)$ belongs to `TrussHom.graph` $f$. -/
theorem apply_pair_mem_graph (f : TrussHom T₁ T₂) (x : T₁) : (f x, x) ∈ f.graph := rfl

/-- Canonical truss isomorphism between the graph subtruss `f.graph` $\le T_2 \times T_1$ and
the domain truss $T_1$. -/
@[expose] def graphEquiv (f : TrussHom T₁ T₂) : TrussEquiv f.graph T₁ where
  toFun p := p.val.2; invFun x := ⟨(f x, x), rfl⟩
  left_inv p := Subtype.ext (_root_.Prod.ext p.property.symm rfl); right_inv _ := rfl
  map_heapOp' _ _ _ := rfl; map_mul' _ _ := rfl

@[simp, grind =] theorem graphEquiv_apply (f : TrussHom T₁ T₂) (p : f.graph) :
    f.graphEquiv p = p.val.2 := rfl

@[simp, grind =] theorem graphEquiv_symm_apply (f : TrussHom T₁ T₂) (x : T₁) :
    f.graphEquiv.symm x = ⟨(f x, x), rfl⟩ := rfl
end TrussHom

namespace TrussEquiv
variable {T₁ T₂ T₃ T₄ : Type*} [Truss T₁] [Truss T₂] [Truss T₃] [Truss T₄]
/-- Underlying `HeapEquiv` of a `TrussEquiv`. -/
@[expose] def toHeapEquiv (φ : TrussEquiv T₁ T₂) : HeapEquiv T₁ T₂ where
  toEquiv := φ.toEquiv; map_bracket' := φ.map_heapOp'

@[simp, grind =] theorem coe_toHeapEquiv (φ : TrussEquiv T₁ T₂) : ⇑φ.toHeapEquiv = φ := rfl

/-- Every `TrussEquiv` satisfies `IsHeapHom`. -/
theorem isHeapHom (φ : TrussEquiv T₁ T₂) : IsHeapHom φ := φ.map_heapOp'

/-- Every `TrussEquiv` satisfies `IsTrussHom`. -/
theorem isTrussHom (φ : TrussEquiv T₁ T₂) : IsTrussHom φ := ⟨φ.map_heapOp', φ.map_mul'⟩

/-- `TrussEquiv` $T_1$ $T_1$ is inhabited by `TrussEquiv.refl` $T_1$. -/
instance instInhabited : Inhabited (TrussEquiv T₁ T₁) := ⟨refl T₁⟩

/-- Associativity of `TrussEquiv.trans`. -/
theorem trans_assoc (φ₁ : TrussEquiv T₁ T₂) (φ₂ : TrussEquiv T₂ T₃) (φ₃ : TrussEquiv T₃ T₄) :
    (φ₁.trans φ₂).trans φ₃ = φ₁.trans (φ₂.trans φ₃) := ext fun _ ↦ rfl

@[simp, grind =] theorem trans_refl (φ : TrussEquiv T₁ T₂) : φ.trans (refl T₂) = φ :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem refl_trans (φ : TrussEquiv T₁ T₂) : (refl T₁).trans φ = φ :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem symm_trans_self (φ : TrussEquiv T₁ T₂) : φ.symm.trans φ = refl T₂ :=
  ext fun _ ↦ φ.apply_symm_apply _

@[simp, grind =] theorem self_trans_symm (φ : TrussEquiv T₁ T₂) : φ.trans φ.symm = refl T₁ :=
  ext fun _ ↦ φ.symm_apply_apply _

@[simp] theorem refl_symm : (refl T₁).symm = refl T₁ := ext fun _ ↦ rfl
end TrussEquiv
end Morphisms

section Absorbers
universe v

namespace Truss
variable {T T₁ T₂ : Type*} [Truss T] [Truss T₁] [Truss T₂]
/-- An element $e \in T$ is a **left absorber** of a truss $T$ if $e t = e$ for all $t \in T$. -/
@[expose] def IsLeftAbsorber (e : T) : Prop := ∀ t : T, e * t = e

/-- Definitional equality for `Truss.IsLeftAbsorber`. -/
theorem isLeftAbsorber_def (e : T) : IsLeftAbsorber e = ∀ t : T, e * t = e := rfl

@[grind =] theorem isLeftAbsorber_iff (e : T) :
    IsLeftAbsorber e ↔ ∀ t : T, e * t = e := Iff.rfl

/-- An element $e \in T$ is a **right absorber** of a truss $T$ if $t e = e$ for all $t \in T$. -/
@[expose] def IsRightAbsorber (e : T) : Prop := ∀ t : T, t * e = e

/-- Definitional equality for `Truss.IsRightAbsorber`. -/
theorem isRightAbsorber_def (e : T) : IsRightAbsorber e = ∀ t : T, t * e = e := rfl

@[grind =] theorem isRightAbsorber_iff (e : T) :
    IsRightAbsorber e ↔ ∀ t : T, t * e = e := Iff.rfl

/-- An element $e \in T$ is a **(two-sided) absorber** of a truss $T$ if $e t = e$ and
$t e = e$ for all $t \in T$. -/
@[expose] def IsAbsorber (e : T) : Prop := (∀ t : T, e * t = e) ∧ ∀ t : T, t * e = e

/-- Definitional equality for `Truss.IsAbsorber`. -/
theorem isAbsorber_def (e : T) : IsAbsorber e = ((∀ t : T, e * t = e) ∧ ∀ t : T, t * e = e) := rfl

@[grind =] theorem isAbsorber_iff (e : T) :
    IsAbsorber e ↔ (∀ t : T, e * t = e) ∧ ∀ t : T, t * e = e := Iff.rfl

/-- Equivalence between `Truss.IsAbsorber` and the conjunction of left and right absorption. -/
theorem isAbsorber_iff_isLeft_and_isRight (e : T) :
    IsAbsorber e ↔ IsLeftAbsorber e ∧ IsRightAbsorber e := Iff.rfl

/-- A two-sided absorber is a left absorber. -/
theorem IsAbsorber.isLeftAbsorber {e : T} (he : IsAbsorber e) : IsLeftAbsorber e := he.1

/-- A two-sided absorber is a right absorber. -/
theorem IsAbsorber.isRightAbsorber {e : T} (he : IsAbsorber e) : IsRightAbsorber e := he.2

/-- In any truss $T$, any left absorber $e_1$ and any right absorber $e_2$ are equal:
$e_1 = e_1 e_2 = e_2$. -/
theorem IsLeftAbsorber.eq_of_isRightAbsorber {e₁ e₂ : T}
    (h₁ : IsLeftAbsorber e₁) (h₂ : IsRightAbsorber e₂) : e₁ = e₂ := (h₁ e₂).symm.trans (h₂ e₁)

/-- Any truss has at most one two-sided absorber. -/
theorem IsAbsorber.unique {e₁ e₂ : T} (h₁ : IsAbsorber e₁) (h₂ : IsAbsorber e₂) : e₁ = e₂ :=
  h₁.isLeftAbsorber.eq_of_isRightAbsorber h₂.isRightAbsorber

/-- Surjective truss homomorphisms preserve left absorbers. -/
theorem IsLeftAbsorber.map_of_surjective {f : TrussHom T₁ T₂} (hf : Function.Surjective f)
    {e : T₁} (he : IsLeftAbsorber e) : IsLeftAbsorber (f e) := fun y ↦ by
  obtain ⟨t, rfl⟩ := hf y; rw [← map_mul f, he t]

/-- Surjective truss homomorphisms preserve right absorbers. -/
theorem IsRightAbsorber.map_of_surjective {f : TrussHom T₁ T₂} (hf : Function.Surjective f)
    {e : T₁} (he : IsRightAbsorber e) : IsRightAbsorber (f e) := fun y ↦ by
  obtain ⟨t, rfl⟩ := hf y; rw [← map_mul f, he t]

/-- Surjective truss homomorphisms preserve two-sided absorbers. -/
theorem IsAbsorber.map_of_surjective {f : TrussHom T₁ T₂} (hf : Function.Surjective f)
    {e : T₁} (he : IsAbsorber e) : IsAbsorber (f e) :=
  ⟨he.isLeftAbsorber.map_of_surjective hf, he.isRightAbsorber.map_of_surjective hf⟩

/-- Truss isomorphisms preserve two-sided absorbers. -/
theorem IsAbsorber.map_equiv (φ : TrussEquiv T₁ T₂) {e : T₁} (he : IsAbsorber e) :
    IsAbsorber (φ e) := by
  simpa only [TrussEquiv.coe_toTrussHom] using
    he.map_of_surjective (f := φ.toTrussHom) (EquivLike.surjective φ)
end Truss

/-- The unique element `PUnit.unit` is a two-sided absorber of `PUnit`. -/
theorem PUnit.isAbsorber_unit : Truss.IsAbsorber (_root_.PUnit.unit : _root_.PUnit.{v + 1}) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
end Absorbers

section RingTrussCorrespondence
/-- Type wrapper turning a (non-unital) associative ring $R$ into a truss $\mathcal{T}(R)$
with ternary heap bracket $\llbracket a, b, c \rrbracket = a - b + c$ and the original
multiplication. -/
@[ext] structure RingTruss (R : Type*) where
  /-- Wrap an element of $R$ into `RingTruss` $R$. -/
  ofRing ::
  /-- Extract the underlying element of $R$ from `RingTruss` $R$. -/
  val : R

namespace RingTruss
variable {R : Type*}
/-- Canonical bijection between `RingTruss` $R$ and the underlying type $R$. -/
@[expose] def equiv (R : Type*) : RingTruss R ≃ R := ⟨val, ofRing, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : RingTruss R) : equiv R x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (r : R) : (equiv R).symm r = ofRing r := rfl

/-- `RingTruss` $R$ is nonempty whenever $R$ is nonempty. -/
@[expose] instance instNonempty [h : Nonempty R] : Nonempty (RingTruss R) := h.map ofRing

/-- `RingTruss` $R$ is inhabited whenever $R$ is inhabited. -/
instance instInhabited [Inhabited R] : Inhabited (RingTruss R) := ⟨ofRing default⟩

/-- `RingTruss` $R$ is a subsingleton whenever $R$ is a subsingleton. -/
@[expose] instance instSubsingleton [Subsingleton R] : Subsingleton (RingTruss R) :=
  (equiv R).injective.subsingleton

/-- `RingTruss` $R$ is nontrivial whenever $R$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial R] : Nontrivial (RingTruss R) :=
  (equiv R).symm.injective.nontrivial

/-- `RingTruss` $R$ carries a `Fintype` instance whenever $R$ does. -/
instance instFintype [Fintype R] : Fintype (RingTruss R) := Fintype.ofEquiv R (equiv R).symm

/-- `RingTruss` $R$ is finite whenever $R$ is finite. -/
@[expose] instance instFinite [Finite R] : Finite (RingTruss R) := Finite.of_equiv R (equiv R).symm

/-- `RingTruss` $R$ has decidable equality whenever $R$ does. -/
instance instDecidableEq [DecidableEq R] : DecidableEq (RingTruss R) := (equiv R).decidableEq

/-- Canonical truss instance on `RingTruss` $R$ for any non-unital ring $R$. -/
instance instTruss [NonUnitalRing R] : Truss (RingTruss R) where
  heapOp a b c := ofRing (a.val - b.val + c.val)
  heapOp_assoc _ _ _ _ _ := RingTruss.ext (by dsimp; abel)
  heapOp_self_left _ _ := RingTruss.ext (by dsimp; abel)
  heapOp_self_right _ _ := RingTruss.ext (by dsimp; abel)
  heapOp_comm _ _ _ := RingTruss.ext (by dsimp; abel)
  mul a b := ofRing (a.val * b.val)
  mul_assoc a b c := RingTruss.ext (mul_assoc a.val b.val c.val)
  mul_heapOp a b c d := RingTruss.ext (by
    change a.val * (b.val - c.val + d.val) = a.val * b.val - a.val * c.val + a.val * d.val
    rw [mul_add, mul_sub])
  heapOp_mul a b c d := RingTruss.ext (by
    change (a.val - b.val + c.val) * d.val = a.val * d.val - b.val * d.val + c.val * d.val
    rw [add_mul, sub_mul])

@[simp, grind =] theorem val_bracket [NonUnitalRing R] (a b c : RingTruss R) :
    (⦃a, b, c⦄).val = a.val - b.val + c.val := rfl

@[simp, grind =] theorem ofRing_bracket [NonUnitalRing R] (a b c : R) :
    ⦃ofRing a, ofRing b, ofRing c⦄ = ofRing (a - b + c) := rfl

@[simp, grind =] theorem val_mul [NonUnitalRing R] (a b : RingTruss R) :
    (a * b).val = a.val * b.val := rfl

@[simp, grind =] theorem ofRing_mul [NonUnitalRing R] (a b : R) :
    ofRing a * ofRing b = ofRing (a * b) := rfl

/-- The zero element `RingTruss.ofRing 0` is a two-sided absorber of `RingTruss` $R$. -/
theorem isAbsorber_zero (R : Type*) [NonUnitalRing R] : Truss.IsAbsorber (ofRing (0 : R)) :=
  ⟨fun t ↦ RingTruss.ext (zero_mul t.val), fun t ↦ RingTruss.ext (mul_zero t.val)⟩
end RingTruss

namespace NonUnitalRingHom
section
variable {R S U : Type*} [NonUnitalRing R] [NonUnitalRing S] [NonUnitalRing U]
/-- Every non-unital ring homomorphism $f : R \to_{\mathrm{nu}} S$ induces an
absorber-preserving truss homomorphism `RingTruss` $R \to \mathrm{RingTruss}\;S$. -/
@[expose] def toTrussHom (f : R →ₙ+* S) : TrussHom (RingTruss R) (RingTruss S) where
  toFun x := RingTruss.ofRing (f x.val)
  map_heapOp' a b c := RingTruss.ext (by simp only [RingTruss.val_bracket, map_add, map_sub])
  map_mul' a b := RingTruss.ext (by simp only [RingTruss.val_mul, map_mul])

@[simp, grind =] theorem toTrussHom_apply (f : R →ₙ+* S) (x : RingTruss R) :
    toTrussHom f x = RingTruss.ofRing (f x.val) := rfl

/-- Every non-unital ring homomorphism sends `RingTruss.ofRing 0` to `RingTruss.ofRing 0`. -/
theorem toTrussHom_map_zero (f : R →ₙ+* S) :
    toTrussHom f (RingTruss.ofRing 0) = RingTruss.ofRing 0 := RingTruss.ext (map_zero f)

/-- `NonUnitalRingHom.toTrussHom` respects composition. -/
theorem toTrussHom_comp (g : S →ₙ+* U) (f : R →ₙ+* S) :
    toTrussHom (g.comp f) = (toTrussHom g).comp (toTrussHom f) := rfl

/-- `NonUnitalRingHom.toTrussHom` is faithful. -/
theorem toTrussHom_injective :
    Function.Injective (toTrussHom : (R →ₙ+* S) → TrussHom (RingTruss R) (RingTruss S)) :=
  fun _ _ h ↦ DFunLike.ext _ _ fun r ↦
    congrArg RingTruss.val (DFunLike.congr_fun h (RingTruss.ofRing r))
end
@[simp] theorem toTrussHom_id (R : Type*) [NonUnitalRing R] :
    toTrussHom (_root_.NonUnitalRingHom.id R) = TrussHom.id (RingTruss R) := rfl
end NonUnitalRingHom

namespace RingEquiv
section
variable {R S U : Type*} [NonUnitalRing R] [NonUnitalRing S] [NonUnitalRing U]
/-- Every ring isomorphism $\varphi : R \simeq_{+*} S$ between non-unital rings induces a
truss isomorphism `RingTruss` $R \simeq \mathrm{RingTruss}\;S$ sending $0$ to $0$. -/
@[expose] def toRingTrussEquiv (φ : R ≃+* S) : TrussEquiv (RingTruss R) (RingTruss S) where
  toFun x := RingTruss.ofRing (φ x.val); invFun y := RingTruss.ofRing (φ.symm y.val)
  left_inv x := RingTruss.ext (φ.symm_apply_apply x.val)
  right_inv y := RingTruss.ext (φ.apply_symm_apply y.val)
  map_heapOp' a b c := RingTruss.ext (by simp only [RingTruss.val_bracket, map_add, map_sub])
  map_mul' a b := RingTruss.ext (by simp only [RingTruss.val_mul, map_mul])

@[simp, grind =] theorem toRingTrussEquiv_apply (φ : R ≃+* S) (x : RingTruss R) :
    toRingTrussEquiv φ x = RingTruss.ofRing (φ x.val) := rfl

@[simp, grind =] theorem toRingTrussEquiv_symm_apply (φ : R ≃+* S) (y : RingTruss S) :
    (toRingTrussEquiv φ).symm y = RingTruss.ofRing (φ.symm y.val) := rfl

/-- Every ring isomorphism sends `RingTruss.ofRing 0` to `RingTruss.ofRing 0`. -/
theorem toRingTrussEquiv_map_zero (φ : R ≃+* S) :
    toRingTrussEquiv φ (RingTruss.ofRing 0) = RingTruss.ofRing 0 := RingTruss.ext (map_zero φ)

@[simp] theorem toRingTrussEquiv_symm (φ : R ≃+* S) :
    (toRingTrussEquiv φ).symm = toRingTrussEquiv φ.symm := rfl

/-- `RingEquiv.toRingTrussEquiv` preserves transitive composition. -/
theorem toRingTrussEquiv_trans (φ₁ : R ≃+* S) (φ₂ : S ≃+* U) :
    toRingTrussEquiv (φ₁.trans φ₂) = (toRingTrussEquiv φ₁).trans (toRingTrussEquiv φ₂) := rfl

@[simp] theorem toRingTrussEquiv_toTrussHom (φ : R ≃+* S) :
    (toRingTrussEquiv φ).toTrussHom = NonUnitalRingHom.toTrussHom (φ : R →ₙ+* S) := rfl
end
@[simp] theorem toRingTrussEquiv_refl (R : Type*) [NonUnitalRing R] :
    toRingTrussEquiv (_root_.RingEquiv.refl R) = TrussEquiv.refl (RingTruss R) := rfl
end RingEquiv

/-- The **absorber ring** $\mathcal{R}(T; e)$ of a truss $T$ at a two-sided absorber $e \in T$,
equipping the basepoint retract $(T, +_e, e, -_e)$ with the original multiplication of $T$ to
form a non-unital associative ring. -/
@[ext] structure AbsorberRing (T : Type*) [Truss T] (e : T) (he : Truss.IsAbsorber e) where
  /-- Wrap an element of $T$ into `AbsorberRing` $T$ $e$ `he`. -/
  of ::
  /-- Extract the underlying element of $T$ from `AbsorberRing` $T$ $e$ `he`. -/
  val : T

namespace AbsorberRing
/-- Canonical bijection between `AbsorberRing` $T$ $e$ `he` and $T$. -/
@[expose] def equiv (T : Type*) [Truss T] (e : T) (he : Truss.IsAbsorber e) :
    AbsorberRing T e he ≃ T := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩
variable {T : Type*} [Truss T] {e : T} {he : Truss.IsAbsorber e}
@[simp, grind =] theorem equiv_apply (x : AbsorberRing T e he) : equiv T e he x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (t : T) : (equiv T e he).symm t = of t := rfl

/-- Every `AbsorberRing` $T$ $e$ `he` is inhabited by the absorber `of` $e$. -/
instance instInhabited : Inhabited (AbsorberRing T e he) := ⟨of e⟩

/-- `AbsorberRing` $T$ $e$ `he` is nontrivial whenever $T$ is nontrivial. -/
@[expose] instance instNontrivial [Nontrivial T] : Nontrivial (AbsorberRing T e he) :=
  (equiv T e he).symm.injective.nontrivial

/-- `AbsorberRing` $T$ $e$ `he` carries a `Fintype` instance whenever $T$ does. -/
instance instFintype [Fintype T] : Fintype (AbsorberRing T e he) :=
  Fintype.ofEquiv T (equiv T e he).symm

/-- `AbsorberRing` $T$ $e$ `he` is finite whenever $T$ is finite. -/
@[expose] instance instFinite [Finite T] : Finite (AbsorberRing T e he) :=
  Finite.of_equiv T (equiv T e he).symm

/-- `AbsorberRing` $T$ $e$ `he` has decidable equality whenever $T$ does. -/
instance instDecidableEq [DecidableEq T] : DecidableEq (AbsorberRing T e he) :=
  (equiv T e he).decidableEq

/-- Non-unital associative ring structure on `AbsorberRing` $T$ $e$ `he` for a two-sided
absorber $e \in T$. -/
instance instNonUnitalRing : NonUnitalRing (AbsorberRing T e he) :=
  let _ : Zero (AbsorberRing T e he) := ⟨of e⟩
  let _ : Add (AbsorberRing T e he) := ⟨fun x y ↦ of ⦃x.val, e, y.val⦄⟩
  let _ : Neg (AbsorberRing T e he) := ⟨fun x ↦ of ⦃e, x.val, e⦄⟩
  let _ : Sub (AbsorberRing T e he) := ⟨fun x y ↦ of ⦃x.val, y.val, e⦄⟩
  let _ : Mul (AbsorberRing T e he) := ⟨fun x y ↦ of (x.val * y.val)⟩
  { nsmul := nsmulRec, zsmul := zsmulRec,
    nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl,
    zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl,
    add_assoc := fun x y z ↦ AbsorberRing.ext (AbelianHeap.heapOp_assoc x.val e y.val e z.val),
    zero_add := fun x ↦ AbsorberRing.ext (AbelianHeap.heapOp_self_left e x.val),
    add_zero := fun x ↦ AbsorberRing.ext (AbelianHeap.heapOp_self_right x.val e),
    neg_add_cancel := fun x ↦ AbsorberRing.ext (by
      change ⦃⦃e, x.val, e⦄, e, x.val⦄ = e
      rw [AbelianHeap.heapOp_assoc, AbelianHeap.heapOp_self_left, AbelianHeap.heapOp_self_right]),
    sub_eq_add_neg := fun x y ↦ AbsorberRing.ext (by
      change ⦃x.val, y.val, e⦄ = ⦃x.val, e, ⦃e, y.val, e⦄⦄
      rw [← AbelianHeap.heapOp_assoc, AbelianHeap.heapOp_self_right]),
    add_comm := fun x y ↦ AbsorberRing.ext (AbelianHeap.heapOp_comm x.val e y.val),
    mul_assoc := fun x y z ↦ AbsorberRing.ext (mul_assoc x.val y.val z.val),
    zero_mul := fun x ↦ AbsorberRing.ext (he.1 x.val),
    mul_zero := fun x ↦ AbsorberRing.ext (he.2 x.val),
    left_distrib := fun x y z ↦ AbsorberRing.ext (by
      change x.val * ⦃y.val, e, z.val⦄ = ⦃x.val * y.val, e, x.val * z.val⦄
      rw [Truss.mul_heapOp, he.2 x.val]),
    right_distrib := fun x y z ↦ AbsorberRing.ext (by
      change ⦃x.val, e, y.val⦄ * z.val = ⦃x.val * z.val, e, y.val * z.val⦄
      rw [Truss.heapOp_mul, he.1 z.val]) }

@[simp, grind =] theorem zero_val : (0 : AbsorberRing T e he).val = e := rfl

@[simp, grind =] theorem add_val (x y : AbsorberRing T e he) :
    (x + y).val = ⦃x.val, e, y.val⦄ := rfl

@[simp, grind =] theorem neg_val (x : AbsorberRing T e he) : (-x).val = ⦃e, x.val, e⦄ := rfl

@[simp, grind =] theorem sub_val (x y : AbsorberRing T e he) :
    (x - y).val = ⦃x.val, y.val, e⦄ := rfl

@[simp, grind =] theorem mul_val (x y : AbsorberRing T e he) : (x * y).val = x.val * y.val := rfl

/-- In `AbsorberRing` $T$ $e$ `he`, $x - y + z$ recovers `AbsorberRing.of`
$\llbracket x.\mathrm{val}, y.\mathrm{val}, z.\mathrm{val} \rrbracket$. -/
theorem bracket_eq (x y z : AbsorberRing T e he) : x - y + z = of ⦃x.val, y.val, z.val⦄ :=
  AbsorberRing.ext (by
    rw [add_val, sub_val, AbelianHeap.heapOp_assoc, AbelianHeap.heapOp_self_left])

/-- Canonical additive group isomorphism between `AbsorberRing` $T$ $e$ `he` and the heap
retract `AbelianHeap.Retract` $e$. -/
@[expose] def addEquivRetract : AbsorberRing T e he ≃+ AbelianHeap.Retract e where
  toFun x := AbelianHeap.toRetract e x.val
  invFun y := of (AbelianHeap.ofRetract e y)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp, grind =] theorem addEquivRetract_apply (x : AbsorberRing T e he) :
    (addEquivRetract : AbsorberRing T e he ≃+ AbelianHeap.Retract e) x =
      AbelianHeap.toRetract e x.val := rfl

@[simp, grind =] theorem addEquivRetract_symm_apply (y : AbelianHeap.Retract e) :
    (addEquivRetract : AbsorberRing T e he ≃+ AbelianHeap.Retract e).symm y =
      of (AbelianHeap.ofRetract e y) := rfl
end AbsorberRing

namespace TrussHom
variable {T₁ T₂ T₃ : Type*} [Truss T₁] [Truss T₂] [Truss T₃]
/-- Any absorber-preserving truss homomorphism $f : (T_1, e_1) \to (T_2, e_2)$ induces a
non-unital ring homomorphism `AbsorberRing` $T_1$ $e_1$ $he_1 \to_{\mathrm{nu}}$
`AbsorberRing` $T_2$ $e_2$ $he_2$. -/
@[expose] def toNonUnitalRingHom (f : TrussHom T₁ T₂) {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁)
    {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hf : f e₁ = e₂) :
    AbsorberRing T₁ e₁ he₁ →ₙ+* AbsorberRing T₂ e₂ he₂ where
  toFun x := AbsorberRing.of (f x.val); map_zero' := AbsorberRing.ext hf
  map_add' x y := AbsorberRing.ext (by
    change f ⦃x.val, e₁, y.val⦄ = ⦃f x.val, e₂, f y.val⦄; rw [f.map_heapOp, hf])
  map_mul' x y := AbsorberRing.ext (map_mul f x.val y.val)

@[simp, grind =] theorem toNonUnitalRingHom_apply (f : TrussHom T₁ T₂)
    {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁) {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hf : f e₁ = e₂)
    (x : AbsorberRing T₁ e₁ he₁) :
    f.toNonUnitalRingHom he₁ he₂ hf x = AbsorberRing.of (f x.val) := rfl

@[simp] theorem toNonUnitalRingHom_id {e : T₁} (he : Truss.IsAbsorber e) :
    (TrussHom.id T₁).toNonUnitalRingHom he he rfl =
      _root_.NonUnitalRingHom.id (AbsorberRing T₁ e he) := rfl

/-- `TrussHom.toNonUnitalRingHom` respects composition of absorber-preserving homomorphisms. -/
theorem toNonUnitalRingHom_comp (g : TrussHom T₂ T₃) (f : TrussHom T₁ T₂)
    {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁) {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂)
    {e₃ : T₃} (he₃ : Truss.IsAbsorber e₃) (hf : f e₁ = e₂) (hg : g e₂ = e₃) :
    (g.comp f).toNonUnitalRingHom he₁ he₃ (by rw [comp_apply, hf, hg]) =
      (g.toNonUnitalRingHom he₂ he₃ hg).comp (f.toNonUnitalRingHom he₁ he₂ hf) := rfl
end TrussHom

namespace TrussEquiv
variable {T₁ T₂ T₃ : Type*} [Truss T₁] [Truss T₂] [Truss T₃]
/-- Any absorber-preserving truss isomorphism $\varphi : (T_1, e_1) \simeq (T_2, e_2)$ induces
a ring isomorphism `AbsorberRing` $T_1$ $e_1$ $he_1 \simeq_{+*}$
`AbsorberRing` $T_2$ $e_2$ $he_2$. -/
@[expose] def toRingEquiv (φ : TrussEquiv T₁ T₂) {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁)
    {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hφ : φ e₁ = e₂) :
    AbsorberRing T₁ e₁ he₁ ≃+* AbsorberRing T₂ e₂ he₂ where
  toFun x := AbsorberRing.of (φ x.val); invFun y := AbsorberRing.of (φ.symm y.val)
  left_inv x := AbsorberRing.ext (φ.symm_apply_apply x.val)
  right_inv y := AbsorberRing.ext (φ.apply_symm_apply y.val)
  map_mul' x y := AbsorberRing.ext (map_mul φ x.val y.val)
  map_add' x y := AbsorberRing.ext (by
    change φ ⦃x.val, e₁, y.val⦄ = ⦃φ x.val, e₂, φ y.val⦄; rw [φ.map_heapOp, hφ])

@[simp, grind =] theorem toRingEquiv_apply (φ : TrussEquiv T₁ T₂)
    {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁) {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hφ : φ e₁ = e₂)
    (x : AbsorberRing T₁ e₁ he₁) :
    φ.toRingEquiv he₁ he₂ hφ x = AbsorberRing.of (φ x.val) := rfl

@[simp, grind =] theorem toRingEquiv_symm_apply (φ : TrussEquiv T₁ T₂)
    {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁) {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hφ : φ e₁ = e₂)
    (y : AbsorberRing T₂ e₂ he₂) :
    (φ.toRingEquiv he₁ he₂ hφ).symm y = AbsorberRing.of (φ.symm y.val) := rfl

@[simp] theorem toRingEquiv_refl {e : T₁} (he : Truss.IsAbsorber e) :
    (TrussEquiv.refl T₁).toRingEquiv he he rfl =
      _root_.RingEquiv.refl (AbsorberRing T₁ e he) := rfl

/-- `TrussEquiv.toRingEquiv` commutes with inversion. -/
theorem toRingEquiv_symm (φ : TrussEquiv T₁ T₂) {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁)
    {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hφ : φ e₁ = e₂) :
    (φ.toRingEquiv he₁ he₂ hφ).symm =
      φ.symm.toRingEquiv he₂ he₁ (by rw [← hφ, φ.symm_apply_apply]) := rfl

/-- `TrussEquiv.toRingEquiv` preserves transitive composition. -/
theorem toRingEquiv_trans (φ₁ : TrussEquiv T₁ T₂) (φ₂ : TrussEquiv T₂ T₃)
    {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁) {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂)
    {e₃ : T₃} (he₃ : Truss.IsAbsorber e₃) (h₁ : φ₁ e₁ = e₂) (h₂ : φ₂ e₂ = e₃) :
    (φ₁.trans φ₂).toRingEquiv he₁ he₃ (by rw [trans_apply, h₁, h₂]) =
      (φ₁.toRingEquiv he₁ he₂ h₁).trans (φ₂.toRingEquiv he₂ he₃ h₂) := rfl

@[simp] theorem toRingEquiv_toNonUnitalRingHom (φ : TrussEquiv T₁ T₂)
    {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁) {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hφ : φ e₁ = e₂) :
    (φ.toRingEquiv he₁ he₂ hφ : AbsorberRing T₁ e₁ he₁ →ₙ+* AbsorberRing T₂ e₂ he₂) =
      φ.toTrussHom.toNonUnitalRingHom he₁ he₂ hφ := rfl
end TrussEquiv

namespace AbsorberRing
variable {T : Type*} [Truss T] {e : T} {he : Truss.IsAbsorber e}
/-- Canonical truss isomorphism $\mathcal{T}(\mathcal{R}(T; e)) \simeq T$ sending `0` to `e`. -/
@[expose] def trussEquiv : TrussEquiv (RingTruss (AbsorberRing T e he)) T where
  toFun x := x.val.val; invFun t := RingTruss.ofRing (of t)
  left_inv _ := rfl; right_inv _ := rfl
  map_heapOp' a b c := by
    change ((a.val - b.val + c.val : AbsorberRing T e he).val) = ⦃a.val.val, b.val.val, c.val.val⦄
    rw [bracket_eq]
  map_mul' _ _ := rfl

@[simp, grind =] theorem trussEquiv_apply (x : RingTruss (AbsorberRing T e he)) :
    (trussEquiv : TrussEquiv (RingTruss (AbsorberRing T e he)) T) x = x.val.val := rfl

@[simp, grind =] theorem trussEquiv_symm_apply (t : T) :
    (trussEquiv : TrussEquiv (RingTruss (AbsorberRing T e he)) T).symm t =
      RingTruss.ofRing (of t) := rfl

/-- `AbsorberRing.trussEquiv` sends the zero absorber `RingTruss.ofRing 0` to `e`. -/
theorem trussEquiv_map_zero :
    (trussEquiv : TrussEquiv (RingTruss (AbsorberRing T e he)) T) (RingTruss.ofRing 0) = e := rfl

/-- Naturality of `AbsorberRing.trussEquiv`: passing from `(T₁, e₁) → (T₂, e₂)` to
non-unital rings and back recovers the original truss homomorphism. -/
theorem trussEquiv_naturality {T₁ T₂ : Type*} [Truss T₁] [Truss T₂]
    (f : TrussHom T₁ T₂) {e₁ : T₁} (he₁ : Truss.IsAbsorber e₁)
    {e₂ : T₂} (he₂ : Truss.IsAbsorber e₂) (hf : f e₁ = e₂) (x : T₁) :
    (trussEquiv : TrussEquiv (RingTruss (AbsorberRing T₂ e₂ he₂)) T₂)
      (NonUnitalRingHom.toTrussHom (f.toNonUnitalRingHom he₁ he₂ hf)
        ((trussEquiv : TrussEquiv (RingTruss (AbsorberRing T₁ e₁ he₁)) T₁).symm x)) = f x := rfl
end AbsorberRing

namespace RingTruss
/-- Canonical ring isomorphism $\mathcal{R}(\mathcal{T}(R); 0) \simeq_{+*} R$. -/
@[expose] def ringEquiv (R : Type*) [NonUnitalRing R] :
    AbsorberRing (RingTruss R) (ofRing 0) (isAbsorber_zero R) ≃+* R where
  toFun x := x.val.val; invFun r := AbsorberRing.of (ofRing r)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
  map_add' x y := by
    change (⦃x.val, ofRing 0, y.val⦄).val = x.val.val + y.val.val
    simp only [val_bracket, sub_zero]

@[simp, grind =] theorem ringEquiv_apply (R : Type*) [NonUnitalRing R]
    (x : AbsorberRing (RingTruss R) (ofRing 0) (isAbsorber_zero R)) :
    ringEquiv R x = x.val.val := rfl

@[simp, grind =] theorem ringEquiv_symm_apply (R : Type*) [NonUnitalRing R] (r : R) :
    (ringEquiv R).symm r = AbsorberRing.of (ofRing r) := rfl

/-- Naturality of `RingTruss.ringEquiv`: passing from `R →ₙ+* S` to trusses and back
recovers the original non-unital ring homomorphism. -/
theorem ringEquiv_naturality {R S : Type*} [NonUnitalRing R] [NonUnitalRing S]
    (f : R →ₙ+* S) (r : R) :
    ringEquiv S ((NonUnitalRingHom.toTrussHom f).toNonUnitalRingHom
      (isAbsorber_zero R) (isAbsorber_zero S)
      (NonUnitalRingHom.toTrussHom_map_zero f) ((ringEquiv R).symm r)) = f r := rfl
end RingTruss
end RingTrussCorrespondence

section AbsorberCounterexamples
namespace Truss

/-- Non-surjective truss homomorphism `PUnit` $\to \mathrm{RingTruss}\;\mathbb{Z}$ sending
`PUnit.unit` to $1$. -/
@[expose] def punitToOneRingTrussInt : TrussHom _root_.PUnit (RingTruss ℤ) where
  toFun _ := RingTruss.ofRing 1
  map_heapOp' _ _ _ := RingTruss.ext (by decide)
  map_mul' _ _ := RingTruss.ext (by decide)

@[simp, grind =] theorem punitToOneRingTrussInt_apply (u : _root_.PUnit) :
    punitToOneRingTrussInt u = RingTruss.ofRing 1 := rfl

/-- The image $1 \in \mathrm{RingTruss}\;\mathbb{Z}$ of the absorber `PUnit.unit` under
`Truss.punitToOneRingTrussInt` is not a two-sided absorber of `RingTruss` $\mathbb{Z}$, showing
that non-surjective truss homomorphisms need not preserve absorbers. -/
theorem not_isAbsorber_one_ringTruss_int : ¬ IsAbsorber (RingTruss.ofRing (1 : ℤ)) := by
  intro h
  have hv := congrArg RingTruss.val (h.1 (RingTruss.ofRing 0))
  simp only [RingTruss.val_mul] at hv; revert hv; decide

/-- `Truss.punitToOneRingTrussInt` is not surjective. -/
theorem not_surjective_punitToOneRingTrussInt :
    ¬ Function.Surjective punitToOneRingTrussInt := by
  intro h
  rcases h (RingTruss.ofRing 0) with ⟨u, hu⟩
  have hv := congrArg RingTruss.val hu
  simp only [punitToOneRingTrussInt_apply] at hv; revert hv; decide

/-- Left-zero multiplication $m \cdot n := m$ on `AdditiveHeap` $\mathbb{Z}$. -/
@[expose] def leftZeroIntMul (m _ : AdditiveHeap ℤ) : AdditiveHeap ℤ := m

@[simp, grind =] theorem leftZeroIntMul_apply (m n : AdditiveHeap ℤ) :
    leftZeroIntMul m n = m := rfl

/-- Left-zero multiplication on `AdditiveHeap` $\mathbb{Z}$ satisfies `IsTrussMul`. -/
theorem isTrussMul_leftZeroIntMul : IsTrussMul leftZeroIntMul :=
  ⟨fun _ _ _ ↦ rfl, fun a _ _ _ ↦ (AbelianHeap.heapOp_idem a).symm, fun _ _ _ _ ↦ rfl⟩

/-- Left-zero truss structure on `AdditiveHeap` $\mathbb{Z}$ with $m \cdot n = m$. -/
@[expose, instance_reducible] def leftZeroInt : Truss (AdditiveHeap ℤ) :=
  Truss.ofMul leftZeroIntMul isTrussMul_leftZeroIntMul

/-- Every integer $m \in \mathbb{Z}$ is a left absorber for `Truss.leftZeroInt`. -/
theorem isLeftAbsorber_leftZeroInt (m : AdditiveHeap ℤ) :
    @IsLeftAbsorber (AdditiveHeap ℤ) leftZeroInt m := fun _ ↦ rfl

/-- `Truss.leftZeroInt` admits no right absorber (and hence no two-sided absorber). -/
theorem not_exists_isRightAbsorber_leftZeroInt :
    ¬ ∃ e : AdditiveHeap ℤ, @IsRightAbsorber (AdditiveHeap ℤ) leftZeroInt e := by
  rintro ⟨e, he⟩
  have h0 := @IsLeftAbsorber.eq_of_isRightAbsorber (AdditiveHeap ℤ) leftZeroInt
    (AdditiveHeap.ofAdd 0) e (isLeftAbsorber_leftZeroInt _) he
  have h1 := @IsLeftAbsorber.eq_of_isRightAbsorber (AdditiveHeap ℤ) leftZeroInt
    (AdditiveHeap.ofAdd 1) e (isLeftAbsorber_leftZeroInt _) he
  have hv := congrArg AdditiveHeap.val (h0.trans h1.symm); revert hv; decide

/-- Shifted multiplication $m \star n := m + n + 1$ on `AdditiveHeap` $\mathbb{Z}$. -/
@[expose] def shiftedIntMul (m n : AdditiveHeap ℤ) : AdditiveHeap ℤ :=
  AdditiveHeap.ofAdd (m.val + n.val + 1)

@[simp, grind =] theorem shiftedIntMul_apply (m n : AdditiveHeap ℤ) :
    shiftedIntMul m n = AdditiveHeap.ofAdd (m.val + n.val + 1) := rfl

/-- Shifted multiplication on `AdditiveHeap` $\mathbb{Z}$ satisfies `IsTrussMul`. -/
theorem isTrussMul_shiftedIntMul : IsTrussMul shiftedIntMul := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c; apply AdditiveHeap.ext; dsimp [shiftedIntMul]; omega
  · intro a b c d; apply AdditiveHeap.ext
    simp only [AdditiveHeap.val_bracket, shiftedIntMul]; omega
  · intro a b c d; apply AdditiveHeap.ext
    simp only [AdditiveHeap.val_bracket, shiftedIntMul]; omega

/-- Shifted truss structure on `AdditiveHeap` $\mathbb{Z}$ with $m \star n = m + n + 1$. -/
@[expose, instance_reducible] def shiftedInt : Truss (AdditiveHeap ℤ) :=
  Truss.ofMul shiftedIntMul isTrussMul_shiftedIntMul

/-- `-1` acts as a left multiplicative unit for `Truss.shiftedInt`. -/
theorem shiftedInt_neg_one_mul (m : AdditiveHeap ℤ) :
    @HMul.hMul _ _ _ (@instHMul _ shiftedInt.toMul) (AdditiveHeap.ofAdd (-1)) m = m := by
  apply AdditiveHeap.ext; change (-1 : ℤ) + m.val + 1 = m.val; omega

/-- `-1` acts as a right multiplicative unit for `Truss.shiftedInt`. -/
theorem shiftedInt_mul_neg_one (m : AdditiveHeap ℤ) :
    @HMul.hMul _ _ _ (@instHMul _ shiftedInt.toMul) m (AdditiveHeap.ofAdd (-1)) = m := by
  apply AdditiveHeap.ext; change m.val + (-1 : ℤ) + 1 = m.val; omega

/-- `Truss.shiftedInt` admits neither a left absorber nor a right absorber. -/
theorem not_exists_isLeftOrRightAbsorber_shiftedInt :
    (¬ ∃ e : AdditiveHeap ℤ, @IsLeftAbsorber (AdditiveHeap ℤ) shiftedInt e) ∧
      (¬ ∃ e : AdditiveHeap ℤ, @IsRightAbsorber (AdditiveHeap ℤ) shiftedInt e) := by
  constructor
  · rintro ⟨e, he⟩
    have hv := congrArg AdditiveHeap.val (he (AdditiveHeap.ofAdd 0))
    change e.val + 0 + 1 = e.val at hv; omega
  · rintro ⟨e, he⟩
    have hv := congrArg AdditiveHeap.val (he (AdditiveHeap.ofAdd 0))
    change 0 + e.val + 1 = e.val at hv; omega

end Truss
end AbsorberCounterexamples

end PaperLib
