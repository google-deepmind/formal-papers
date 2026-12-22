module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Image

/-!
# Ternars, Semiheaps, Biunits, and Heaps

Foundational algebraic hierarchy for ternary brackets, semiheaps, biunits, and heaps:
- **Ternars (`Ternar`)**: triple bracket `⁅a, b, c⁆`, curried binary ops (`leftCurrying`,
  `retract`, `rightCurrying`), unary shifts (`leftShift`, `middleShift`, `rightShift`), reversal
  (`Ternar.Rev`, `Ternar.rev`), products (`Prod.instTernar`, `Pi.instTernar`), and bundled
  morphisms/isomorphisms (`TernarHom`, `TernarEquiv`).
- **Semiheaps (`Semiheap`)**: skew-associativity, abelian semiheaps (`Semiheap.IsAbelian`),
  reversal, products, injective pullbacks (`Function.Injective.semiheap`), and the complete lattice
  of subsemiheaps (`Subsemiheap`, `closure`, `gi`, `map`, `comap`, `TernarHom.range`).
- **Biunits and heaps (`IsLeftBiunit`, `IsRightBiunit`, `IsBiunit`, `Heap`)**: biunits with
  morphism/equivalence transfer, heaps, abelian heap characterizations (`Heap.isAbelian_iff`,
  `isAbelian_iff_swap_mid`, `isAbelian_iff_retract_comm`), reversal, products, injective pullbacks,
  and heap structure on subsemiheaps (`Subsemiheap.instHeap`).
- **Concrete witnesses on `ℤ` and `ℤ × Bool`**: abelian heap (`Int.subAddHeap`), dihedral
  non-abelian heap (`Int.dihedralHeap`), abelian semiheap with unique biunit `0`
  (`Int.addSemiheap`), biunit-free abelian semiheap (`Int.addOneSemiheap`), and right-biunit-only
  non-abelian semiheap (`Int.leftZeroSemiheap`).

## Main declarations

- `Ternar`, `Ternar.br`, `Ternar.leftCurrying`, `Ternar.retract`, `Ternar.rightCurrying`,
  `Ternar.leftShift`, `Ternar.middleShift`, `Ternar.rightShift`, `Ternar.Rev`, `Ternar.rev`,
  `Prod.instTernar`, `Pi.instTernar`, `TernarHom`, `TernarEquiv`.
- `Semiheap`, `Semiheap.br_assoc_mid_right`, `Semiheap.ext`, `Semiheap.IsAbelian`,
  `Semiheap.rev`, `Ternar.Rev.instSemiheap`, `Prod.instSemiheap`, `Pi.instSemiheap`,
  `Function.Injective.semiheap`, `Subsemiheap`, `Subsemiheap.instCompleteLattice`,
  `Subsemiheap.closure`, `Subsemiheap.gi`, `Subsemiheap.map`, `Subsemiheap.comap`,
  `TernarHom.range`.
- `Semiheap.IsLeftBiunit`, `Semiheap.IsRightBiunit`, `Semiheap.IsBiunit`, `Heap`, `Heap.ext`,
  `Heap.isBiunit`, `Heap.isAbelian_iff`, `Heap.isAbelian_iff_swap_mid`,
  `Heap.isAbelian_iff_retract_comm`, `Heap.rev`, `Ternar.Rev.instHeap`, `Prod.instHeap`,
  `Pi.instHeap`, `Function.Injective.heap`, `Subsemiheap.instHeap`.
- `Int.subAddHeap`, `Int.dihedralHeap`, `Int.addSemiheap`, `Int.addOneSemiheap`,
  `Int.leftZeroSemiheap`.

## References

* Bernard Rybołowicz, Carlos Zapata-Carratalá, *Biunit pairs in semiheaps and associated
  semigroups*, arXiv:2209.07203 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Ternars, Curried Operations, Reversal, Products, and Morphisms -/

/-- A *ternar* is a type `T` equipped with a ternary bracket `br : T → T → T → T`, denoted
`⁅a, b, c⁆` when `Ternar` is in scope. -/
class Ternar (T : Type*) where
  /-- The ternary bracket `(a, b, c) ↦ ⁅a, b, c⁆`. -/
  br : T → T → T → T

/-- Two `Ternar` structures on the same type are equal iff their brackets agree pointwise. -/
@[ext] theorem Ternar.ext {T : Type*} {t₁ t₂ : Ternar T}
    (h : ∀ a b c : T, @Ternar.br T t₁ a b c = @Ternar.br T t₂ a b c) : t₁ = t₂ := by
  cases t₁; cases t₂; congr; funext a b c; exact h a b c

namespace Ternar
/-- Scoped triple-bracket notation `⁅a, b, c⁆` for `Ternar.br a b c`. -/
scoped notation "⁅" a ", " b ", " c "⁆" => Ternar.br a b c

section Operations
variable {T : Type*} [Ternar T]
/-- Left-curried binary operation `(x, y) ↦ ⁅a, x, y⁆` fixing the first argument `a`. -/
def leftCurrying (a x y : T) : T := br a x y

/-- Definitional unfolding of `Ternar.leftCurrying`. -/
theorem leftCurrying_def (a : T) : leftCurrying a = fun x y ↦ br a x y := rfl

@[simp, grind =] theorem leftCurrying_apply (a x y : T) : leftCurrying a x y = br a x y := rfl

/-- Retract binary operation `(x, y) ↦ ⁅x, a, y⁆` fixing the middle argument `a`. -/
def retract (a x y : T) : T := br x a y

/-- Definitional unfolding of `Ternar.retract`. -/
theorem retract_def (a : T) : retract a = fun x y ↦ br x a y := rfl

@[simp, grind =] theorem retract_apply (a x y : T) : retract a x y = br x a y := rfl

/-- Right-curried binary operation `(x, y) ↦ ⁅x, y, a⁆` fixing the third argument `a`. -/
def rightCurrying (a x y : T) : T := br x y a

/-- Definitional unfolding of `Ternar.rightCurrying`. -/
theorem rightCurrying_def (a : T) : rightCurrying a = fun x y ↦ br x y a := rfl

@[simp, grind =] theorem rightCurrying_apply (a x y : T) : rightCurrying a x y = br x y a := rfl

/-- Left unary shift `x ↦ ⁅a, b, x⁆` fixing the first two arguments `a, b`. -/
def leftShift (a b x : T) : T := br a b x

/-- Definitional unfolding of `Ternar.leftShift`. -/
theorem leftShift_def (a b : T) : leftShift a b = fun x ↦ br a b x := rfl

@[simp, grind =] theorem leftShift_apply (a b x : T) : leftShift a b x = br a b x := rfl

/-- Middle unary shift `x ↦ ⁅a, x, b⁆` fixing the outer arguments `a, b`. -/
def middleShift (a b x : T) : T := br a x b

/-- Definitional unfolding of `Ternar.middleShift`. -/
theorem middleShift_def (a b : T) : middleShift a b = fun x ↦ br a x b := rfl

@[simp, grind =] theorem middleShift_apply (a b x : T) : middleShift a b x = br a x b := rfl

/-- Right unary shift `x ↦ ⁅x, a, b⁆` fixing the last two arguments `a, b`. -/
def rightShift (a b x : T) : T := br x a b

/-- Definitional unfolding of `Ternar.rightShift`. -/
theorem rightShift_def (a b : T) : rightShift a b = fun x ↦ br x a b := rfl

@[simp, grind =] theorem rightShift_apply (a b x : T) : rightShift a b x = br x a b := rfl
end Operations

/-- Reverses the ternary bracket on `T` in place: `(Ternar.rev T).br a b c = br c b a`. -/
@[instance_reducible] def rev (T : Type*) [Ternar T] : Ternar T where br a b c := br c b a

/-- Evaluating the bracket of `Ternar.rev T` reverses the outer arguments. -/
theorem rev_br (T : Type*) [Ternar T] (a b c : T) : (rev T).br a b c = br c b a := rfl

/-- Reversing a `Ternar` structure twice recovers the original `Ternar`. -/
theorem rev_rev (T : Type*) [inst : Ternar T] : @rev T (rev T) = inst := Ternar.ext fun _ _ _ ↦ rfl

/-- Type wrapper equipping `T` with the reversed ternary bracket `br a b c = mk (br c b a)`. -/
@[ext] structure Rev (T : Type*) where
  /-- Wraps an element of `T` into `Ternar.Rev T`. -/
  mk ::
  /-- Extracts the underlying element of `T`. -/
  unrev : T

namespace Rev
variable {T : Type*}
@[simp] theorem mk_unrev (a : Rev T) : mk a.unrev = a := rfl

@[simp] theorem unrev_mk (a : T) : (mk a).unrev = a := rfl

/-- `Ternar.Rev.mk` is injective. -/
theorem mk_injective : Function.Injective (mk : T → Rev T) := fun _ _ h ↦ congrArg unrev h

/-- `Ternar.Rev.unrev` is injective. -/
theorem unrev_injective : Function.Injective (unrev : Rev T → T) :=
  fun a b h ↦ by cases a; cases b; cases h; rfl

/-- Injectivity equivalence for `Ternar.Rev.mk`. -/
theorem mk_inj {a b : T} : (mk a : Rev T) = mk b ↔ a = b := mk_injective.eq_iff

@[simp] theorem unrev_inj {a b : Rev T} : a.unrev = b.unrev ↔ a = b := unrev_injective.eq_iff

/-- `Ternar.Rev T` is inhabited when `T` is inhabited. -/
instance instInhabited [Inhabited T] : Inhabited (Rev T) := ⟨mk default⟩

/-- `Ternar.Rev T` is a subsingleton when `T` is a subsingleton. -/
instance instSubsingleton [Subsingleton T] : Subsingleton (Rev T) := unrev_injective.subsingleton

/-- `Ternar.Rev T` is nontrivial when `T` is nontrivial. -/
instance instNontrivial [Nontrivial T] : Nontrivial (Rev T) := mk_injective.nontrivial

/-- Reversed `Ternar` structure on `Ternar.Rev T`: `br a b c = mk (br c.unrev b.unrev a.unrev)`. -/
instance instTernar [Ternar T] : Ternar (Rev T) where
  br a b c := mk (br c.unrev b.unrev a.unrev)

@[simp, grind =] theorem unrev_br [Ternar T] (a b c : Rev T) :
    (br a b c).unrev = br c.unrev b.unrev a.unrev := rfl

@[simp, grind =] theorem br_mk [Ternar T] (a b c : T) : br (mk a) (mk b) (mk c) = mk (br c b a) :=
  rfl
end Rev
end Ternar

namespace Prod
/-- Coordinatewise `Ternar` structure on `S × T`. -/
instance instTernar {S T : Type*} [Ternar S] [Ternar T] : Ternar (S × T) where
  br a b c := (Ternar.br a.1 b.1 c.1, Ternar.br a.2 b.2 c.2)

@[simp, grind =] theorem fst_br {S T : Type*} [Ternar S] [Ternar T] (a b c : S × T) :
    (Ternar.br a b c).1 = Ternar.br a.1 b.1 c.1 := rfl

@[simp, grind =] theorem snd_br {S T : Type*} [Ternar S] [Ternar T] (a b c : S × T) :
    (Ternar.br a b c).2 = Ternar.br a.2 b.2 c.2 := rfl

@[simp] theorem mk_br {S T : Type*} [Ternar S] [Ternar T] (a₁ b₁ c₁ : S) (a₂ b₂ c₂ : T) :
    Ternar.br (a₁, a₂) (b₁, b₂) (c₁, c₂) = (Ternar.br a₁ b₁ c₁, Ternar.br a₂ b₂ c₂) := rfl
end Prod

namespace Pi
/-- Pointwise `Ternar` structure on dependent function types `∀ i, T i`. -/
instance instTernar {ι : Type*} {T : ι → Type*} [∀ i, Ternar (T i)] : Ternar (∀ i, T i) where
  br a b c i := Ternar.br (a i) (b i) (c i)

@[simp, grind =] theorem br_apply {ι : Type*} {T : ι → Type*} [∀ i, Ternar (T i)]
    (a b c : ∀ i, T i) (i : ι) : Ternar.br a b c i = Ternar.br (a i) (b i) (c i) := rfl
end Pi

/-- Bundled homomorphism between ternars (and hence between semiheaps or heaps): a map
`toFun : S → T` preserving the ternary bracket `Ternar.br`. -/
structure TernarHom (S T : Type*) [Ternar S] [Ternar T] where
  /-- Underlying function of a `TernarHom`. -/
  toFun : S → T
  /-- Preservation of the ternary bracket `Ternar.br`. -/
  map_br' : ∀ a b c : S, toFun (Ternar.br a b c) = Ternar.br (toFun a) (toFun b) (toFun c)

namespace TernarHom
section Basic
variable {S T U V : Type*} [Ternar S] [Ternar T] [Ternar U] [Ternar V]
/-- `FunLike` instance for `TernarHom`. -/
instance instFunLike : FunLike (TernarHom S T) S T where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : TernarHom S T) : f.toFun = f := rfl

@[ext] theorem ext {f g : TernarHom S T} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_br (f : TernarHom S T) (a b c : S) :
    f (Ternar.br a b c) = Ternar.br (f a) (f b) (f c) := f.map_br' a b c

variable (S) in
/-- Identity `TernarHom` on `S`. -/
def id : TernarHom S S where toFun := _root_.id; map_br' _ _ _ := rfl

/-- `TernarHom S S` is inhabited by `TernarHom.id S`. -/
instance instInhabited : Inhabited (TernarHom S S) := ⟨id S⟩

@[simp, grind =] theorem id_apply (x : S) : id S x = x := rfl

@[simp] theorem coe_id : ⇑(id S) = _root_.id := rfl

/-- Composition `g.comp f` of `TernarHom`s. -/
def comp (g : TernarHom T U) (f : TernarHom S T) : TernarHom S U where
  toFun := g ∘ f; map_br' a b c := by simp

@[simp, grind =] theorem comp_apply (g : TernarHom T U) (f : TernarHom S T) (x : S) :
    (g.comp f) x = g (f x) := rfl

@[simp] theorem coe_comp (g : TernarHom T U) (f : TernarHom S T) : ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem comp_id (f : TernarHom S T) : f.comp (id S) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : TernarHom S T) : (id T).comp f = f := ext fun _ ↦ rfl

/-- Associativity of `TernarHom.comp`. -/
theorem comp_assoc (h : TernarHom U V) (g : TernarHom T U) (f : TernarHom S T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Preservation of `Ternar.leftCurrying` under a `TernarHom`. -/
theorem map_leftCurrying (f : TernarHom S T) (a x y : S) :
    f (Ternar.leftCurrying a x y) = Ternar.leftCurrying (f a) (f x) (f y) := f.map_br a x y

/-- Preservation of `Ternar.retract` under a `TernarHom`. -/
theorem map_retract (f : TernarHom S T) (a x y : S) :
    f (Ternar.retract a x y) = Ternar.retract (f a) (f x) (f y) := f.map_br x a y

/-- Preservation of `Ternar.rightCurrying` under a `TernarHom`. -/
theorem map_rightCurrying (f : TernarHom S T) (a x y : S) :
    f (Ternar.rightCurrying a x y) = Ternar.rightCurrying (f a) (f x) (f y) := f.map_br x y a

/-- Preservation of `Ternar.leftShift` under a `TernarHom`. -/
theorem map_leftShift (f : TernarHom S T) (a b x : S) :
    f (Ternar.leftShift a b x) = Ternar.leftShift (f a) (f b) (f x) := f.map_br a b x

/-- Preservation of `Ternar.middleShift` under a `TernarHom`. -/
theorem map_middleShift (f : TernarHom S T) (a b x : S) :
    f (Ternar.middleShift a b x) = Ternar.middleShift (f a) (f b) (f x) := f.map_br a x b

/-- Preservation of `Ternar.rightShift` under a `TernarHom`. -/
theorem map_rightShift (f : TernarHom S T) (a b x : S) :
    f (Ternar.rightShift a b x) = Ternar.rightShift (f a) (f b) (f x) := f.map_br x a b
end Basic
end TernarHom

/-- Bundled isomorphism between ternars (and hence between semiheaps or heaps): a bijection
`S ≃ T` preserving the ternary bracket `Ternar.br`. -/
structure TernarEquiv (S T : Type*) [Ternar S] [Ternar T] extends S ≃ T, TernarHom S T
/-- Underlying bijection of a `TernarEquiv`. -/
add_decl_doc TernarEquiv.toEquiv
/-- Underlying `TernarHom` of a `TernarEquiv`. -/
add_decl_doc TernarEquiv.toTernarHom

namespace TernarEquiv
variable {S T U V : Type*} [Ternar S] [Ternar T] [Ternar U] [Ternar V]

/-- `EquivLike` instance for `TernarEquiv`. -/
instance instEquivLike : EquivLike (TernarEquiv S T) S T where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[simp] theorem toEquiv_eq_coe (e : TernarEquiv S T) : e.toEquiv = e := rfl

@[simp] theorem coe_toEquiv (e : TernarEquiv S T) : ⇑(e : S ≃ T) = e := rfl

@[simp] theorem coe_toTernarHom (e : TernarEquiv S T) : ⇑e.toTernarHom = e := rfl

@[simp] theorem toFun_eq_coe (e : TernarEquiv S T) : e.toFun = e := rfl

@[ext] theorem ext {e₁ e₂ : TernarEquiv S T} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_br (e : TernarEquiv S T) (a b c : S) :
    e (Ternar.br a b c) = Ternar.br (e a) (e b) (e c) := e.map_br' a b c

/-- Bijectivity of a `TernarEquiv`. -/
protected theorem bijective (e : TernarEquiv S T) : Function.Bijective e := EquivLike.bijective e

/-- Injectivity of a `TernarEquiv`. -/
protected theorem injective (e : TernarEquiv S T) : Function.Injective e := EquivLike.injective e

/-- Surjectivity of a `TernarEquiv`. -/
protected theorem surjective (e : TernarEquiv S T) : Function.Surjective e := EquivLike.surjective e

variable (S) in
/-- Identity `TernarEquiv` on `S`. -/
@[refl] def refl : TernarEquiv S S := { Equiv.refl S with map_br' := fun _ _ _ ↦ rfl }

/-- `TernarEquiv S S` is inhabited by `TernarEquiv.refl S`. -/
instance instInhabited : Inhabited (TernarEquiv S S) := ⟨refl S⟩

@[simp, grind =] theorem refl_apply (x : S) : refl S x = x := rfl

@[simp] theorem coe_refl : ⇑(refl S) = _root_.id := rfl

@[simp] theorem toTernarHom_refl : (refl S).toTernarHom = TernarHom.id S := rfl

/-- Inverse `TernarEquiv` of a `TernarEquiv`. -/
@[symm] def symm (e : TernarEquiv S T) : TernarEquiv T S :=
  { e.toEquiv.symm with
    map_br' := fun a b c ↦ e.injective <| by
      change e (e.invFun (Ternar.br a b c)) =
        e (Ternar.br (e.invFun a) (e.invFun b) (e.invFun c))
      rw [e.map_br, show e (e.invFun (Ternar.br a b c)) = Ternar.br a b c from e.right_inv _,
        show e (e.invFun a) = a from e.right_inv a, show e (e.invFun b) = b from e.right_inv b,
        show e (e.invFun c) = c from e.right_inv c] }

@[simp] theorem coe_toEquiv_symm (e : TernarEquiv S T) : ⇑(e : S ≃ T).symm = e.symm := rfl

@[simp] theorem invFun_eq_symm (e : TernarEquiv S T) : e.invFun = e.symm := rfl

@[simp, grind =] theorem symm_symm (e : TernarEquiv S T) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_apply_apply (e : TernarEquiv S T) (x : S) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : TernarEquiv S T) (y : T) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

@[simp] theorem refl_symm : (refl S).symm = refl S := rfl

/-- Characterization of `e.symm y = x` as `y = e x`. -/
theorem symm_apply_eq (e : TernarEquiv S T) {y : T} {x : S} :
    e.symm y = x ↔ y = e x := e.toEquiv.symm_apply_eq

/-- Characterization of `x = e.symm y` as `e x = y`. -/
theorem eq_symm_apply (e : TernarEquiv S T) {y : T} {x : S} :
    x = e.symm y ↔ e x = y := e.toEquiv.eq_symm_apply

/-- Composition of `TernarEquiv`s in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[trans] def trans (e₁ : TernarEquiv S T) (e₂ : TernarEquiv T U) : TernarEquiv S U :=
  { e₁.toEquiv.trans e₂.toEquiv with map_br' := fun _ _ _ ↦ by simp }

@[simp, grind =] theorem trans_apply (e₁ : TernarEquiv S T) (e₂ : TernarEquiv T U) (x : S) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem coe_trans (e₁ : TernarEquiv S T) (e₂ : TernarEquiv T U) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp] theorem toTernarHom_trans (e₁ : TernarEquiv S T) (e₂ : TernarEquiv T U) :
    (e₁.trans e₂).toTernarHom = e₂.toTernarHom.comp e₁.toTernarHom := rfl

@[simp] theorem symm_trans_apply (e₁ : TernarEquiv S T) (e₂ : TernarEquiv T U) (z : U) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp, grind =] theorem trans_refl (e : TernarEquiv S T) : e.trans (refl T) = e := by ext x; rfl

@[simp, grind =] theorem refl_trans (e : TernarEquiv S T) : (refl S).trans e = e := by ext x; rfl

/-- Associativity of `TernarEquiv.trans`. -/
theorem trans_assoc (e₁ : TernarEquiv S T) (e₂ : TernarEquiv T U) (e₃ : TernarEquiv U V) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

@[simp, grind =] theorem symm_trans_self (e : TernarEquiv S T) :
    e.symm.trans e = refl T := by ext x; simp

@[simp, grind =] theorem self_trans_symm (e : TernarEquiv S T) :
    e.trans e.symm = refl S := by ext x; simp

/-- Upgrades a bijective `TernarHom` to a `TernarEquiv`. -/
noncomputable def ofBijective (f : TernarHom S T) (hf : Function.Bijective f) :
    TernarEquiv S T := { Equiv.ofBijective f hf with map_br' := f.map_br }

@[simp, grind =] theorem ofBijective_apply (f : TernarHom S T) (hf : Function.Bijective f)
    (x : S) : ofBijective f hf x = f x := rfl

@[simp] theorem coe_ofBijective (f : TernarHom S T) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

@[simp] theorem toTernarHom_ofBijective (f : TernarHom S T) (hf : Function.Bijective f) :
    (ofBijective f hf).toTernarHom = f := by ext x; rfl

/-- Preservation of `Ternar.leftCurrying` under a `TernarEquiv`. -/
theorem map_leftCurrying (e : TernarEquiv S T) (a x y : S) :
    e (Ternar.leftCurrying a x y) = Ternar.leftCurrying (e a) (e x) (e y) := e.map_br a x y

/-- Preservation of `Ternar.retract` under a `TernarEquiv`. -/
theorem map_retract (e : TernarEquiv S T) (a x y : S) :
    e (Ternar.retract a x y) = Ternar.retract (e a) (e x) (e y) := e.map_br x a y

/-- Preservation of `Ternar.rightCurrying` under a `TernarEquiv`. -/
theorem map_rightCurrying (e : TernarEquiv S T) (a x y : S) :
    e (Ternar.rightCurrying a x y) = Ternar.rightCurrying (e a) (e x) (e y) := e.map_br x y a

/-- Preservation of `Ternar.leftShift` under a `TernarEquiv`. -/
theorem map_leftShift (e : TernarEquiv S T) (a b x : S) :
    e (Ternar.leftShift a b x) = Ternar.leftShift (e a) (e b) (e x) := e.map_br a b x

/-- Preservation of `Ternar.middleShift` under a `TernarEquiv`. -/
theorem map_middleShift (e : TernarEquiv S T) (a b x : S) :
    e (Ternar.middleShift a b x) = Ternar.middleShift (e a) (e b) (e x) := e.map_br a x b

/-- Preservation of `Ternar.rightShift` under a `TernarEquiv`. -/
theorem map_rightShift (e : TernarEquiv S T) (a b x : S) :
    e (Ternar.rightShift a b x) = Ternar.rightShift (e a) (e b) (e x) := e.map_br x a b
end TernarEquiv

/-! ### Section 2: Semiheaps, Abelian Semiheaps, Pullbacks, and Subsemiheaps -/

/-- A *semiheap* is a ternar `S` satisfying Vagner's left-middle and left-right skew-associativity
axioms: `⁅⁅a, b, c⁆, d, e⁆ = ⁅a, ⁅d, c, b⁆, e⁆ = ⁅a, b, ⁅c, d, e⁆⁆`. -/
class Semiheap (S : Type*) extends Ternar S where
  /-- Left-to-middle skew-associativity: `⁅⁅a, b, c⁆, d, e⁆ = ⁅a, ⁅d, c, b⁆, e⁆`. -/
  br_assoc_left : ∀ a b c d e : S, br (br a b c) d e = br a (br d c b) e
  /-- Outer ternary associativity: `⁅⁅a, b, c⁆, d, e⁆ = ⁅a, b, ⁅c, d, e⁆⁆`. -/
  br_assoc_right : ∀ a b c d e : S, br (br a b c) d e = br a b (br c d e)

/-- Two `Semiheap` structures on `S` are equal iff their brackets agree pointwise. -/
@[ext] theorem Semiheap.ext {S : Type*} {s₁ s₂ : Semiheap S}
    (h : ∀ a b c : S, @Ternar.br S s₁.toTernar a b c = @Ternar.br S s₂.toTernar a b c) :
    s₁ = s₂ := by cases s₁; cases s₂; congr; exact Ternar.ext h

namespace Semiheap
section Laws
variable {S : Type*} [Semiheap S]
/-- Middle-to-right skew-associativity: `⁅a, ⁅d, c, b⁆, e⁆ = ⁅a, b, ⁅c, d, e⁆⁆`. -/
theorem br_assoc_mid_right (a b c d e : S) :
    Ternar.br a (Ternar.br d c b) e = Ternar.br a b (Ternar.br c d e) :=
  (br_assoc_left a b c d e).symm.trans (br_assoc_right a b c d e)
end Laws

/-- A ternar (in particular, a semiheap or heap) is *abelian* if its ternary bracket is symmetric
in its outer arguments: `⁅a, b, c⁆ = ⁅c, b, a⁆`. -/
class IsAbelian (S : Type*) [Ternar S] : Prop where
  /-- Outer-argument symmetry `⁅a, b, c⁆ = ⁅c, b, a⁆`. -/
  br_comm : ∀ a b c : S, Ternar.br a b c = Ternar.br c b a

section Abelian
variable {S T : Type*} [Ternar S] [Ternar T]
variable (S) in
/-- Definitional characterization of `Semiheap.IsAbelian`. -/
theorem isAbelian_def :
    IsAbelian S ↔ ∀ a b c : S, Ternar.br a b c = Ternar.br c b a := ⟨fun h ↦ h.br_comm, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Semiheap.IsAbelian` via outer-argument symmetry. -/
@[grind =] theorem isAbelian_iff :
    IsAbelian S ↔ ∀ a b c : S, Ternar.br a b c = Ternar.br c b a := ⟨fun h ↦ h.br_comm, fun h ↦ ⟨h⟩⟩

/-- `Semiheap.IsAbelian` descends along surjective `TernarHom`s. -/
theorem IsAbelian.of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    [h : IsAbelian S] : IsAbelian T := by
  refine ⟨fun a b c ↦ ?_⟩
  obtain ⟨a₀, rfl⟩ := hf a; obtain ⟨b₀, rfl⟩ := hf b; obtain ⟨c₀, rfl⟩ := hf c
  simp only [← f.map_br, h.br_comm a₀ b₀ c₀]

/-- `Semiheap.IsAbelian` reflects along injective `TernarHom`s. -/
theorem IsAbelian.of_injective {f : TernarHom S T} (hf : Function.Injective f)
    [h : IsAbelian T] : IsAbelian S := ⟨fun a b c ↦ hf <| by simp only [f.map_br, h.br_comm]⟩

/-- `Semiheap.IsAbelian` is preserved under `TernarEquiv`. -/
theorem isAbelian_congr (e : TernarEquiv S T) : IsAbelian S ↔ IsAbelian T :=
  ⟨fun _ ↦ IsAbelian.of_surjective (f := e.toTernarHom) e.surjective,
   fun _ ↦ IsAbelian.of_injective (f := e.toTernarHom) e.injective⟩

/-- Transfers `Semiheap.IsAbelian` forward along a `TernarEquiv`. -/
theorem IsAbelian.of_ternarEquiv (e : TernarEquiv S T) [IsAbelian S] : IsAbelian T :=
  (isAbelian_congr e).mp ‹_›
end Abelian

/-- Reverses a semiheap `S` in place: `br_rev a b c = br c b a` is again a semiheap. -/
@[instance_reducible] def rev (S : Type*) [Semiheap S] : Semiheap S where
  toTernar := Ternar.rev S
  br_assoc_left a b c d e := (br_assoc_mid_right e d c b a).symm
  br_assoc_right a b c d e := (br_assoc_right e d c b a).symm

/-- Reversing a `Semiheap` structure twice recovers the original `Semiheap`. -/
theorem rev_rev (S : Type*) [inst : Semiheap S] : @rev S (rev S) = inst :=
  Semiheap.ext fun _ _ _ ↦ rfl
end Semiheap

namespace Ternar.Rev
/-- Reversed `Semiheap` structure on `Ternar.Rev S`. -/
instance instSemiheap {S : Type*} [Semiheap S] : Semiheap (Rev S) where
  br_assoc_left _ _ _ _ _ := congrArg mk (Semiheap.br_assoc_mid_right _ _ _ _ _).symm
  br_assoc_right _ _ _ _ _ := congrArg mk (Semiheap.br_assoc_right _ _ _ _ _).symm

/-- `Ternar.Rev T` is abelian when `T` is abelian. -/
instance instIsAbelian {T : Type*} [Ternar T] [Semiheap.IsAbelian T] :
    Semiheap.IsAbelian (Rev T) :=
  ⟨fun a b c ↦ congrArg mk (Semiheap.IsAbelian.br_comm c.unrev b.unrev a.unrev)⟩

@[simp] theorem isAbelian_iff {T : Type*} [Ternar T] :
    Semiheap.IsAbelian (Rev T) ↔ Semiheap.IsAbelian T :=
  ⟨fun h ↦ ⟨fun a b c ↦ by simpa using h.br_comm (mk c) (mk b) (mk a)⟩, fun _ ↦ inferInstance⟩
end Ternar.Rev

namespace Prod
/-- Coordinatewise `Semiheap` structure on `S × T`. -/
instance instSemiheap {S T : Type*} [Semiheap S] [Semiheap T] : Semiheap (S × T) where
  br_assoc_left _ _ _ _ _ :=
    Prod.ext (Semiheap.br_assoc_left _ _ _ _ _) (Semiheap.br_assoc_left _ _ _ _ _)
  br_assoc_right _ _ _ _ _ :=
    Prod.ext (Semiheap.br_assoc_right _ _ _ _ _) (Semiheap.br_assoc_right _ _ _ _ _)

/-- Product of abelian ternars is abelian. -/
instance instIsAbelian {S T : Type*} [Ternar S] [Ternar T]
    [Semiheap.IsAbelian S] [Semiheap.IsAbelian T] : Semiheap.IsAbelian (S × T) :=
  ⟨fun _ _ _ ↦ Prod.ext (Semiheap.IsAbelian.br_comm _ _ _) (Semiheap.IsAbelian.br_comm _ _ _)⟩
end Prod

namespace Pi
/-- Pointwise `Semiheap` structure on dependent function types `∀ i, S i`. -/
instance instSemiheap {ι : Type*} {S : ι → Type*} [∀ i, Semiheap (S i)] :
    Semiheap (∀ i, S i) where
  br_assoc_left _ _ _ _ _ := funext fun _ ↦ Semiheap.br_assoc_left _ _ _ _ _
  br_assoc_right _ _ _ _ _ := funext fun _ ↦ Semiheap.br_assoc_right _ _ _ _ _

/-- Pointwise product of abelian ternars is abelian. -/
instance instIsAbelian {ι : Type*} {T : ι → Type*} [∀ i, Ternar (T i)]
    [∀ i, Semiheap.IsAbelian (T i)] : Semiheap.IsAbelian (∀ i, T i) :=
  ⟨fun _ _ _ ↦ funext fun _ ↦ Semiheap.IsAbelian.br_comm _ _ _⟩
end Pi

/-- A type `R` equipped with a `Ternar` structure is a `Semiheap` if it admits an injective
`Ternar`-preserving map into a `Semiheap`. -/
protected abbrev Function.Injective.semiheap {R S : Type*} [Ternar R] [Semiheap S]
    (f : R → S) (hf : Function.Injective f)
    (br : ∀ a b c : R, f (Ternar.br a b c) = Ternar.br (f a) (f b) (f c)) : Semiheap R where
  br_assoc_left a b c d e := hf <| by simp only [br]; exact Semiheap.br_assoc_left _ _ _ _ _
  br_assoc_right a b c d e := hf <| by simp only [br]; exact Semiheap.br_assoc_right _ _ _ _ _

/-- A *subsemiheap* of a ternar (in particular, a semiheap) `S` is a subset `carrier ⊆ S` closed
under the ternary bracket `Ternar.br`. -/
structure Subsemiheap (S : Type*) [Ternar S] where
  /-- Underlying subset of `S`. -/
  carrier : Set S
  /-- Closure of `carrier` under `Ternar.br`. -/
  br_mem' : ∀ {a b c : S}, a ∈ carrier → b ∈ carrier → c ∈ carrier →
    Ternar.br a b c ∈ carrier

namespace Subsemiheap
section Basic
variable {S T U : Type*} [Ternar S] [Ternar T] [Ternar U]

/-- `SetLike` instance identifying a `Subsemiheap S` with its carrier set. -/
instance instSetLike : SetLike (Subsemiheap S) S where
  coe H := H.carrier; coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

/-- Inclusion partial order on `Subsemiheap S`. -/
instance instPartialOrder : PartialOrder (Subsemiheap S) := .ofSetLike (Subsemiheap S)

@[simp, grind =] theorem mem_carrier {H : Subsemiheap S} {x : S} : x ∈ H.carrier ↔ x ∈ H := Iff.rfl

@[simp, grind =] theorem mem_mk {s : Set S} {h} {x : S} :
    x ∈ (⟨s, h⟩ : Subsemiheap S) ↔ x ∈ s := Iff.rfl

@[ext] theorem ext {H₁ H₂ : Subsemiheap S} (h : ∀ x, x ∈ H₁ ↔ x ∈ H₂) : H₁ = H₂ := SetLike.ext h

/-- Closure of a subsemiheap under `Ternar.br`. -/
theorem br_mem (H : Subsemiheap S) {a b c : S} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) :
    Ternar.br a b c ∈ H := H.br_mem' ha hb hc

/-- Induced `Ternar` structure on the subtype `↥H` of a subsemiheap. -/
instance instTernar (H : Subsemiheap S) : Ternar H where
  br a b c := ⟨Ternar.br a.val b.val c.val, H.br_mem a.property b.property c.property⟩

@[simp, grind =] theorem coe_br (H : Subsemiheap S) (a b c : H) :
    ((Ternar.br a b c : H) : S) = Ternar.br (a : S) (b : S) (c : S) := rfl

/-- Induced `Semiheap` structure on the subtype `↥H` of a subsemiheap of a semiheap. -/
instance instSemiheap {S₀ : Type*} [Semiheap S₀] (H : Subsemiheap S₀) : Semiheap H :=
  Subtype.val_injective.semiheap Subtype.val fun _ _ _ ↦ rfl

/-- Canonical inclusion homomorphism `H → S` of a subsemiheap. -/
def subtype (H : Subsemiheap S) : TernarHom H S where toFun := Subtype.val; map_br' _ _ _ := rfl

@[simp, grind =] theorem subtype_apply (H : Subsemiheap S) (x : H) : H.subtype x = x.val := rfl

/-- Top subsemiheap `⊤ = Set.univ`. -/
instance instTop : Top (Subsemiheap S) where top := ⟨Set.univ, fun _ _ _ ↦ trivial⟩

/-- Bottom subsemiheap `⊥ = ∅`. -/
instance instBot : Bot (Subsemiheap S) where bot := ⟨∅, fun ha _ _ ↦ False.elim ha⟩

/-- `Subsemiheap S` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Subsemiheap S) := ⟨⊥⟩

/-- Binary intersection `H₁ ⊓ H₂` of subsemiheaps. -/
instance instMin : Min (Subsemiheap S) where
  min H₁ H₂ := ⟨(H₁ : Set S) ∩ H₂,
    fun ha hb hc ↦ ⟨H₁.br_mem ha.1 hb.1 hc.1, H₂.br_mem ha.2 hb.2 hc.2⟩⟩

/-- Arbitrary intersection `sInf` of a set of subsemiheaps. -/
instance instInfSet : InfSet (Subsemiheap S) where
  sInf 𝒜 := ⟨⋂ H ∈ 𝒜, (H : Set S), fun ha hb hc ↦ Set.mem_iInter₂.2 fun H hH ↦
    H.br_mem (Set.mem_iInter₂.1 ha H hH) (Set.mem_iInter₂.1 hb H hH) (Set.mem_iInter₂.1 hc H hH)⟩

@[simp] theorem mem_top (x : S) : x ∈ (⊤ : Subsemiheap S) := trivial

@[simp] theorem coe_top : ((⊤ : Subsemiheap S) : Set S) = Set.univ := rfl

@[simp] theorem notMem_bot (x : S) : x ∉ (⊥ : Subsemiheap S) := id

@[simp] theorem coe_bot : ((⊥ : Subsemiheap S) : Set S) = ∅ := rfl

@[simp, grind =] theorem mem_inf {H₁ H₂ : Subsemiheap S} {x : S} :
    x ∈ H₁ ⊓ H₂ ↔ x ∈ H₁ ∧ x ∈ H₂ := Iff.rfl

@[simp] theorem coe_inf (H₁ H₂ : Subsemiheap S) :
    ((H₁ ⊓ H₂ : Subsemiheap S) : Set S) = (H₁ : Set S) ∩ H₂ := rfl

@[simp, grind =] theorem mem_sInf {𝒜 : Set (Subsemiheap S)} {x : S} : x ∈ sInf 𝒜 ↔ ∀ H ∈ 𝒜, x ∈ H :=
  Set.mem_iInter₂

@[simp] theorem coe_sInf (𝒜 : Set (Subsemiheap S)) :
    ((sInf 𝒜 : Subsemiheap S) : Set S) = ⋂ H ∈ 𝒜, (H : Set S) := rfl

@[simp, grind =] theorem mem_iInf {ι : Sort*} {H : ι → Subsemiheap S} {x : S} :
    x ∈ ⨅ i, H i ↔ ∀ i, x ∈ H i := by simp only [iInf, mem_sInf, Set.forall_mem_range]

@[simp] theorem coe_iInf {ι : Sort*} {H : ι → Subsemiheap S} :
    ((⨅ i, H i : Subsemiheap S) : Set S) = ⋂ i, (H i : Set S) := by
  simp only [iInf, coe_sInf, Set.biInter_range]

/-- Complete lattice structure on `Subsemiheap S` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (Subsemiheap S) :=
  { completeLatticeOfInf (Subsemiheap S) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·), lt := (· < ·), bot := ⊥, bot_le := fun _ _ hx ↦ False.elim hx,
    top := ⊤, le_top := fun _ _ _ ↦ trivial, inf := (· ⊓ ·), sInf := InfSet.sInf,
    le_inf := fun _ _ _ h₁ h₂ _ hx ↦ ⟨h₁ hx, h₂ hx⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Smallest subsemiheap of `S` containing `A : Set S`. -/
def closure (A : Set S) : Subsemiheap S := sInf {H : Subsemiheap S | A ⊆ H}

/-- Definitional unfolding of `Subsemiheap.closure`. -/
theorem closure_def (A : Set S) : closure A = sInf {H : Subsemiheap S | A ⊆ H} := rfl

/-- Membership in `Subsemiheap.closure A` via quantification over enclosing subsemiheaps. -/
theorem mem_closure_iff {A : Set S} {x : S} :
    x ∈ closure A ↔ ∀ H : Subsemiheap S, A ⊆ H → x ∈ H := mem_sInf

@[simp] theorem subset_closure {A : Set S} : A ⊆ (closure A : Set S) :=
  fun _ hx ↦ mem_closure_iff.2 fun _ hH ↦ hH hx

@[simp, grind =] theorem closure_le {A : Set S} {H : Subsemiheap S} : closure A ≤ H ↔ A ⊆ H :=
  ⟨Set.Subset.trans subset_closure, fun h ↦ sInf_le h⟩

/-- Monotonicity of `Subsemiheap.closure`. -/
@[gcongr] theorem closure_mono {A B : Set S} (h : A ⊆ B) : closure A ≤ closure B :=
  closure_le.2 (h.trans subset_closure)

/-- Induction principle for membership in `Subsemiheap.closure A`. -/
@[elab_as_elim] theorem closure_induction {A : Set S} {motive : (x : S) → x ∈ closure A → Prop}
    (mem : ∀ x (h : x ∈ A), motive x (subset_closure h))
    (br : ∀ a b c ha hb hc,
      motive a ha → motive b hb → motive c hc → motive (Ternar.br a b c) (br_mem _ ha hb hc))
    {x : S} (hx : x ∈ closure A) : motive x hx :=
  let H : Subsemiheap S :=
    { carrier := {y | ∃ hy, motive y hy}
      br_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ↦ ⟨_, br _ _ _ _ _ _ ha hb hc⟩ }
  (closure_le (H := H)).2 (fun y hy ↦ ⟨subset_closure hy, mem y hy⟩) hx |>.elim fun _ ↦ id

variable (S) in
/-- Galois insertion between `Subsemiheap.closure` and coercion `Subsemiheap S → Set S`. -/
def gi : GaloisInsertion (@closure S _) SetLike.coe :=
  ⟨fun A _ ↦ closure A, fun _ _ ↦ closure_le, fun _ ↦ subset_closure, fun _ _ ↦ rfl⟩

@[simp] theorem closure_eq (H : Subsemiheap S) : closure (H : Set S) = H := (gi S).l_u_eq H

@[simp] theorem closure_empty : closure (∅ : Set S) = ⊥ := (gi S).gc.l_bot

@[simp] theorem closure_univ : closure (Set.univ : Set S) = ⊤ := eq_top_iff.2 subset_closure

/-- Binary join `H₁ ⊔ H₂` equals `Subsemiheap.closure (H₁ ∪ H₂)`. -/
theorem sup_eq_closure (H₁ H₂ : Subsemiheap S) : H₁ ⊔ H₂ = closure ((H₁ : Set S) ∪ H₂) :=
  le_antisymm
    (sup_le (Set.subset_union_left.trans subset_closure)
      (Set.subset_union_right.trans subset_closure))
    (closure_le.2 (Set.union_subset (SetLike.coe_subset_coe.2 le_sup_left)
      (SetLike.coe_subset_coe.2 le_sup_right)))

/-- Preimage of a subsemiheap along a `TernarHom`. -/
def comap (f : TernarHom S T) (K : Subsemiheap T) : Subsemiheap S where
  carrier := f ⁻¹' K
  br_mem' ha hb hc := by rw [Set.mem_preimage, f.map_br]; exact K.br_mem ha hb hc

@[simp, grind =] theorem mem_comap {f : TernarHom S T} {K : Subsemiheap T} {x : S} :
    x ∈ K.comap f ↔ f x ∈ K := Iff.rfl

@[simp] theorem coe_comap (f : TernarHom S T) (K : Subsemiheap T) :
    ((K.comap f : Subsemiheap S) : Set S) = f ⁻¹' K := rfl

@[simp] theorem comap_id (H : Subsemiheap S) : H.comap (TernarHom.id S) = H := rfl

@[simp] theorem comap_comp (g : TernarHom T U) (f : TernarHom S T) (K : Subsemiheap U) :
    K.comap (g.comp f) = (K.comap g).comap f := rfl

/-- Image of a subsemiheap along a `TernarHom`. -/
def map (f : TernarHom S T) (H : Subsemiheap S) : Subsemiheap T where
  carrier := f '' H
  br_mem' := by
    rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨Ternar.br a b c, H.br_mem ha hb hc, f.map_br a b c⟩

@[simp, grind =] theorem mem_map {f : TernarHom S T} {H : Subsemiheap S} {y : T} :
    y ∈ H.map f ↔ ∃ x ∈ H, f x = y := Iff.rfl

@[simp] theorem coe_map (f : TernarHom S T) (H : Subsemiheap S) :
    ((H.map f : Subsemiheap T) : Set T) = f '' H := rfl

@[simp] theorem map_id (H : Subsemiheap S) : H.map (TernarHom.id S) = H :=
  SetLike.coe_injective (Set.image_id _)

@[simp] theorem map_comp (g : TernarHom T U) (f : TernarHom S T) (H : Subsemiheap S) :
    H.map (g.comp f) = (H.map f).map g := SetLike.coe_injective (Set.image_comp g f H)

/-- Galois connection between `Subsemiheap.map f` and `Subsemiheap.comap f`. -/
theorem gc_map_comap (f : TernarHom S T) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- Adjunction `H.map f ≤ K ↔ H ≤ K.comap f`. -/
theorem map_le_iff_le_comap {f : TernarHom S T} {H : Subsemiheap S} {K : Subsemiheap T} :
    H.map f ≤ K ↔ H ≤ K.comap f := gc_map_comap f H K

/-- Image of `Subsemiheap.closure A` under `f` is `Subsemiheap.closure (f '' A)`. -/
theorem map_closure (f : TernarHom S T) (A : Set S) : (closure A).map f = closure (f '' A) :=
  le_antisymm (map_le_iff_le_comap.2 (closure_le.2 (Set.image_subset_iff.1 subset_closure)))
    (closure_le.2 (Set.image_mono subset_closure))
end Basic
end Subsemiheap

namespace TernarHom
variable {S T : Type*} [Ternar S] [Ternar T]
/-- Range of a `TernarHom` as a `Subsemiheap T`. -/
def range (f : TernarHom S T) : Subsemiheap T := (⊤ : Subsemiheap S).map f

@[simp, grind =] theorem mem_range {f : TernarHom S T} {y : T} :
    y ∈ f.range ↔ ∃ x : S, f x = y := by simp [range]

@[simp] theorem coe_range (f : TernarHom S T) : (f.range : Set T) = Set.range f := by ext y; simp
end TernarHom

/-! ### Section 3: Biunits and Heaps -/

namespace Semiheap
section Biunits
variable {S T : Type*} [Ternar S] [Ternar T]

/-- An element `e : S` is a *left biunit* if `⁅e, e, s⁆ = s` for all `s : S`. -/
def IsLeftBiunit (e : S) : Prop := ∀ s : S, Ternar.br e e s = s

/-- Definitional unfolding of `Semiheap.IsLeftBiunit`. -/
theorem isLeftBiunit_def (e : S) : IsLeftBiunit e ↔ ∀ s : S, Ternar.br e e s = s := Iff.rfl

/-- Characterization of `Semiheap.IsLeftBiunit`. -/
@[grind =] theorem isLeftBiunit_iff {e : S} :
    IsLeftBiunit e ↔ ∀ s : S, Ternar.br e e s = s := Iff.rfl

/-- An element `e : S` is a *right biunit* if `⁅s, e, e⁆ = s` for all `s : S`. -/
def IsRightBiunit (e : S) : Prop := ∀ s : S, Ternar.br s e e = s

/-- Definitional unfolding of `Semiheap.IsRightBiunit`. -/
theorem isRightBiunit_def (e : S) : IsRightBiunit e ↔ ∀ s : S, Ternar.br s e e = s := Iff.rfl

/-- Characterization of `Semiheap.IsRightBiunit`. -/
@[grind =] theorem isRightBiunit_iff {e : S} :
    IsRightBiunit e ↔ ∀ s : S, Ternar.br s e e = s := Iff.rfl

/-- An element `e : S` is a *biunit* if it is both a left biunit and a right biunit. -/
def IsBiunit (e : S) : Prop := IsLeftBiunit e ∧ IsRightBiunit e

/-- Definitional unfolding of `Semiheap.IsBiunit`. -/
theorem isBiunit_def (e : S) : IsBiunit e ↔ IsLeftBiunit e ∧ IsRightBiunit e := Iff.rfl

/-- Characterization of `Semiheap.IsBiunit`. -/
@[grind =] theorem isBiunit_iff {e : S} :
    IsBiunit e ↔ (∀ s : S, Ternar.br e e s = s) ∧ (∀ s : S, Ternar.br s e e = s) := Iff.rfl

/-- Every left biunit is idempotent: `⁅e, e, e⁆ = e`. -/
theorem IsLeftBiunit.br_self {e : S} (he : IsLeftBiunit e) : Ternar.br e e e = e := he e

/-- Every right biunit is idempotent: `⁅e, e, e⁆ = e`. -/
theorem IsRightBiunit.br_self {e : S} (he : IsRightBiunit e) : Ternar.br e e e = e := he e

/-- Every biunit is idempotent: `⁅e, e, e⁆ = e`. -/
theorem IsBiunit.br_self {e : S} (he : IsBiunit e) : Ternar.br e e e = e := he.1 e

/-- In an abelian ternar, left biunits coincide with right biunits. -/
theorem isLeftBiunit_iff_isRightBiunit [IsAbelian S] (e : S) : IsLeftBiunit e ↔ IsRightBiunit e :=
  ⟨fun he s ↦ by rw [IsAbelian.br_comm, he s], fun he s ↦ by rw [IsAbelian.br_comm, he s]⟩

/-- In an abelian ternar, biunits coincide with left biunits. -/
theorem isBiunit_iff_isLeftBiunit [IsAbelian S] (e : S) : IsBiunit e ↔ IsLeftBiunit e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, (isLeftBiunit_iff_isRightBiunit e).1 h⟩⟩

/-- In an abelian ternar, biunits coincide with right biunits. -/
theorem isBiunit_iff_isRightBiunit [IsAbelian S] (e : S) : IsBiunit e ↔ IsRightBiunit e :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(isLeftBiunit_iff_isRightBiunit e).2 h, h⟩⟩

/-- Surjective `TernarHom`s preserve left biunits. -/
theorem IsLeftBiunit.map_of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    {e : S} (he : IsLeftBiunit e) : IsLeftBiunit (f e) := fun t ↦ by
  obtain ⟨s, rfl⟩ := hf t; rw [← f.map_br, he s]

/-- Surjective `TernarHom`s preserve right biunits. -/
theorem IsRightBiunit.map_of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    {e : S} (he : IsRightBiunit e) : IsRightBiunit (f e) := fun t ↦ by
  obtain ⟨s, rfl⟩ := hf t; rw [← f.map_br, he s]

/-- Surjective `TernarHom`s preserve biunits. -/
theorem IsBiunit.map_of_surjective {f : TernarHom S T} (hf : Function.Surjective f)
    {e : S} (he : IsBiunit e) : IsBiunit (f e) :=
  ⟨he.1.map_of_surjective hf, he.2.map_of_surjective hf⟩

/-- Injective `TernarHom`s reflect left biunits. -/
theorem IsLeftBiunit.of_map_injective {f : TernarHom S T} (hf : Function.Injective f)
    {e : S} (he : IsLeftBiunit (f e)) : IsLeftBiunit e := fun s ↦ hf <| by rw [f.map_br, he (f s)]

/-- Injective `TernarHom`s reflect right biunits. -/
theorem IsRightBiunit.of_map_injective {f : TernarHom S T} (hf : Function.Injective f)
    {e : S} (he : IsRightBiunit (f e)) : IsRightBiunit e := fun s ↦ hf <| by rw [f.map_br, he (f s)]

/-- Injective `TernarHom`s reflect biunits. -/
theorem IsBiunit.of_map_injective {f : TernarHom S T} (hf : Function.Injective f)
    {e : S} (he : IsBiunit (f e)) : IsBiunit e :=
  ⟨IsLeftBiunit.of_map_injective hf he.1, IsRightBiunit.of_map_injective hf he.2⟩

@[simp] theorem isLeftBiunit_map_iff (φ : TernarEquiv S T) (e : S) :
    IsLeftBiunit (φ e) ↔ IsLeftBiunit e :=
  ⟨IsLeftBiunit.of_map_injective (f := φ.toTernarHom) φ.injective,
   fun he ↦ he.map_of_surjective (f := φ.toTernarHom) φ.surjective⟩

@[simp] theorem isRightBiunit_map_iff (φ : TernarEquiv S T) (e : S) :
    IsRightBiunit (φ e) ↔ IsRightBiunit e :=
  ⟨IsRightBiunit.of_map_injective (f := φ.toTernarHom) φ.injective,
   fun he ↦ he.map_of_surjective (f := φ.toTernarHom) φ.surjective⟩

@[simp] theorem isBiunit_map_iff (φ : TernarEquiv S T) (e : S) : IsBiunit (φ e) ↔ IsBiunit e :=
  ⟨IsBiunit.of_map_injective (f := φ.toTernarHom) φ.injective,
   fun he ↦ he.map_of_surjective (f := φ.toTernarHom) φ.surjective⟩

@[simp] theorem isLeftBiunit_rev_mk_iff (e : S) :
    IsLeftBiunit (Ternar.Rev.mk e) ↔ IsRightBiunit e :=
  ⟨fun h s ↦ by simpa using congrArg Ternar.Rev.unrev (h (Ternar.Rev.mk s)),
   fun h ⟨s⟩ ↦ congrArg Ternar.Rev.mk (h s)⟩

@[simp] theorem isRightBiunit_rev_mk_iff (e : S) :
    IsRightBiunit (Ternar.Rev.mk e) ↔ IsLeftBiunit e :=
  ⟨fun h s ↦ by simpa using congrArg Ternar.Rev.unrev (h (Ternar.Rev.mk s)),
   fun h ⟨s⟩ ↦ congrArg Ternar.Rev.mk (h s)⟩

@[simp] theorem isBiunit_rev_mk_iff (e : S) : IsBiunit (Ternar.Rev.mk e) ↔ IsBiunit e := by
  simp only [isBiunit_def, isLeftBiunit_rev_mk_iff, isRightBiunit_rev_mk_iff, and_comm]

@[simp] theorem isLeftBiunit_prod_iff (e : S × T) :
    IsLeftBiunit e ↔ IsLeftBiunit e.1 ∧ IsLeftBiunit e.2 :=
  ⟨fun h ↦ ⟨fun s ↦ congrArg Prod.fst (h (s, e.2)), fun t ↦ congrArg Prod.snd (h (e.1, t))⟩,
   fun ⟨h₁, h₂⟩ s ↦ Prod.ext (h₁ s.1) (h₂ s.2)⟩

@[simp] theorem isRightBiunit_prod_iff (e : S × T) :
    IsRightBiunit e ↔ IsRightBiunit e.1 ∧ IsRightBiunit e.2 :=
  ⟨fun h ↦ ⟨fun s ↦ congrArg Prod.fst (h (s, e.2)), fun t ↦ congrArg Prod.snd (h (e.1, t))⟩,
   fun ⟨h₁, h₂⟩ s ↦ Prod.ext (h₁ s.1) (h₂ s.2)⟩

@[simp] theorem isBiunit_prod_iff (e : S × T) :
    IsBiunit e ↔ IsBiunit e.1 ∧ IsBiunit e.2 := by
  simp only [isBiunit_def, isLeftBiunit_prod_iff, isRightBiunit_prod_iff]; tauto

@[simp] theorem isLeftBiunit_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, Ternar (F i)]
    (e : ∀ i, F i) : IsLeftBiunit e ↔ ∀ i, IsLeftBiunit (e i) := by
  classical
  refine ⟨fun h i s ↦ ?_, fun h s ↦ funext fun i ↦ h i (s i)⟩
  simpa [Function.update] using congrFun (h (Function.update e i s)) i

@[simp] theorem isRightBiunit_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, Ternar (F i)]
    (e : ∀ i, F i) : IsRightBiunit e ↔ ∀ i, IsRightBiunit (e i) := by
  classical
  refine ⟨fun h i s ↦ ?_, fun h s ↦ funext fun i ↦ h i (s i)⟩
  simpa [Function.update] using congrFun (h (Function.update e i s)) i

@[simp] theorem isBiunit_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, Ternar (F i)] (e : ∀ i, F i) :
    IsBiunit e ↔ ∀ i, IsBiunit (e i) := by
  simp only [isBiunit_def, isLeftBiunit_pi_iff, isRightBiunit_pi_iff, forall_and]
end Biunits
end Semiheap

/-- A *heap* is a semiheap `H` in which every element is a two-sided biunit:
`⁅a, a, x⁆ = x` and `⁅x, a, a⁆ = x` for all `a, x : H`. -/
class Heap (H : Type*) extends Semiheap H where
  /-- Left biunit law: `⁅a, a, x⁆ = x`. -/
  br_self_left : ∀ a x : H, br a a x = x
  /-- Right biunit law: `⁅x, a, a⁆ = x`. -/
  br_self_right : ∀ a x : H, br x a a = x

attribute [simp, grind =] Heap.br_self_left Heap.br_self_right

/-- Two `Heap` structures on `H` are equal iff their brackets agree pointwise. -/
@[ext] theorem Heap.ext {H : Type*} {h₁ h₂ : Heap H}
    (h : ∀ a b c : H, @Ternar.br H h₁.toTernar a b c = @Ternar.br H h₂.toTernar a b c) :
    h₁ = h₂ := by cases h₁; cases h₂; congr; exact Semiheap.ext h

namespace Heap
section Basic
variable {H : Type*} [Heap H]
/-- Every element of a heap is a two-sided biunit. -/
theorem isBiunit (e : H) : Semiheap.IsBiunit e := ⟨br_self_left e, br_self_right e⟩

/-- A heap `H` is abelian iff `⁅⁅a, b, c⁆, a, b⁆ = c` for all `a, b, c : H`. -/
theorem isAbelian_iff :
    Semiheap.IsAbelian H ↔ ∀ a b c : H, Ternar.br (Ternar.br a b c) a b = c := by
  refine ⟨fun h a b c ↦ ?_, fun h ↦ ⟨fun a b c ↦ ?_⟩⟩
  · calc Ternar.br (Ternar.br a b c) a b
      _ = Ternar.br b a (Ternar.br a b c) := h.br_comm _ _ _
      _ = Ternar.br (Ternar.br b a a) b c := (Semiheap.br_assoc_right _ _ _ _ _).symm
      _ = c := by simp
  · calc Ternar.br a b c
      _ = Ternar.br (Ternar.br a b c) a a := (br_self_right a _).symm
      _ = Ternar.br (Ternar.br a b c) a (Ternar.br b b a) := by simp
      _ = Ternar.br (Ternar.br (Ternar.br a b c) a b) b a :=
        (Semiheap.br_assoc_right _ _ _ _ _).symm
      _ = Ternar.br c b a := by rw [h]

/-- A heap `H` is abelian iff `⁅⁅a, b, c⁆, d, e⁆ = ⁅⁅a, d, c⁆, b, e⁆` for all `a, b, c, d, e`. -/
theorem isAbelian_iff_swap_mid :
    Semiheap.IsAbelian H ↔ ∀ a b c d e : H,
      Ternar.br (Ternar.br a b c) d e = Ternar.br (Ternar.br a d c) b e :=
  ⟨fun h a b c d e ↦ by
    rw [Semiheap.br_assoc_left, h.br_comm d c b, ← Semiheap.br_assoc_left],
   fun h ↦ isAbelian_iff.2 fun a b c ↦ by simpa using h a b c a b⟩

/-- Fixing any basepoint `e : H`, a heap `H` is abelian iff its retract `Ternar.retract e` is
commutative. -/
theorem isAbelian_iff_retract_comm (e : H) :
    Semiheap.IsAbelian H ↔ ∀ a b : H, Ternar.br a e b = Ternar.br b e a := by
  refine ⟨fun h a b ↦ h.br_comm a e b, fun h ↦ ⟨fun x y z ↦ ?_⟩⟩
  have hxy : Ternar.br x y e = Ternar.br x e (Ternar.br e y e) := by
    calc Ternar.br x y e = Ternar.br (Ternar.br x e e) y e := by simp
      _ = Ternar.br x e (Ternar.br e y e) := Semiheap.br_assoc_right _ _ _ _ _
  calc Ternar.br x y z = Ternar.br (Ternar.br x y e) e z := by rw [Semiheap.br_assoc_left]; simp
    _ = Ternar.br z e (Ternar.br x e (Ternar.br e y e)) := by rw [h _ _, hxy]
    _ = Ternar.br (Ternar.br (Ternar.br z e e) y e) e x := by
        rw [h x (Ternar.br e y e), ← Semiheap.br_assoc_right, ← Semiheap.br_assoc_right]
    _ = Ternar.br z y x := by simp only [br_self_right]; rw [Semiheap.br_assoc_left]; simp
end Basic

/-- Reverses a heap `H` in place: `br_rev a b c = br c b a` is again a heap. -/
@[instance_reducible] def rev (H : Type*) [Heap H] : Heap H where
  toSemiheap := Semiheap.rev H
  br_self_left a x := br_self_right a x
  br_self_right a x := br_self_left a x

/-- Reversing a `Heap` structure twice recovers the original `Heap`. -/
theorem rev_rev (H : Type*) [inst : Heap H] : @rev H (rev H) = inst := Heap.ext fun _ _ _ ↦ rfl
end Heap

namespace Ternar.Rev
/-- Reversed `Heap` structure on `Ternar.Rev H`. -/
instance instHeap {H : Type*} [Heap H] : Heap (Rev H) where
  br_self_left a x := congrArg mk (Heap.br_self_right a.unrev x.unrev)
  br_self_right a x := congrArg mk (Heap.br_self_left a.unrev x.unrev)
end Ternar.Rev

namespace Prod
/-- Coordinatewise `Heap` structure on `H₁ × H₂`. -/
instance instHeap {H₁ H₂ : Type*} [Heap H₁] [Heap H₂] : Heap (H₁ × H₂) where
  br_self_left _ _ := Prod.ext (Heap.br_self_left _ _) (Heap.br_self_left _ _)
  br_self_right _ _ := Prod.ext (Heap.br_self_right _ _) (Heap.br_self_right _ _)
end Prod

namespace Pi
/-- Pointwise `Heap` structure on dependent function types `∀ i, H i`. -/
instance instHeap {ι : Type*} {H : ι → Type*} [∀ i, Heap (H i)] : Heap (∀ i, H i) where
  br_self_left _ _ := funext fun _ ↦ Heap.br_self_left _ _
  br_self_right _ _ := funext fun _ ↦ Heap.br_self_right _ _
end Pi

/-- A type `R` equipped with a `Ternar` structure is a `Heap` if it admits an injective
`Ternar`-preserving map into a `Heap`. -/
protected abbrev Function.Injective.heap {R H : Type*} [Ternar R] [Heap H] (f : R → H)
    (hf : Function.Injective f)
    (br : ∀ a b c : R, f (Ternar.br a b c) = Ternar.br (f a) (f b) (f c)) : Heap R where
  toSemiheap := hf.semiheap f br
  br_self_left a x := hf <| by rw [br, Heap.br_self_left]
  br_self_right a x := hf <| by rw [br, Heap.br_self_right]

namespace Subsemiheap
/-- Every subsemiheap of a heap is canonically a heap under the induced bracket. -/
instance instHeap {H : Type*} [Heap H] (U : Subsemiheap H) : Heap U :=
  Subtype.val_injective.heap Subtype.val fun _ _ _ ↦ rfl
end Subsemiheap

/-! ### Section 4: Concrete Witnesses and Non-Vacuity on `ℤ` and `ℤ × Bool` -/

namespace Int
/-- Canonical abelian heap structure on `ℤ` given by `⁅a, b, c⁆ = a - b + c`. -/
@[instance_reducible] def subAddHeap : Heap ℤ where
  br a b c := a - b + c
  br_assoc_left _ _ _ _ _ := by omega
  br_assoc_right _ _ _ _ _ := by omega
  br_self_left _ _ := by omega
  br_self_right _ _ := by omega

/-- Evaluation of the bracket on `Int.subAddHeap`. -/
theorem subAddHeap_br (a b c : ℤ) : @Ternar.br ℤ Int.subAddHeap.toTernar a b c = a - b + c := rfl

/-- `Int.subAddHeap` is an abelian heap. -/
theorem isAbelian_subAddHeap : @Semiheap.IsAbelian ℤ Int.subAddHeap.toTernar :=
  @Semiheap.IsAbelian.mk ℤ Int.subAddHeap.toTernar fun a b c ↦ by
    change a - b + c = c - b + a; omega

/-- Infinite dihedral non-abelian heap on `ℤ × Bool` given by `⁅a, b, c⁆ = a * b⁻¹ * c` in
`ℤ ⋊ Bool`. -/
@[instance_reducible] def dihedralHeap : Heap (ℤ × Bool) where
  br a b c := (a.1 + cond (xor a.2 b.2) (b.1 - c.1) (c.1 - b.1), xor (xor a.2 b.2) c.2)
  br_assoc_left := by
    rintro ⟨a, sa⟩ ⟨b, sb⟩ ⟨c, sc⟩ ⟨d, sd⟩ ⟨e, se⟩
    cases sa <;> cases sb <;> cases sc <;> cases sd <;> cases se <;> simp <;> omega
  br_assoc_right := by
    rintro ⟨a, sa⟩ ⟨b, sb⟩ ⟨c, sc⟩ ⟨d, sd⟩ ⟨e, se⟩
    cases sa <;> cases sb <;> cases sc <;> cases sd <;> cases se <;> simp <;> omega
  br_self_left := by rintro ⟨a, sa⟩ ⟨x, sx⟩; cases sa <;> cases sx <;> simp <;> omega
  br_self_right := by rintro ⟨a, sa⟩ ⟨x, sx⟩; cases sa <;> cases sx <;> simp

/-- `Int.dihedralHeap` is non-abelian. -/
theorem not_isAbelian_dihedralHeap :
    ¬ @Semiheap.IsAbelian (ℤ × Bool) Int.dihedralHeap.toTernar := by
  intro h; have h1 := h.br_comm (1, false) (0, false) (0, true)
  change ((1 : ℤ) + cond (xor false false) (0 - 0) (0 - 0), xor (xor false false) true) =
    ((0 : ℤ) + cond (xor true false) (0 - 1) (1 - 0), xor (xor true false) false) at h1; simp at h1

/-- Abelian semiheap structure on `ℤ` given by `⁅a, b, c⁆ = a + b + c`. Its unique biunit is
`0`, so it is not a heap. -/
@[instance_reducible] def addSemiheap : Semiheap ℤ where
  br a b c := a + b + c
  br_assoc_left _ _ _ _ _ := by omega
  br_assoc_right _ _ _ _ _ := by omega

/-- Evaluation of the bracket on `Int.addSemiheap`. -/
theorem addSemiheap_br (a b c : ℤ) : @Ternar.br ℤ Int.addSemiheap.toTernar a b c = a + b + c := rfl

/-- `Int.addSemiheap` is an abelian semiheap. -/
theorem isAbelian_addSemiheap : @Semiheap.IsAbelian ℤ Int.addSemiheap.toTernar :=
  @Semiheap.IsAbelian.mk ℤ Int.addSemiheap.toTernar fun a b c ↦ by
    change a + b + c = c + b + a; omega

/-- The unique biunit of `Int.addSemiheap` is `0`. -/
theorem isBiunit_addSemiheap_iff (e : ℤ) :
    @Semiheap.IsBiunit ℤ Int.addSemiheap.toTernar e ↔ e = 0 := by
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · have h0 := he.1 0; change e + e + 0 = 0 at h0; omega
  · subst he; refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
    · change (0 : ℤ) + 0 + s = s; omega
    · change s + 0 + 0 = s; omega

/-- `Int.addSemiheap` does not extend to a `Heap` structure on `ℤ`. -/
theorem not_isHeap_addSemiheap : ¬ ∃ h : Heap ℤ, h.toSemiheap = Int.addSemiheap := by
  rintro ⟨h, hh⟩
  have h1 : @Semiheap.IsBiunit ℤ Int.addSemiheap.toTernar 1 := by
    have hb := @Heap.isBiunit ℤ h 1; rwa [hh] at hb
  have hzero := (isBiunit_addSemiheap_iff 1).1 h1; omega

/-- Biunit-free abelian semiheap structure on `ℤ` given by `⁅a, b, c⁆ = a + b + c + 1`. -/
@[instance_reducible] def addOneSemiheap : Semiheap ℤ where
  br a b c := a + b + c + 1
  br_assoc_left _ _ _ _ _ := by omega
  br_assoc_right _ _ _ _ _ := by omega

/-- Evaluation of the bracket on `Int.addOneSemiheap`. -/
theorem addOneSemiheap_br (a b c : ℤ) :
    @Ternar.br ℤ Int.addOneSemiheap.toTernar a b c = a + b + c + 1 := rfl

/-- `Int.addOneSemiheap` is an abelian semiheap. -/
theorem isAbelian_addOneSemiheap : @Semiheap.IsAbelian ℤ Int.addOneSemiheap.toTernar :=
  @Semiheap.IsAbelian.mk ℤ Int.addOneSemiheap.toTernar fun a b c ↦ by
    change a + b + c + 1 = c + b + a + 1; omega

/-- `Int.addOneSemiheap` has no left biunit element. -/
theorem not_isLeftBiunit_addOneSemiheap (e : ℤ) :
    ¬ @Semiheap.IsLeftBiunit ℤ Int.addOneSemiheap.toTernar e := by
  intro he; have h0 := he 0; change e + e + 0 + 1 = 0 at h0; omega

/-- `Int.addOneSemiheap` has no right biunit element. -/
theorem not_isRightBiunit_addOneSemiheap (e : ℤ) :
    ¬ @Semiheap.IsRightBiunit ℤ Int.addOneSemiheap.toTernar e := by
  intro he; have h0 := he 0; change 0 + e + e + 1 = 0 at h0; omega

/-- `Int.addOneSemiheap` has no biunit element. -/
theorem not_isBiunit_addOneSemiheap (e : ℤ) :
    ¬ @Semiheap.IsBiunit ℤ Int.addOneSemiheap.toTernar e :=
  fun he ↦ not_isLeftBiunit_addOneSemiheap e he.1

/-- Non-abelian left-projection semiheap on `ℤ` given by `⁅a, b, c⁆ = a`. Every element is a
right biunit, whereas no element is a left biunit. -/
@[instance_reducible] def leftZeroSemiheap : Semiheap ℤ where
  br a _ _ := a; br_assoc_left _ _ _ _ _ := rfl; br_assoc_right _ _ _ _ _ := rfl

/-- `Int.leftZeroSemiheap` is non-abelian. -/
theorem not_isAbelian_leftZeroSemiheap :
    ¬ @Semiheap.IsAbelian ℤ Int.leftZeroSemiheap.toTernar := by
  intro h; have h01 := h.br_comm 0 0 1; change (0 : ℤ) = 1 at h01; omega

/-- Every integer is a right biunit in `Int.leftZeroSemiheap`. -/
theorem isRightBiunit_leftZeroSemiheap (e : ℤ) :
    @Semiheap.IsRightBiunit ℤ Int.leftZeroSemiheap.toTernar e := fun _ ↦ rfl

/-- No integer is a left biunit in `Int.leftZeroSemiheap`. -/
theorem not_isLeftBiunit_leftZeroSemiheap (e : ℤ) :
    ¬ @Semiheap.IsLeftBiunit ℤ Int.leftZeroSemiheap.toTernar e := by
  intro he; have h' := he (e + 1); change e = e + 1 at h'; omega
end Int

namespace Heap
/-- Witness of a nontrivial abelian heap (`ℤ` with `⁅a, b, c⁆ = a - b + c`). -/
theorem exists_nontrivial_isAbelian :
    ∃ (H : Type) (h : Heap H), Nontrivial H ∧ @Semiheap.IsAbelian H h.toTernar :=
  ⟨ℤ, Int.subAddHeap, ⟨⟨0, 1, by omega⟩⟩, Int.isAbelian_subAddHeap⟩

/-- Witness of a nontrivial non-abelian heap (the infinite dihedral heap on `ℤ × Bool`). -/
theorem exists_nontrivial_not_isAbelian :
    ∃ (H : Type) (h : Heap H), Nontrivial H ∧ ¬ @Semiheap.IsAbelian H h.toTernar :=
  ⟨ℤ × Bool, Int.dihedralHeap, ⟨⟨(0, false), (1, false), by decide⟩⟩,
   Int.not_isAbelian_dihedralHeap⟩
end Heap

namespace Semiheap
/-- Witness of a nontrivial abelian semiheap admitting no left or right biunit (`ℤ` with
`⁅a, b, c⁆ = a + b + c + 1`). -/
theorem exists_nontrivial_isAbelian_no_biunit :
    ∃ (S : Type) (s : Semiheap S), Nontrivial S ∧ @Semiheap.IsAbelian S s.toTernar ∧
      ∀ e : S, ¬ @Semiheap.IsLeftBiunit S s.toTernar e ∧
        ¬ @Semiheap.IsRightBiunit S s.toTernar e :=
  ⟨ℤ, Int.addOneSemiheap, ⟨⟨0, 1, by omega⟩⟩, Int.isAbelian_addOneSemiheap,
   fun e ↦ ⟨Int.not_isLeftBiunit_addOneSemiheap e, Int.not_isRightBiunit_addOneSemiheap e⟩⟩

/-- Witness of a nontrivial non-abelian semiheap in which every element is a right biunit yet no
element is a left biunit. -/
theorem exists_nontrivial_not_isAbelian_isRightBiunit_not_isLeftBiunit :
    ∃ (S : Type) (s : Semiheap S), Nontrivial S ∧ ¬ @Semiheap.IsAbelian S s.toTernar ∧
      ∀ e : S, @Semiheap.IsRightBiunit S s.toTernar e ∧
        ¬ @Semiheap.IsLeftBiunit S s.toTernar e :=
  ⟨ℤ, Int.leftZeroSemiheap, ⟨⟨0, 1, by omega⟩⟩, Int.not_isAbelian_leftZeroSemiheap,
   fun e ↦ ⟨Int.isRightBiunit_leftZeroSemiheap e, Int.not_isLeftBiunit_leftZeroSemiheap e⟩⟩
end Semiheap
