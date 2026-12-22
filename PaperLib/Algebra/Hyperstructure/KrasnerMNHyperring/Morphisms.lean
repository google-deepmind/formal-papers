module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Defs
public import Mathlib.Basic.FunLike.Equiv

/-!
# Morphisms and Isomorphisms of Commutative Krasner $(m, n)$-Hyperrings

This module defines bundled morphisms and isomorphisms for commutative Krasner
$(m, n)$-hyperrings (`CommKrasnerMNHyperring`):

1. **`MNHyperringInclHom`**: unital inclusion homomorphisms preserving `0` and `1`,
   satisfying $f(\bigoplus v) \subseteq \bigoplus (f \circ v)$, and preserving $n$-ary
   multiplication $f(\bigodot v) = \bigodot (f \circ v)$, together with `FunLike`,
   extensionality, preservation of `haddTwo` (setwise), `map_neg`, `map_mulTwo`, `map_mpow`,
   identity, and composition.
2. **`MNHyperringHom`**: bundled good (strong) unital homomorphisms satisfying exact
   setwise preservation $f(\bigoplus v) = \bigoplus (f \circ v)$, together with `FunLike`,
   coercion `toInclHom`, `map_zero_of_surjective`, `mkOfSurjective`, preservation of
   `haddTwo`, `map_neg`, `map_mulTwo`, `map_mpow`, identity, and composition.
3. **`MNHyperringEquiv`**: bundled unital strong isomorphisms extending `A₁ ≃ A₂` and
   `MNHyperringHom A₁ A₂`, together with `EquivLike`, `refl`, `symm`, `trans`,
   `ofBijective`, and `mkOfEquiv`.

## Main declarations

- `MNHyperringInclHom`, `MNHyperringInclHom.map_zero`, `MNHyperringInclHom.map_one`,
  `MNHyperringInclHom.map_hadd_subset`, `MNHyperringInclHom.mem_hadd_map`,
  `MNHyperringInclHom.map_hmul`, `MNHyperringInclHom.map_neg`,
  `MNHyperringInclHom.map_mulTwo`, `MNHyperringInclHom.map_mpow`.
- `MNHyperringHom`, `MNHyperringHom.toInclHom`, `MNHyperringHom.map_zero`,
  `MNHyperringHom.map_one`, `MNHyperringHom.map_hadd`, `MNHyperringHom.map_hmul`,
  `MNHyperringHom.map_zero_of_surjective`, `MNHyperringHom.mkOfSurjective`,
  `MNHyperringHom.map_haddTwo`, `MNHyperringHom.map_neg`, `MNHyperringHom.map_mulTwo`,
  `MNHyperringHom.map_mpow`, `MNHyperringHom.id`, `MNHyperringHom.comp`.
- `MNHyperringEquiv`, `MNHyperringEquiv.refl`, `MNHyperringEquiv.symm`,
  `MNHyperringEquiv.trans`, `MNHyperringEquiv.ofBijective`, `MNHyperringEquiv.mkOfEquiv`.

## References

* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Inclusion Homomorphisms (`MNHyperringInclHom`) -/

/-- Bundled unital inclusion homomorphism between commutative Krasner `(m, n)`-hyperrings:
preserves `0` and `1`, satisfies `f '' hadd v ⊆ hadd (f ∘ v)`, and preserves `hmul`. -/
structure MNHyperringInclHom (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] where
  /-- Underlying function of an inclusion homomorphism. -/
  toFun : A₁ → A₂
  /-- Preservation of the scalar additive identity `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Setwise inclusion compatibility `f '' hadd v ⊆ hadd (f ∘ v)`. -/
  map_hadd_subset' : ∀ v : Fin m → A₁,
    toFun '' NAryHyperAdd.hadd v ⊆ NAryHyperAdd.hadd (toFun ∘ v)
  /-- Preservation of `n`-ary multiplication. -/
  map_hmul' : ∀ v : Fin n → A₁,
    toFun (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (toFun ∘ v)

namespace MNHyperringInclHom
section Basic
variable {A₁ A₂ A₃ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
  [CommKrasnerMNHyperring A₃ m n]

/-- `FunLike` instance for `MNHyperringInclHom`. -/
instance instFunLike : FunLike (MNHyperringInclHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `MNHyperringInclHom`. -/
@[ext] theorem ext {f g : MNHyperringInclHom A₁ A₂} (h : ∀ x : A₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of a constructed `MNHyperringInclHom` to a function. -/
@[simp] theorem coe_mk (f : A₁ → A₂) (h0 h1 hadd hmul) :
    ⇑(⟨f, h0, h1, hadd, hmul⟩ : MNHyperringInclHom A₁ A₂) = f := rfl

/-- An inclusion homomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (f : MNHyperringInclHom A₁ A₂) : f 0 = 0 := f.map_zero'

/-- An inclusion homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (f : MNHyperringInclHom A₁ A₂) : f 1 = 1 := f.map_one'

/-- Setwise inclusion compatibility `f '' hadd v ⊆ hadd (f ∘ v)`. -/
theorem map_hadd_subset (f : MNHyperringInclHom A₁ A₂) (v : Fin m → A₁) :
    f '' NAryHyperAdd.hadd v ⊆ NAryHyperAdd.hadd (f ∘ v) := f.map_hadd_subset' v

/-- Elementwise image membership under `MNHyperringInclHom`. -/
theorem mem_hadd_map (f : MNHyperringInclHom A₁ A₂) {v : Fin m → A₁} {z : A₁}
    (hz : z ∈ NAryHyperAdd.hadd v) : f z ∈ NAryHyperAdd.hadd (f ∘ v) :=
  f.map_hadd_subset v ⟨z, hz, rfl⟩

/-- An inclusion homomorphism preserves `n`-ary multiplication. -/
@[simp, grind =] theorem map_hmul (f : MNHyperringInclHom A₁ A₂) (v : Fin n → A₁) :
    f (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (f ∘ v) := f.map_hmul' v

/-- An inclusion homomorphism maps binary hyperaddition `haddTwo x y` into
`haddTwo (f x) (f y)`. -/
theorem map_haddTwo_subset (f : MNHyperringInclHom A₁ A₂) (x y : A₁) :
    f '' CanonicalNAryHypergroup.haddTwo x y ⊆
      CanonicalNAryHypergroup.haddTwo (f x) (f y) := by
  rw [CanonicalNAryHypergroup.haddTwo_def, CanonicalNAryHypergroup.haddTwo_def]
  have hcomp : f ∘ NAry.twoSlot m x y 0 = NAry.twoSlot m (f x) (f y) 0 := by
    ext j; simp only [Function.comp_apply, NAry.twoSlot_apply]; split_ifs <;> simp
  rw [← hcomp]; exact f.map_hadd_subset (NAry.twoSlot m x y 0)

/-- An inclusion homomorphism preserves unary negation. -/
@[simp, grind =] theorem map_neg (f : MNHyperringInclHom A₁ A₂) (x : A₁) : f (-x) = -f x :=
  CanonicalNAryHypergroup.neg_unique (f x) (f (-x))
    (f.map_haddTwo_subset x (-x) ⟨0, CanonicalNAryHypergroup.zero_mem_haddTwo_neg x, f.map_zero⟩)

/-- An inclusion homomorphism preserves derived binary multiplication `mulTwo`. -/
@[simp, grind =] theorem map_mulTwo (f : MNHyperringInclHom A₁ A₂) (x y : A₁) :
    f (CommKrasnerMNHyperring.mulTwo x y) = CommKrasnerMNHyperring.mulTwo (f x) (f y) := by
  rw [CommKrasnerMNHyperring.mulTwo_def, CommKrasnerMNHyperring.mulTwo_def, f.map_hmul]
  congr 1; ext j; simp only [Function.comp_apply, NAry.twoSlot_apply]; split_ifs <;> simp

/-- An inclusion homomorphism preserves derived natural powers `mpow`. -/
@[simp, grind =] theorem map_mpow (f : MNHyperringInclHom A₁ A₂) (x : A₁) (k : ℕ) :
    f (CommKrasnerMNHyperring.mpow x k) = CommKrasnerMNHyperring.mpow (f x) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [CommKrasnerMNHyperring.mpow_succ, CommKrasnerMNHyperring.mpow_succ, f.map_mulTwo, ih]

/-- Identity inclusion homomorphism on `A`. -/
protected def id (A : Type*) {m n : ℕ} [CommKrasnerMNHyperring A m n] :
    MNHyperringInclHom A A where
  toFun x := x
  map_zero' := rfl
  map_one' := rfl
  map_hadd_subset' _ := by simp only [Set.image_id']; exact Set.Subset.rfl
  map_hmul' _ := rfl

/-- Evaluation of the identity inclusion homomorphism. -/
@[simp, grind =] theorem id_apply (x : A₁) : MNHyperringInclHom.id A₁ x = x := rfl

/-- Composition of inclusion homomorphisms. -/
protected def comp (g : MNHyperringInclHom A₂ A₃) (f : MNHyperringInclHom A₁ A₂) :
    MNHyperringInclHom A₁ A₃ where
  toFun := g ∘ f
  map_zero' := by simp
  map_one' := by simp
  map_hadd_subset' v := by
    rw [Set.image_comp]
    exact (Set.image_mono (f.map_hadd_subset v)).trans (g.map_hadd_subset (f ∘ v))
  map_hmul' v := by
    change g (f (CommKrasnerMNHyperring.hmul v)) = CommKrasnerMNHyperring.hmul ((g ∘ f) ∘ v)
    rw [f.map_hmul, g.map_hmul]; rfl

/-- Evaluation of a composed inclusion homomorphism. -/
@[simp, grind =] theorem comp_apply (g : MNHyperringInclHom A₂ A₃)
    (f : MNHyperringInclHom A₁ A₂) (x : A₁) : g.comp f x = g (f x) := rfl

/-- Right identity law for inclusion homomorphism composition. -/
@[simp] theorem comp_id (f : MNHyperringInclHom A₁ A₂) :
    f.comp (MNHyperringInclHom.id A₁) = f := rfl

/-- Left identity law for inclusion homomorphism composition. -/
@[simp] theorem id_comp (f : MNHyperringInclHom A₁ A₂) :
    (MNHyperringInclHom.id A₂).comp f = f := rfl

/-- Associativity of inclusion homomorphism composition. -/
theorem comp_assoc {A₄ : Type*} [CommKrasnerMNHyperring A₄ m n]
    (h : MNHyperringInclHom A₃ A₄) (g : MNHyperringInclHom A₂ A₃)
    (f : MNHyperringInclHom A₁ A₂) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic
end MNHyperringInclHom

/-! ### Section 2: Strong Homomorphisms (`MNHyperringHom`) -/

/-- Bundled good (strong) unital homomorphism between commutative Krasner `(m, n)`-hyperrings:
preserves `0` and `1`, satisfies exact setwise equality `f '' hadd v = hadd (f ∘ v)`, and
preserves `n`-ary multiplication `f (hmul v) = hmul (f ∘ v)`. -/
structure MNHyperringHom (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] where
  /-- Underlying function of a commutative Krasner `(m, n)`-hyperring homomorphism. -/
  toFun : A₁ → A₂
  /-- Preservation of the scalar additive identity `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1
  /-- Exact setwise preservation of `m`-ary hyperaddition. -/
  map_hadd' : ∀ v : Fin m → A₁,
    toFun '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (toFun ∘ v)
  /-- Preservation of `n`-ary multiplication. -/
  map_hmul' : ∀ v : Fin n → A₁,
    toFun (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (toFun ∘ v)

namespace MNHyperringHom
section Basic
variable {A₁ A₂ A₃ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
  [CommKrasnerMNHyperring A₃ m n]

/-- `FunLike` instance for `MNHyperringHom`. -/
instance instFunLike : FunLike (MNHyperringHom A₁ A₂) A₁ A₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `MNHyperringHom`. -/
@[ext] theorem ext {f g : MNHyperringHom A₁ A₂} (h : ∀ x : A₁, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of a constructed `MNHyperringHom` to a function. -/
@[simp] theorem coe_mk (f : A₁ → A₂) (h0 h1 hadd hmul) :
    ⇑(⟨f, h0, h1, hadd, hmul⟩ : MNHyperringHom A₁ A₂) = f := rfl

/-- Underlying unital inclusion homomorphism of a strong homomorphism. -/
def toInclHom (f : MNHyperringHom A₁ A₂) : MNHyperringInclHom A₁ A₂ where
  toFun := f
  map_zero' := f.map_zero'
  map_one' := f.map_one'
  map_hadd_subset' v := (f.map_hadd' v).subset
  map_hmul' := f.map_hmul'

/-- Coercion compatibility for `toInclHom`. -/
@[simp] theorem coe_toInclHom (f : MNHyperringHom A₁ A₂) : ⇑f.toInclHom = f := rfl

/-- A strong homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (f : MNHyperringHom A₁ A₂) : f 1 = 1 := f.map_one'

/-- A strong homomorphism preserves `m`-ary hyperaddition setwise. -/
@[simp, grind =] theorem map_hadd (f : MNHyperringHom A₁ A₂) (v : Fin m → A₁) :
    f '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (f ∘ v) := f.map_hadd' v

/-- A strong homomorphism preserves `n`-ary multiplication. -/
@[simp, grind =] theorem map_hmul (f : MNHyperringHom A₁ A₂) (v : Fin n → A₁) :
    f (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (f ∘ v) := f.map_hmul' v

/-- A strong homomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (f : MNHyperringHom A₁ A₂) : f 0 = 0 := f.map_zero'

/-- Any surjective map preserving `m`-ary hyperaddition automatically preserves `0`, via
`hadd_zero` and `zero_unique`. -/
theorem map_zero_of_surjective (f : A₁ → A₂) (hf_surj : Function.Surjective f)
    (hf_hadd : ∀ v : Fin m → A₁, f '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (f ∘ v)) :
    f 0 = 0 := by
  refine CanonicalNAryHypergroup.zero_unique (f 0) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf_surj y
  have hcomp : f ∘ NAry.oneSlot m x 0 = NAry.oneSlot m (f x) (f 0) := by
    ext j; simp only [Function.comp_apply, NAry.oneSlot_apply]; split_ifs <;> rfl
  rw [← hcomp, ← hf_hadd, CanonicalNAryHypergroup.hadd_zero, Set.image_singleton]

/-- Constructor for a surjective `MNHyperringHom`, deriving `map_zero'` automatically from
`hadd_zero` and `zero_unique`. -/
def mkOfSurjective (f : A₁ → A₂) (hf_surj : Function.Surjective f)
    (hf_hadd : ∀ v : Fin m → A₁, f '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (f ∘ v))
    (hf_hmul : ∀ v : Fin n → A₁,
      f (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (f ∘ v))
    (hf_one : f 1 = 1) : MNHyperringHom A₁ A₂ where
  toFun := f
  map_zero' := map_zero_of_surjective f hf_surj hf_hadd
  map_one' := hf_one
  map_hadd' := hf_hadd
  map_hmul' := hf_hmul

/-- Evaluation of `mkOfSurjective`. -/
@[simp, grind =] theorem mkOfSurjective_apply (f : A₁ → A₂) (hf_surj hf_hadd hf_hmul hf_one)
    (x : A₁) : mkOfSurjective f hf_surj hf_hadd hf_hmul hf_one x = f x := rfl

/-- A strong homomorphism preserves derived binary hyperaddition `haddTwo` setwise. -/
@[simp, grind =] theorem map_haddTwo (f : MNHyperringHom A₁ A₂) (x y : A₁) :
    f '' CanonicalNAryHypergroup.haddTwo x y =
      CanonicalNAryHypergroup.haddTwo (f x) (f y) := by
  rw [CanonicalNAryHypergroup.haddTwo_def, CanonicalNAryHypergroup.haddTwo_def, f.map_hadd]
  congr 1; ext j; simp only [Function.comp_apply, NAry.twoSlot_apply]; split_ifs <;> simp

/-- A strong homomorphism preserves unary negation. -/
@[simp, grind =] theorem map_neg (f : MNHyperringHom A₁ A₂) (x : A₁) : f (-x) = -f x :=
  f.toInclHom.map_neg x

/-- A strong homomorphism preserves derived binary multiplication `mulTwo`. -/
@[simp, grind =] theorem map_mulTwo (f : MNHyperringHom A₁ A₂) (x y : A₁) :
    f (CommKrasnerMNHyperring.mulTwo x y) = CommKrasnerMNHyperring.mulTwo (f x) (f y) :=
  f.toInclHom.map_mulTwo x y

/-- A strong homomorphism preserves derived natural powers `mpow`. -/
@[simp, grind =] theorem map_mpow (f : MNHyperringHom A₁ A₂) (x : A₁) (k : ℕ) :
    f (CommKrasnerMNHyperring.mpow x k) = CommKrasnerMNHyperring.mpow (f x) k :=
  f.toInclHom.map_mpow x k

/-- Identity homomorphism on `A`. -/
protected def id (A : Type*) {m n : ℕ} [CommKrasnerMNHyperring A m n] :
    MNHyperringHom A A where
  toFun x := x
  map_zero' := rfl
  map_one' := rfl
  map_hadd' _ := by simp only [Set.image_id']; rfl
  map_hmul' _ := rfl

/-- Evaluation of the identity homomorphism. -/
@[simp, grind =] theorem id_apply (x : A₁) : MNHyperringHom.id A₁ x = x := rfl

/-- Composition of strong homomorphisms. -/
protected def comp (g : MNHyperringHom A₂ A₃) (f : MNHyperringHom A₁ A₂) :
    MNHyperringHom A₁ A₃ where
  toFun := g ∘ f
  map_zero' := by simp
  map_one' := by simp
  map_hadd' v := by rw [Set.image_comp, f.map_hadd, g.map_hadd]; rfl
  map_hmul' v := by
    change g (f (CommKrasnerMNHyperring.hmul v)) = CommKrasnerMNHyperring.hmul ((g ∘ f) ∘ v)
    rw [f.map_hmul, g.map_hmul]; rfl

/-- Evaluation of a composed homomorphism. -/
@[simp, grind =] theorem comp_apply (g : MNHyperringHom A₂ A₃) (f : MNHyperringHom A₁ A₂)
    (x : A₁) : g.comp f x = g (f x) := rfl

/-- Right identity law for homomorphism composition. -/
@[simp] theorem comp_id (f : MNHyperringHom A₁ A₂) :
    f.comp (MNHyperringHom.id A₁) = f := rfl

/-- Left identity law for homomorphism composition. -/
@[simp] theorem id_comp (f : MNHyperringHom A₁ A₂) :
    (MNHyperringHom.id A₂).comp f = f := rfl

/-- Associativity of homomorphism composition. -/
theorem comp_assoc {A₄ : Type*} [CommKrasnerMNHyperring A₄ m n]
    (h : MNHyperringHom A₃ A₄) (g : MNHyperringHom A₂ A₃) (f : MNHyperringHom A₁ A₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic
end MNHyperringHom

/-! ### Section 3: Bundled Isomorphisms (`MNHyperringEquiv`) -/

/-- Bundled unital strong isomorphism between commutative Krasner `(m, n)`-hyperrings,
extending both `A₁ ≃ A₂` and `MNHyperringHom A₁ A₂`. -/
structure MNHyperringEquiv (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] extends
    A₁ ≃ A₂, MNHyperringHom A₁ A₂

/-- Underlying strong homomorphism of a commutative Krasner `(m, n)`-hyperring
isomorphism. -/
add_decl_doc MNHyperringEquiv.toMNHyperringHom

namespace MNHyperringEquiv
section Basic
variable {A₁ A₂ A₃ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
  [CommKrasnerMNHyperring A₃ m n]

/-- `EquivLike` instance for `MNHyperringEquiv`. -/
instance instEquivLike : EquivLike (MNHyperringEquiv A₁ A₂) A₁ A₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ =>
    cases e₂ with | mk e₂ _ =>
    congr; exact DFunLike.coe_injective h₁

/-- Pointwise extensionality for `MNHyperringEquiv`. -/
@[ext] theorem ext {e₁ e₂ : MNHyperringEquiv A₁ A₂} (h : ∀ x : A₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion compatibility with `toEquiv`. -/
@[simp] theorem coe_toEquiv (e : MNHyperringEquiv A₁ A₂) : ⇑e.toEquiv = e := rfl

/-- Coercion compatibility with `toMNHyperringHom`. -/
@[simp] theorem coe_toMNHyperringHom (e : MNHyperringEquiv A₁ A₂) :
    ⇑e.toMNHyperringHom = e := rfl

/-- An isomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (e : MNHyperringEquiv A₁ A₂) : e 0 = 0 :=
  e.toMNHyperringHom.map_zero

/-- An isomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (e : MNHyperringEquiv A₁ A₂) : e 1 = 1 :=
  e.toMNHyperringHom.map_one

/-- An isomorphism preserves `m`-ary hyperaddition setwise. -/
@[simp, grind =] theorem map_hadd (e : MNHyperringEquiv A₁ A₂) (v : Fin m → A₁) :
    e '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (e ∘ v) := e.toMNHyperringHom.map_hadd v

/-- An isomorphism preserves `n`-ary multiplication. -/
@[simp, grind =] theorem map_hmul (e : MNHyperringEquiv A₁ A₂) (v : Fin n → A₁) :
    e (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (e ∘ v) :=
  e.toMNHyperringHom.map_hmul v

/-- An isomorphism preserves `haddTwo` setwise. -/
@[simp, grind =] theorem map_haddTwo (e : MNHyperringEquiv A₁ A₂) (x y : A₁) :
    e '' CanonicalNAryHypergroup.haddTwo x y =
      CanonicalNAryHypergroup.haddTwo (e x) (e y) := e.toMNHyperringHom.map_haddTwo x y

/-- An isomorphism preserves unary negation. -/
@[simp, grind =] theorem map_neg (e : MNHyperringEquiv A₁ A₂) (x : A₁) : e (-x) = -e x :=
  e.toMNHyperringHom.map_neg x

/-- An isomorphism preserves `mulTwo`. -/
@[simp, grind =] theorem map_mulTwo (e : MNHyperringEquiv A₁ A₂) (x y : A₁) :
    e (CommKrasnerMNHyperring.mulTwo x y) = CommKrasnerMNHyperring.mulTwo (e x) (e y) :=
  e.toMNHyperringHom.map_mulTwo x y

/-- An isomorphism preserves `mpow`. -/
@[simp, grind =] theorem map_mpow (e : MNHyperringEquiv A₁ A₂) (x : A₁) (k : ℕ) :
    e (CommKrasnerMNHyperring.mpow x k) = CommKrasnerMNHyperring.mpow (e x) k :=
  e.toMNHyperringHom.map_mpow x k

/-- Identity isomorphism on `A`. -/
protected def refl (A : Type*) {m n : ℕ} [CommKrasnerMNHyperring A m n] :
    MNHyperringEquiv A A where
  toEquiv := Equiv.refl A
  map_zero' := rfl
  map_one' := rfl
  map_hadd' _ := by ext; simp
  map_hmul' _ := rfl

/-- Evaluation of `MNHyperringEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (x : A₁) : MNHyperringEquiv.refl A₁ x = x := rfl

/-- Inverse of a commutative Krasner `(m, n)`-hyperring isomorphism. -/
protected def symm (e : MNHyperringEquiv A₁ A₂) : MNHyperringEquiv A₂ A₁ where
  toEquiv := e.toEquiv.symm
  map_zero' := e.toEquiv.symm_apply_eq.mpr e.map_zero.symm
  map_one' := e.toEquiv.symm_apply_eq.mpr e.map_one.symm
  map_hadd' v := by
    have hv : NAryHyperAdd.hadd v = ⇑e '' NAryHyperAdd.hadd (e.toEquiv.symm ∘ v) := by
      have h1 := (e.map_hadd (e.toEquiv.symm ∘ v)).symm
      have hcomp : ⇑e ∘ (e.toEquiv.symm ∘ v) = v := by
        ext j; exact e.toEquiv.apply_symm_apply (v j)
      rwa [hcomp] at h1
    change ⇑e.toEquiv.symm '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (e.toEquiv.symm ∘ v)
    rw [hv, ← coe_toEquiv]; exact e.toEquiv.symm_image_image _
  map_hmul' v := by
    apply EquivLike.injective e
    change e (e.toEquiv.symm (CommKrasnerMNHyperring.hmul v)) =
      e (CommKrasnerMNHyperring.hmul (e.toEquiv.symm ∘ v))
    rw [e.map_hmul, ← coe_toEquiv, e.toEquiv.apply_symm_apply]
    congr 1; ext j; exact (e.toEquiv.apply_symm_apply (v j)).symm

/-- Left inverse cancellation for `MNHyperringEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : MNHyperringEquiv A₁ A₂) (x : A₁) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right inverse cancellation for `MNHyperringEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : MNHyperringEquiv A₁ A₂) (y : A₂) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Involution of `symm`. -/
@[simp] theorem symm_symm (e : MNHyperringEquiv A₁ A₂) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of commutative Krasner `(m, n)`-hyperring isomorphisms. -/
protected def trans (e₁ : MNHyperringEquiv A₁ A₂) (e₂ : MNHyperringEquiv A₂ A₃) :
    MNHyperringEquiv A₁ A₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_zero' := by change e₂ (e₁ 0) = 0; simp
  map_one' := by change e₂ (e₁ 1) = 1; simp
  map_hadd' v := by
    change (e₂ ∘ e₁) '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd ((e₂ ∘ e₁) ∘ v)
    rw [Set.image_comp, e₁.map_hadd, e₂.map_hadd]; rfl
  map_hmul' v := by
    change e₂ (e₁ (CommKrasnerMNHyperring.hmul v)) =
      CommKrasnerMNHyperring.hmul ((e₂ ∘ e₁) ∘ v)
    rw [e₁.map_hmul, e₂.map_hmul]; rfl

/-- Evaluation of `MNHyperringEquiv.trans`. -/
@[simp, grind =] theorem trans_apply (e₁ : MNHyperringEquiv A₁ A₂)
    (e₂ : MNHyperringEquiv A₂ A₃) (x : A₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Promotion of a bijective `MNHyperringHom` to `MNHyperringEquiv`. -/
noncomputable def ofBijective (f : MNHyperringHom A₁ A₂) (hf : Function.Bijective f) :
    MNHyperringEquiv A₁ A₂ where
  toEquiv := Equiv.ofBijective f hf
  map_zero' := f.map_zero
  map_one' := f.map_one
  map_hadd' := f.map_hadd
  map_hmul' := f.map_hmul

/-- Evaluation of `ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : MNHyperringHom A₁ A₂)
    (hf : Function.Bijective f) (x : A₁) : ofBijective f hf x = f x := rfl

/-- Constructs an `MNHyperringEquiv` from an equivalence `e : A₁ ≃ A₂` preserving `hadd`,
`hmul`, and `1`, deriving `e 0 = 0` automatically via `map_zero_of_surjective`. -/
def mkOfEquiv (e : A₁ ≃ A₂)
    (he_hadd : ∀ v : Fin m → A₁, e '' NAryHyperAdd.hadd v = NAryHyperAdd.hadd (e ∘ v))
    (he_hmul : ∀ v : Fin n → A₁,
      e (CommKrasnerMNHyperring.hmul v) = CommKrasnerMNHyperring.hmul (e ∘ v))
    (he_one : e 1 = 1) : MNHyperringEquiv A₁ A₂ where
  toEquiv := e
  map_zero' := MNHyperringHom.map_zero_of_surjective e e.surjective he_hadd
  map_one' := he_one
  map_hadd' := he_hadd
  map_hmul' := he_hmul

/-- Evaluation of `mkOfEquiv`. -/
@[simp, grind =] theorem mkOfEquiv_apply (e : A₁ ≃ A₂) (he_hadd he_hmul he_one) (x : A₁) :
    mkOfEquiv e he_hadd he_hmul he_one x = e x := rfl

end Basic
end MNHyperringEquiv

end
