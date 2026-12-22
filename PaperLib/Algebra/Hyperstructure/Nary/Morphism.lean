module

public import PaperLib.Algebra.Hyperstructure.Nary.Basic

/-!
# Morphisms and Isomorphisms of Krasner $(m,n)$-Hyperrings

This module develops bundled homomorphisms (`Hyperstructure.Nary.KrasnerMNHom`) and
isomorphisms (`Hyperstructure.Nary.KrasnerMNEquiv`) between Krasner $(m,n)$-hyperrings on top of
`PaperLib.Algebra.Hyperstructure.Nary.Basic` inside `Hyperstructure.Nary`:

1. **`KrasnerMNHom`**: bundled good homomorphisms preserving `0`, $m$-ary hyperaddition
   (`f '' hadd x = hadd (f ∘ x)`), and $n$-ary multiplication (`f (nmul x) = nmul (f ∘ x)`), with
   `FunLike`, `@[ext]`, `id`, `comp`, automatic negation preservation `f (-x) = -f x`, and
   induced binary compatibility (`image_binHadd`, `map_binMul`, `map_binPow`).
2. **`KrasnerMNEquiv`**: bundled bijective good homomorphisms (`EquivLike`, `refl`, `symm`,
   `trans`), automatic negation preservation, transfer of scalar multiplicative identities, and
   automatic `e 1 = 1` in the binary multiplicative case `n = 2`.

## Main declarations

- `Hyperstructure.Nary.KrasnerMNHom`: bundled homomorphism of Krasner $(m,n)$-hyperrings.
- `Hyperstructure.Nary.KrasnerMNHom.map_neg`: automatic negation preservation on canonical
  $m$-ary hypergroups.
- `Hyperstructure.Nary.KrasnerMNHom.image_binHadd`,
  `Hyperstructure.Nary.KrasnerMNHom.map_binMul`, `Hyperstructure.Nary.KrasnerMNHom.map_binPow`:
  compatibility with induced binary operations.
- `Hyperstructure.Nary.KrasnerMNEquiv`: bundled isomorphism of Krasner $(m,n)$-hyperrings.
- `Hyperstructure.Nary.KrasnerMNEquiv.isOne_map_one`,
  `Hyperstructure.Nary.KrasnerMNEquiv.map_one_of_two`: scalar-identity transfer and automatic
  preservation of `1` for `n = 2`.

## References

* M. Anbarloei, *Extensions of $n$-ary prime hyperideals via an $n$-ary multiplicative subset in
  a Krasner $(m,n)$-hyperring*, arXiv:2205.15318 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hyperstructure.Nary

/-! ### Section 1: Bundled Good Homomorphisms (`KrasnerMNHom`) -/

/-- Bundled good homomorphism between Krasner $(m,n)$-hyperring carriers: preserves `0`, satisfies
`f '' hadd x = hadd (f ∘ x)`, and satisfies `f (nmul x) = nmul (f ∘ x)`. -/
@[ext] structure KrasnerMNHom (R₁ R₂ : Type*) (m n : ℕ) [NaryHyperAdd R₁ m] [Zero R₁]
    [NaryMul R₁ n] [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n] where
  /-- Underlying function of the homomorphism. -/
  toFun : R₁ → R₂
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Exact setwise preservation of $m$-ary hyperaddition. -/
  image_hadd' : ∀ x : Fin m → R₁, toFun '' NaryHyperAdd.hadd x = NaryHyperAdd.hadd (toFun ∘ x)
  /-- Preservation of $n$-ary multiplication. -/
  map_nmul' : ∀ x : Fin n → R₁, toFun (NaryMul.nmul x) = NaryMul.nmul (toFun ∘ x)

namespace KrasnerMNHom

/-- Identity homomorphism on `R`. -/
protected def id (R : Type*) (m n : ℕ) [NaryHyperAdd R m] [Zero R] [NaryMul R n] :
    KrasnerMNHom R R m n where
  toFun := id
  map_zero' := rfl
  image_hadd' := fun _ ↦ Set.image_id _
  map_nmul' := fun _ ↦ rfl

section Basic
variable {R₁ R₂ R₃ : Type*} {m n : ℕ}
  [NaryHyperAdd R₁ m] [Zero R₁] [NaryMul R₁ n]
  [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n]
  [NaryHyperAdd R₃ m] [Zero R₃] [NaryMul R₃ n]

/-- `FunLike` coercion for `KrasnerMNHom`. -/
instance instFunLike : FunLike (KrasnerMNHom R₁ R₂ m n) R₁ R₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- A `KrasnerMNHom` preserves `0`. -/
@[simp, grind =] theorem map_zero (f : KrasnerMNHom R₁ R₂ m n) : f 0 = 0 := f.map_zero'

/-- Evaluation of the identity homomorphism. -/
@[simp, grind =] theorem id_apply (x : R₁) : KrasnerMNHom.id R₁ m n x = x := rfl

/-- Exact setwise preservation of $m$-ary hyperaddition. -/
@[simp, grind =] theorem image_hadd (f : KrasnerMNHom R₁ R₂ m n) (x : Fin m → R₁) :
    f '' NaryHyperAdd.hadd x = NaryHyperAdd.hadd (f ∘ x) := f.image_hadd' x

/-- Elementwise preservation of $m$-ary hyperaddition. -/
theorem mem_hadd_map (f : KrasnerMNHom R₁ R₂ m n) {x : Fin m → R₁} {z : R₁}
    (hz : z ∈ NaryHyperAdd.hadd x) : f z ∈ NaryHyperAdd.hadd (f ∘ x) := by
  rw [← f.image_hadd x]
  exact ⟨z, hz, rfl⟩

/-- Preservation of $n$-ary multiplication. -/
@[simp, grind =] theorem map_nmul (f : KrasnerMNHom R₁ R₂ m n) (x : Fin n → R₁) :
    f (NaryMul.nmul x) = NaryMul.nmul (f ∘ x) := f.map_nmul' x

/-- Composition of `KrasnerMNHom` morphisms. -/
protected def comp (g : KrasnerMNHom R₂ R₃ m n) (f : KrasnerMNHom R₁ R₂ m n) :
    KrasnerMNHom R₁ R₃ m n where
  toFun := g ∘ f
  map_zero' := by simp
  image_hadd' x := by rw [Set.image_comp, f.image_hadd, g.image_hadd]; rfl
  map_nmul' x := by
    change g (f (NaryMul.nmul x)) = NaryMul.nmul ((g ∘ f) ∘ x)
    simp only [f.map_nmul, g.map_nmul]; rfl

/-- Evaluation of a composite homomorphism. -/
@[simp, grind =] theorem comp_apply (g : KrasnerMNHom R₂ R₃ m n) (f : KrasnerMNHom R₁ R₂ m n)
    (x : R₁) : g.comp f x = g (f x) := rfl

/-- Preservation of the induced binary hyperaddition `binHadd`. -/
theorem image_binHadd (f : KrasnerMNHom R₁ R₂ m n) (x y : R₁) :
    f '' NaryHyperAdd.binHadd m x y = NaryHyperAdd.binHadd m (f x) (f y) := by
  rw [NaryHyperAdd.binHadd_def, f.image_hadd, NaryHyperAdd.binHadd_def]
  congr 1; ext j
  simp only [Function.comp_apply, pairConst_apply]
  split_ifs <;> simp

end Basic

section Canonical
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [NaryMul R₁ n]
  [CanonicalNaryHypergroup R₂ m] [NaryMul R₂ n]

/-- Every `KrasnerMNHom` between canonical $m$-ary hypergroups automatically preserves `-`. -/
theorem map_neg (f : KrasnerMNHom R₁ R₂ m n) (x : R₁) : f (-x) = -f x := by
  have h0 : (0 : R₂) ∈ NaryHyperAdd.hadd (pairConst m (f x) (f (-x)) 0) := by
    have hmem : f 0 ∈ f '' NaryHyperAdd.hadd (pairConst m x (-x) 0) :=
      ⟨0, CanonicalNaryHypergroup.zero_mem_hadd_neg x, rfl⟩
    rw [f.map_zero, f.image_hadd] at hmem
    have hpc : f ∘ pairConst m x (-x) 0 = pairConst m (f x) (f (-x)) 0 := by
      ext j; simp only [Function.comp_apply, pairConst_apply]
      split_ifs <;> simp
    rwa [hpc] at hmem
  exact CanonicalNaryHypergroup.neg_unique (f x) (f (-x)) h0

end Canonical

section BinMul
variable {R₁ R₂ : Type*} {m n : ℕ}
  [NaryHyperAdd R₁ m] [Zero R₁] [NaryMul R₁ n] [One R₁]
  [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n] [One R₂]

/-- A unital homomorphism (`f 1 = 1`) preserves the induced binary multiplication `binMul`. -/
theorem map_binMul (f : KrasnerMNHom R₁ R₂ m n) (h1 : f 1 = 1) (a b : R₁) :
    f (NaryMul.binMul n a b) = NaryMul.binMul n (f a) (f b) := by
  rw [NaryMul.binMul_def, f.map_nmul, NaryMul.binMul_def]
  congr 1; ext j
  simp only [Function.comp_apply, pairConst_apply]
  split_ifs <;> simp [h1]

/-- A unital homomorphism (`f 1 = 1`) preserves `binPow`. -/
theorem map_binPow (f : KrasnerMNHom R₁ R₂ m n) (h1 : f 1 = 1) (x : R₁) (k : ℕ) :
    f (NaryMul.binPow n x k) = NaryMul.binPow n (f x) k := by
  induction k with
  | zero => simp [h1]
  | succ k ih => simp [NaryMul.binPow_succ, f.map_binMul h1, ih]

end BinMul
end KrasnerMNHom

/-! ### Section 2: Bundled Isomorphisms (`KrasnerMNEquiv`) -/

/-- Bundled isomorphism between Krasner $(m,n)$-hyperrings: a bijection preserving `0`, $m$-ary
hyperaddition, and $n$-ary multiplication. -/
@[ext] structure KrasnerMNEquiv (R₁ R₂ : Type*) (m n : ℕ) [NaryHyperAdd R₁ m] [Zero R₁]
    [NaryMul R₁ n] [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n] extends R₁ ≃ R₂ where
  /-- Preservation of the scalar zero element. -/
  map_zero' : toFun 0 = 0
  /-- Exact setwise preservation of $m$-ary hyperaddition. -/
  image_hadd' : ∀ x : Fin m → R₁, toFun '' NaryHyperAdd.hadd x = NaryHyperAdd.hadd (toFun ∘ x)
  /-- Preservation of $n$-ary multiplication. -/
  map_nmul' : ∀ x : Fin n → R₁, toFun (NaryMul.nmul x) = NaryMul.nmul (toFun ∘ x)

namespace KrasnerMNEquiv

/-- Reflexive isomorphism on `R`. -/
protected def refl (R : Type*) (m n : ℕ) [NaryHyperAdd R m] [Zero R] [NaryMul R n] :
    KrasnerMNEquiv R R m n where
  toEquiv := Equiv.refl R
  map_zero' := rfl
  image_hadd' := fun x ↦ by simp
  map_nmul' := fun _ ↦ rfl

section Basic
variable {R₁ R₂ R₃ : Type*} {m n : ℕ}
  [NaryHyperAdd R₁ m] [Zero R₁] [NaryMul R₁ n]
  [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n]
  [NaryHyperAdd R₃ m] [Zero R₃] [NaryMul R₃ n]

/-- `EquivLike` instance on `KrasnerMNEquiv`. -/
instance instEquivLike : EquivLike (KrasnerMNEquiv R₁ R₂ m n) R₁ R₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ _ _ =>
    cases e₂ with | mk e₂ _ _ _ =>
    congr; exact Equiv.ext (congrFun h₁)

/-- Underlying good homomorphism of a `KrasnerMNEquiv`. -/
def toKrasnerMNHom (e : KrasnerMNEquiv R₁ R₂ m n) : KrasnerMNHom R₁ R₂ m n :=
  ⟨e, e.map_zero', e.image_hadd', e.map_nmul'⟩

/-- Coercion of `toEquiv` agrees with the underlying function. -/
@[simp] theorem coe_toEquiv (e : KrasnerMNEquiv R₁ R₂ m n) : ⇑e.toEquiv = e := rfl

/-- Coercion of `toKrasnerMNHom` agrees with the underlying function. -/
@[simp] theorem coe_toKrasnerMNHom (e : KrasnerMNEquiv R₁ R₂ m n) : ⇑e.toKrasnerMNHom = e := rfl

/-- A `KrasnerMNEquiv` preserves `0`. -/
@[simp, grind =] theorem map_zero (e : KrasnerMNEquiv R₁ R₂ m n) : e 0 = 0 := e.map_zero'

/-- Evaluation of the reflexive isomorphism. -/
@[simp, grind =] theorem refl_apply (x : R₁) : KrasnerMNEquiv.refl R₁ m n x = x := rfl

/-- Exact setwise preservation of $m$-ary hyperaddition. -/
@[simp, grind =] theorem image_hadd (e : KrasnerMNEquiv R₁ R₂ m n) (x : Fin m → R₁) :
    e '' NaryHyperAdd.hadd x = NaryHyperAdd.hadd (e ∘ x) := e.image_hadd' x

/-- Preservation of $n$-ary multiplication. -/
@[simp, grind =] theorem map_nmul (e : KrasnerMNEquiv R₁ R₂ m n) (x : Fin n → R₁) :
    e (NaryMul.nmul x) = NaryMul.nmul (e ∘ x) := e.map_nmul' x

/-- Inverse isomorphism `R₂ ≃ R₁`. -/
protected def symm (e : KrasnerMNEquiv R₁ R₂ m n) : KrasnerMNEquiv R₂ R₁ m n where
  toEquiv := e.toEquiv.symm
  map_zero' := e.toEquiv.symm_apply_eq.mpr e.map_zero.symm
  image_hadd' x' := by
    have h1 : NaryHyperAdd.hadd x' = ⇑e '' NaryHyperAdd.hadd (e.toEquiv.symm ∘ x') := by
      rw [e.image_hadd (e.toEquiv.symm ∘ x')]
      congr 1; ext j; exact (e.toEquiv.apply_symm_apply (x' j)).symm
    change ⇑e.toEquiv.symm '' NaryHyperAdd.hadd x' = NaryHyperAdd.hadd (e.toEquiv.symm ∘ x')
    rw [h1, ← coe_toEquiv]
    exact e.toEquiv.symm_image_image _
  map_nmul' x' := by
    apply EquivLike.injective e
    change e (e.toEquiv.symm (NaryMul.nmul x')) =
      e (NaryMul.nmul (e.toEquiv.symm ∘ x'))
    rw [e.map_nmul, ← coe_toEquiv, e.toEquiv.apply_symm_apply]
    congr 1; ext j; exact (e.toEquiv.apply_symm_apply (x' j)).symm

/-- Left-inverse cancellation. -/
@[simp, grind =] theorem symm_apply_apply (e : KrasnerMNEquiv R₁ R₂ m n) (x : R₁) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right-inverse cancellation. -/
@[simp, grind =] theorem apply_symm_apply (e : KrasnerMNEquiv R₁ R₂ m n) (y : R₂) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Transitive composition of isomorphisms. -/
protected def trans (e₁ : KrasnerMNEquiv R₁ R₂ m n) (e₂ : KrasnerMNEquiv R₂ R₃ m n) :
    KrasnerMNEquiv R₁ R₃ m n where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_zero' := by change e₂ (e₁ 0) = 0; simp
  image_hadd' x := by
    change (e₂ ∘ e₁) '' NaryHyperAdd.hadd x = NaryHyperAdd.hadd ((e₂ ∘ e₁) ∘ x)
    rw [Set.image_comp, e₁.image_hadd, e₂.image_hadd]; rfl
  map_nmul' x := by
    change e₂ (e₁ (NaryMul.nmul x)) = NaryMul.nmul ((e₂ ∘ e₁) ∘ x)
    simp only [e₁.map_nmul, e₂.map_nmul]; rfl

/-- Evaluation of a transitive composition. -/
@[simp, grind =] theorem trans_apply (e₁ : KrasnerMNEquiv R₁ R₂ m n)
    (e₂ : KrasnerMNEquiv R₂ R₃ m n) (x : R₁) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end Basic

section Canonical
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [NaryMul R₁ n]
  [CanonicalNaryHypergroup R₂ m] [NaryMul R₂ n]

/-- Every `KrasnerMNEquiv` between canonical $m$-ary hypergroups preserves negation. -/
theorem map_neg (e : KrasnerMNEquiv R₁ R₂ m n) (x : R₁) : e (-x) = -e x :=
  e.toKrasnerMNHom.map_neg x

end Canonical

section ScalarOne
variable {R₁ R₂ : Type*} {m n : ℕ}
  [CanonicalNaryHypergroup R₁ m] [CommNarySemigroup R₁ n] [One R₁]
  [UnitalCommKrasnerMNHyperring R₁ m n]
  [NaryHyperAdd R₂ m] [Zero R₂] [NaryMul R₂ n]

/-- Any `KrasnerMNEquiv` from a unital Krasner $(m,n)$-hyperring transfers `1` to a scalar
multiplicative identity of `R₂`. -/
theorem isOne_map_one (e : KrasnerMNEquiv R₁ R₂ m n) :
    NaryMulop.IsOne (NaryMul.nmul (R := R₂) (n := n)) (e 1) := by
  intro i y
  have h1 : NaryMul.nmul (constWith n (1 : R₁) i (e.symm y)) = e.symm y :=
    UnitalCommKrasnerMNHyperring.nmul_constWith_one (m := m) i (e.symm y)
  have h2 := congrArg e h1
  rw [e.map_nmul, e.apply_symm_apply] at h2
  have hpc : e ∘ constWith n (1 : R₁) i (e.symm y) = constWith n (e 1) i y := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rwa [hpc] at h2

end ScalarOne

/-- When `n = 2`, every `KrasnerMNEquiv` between unital Krasner $(m,2)$-hyperrings automatically
preserves `1`. -/
theorem map_one_of_two {R₁ R₂ : Type*} {m : ℕ}
    [CanonicalNaryHypergroup R₁ m] [CommNarySemigroup R₁ 2] [One R₁]
    [UnitalCommKrasnerMNHyperring R₁ m 2]
    [CanonicalNaryHypergroup R₂ m] [CommNarySemigroup R₂ 2] [One R₂]
    [UnitalCommKrasnerMNHyperring R₂ m 2]
    (e : KrasnerMNEquiv R₁ R₂ m 2) : e 1 = 1 := by
  have h1 := e.isOne_map_one (m := m) (1 : Fin 2) (1 : R₂)
  have h2 := UnitalCommKrasnerMNHyperring.nmul_constWith_one (R := R₂) (m := m) (n := 2)
    (0 : Fin 2) (e 1)
  have htu : constWith 2 (e 1) 1 (1 : R₂) = constWith 2 (1 : R₂) 0 (e 1) := by
    ext j; match j with | ⟨0, _⟩ => simp | ⟨1, _⟩ => simp
  rw [htu, h2] at h1
  exact h1

end KrasnerMNEquiv

end Hyperstructure.Nary

end
