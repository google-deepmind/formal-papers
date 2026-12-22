module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Half-Homomorphisms, Scott's Theorem, and Moufang Loop Structure

Theory of multiplicative half-homomorphisms, anti-homomorphisms, and bundled half-isomorphisms
`HalfMulEquiv`, W. R. Scott's 1957 theorem classifying half-homomorphisms between groups as
homomorphisms or anti-homomorphisms, an explicit separating witness on `Equiv.Perm (Fin 3)`, and
the structural identities of Moufang loops: equivalence with left-and-right Bol loops, all four
Moufang identities, alternativity and flexibility, coincidence of the three nuclei, invertibility
and commutativity preservation of half-isomorphisms between Moufang loops, and Chein's theorem
that every Moufang loop of exponent two is an abelian group.

## Main declarations

- `IsHalfHom`, `IsAntiHom`, `IsHalfIso`, `HalfMulEquiv`, `HalfMulEquiv.refl`, `HalfMulEquiv.trans`,
  `HalfMulEquiv.ofMulEquiv`, `HalfMulEquiv.ofMulEquivOp`, `IsHalfHom.map_sq`, `IsHalfHom.map_one`,
  `IsHalfHom.map_leftInv`, `IsHalfHom.map_rightInv`, `IsHalfHom.map_inv`: half-homomorphisms,
  anti-homomorphisms, half-isomorphisms, and preservation of identity, squares, inverses, and
  commutativity.
- `IsHalfHom.map_mul_ne_of_ne`, `IsHalfHom.map_mul_self_right`, `IsHalfHom.hom_or_antiHom`,
  `IsHalfHom.toMonoidHomSum`, `HalfMulEquiv.toMulEquivSum`, `HalfMulEquiv.symm`,
  `HalfMulEquiv.toGroupMulEquiv`, `exists_isHalfIso_not_monoidHom_perm_fin3`: W. R. Scott's
  theorem on half-homomorphisms of groups and the symmetric-group inversion witness.
- `Loop.isMoufang_iff_leftBol_and_rightBol`, `Loop.IsMoufang.moufang_left_outer`,
  `Loop.IsMoufang.moufang_right_outer`, `Loop.IsMoufang.moufang_middle_right`,
  `Loop.IsMoufang.moufang_middle_left`, `Loop.IsMoufang.isLeftAlternative`,
  `Loop.IsMoufang.isRightAlternative`, `Loop.IsMoufang.toIsFlexible`,
  `Loop.IsMoufang.toIsAlternative`, `Loop.IsMoufang.leftNucleus_eq_nucleus`,
  `Loop.IsMoufang.midNucleus_eq_nucleus`, `Loop.IsMoufang.rightNucleus_eq_nucleus`,
  `HalfMulEquiv.symmOfIsMoufang`, `Loop.IsMoufang.mul_comm_of_sq_eq_one`,
  `Loop.IsMoufang.mul_assoc_of_sq_eq_one`, `Loop.IsMoufang.commGroupOfSqEqOne`: Moufang loop
  characterizations, four Moufang laws, nuclei, half-isomorphism symmetry, and Chein's
  exponent-two theorem.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Half-Homomorphisms, Anti-Homomorphisms, and Bundled Half-Isomorphisms -/

section MagmaDefs

variable {M N P : Type*} [Mul M] [Mul N] [Mul P]

/-- A map `f : M → N` between multiplicative magmas is a *half-homomorphism* if
`f (x * y) = f x * f y ∨ f (x * y) = f y * f x` for all `x, y : M`. -/
def IsHalfHom (f : M → N) : Prop :=
  ∀ x y : M, f (x * y) = f x * f y ∨ f (x * y) = f y * f x

/-- A map `f : M → N` between multiplicative magmas is an *anti-homomorphism* if
`f (x * y) = f y * f x` for all `x, y : M`. -/
def IsAntiHom (f : M → N) : Prop :=
  ∀ x y : M, f (x * y) = f y * f x

/-- A map `f : M → N` between multiplicative magmas is a *half-isomorphism* if it is bijective and
a half-homomorphism. -/
def IsHalfIso (f : M → N) : Prop :=
  Function.Bijective f ∧ IsHalfHom f

/-- Definitional expansion of `IsHalfHom`. -/
theorem isHalfHom_def (f : M → N) :
    IsHalfHom f = (∀ x y : M, f (x * y) = f x * f y ∨ f (x * y) = f y * f x) := rfl

@[simp, grind =] theorem isHalfHom_iff {f : M → N} :
    IsHalfHom f ↔ ∀ x y : M, f (x * y) = f x * f y ∨ f (x * y) = f y * f x := Iff.rfl

/-- Definitional expansion of `IsAntiHom`. -/
theorem isAntiHom_def (f : M → N) :
    IsAntiHom f = (∀ x y : M, f (x * y) = f y * f x) := rfl

@[simp, grind =] theorem isAntiHom_iff {f : M → N} :
    IsAntiHom f ↔ ∀ x y : M, f (x * y) = f y * f x := Iff.rfl

/-- Definitional expansion of `IsHalfIso`. -/
theorem isHalfIso_def (f : M → N) :
    IsHalfIso f = (Function.Bijective f ∧ IsHalfHom f) := rfl

@[simp, grind =] theorem isHalfIso_iff {f : M → N} :
    IsHalfIso f ↔ Function.Bijective f ∧ IsHalfHom f := Iff.rfl

/-- The identity map on a magma is a half-homomorphism. -/
theorem isHalfHom_id : IsHalfHom (id : M → M) := fun _ _ ↦ Or.inl rfl

/-- Every multiplicative homomorphism condition implies `IsHalfHom`. -/
theorem isHalfHom_of_map_mul {f : M → N} (hf : ∀ x y : M, f (x * y) = f x * f y) : IsHalfHom f :=
  fun x y ↦ Or.inl (hf x y)

/-- Every anti-homomorphism is a half-homomorphism. -/
theorem IsAntiHom.isHalfHom {f : M → N} (hf : IsAntiHom f) : IsHalfHom f :=
  fun x y ↦ Or.inr (hf x y)

/-- Half-homomorphisms are closed under composition. -/
theorem IsHalfHom.comp {g : N → P} {f : M → N} (hg : IsHalfHom g) (hf : IsHalfHom f) :
    IsHalfHom (g ∘ f) := fun x y ↦ by
  simp only [Function.comp_apply]
  rcases hf x y with h | h
  · rw [h]; exact hg (f x) (f y)
  · rw [h]; exact (hg (f y) (f x)).symm

/-- Every `MulHom` `f : M →ₙ* N` is a half-homomorphism. -/
theorem MulHom.isHalfHom (f : M →ₙ* N) : IsHalfHom f := isHalfHom_of_map_mul (map_mul f)

/-- Every `MulHom` `f : M →ₙ* Nᵐᵒᵖ`, unwrapped via `MulOpposite.unop`, is an anti-homomorphism. -/
theorem MulHom.isAntiHom_unop (f : M →ₙ* Nᵐᵒᵖ) : IsAntiHom (fun x ↦ (f x).unop) :=
  fun x y ↦ by simp only [map_mul, MulOpposite.unop_mul]

/-- Every `MulHom` `f : M →ₙ* Nᵐᵒᵖ`, unwrapped via `MulOpposite.unop`, is a half-homomorphism. -/
theorem MulHom.isHalfHom_unop (f : M →ₙ* Nᵐᵒᵖ) : IsHalfHom (fun x ↦ (f x).unop) :=
  f.isAntiHom_unop.isHalfHom

/-- Every half-homomorphism preserves squares: `f (x * x) = f x * f x`. -/
theorem IsHalfHom.map_sq {f : M → N} (hf : IsHalfHom f) (x : M) : f (x * x) = f x * f x := by
  rcases hf x x with h | h <;> exact h

/-- Whenever `f x` and `f y` commute in `N`, a half-homomorphism satisfies
`f (x * y) = f x * f y`. -/
theorem IsHalfHom.map_mul_of_comm {f : M → N} (hf : IsHalfHom f) {x y : M}
    (hcomm : f x * f y = f y * f x) : f (x * y) = f x * f y := by
  rcases hf x y with h | h
  · exact h
  · exact h.trans hcomm.symm

/-- An injective half-homomorphism reflects commuting pairs: if `f x * f y = f y * f x`, then
`x * y = y * x`. -/
theorem IsHalfHom.comm_of_injective {f : M → N} (hf : IsHalfHom f) (hinj : Function.Injective f)
    {x y : M} (hcomm : f x * f y = f y * f x) : x * y = y * x :=
  hinj <| (hf.map_mul_of_comm hcomm).trans <| hcomm.trans (hf.map_mul_of_comm hcomm.symm).symm

/-- Every `IsHalfIso` is bijective. -/
theorem IsHalfIso.bijective {f : M → N} (hf : IsHalfIso f) : Function.Bijective f := hf.1

/-- Every `IsHalfIso` is a half-homomorphism. -/
theorem IsHalfIso.isHalfHom {f : M → N} (hf : IsHalfIso f) : IsHalfHom f := hf.2

/-- The identity map on a magma is a half-isomorphism. -/
theorem isHalfIso_id : IsHalfIso (id : M → M) := ⟨Function.bijective_id, isHalfHom_id⟩

/-- Half-isomorphisms are closed under composition. -/
theorem IsHalfIso.comp {g : N → P} {f : M → N} (hg : IsHalfIso g) (hf : IsHalfIso f) :
    IsHalfIso (g ∘ f) := ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

end MagmaDefs

section MonoidHomHalfHom

variable {M N : Type*} [MulOneClass M] [MulOneClass N]

/-- Every `MonoidHom` `f : M →* N` is a half-homomorphism. -/
theorem MonoidHom.isHalfHom (f : M →* N) : IsHalfHom f :=
  f.toMulHom.isHalfHom

/-- Every `MonoidHom` `f : M →* Nᵐᵒᵖ`, unwrapped via `MulOpposite.unop`, is an
anti-homomorphism. -/
theorem MonoidHom.isAntiHom_unop (f : M →* Nᵐᵒᵖ) : IsAntiHom (fun x ↦ (f x).unop) :=
  f.toMulHom.isAntiHom_unop

/-- Every `MonoidHom` `f : M →* Nᵐᵒᵖ`, unwrapped via `MulOpposite.unop`, is a
half-homomorphism. -/
theorem MonoidHom.isHalfHom_unop (f : M →* Nᵐᵒᵖ) : IsHalfHom (fun x ↦ (f x).unop) :=
  f.toMulHom.isHalfHom_unop

end MonoidHomHalfHom

/-- A bundled half-isomorphism between multiplicative magmas `M` and `N`: an equivalence `M ≃ N`
satisfying `toFun (x * y) = toFun x * toFun y ∨ toFun (x * y) = toFun y * toFun x` for all
`x, y : M`. -/
structure HalfMulEquiv (M N : Type*) [Mul M] [Mul N] extends M ≃ N where
  /-- Every product maps to either the product or the reversed product of the images. -/
  map_mul_or : ∀ x y : M, toFun (x * y) = toFun x * toFun y ∨ toFun (x * y) = toFun y * toFun x

namespace HalfMulEquiv

section Basic

variable {M N : Type*} [Mul M] [Mul N]

/-- `EquivLike` instance on `HalfMulEquiv M N`. -/
instance instEquivLike : EquivLike (HalfMulEquiv M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h

@[simp] theorem toEquiv_eq_coe (e : HalfMulEquiv M N) : (e.toEquiv : M → N) = e := rfl

@[simp, grind =] theorem coe_toEquiv (e : HalfMulEquiv M N) : ⇑e.toEquiv = e := rfl

@[simp, grind =] theorem mk_apply (e : M ≃ N)
    (h : ∀ x y : M, e (x * y) = e x * e y ∨ e (x * y) = e y * e x) (x : M) :
    (⟨e, h⟩ : HalfMulEquiv M N) x = e x := rfl

/-- Two bundled half-isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : HalfMulEquiv M N} (h : ∀ x : M, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every bundled `HalfMulEquiv` satisfies `IsHalfHom`. -/
theorem isHalfHom (e : HalfMulEquiv M N) : IsHalfHom e := e.map_mul_or

/-- Every bundled `HalfMulEquiv` satisfies `IsHalfIso`. -/
theorem isHalfIso (e : HalfMulEquiv M N) : IsHalfIso e := ⟨EquivLike.bijective e, e.isHalfHom⟩

/-- Construct a bundled `HalfMulEquiv M N` from an unbundled half-isomorphism `IsHalfIso f`. -/
noncomputable def ofIsHalfIso {f : M → N} (hf : IsHalfIso f) : HalfMulEquiv M N where
  toEquiv := Equiv.ofBijective f hf.bijective
  map_mul_or := hf.isHalfHom

@[simp, grind =] theorem ofIsHalfIso_apply {f : M → N} (hf : IsHalfIso f) (x : M) :
    ofIsHalfIso hf x = f x := rfl

variable (M) in
/-- Identity half-isomorphism on a multiplicative magma `M`. -/
def refl : HalfMulEquiv M M where
  toEquiv := Equiv.refl M
  map_mul_or _ _ := Or.inl rfl

variable (M) in
theorem refl_def : refl M = ⟨Equiv.refl M, fun _ _ ↦ Or.inl rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (x : M) : refl M x = x := rfl

/-- Composition of bundled half-isomorphisms. -/
def trans {P : Type*} [Mul P] (e₁ : HalfMulEquiv M N) (e₂ : HalfMulEquiv N P) :
    HalfMulEquiv M P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_mul_or := e₂.isHalfHom.comp e₁.isHalfHom

theorem trans_def {P : Type*} [Mul P] (e₁ : HalfMulEquiv M N) (e₂ : HalfMulEquiv N P) :
    e₁.trans e₂ = ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isHalfHom.comp e₁.isHalfHom⟩ := rfl

@[simp, grind =] theorem trans_apply {P : Type*} [Mul P] (e₁ : HalfMulEquiv M N)
    (e₂ : HalfMulEquiv N P) (x : M) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem toEquiv_symm_apply_apply (e : HalfMulEquiv M N) (x : M) :
    e.toEquiv.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_toEquiv_symm_apply (e : HalfMulEquiv M N) (y : N) :
    e (e.toEquiv.symm y) = y := e.right_inv y

/-- Every bundled half-isomorphism preserves squares. -/
@[simp, grind =] theorem map_sq (e : HalfMulEquiv M N) (x : M) : e (x * x) = e x * e x :=
  e.isHalfHom.map_sq x

/-- Every multiplicative equivalence `M ≃* N` induces a `HalfMulEquiv M N`. -/
def ofMulEquiv (e : M ≃* N) : HalfMulEquiv M N where
  toEquiv := e.toEquiv
  map_mul_or x y := Or.inl (map_mul e x y)

theorem ofMulEquiv_def (e : M ≃* N) :
    ofMulEquiv e = ⟨e.toEquiv, fun x y ↦ Or.inl (map_mul e x y)⟩ := rfl

@[simp, grind =] theorem ofMulEquiv_apply (e : M ≃* N) (x : M) : ofMulEquiv e x = e x := rfl

/-- Every multiplicative anti-equivalence `M ≃* Nᵐᵒᵖ` induces a `HalfMulEquiv M N` via
`MulOpposite.unop`. -/
def ofMulEquivOp (e : M ≃* Nᵐᵒᵖ) : HalfMulEquiv M N where
  toEquiv := e.toEquiv.trans MulOpposite.opEquiv.symm
  map_mul_or x y := Or.inr <| by
    change (e (x * y)).unop = (e y).unop * (e x).unop
    rw [map_mul, MulOpposite.unop_mul]

theorem ofMulEquivOp_def (e : M ≃* Nᵐᵒᵖ) :
    ofMulEquivOp e = ⟨e.toEquiv.trans MulOpposite.opEquiv.symm, (ofMulEquivOp e).map_mul_or⟩ := rfl

@[simp, grind =] theorem ofMulEquivOp_apply (e : M ≃* Nᵐᵒᵖ) (x : M) :
    ofMulEquivOp e x = (e x).unop := rfl

private lemma symm_map_mul_or_of_sep (e : HalfMulEquiv M N)
    (hsep : ∀ {a b : M}, e a * e b ≠ e b * e a → e (a * b) ≠ e (b * a)) (u v : N) :
    e.toEquiv.symm (u * v) = e.toEquiv.symm u * e.toEquiv.symm v ∨
      e.toEquiv.symm (u * v) = e.toEquiv.symm v * e.toEquiv.symm u := by
  let a := e.toEquiv.symm u; let b := e.toEquiv.symm v
  have ha : e a = u := e.apply_toEquiv_symm_apply u
  have hb : e b = v := e.apply_toEquiv_symm_apply v
  by_cases hc : u * v = v * u
  · rcases e.isHalfHom a b with h | h
    · left; exact EquivLike.injective e (by rw [e.apply_toEquiv_symm_apply, h, ha, hb])
    · left; exact EquivLike.injective e (by rw [e.apply_toEquiv_symm_apply, h, ha, hb, hc])
  · have hne : e (a * b) ≠ e (b * a) := hsep (by rwa [ha, hb])
    rcases e.isHalfHom a b with hab | hab
    · left; exact EquivLike.injective e (by rw [e.apply_toEquiv_symm_apply, hab, ha, hb])
    · rcases e.isHalfHom b a with hba | hba
      · have hba' : e (b * a) = v * u := by rwa [ha, hb] at hba
        have hab' : e (a * b) = v * u := by rwa [ha, hb] at hab
        exact absurd (hab'.trans hba'.symm) hne
      · right; exact EquivLike.injective e (by rw [e.apply_toEquiv_symm_apply, hba, ha, hb])

end Basic

end HalfMulEquiv

/-! ### Preservation of Identity and Inverses on Loops and Groups -/

section LoopPreservation

variable {L M : Type*} [Loop L] [Loop M]

/-- Every half-homomorphism between loops preserves `1`: `f 1 = 1`. -/
theorem IsHalfHom.map_one {f : L → M} (hf : IsHalfHom f) : f 1 = 1 :=
  Quasigroup.mul_left_cancel (x := f 1) <| by
    rw [mul_one, ← hf.map_sq 1, one_mul]

/-- Every bundled half-isomorphism between loops preserves `1`. -/
@[simp, grind =]
theorem HalfMulEquiv.map_one (e : HalfMulEquiv L M) : e 1 = 1 :=
  e.isHalfHom.map_one

/-- Every half-homomorphism `f : L → M` into a loop `M` with two-sided inverses preserves left
inverses: `f (leftInv x) = leftInv (f x)`. -/
theorem IsHalfHom.map_leftInv (hM : Loop.HasTwoSidedInverses M) {f : L → M} (hf : IsHalfHom f)
    (x : L) : f (Loop.leftInv x) = Loop.leftInv (f x) := by
  have h1 : f (Loop.leftInv x * x) = 1 := by rw [Loop.leftInv_mul, hf.map_one]
  rcases hf (Loop.leftInv x) x with h | h
  · exact (Loop.leftInv_eq_iff.mpr (h.symm.trans h1)).symm
  · rw [hM (f x)]
    exact (Loop.rightInv_eq_iff.mpr (h.symm.trans h1)).symm

/-- Every half-homomorphism `f : L → M` into a loop `M` with two-sided inverses preserves right
inverses: `f (rightInv x) = rightInv (f x)`. -/
theorem IsHalfHom.map_rightInv (hM : Loop.HasTwoSidedInverses M) {f : L → M} (hf : IsHalfHom f)
    (x : L) : f (Loop.rightInv x) = Loop.rightInv (f x) := by
  have h1 : f (x * Loop.rightInv x) = 1 := by rw [Loop.mul_rightInv, hf.map_one]
  rcases hf x (Loop.rightInv x) with h | h
  · exact (Loop.rightInv_eq_iff.mpr (h.symm.trans h1)).symm
  · rw [← hM (f x)]
    exact (Loop.leftInv_eq_iff.mpr (h.symm.trans h1)).symm

end LoopPreservation

section GroupPreservation

variable {G H : Type*} [Group G] [Group H]

/-- Every half-homomorphism between groups preserves inverses: `f x⁻¹ = (f x)⁻¹`. -/
theorem IsHalfHom.map_inv {f : G → H} (hf : IsHalfHom f) (x : G) : f x⁻¹ = (f x)⁻¹ := by
  have hM : Loop.HasTwoSidedInverses H := fun u ↦ by simp only [Loop.group_leftInv,
    Loop.group_rightInv]
  simpa only [Loop.group_leftInv] using hf.map_leftInv hM x

/-- Every bundled half-isomorphism between groups preserves inverses. -/
@[simp, grind =]
theorem HalfMulEquiv.map_inv (e : HalfMulEquiv G H) (x : G) : e x⁻¹ = (e x)⁻¹ :=
  e.isHalfHom.map_inv x

end GroupPreservation

/-! ### W. R. Scott's Theorem (1957) on Half-Homomorphisms of Groups -/

section ScottTheorem

variable {G H : Type*} [Group G] [Group H]

private lemma map_mul_ne_of_ne_aux {f : G → H} (hf : IsHalfHom f) {a b : G}
    (hXY : f a * f b ≠ f b * f a) (hab : f (a * b) = f a * f b) (hba : f (b * a) = f a * f b) :
    False := by
  let X := f a
  let Y := f b
  have hX : f a = X := rfl
  have hY : f b = Y := rfl
  have hW_cases : f (b⁻¹ * a) = Y⁻¹ * X ∨ f (b⁻¹ * a) = X * Y⁻¹ := by
    simpa only [hf.map_inv, hX, hY] using hf b⁻¹ a
  have ha2 : (a * b) * (b⁻¹ * a) = a * a := by simp only [mul_assoc, mul_inv_cancel_left]
  have hW : f (b⁻¹ * a) = Y⁻¹ * X := by
    refine hW_cases.resolve_right fun hW' ↦ hXY ?_
    have hsq := hf (a * b) (b⁻¹ * a)
    rw [ha2, hf.map_sq, hab, hX, hY, hW'] at hsq
    rcases hsq with h1 | h1
    · have h2 := congrArg (fun u ↦ X⁻¹ * u * Y) h1
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h2
    · have h2 := congrArg (fun u ↦ Y * (X⁻¹ * u)) h1
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using h2.symm
  have hZ_cases : f (a⁻¹ * b) = X⁻¹ * Y ∨ f (a⁻¹ * b) = Y * X⁻¹ := by
    simpa only [hf.map_inv, hX, hY] using hf a⁻¹ b
  have hb2 : (b * a) * (a⁻¹ * b) = b * b := by simp only [mul_assoc, mul_inv_cancel_left]
  have hZ : f (a⁻¹ * b) = Y * X⁻¹ := by
    refine hZ_cases.resolve_left fun hZ' ↦ hXY ?_
    have hsq := hf (b * a) (a⁻¹ * b)
    rw [hb2, hf.map_sq, hba, hX, hY, hZ'] at hsq
    rcases hsq with h1 | h1
    · have h2 := congrArg (fun u ↦ (u * Y⁻¹) * X) h1
      simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, inv_mul_cancel, mul_one]
        using h2.symm
    · have h2 := congrArg (fun u ↦ X * (u * Y⁻¹)) h1
      simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using h2
  have hinv : (b⁻¹ * a)⁻¹ = a⁻¹ * b := by simp only [mul_inv_rev, inv_inv]
  have hZW : f (a⁻¹ * b) = (f (b⁻¹ * a))⁻¹ := by rw [← hinv, hf.map_inv]
  rw [hZ, hW, mul_inv_rev, inv_inv] at hZW
  have hcomm := congrArg (fun u ↦ X * u * X) hZW
  exact hXY (by simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] using hcomm)

/-- Scott's separation lemma: if `f : G → H` is a half-homomorphism between groups and
`f a * f b ≠ f b * f a`, then `f (a * b) ≠ f (b * a)`. -/
theorem IsHalfHom.map_mul_ne_of_ne {f : G → H} (hf : IsHalfHom f) {a b : G}
    (h : f a * f b ≠ f b * f a) : f (a * b) ≠ f (b * a) := fun heq ↦ by
  rcases hf a b with hab | hab
  · exact map_mul_ne_of_ne_aux hf h hab (heq.symm.trans hab)
  · exact map_mul_ne_of_ne_aux hf h.symm (heq.symm.trans hab) hab

/-- Every half-homomorphism between groups preserves commuting pairs. -/
theorem IsHalfHom.map_comm_of_comm {f : G → H} (hf : IsHalfHom f) {a b : G}
    (h : a * b = b * a) : f a * f b = f b * f a := by
  by_contra hne
  exact hf.map_mul_ne_of_ne hne (congrArg f h)

/-- Every half-homomorphism `f : G → H` between groups satisfies the Jordan product identity
`f (a * b * a) = f a * f b * f a`. -/
theorem IsHalfHom.map_mul_self_right {f : G → H} (hf : IsHalfHom f) (a b : G) :
    f (a * b * a) = f a * f b * f a := by
  let X := f a
  let Y := f b
  have hX : f a = X := rfl
  have hY : f b = Y := rfl
  by_contra hne
  rcases hf a b with hab | hab
  · have haba1 : f (a * b * a) = X * (X * Y) := by
      rcases hf (a * b) a with h | h
      · exact absurd (by simpa only [hab, hX, hY, mul_assoc] using h) hne
      · simpa only [hab, hX, hY, mul_assoc] using h
    have hXY : X * Y ≠ Y * X := fun hc ↦ hne <|
      haba1.trans ((congrArg (X * ·) hc).trans (mul_assoc X Y X).symm)
    have hba : f (b * a) = Y * X :=
      (hf b a).resolve_right fun h' ↦ hf.map_mul_ne_of_ne hXY (hab.trans h'.symm)
    have haba2 : f (a * b * a) = Y * X * X := by
      have heq : a * b * a = a * (b * a) := mul_assoc a b a
      rcases hf a (b * a) with h | h
      · rw [← heq, hX, hba, ← mul_assoc] at h; exact absurd h hne
      · rwa [← heq, hX, hba] at h
    have hX2Y : X * X * Y = Y * X * X := by
      rw [mul_assoc X X Y, ← haba1, haba2]
    have hX'Y' : (X * Y) * X ≠ X * (X * Y) := fun hc ↦ hXY <|
      (mul_left_cancel (a := X) (by simpa only [mul_assoc] using hc)).symm
    have hne' : f ((a * b) * a) ≠ f (a * (a * b)) :=
      hf.map_mul_ne_of_ne (a := a * b) (b := a) (by rwa [hab, hX, hY])
    have ha2b : f (a * (a * b)) = X * Y * X := by
      rcases hf a (a * b) with h | h
      · rw [hab, hX, hY] at h; exact absurd (haba1.trans h.symm) hne'
      · rwa [hab, hX, hY] at h
    have ha2b' : f ((a * a) * b) = X * X * Y := by
      rcases hf (a * a) b with h | h
      · rw [hf.map_sq, hX, hY] at h; exact h
      · rw [hf.map_sq, hX, hY] at h; exact h.trans (by simpa only [mul_assoc] using hX2Y.symm)
    rw [← mul_assoc a a b, ha2b'] at ha2b
    exact hX'Y' (by simpa only [mul_assoc] using ha2b.symm)
  · have hXY : X * Y ≠ Y * X := fun hc ↦ hne <| by
      rcases hf (a * b) a with h | h
      · rw [hab, hX, hY, ← hc] at h; exact h
      · rw [hab, hX, hY] at h; exact h.trans (mul_assoc X Y X).symm
    have hba : f (b * a) = X * Y :=
      (hf b a).resolve_left fun h' ↦ hf.map_mul_ne_of_ne hXY (hab.trans h'.symm)
    have haba1 : f (a * b * a) = Y * X * X := by
      rcases hf (a * b) a with h | h
      · rwa [hab, hX, hY] at h
      · rw [hab, hX, hY, ← mul_assoc] at h; exact absurd h hne
    have haba2 : f (a * b * a) = X * X * Y := by
      have heq : a * b * a = a * (b * a) := mul_assoc a b a
      rcases hf a (b * a) with h | h
      · rw [← heq, hX, hba, ← mul_assoc] at h; exact h
      · rw [← heq, hX, hba] at h; exact absurd h hne
    have hX2Y : X * X * Y = Y * X * X := haba2.symm.trans haba1
    have hX'Y' : X * (X * Y) ≠ (X * Y) * X := fun hc ↦ hXY <|
      mul_left_cancel (a := X) (by simpa only [mul_assoc] using hc)
    have hne' : f (a * (b * a)) ≠ f ((b * a) * a) :=
      hf.map_mul_ne_of_ne (a := a) (b := b * a) (by rwa [hX, hba])
    have hbaa : f ((b * a) * a) = X * Y * X := by
      rcases hf (b * a) a with h | h
      · rwa [hba, hX] at h
      · rw [hba, hX, ← mul_assoc] at h
        have haba2' : f (a * (b * a)) = X * X * Y := by rwa [← mul_assoc a b a]
        exact absurd (haba2'.trans h.symm) hne'
    have hba2 : f (b * (a * a)) = X * X * Y := by
      rcases hf b (a * a) with h | h
      · rw [hf.map_sq, hX, hY] at h; exact h.trans (by simpa only [mul_assoc] using hX2Y.symm)
      · rw [hf.map_sq, hX, hY] at h; exact h
    rw [mul_assoc b a a, hba2] at hbaa
    exact hX'Y' (by simpa only [mul_assoc] using hbaa)

private lemma pointwise_hom_or_antiHom {f : G → H} (hf : IsHalfHom f) (x : G) :
    (∀ y : G, f (x * y) = f x * f y) ∨ (∀ y : G, f (x * y) = f y * f x) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨c, hc_not_hom⟩, ⟨b, hb_not_anti⟩⟩ := hnot
  let X := f x
  let Y := f b
  let Z := f c
  have hX : f x = X := rfl
  have hY : f b = Y := rfl
  have hZ : f c = Z := rfl
  have hxb : f (x * b) = X * Y := (hf x b).resolve_right hb_not_anti
  have hXY : X * Y ≠ Y * X := fun hc ↦ hb_not_anti (hxb.trans hc)
  have hxc : f (x * c) = Z * X := (hf x c).resolve_left hc_not_hom
  have hXZ : X * Z ≠ Z * X := fun hc ↦ hc_not_hom (hxc.trans hc.symm)
  have hcx : f (c * x) = X * Z :=
    (hf c x).resolve_left fun h' ↦ hf.map_mul_ne_of_ne hXZ.symm (h'.trans hxc.symm)
  have hjord : X * f (b * c) * X = (X * Y) * (X * Z) ∨ X * f (b * c) * X = (X * Z) * (X * Y) := by
    have heq : x * (b * c) * x = (x * b) * (c * x) := by simp only [mul_assoc]
    have h1 := hf (x * b) (c * x)
    rwa [← heq, hf.map_mul_self_right, hX, hxb, hcx] at h1
  rcases hjord with hj | hj
  · have hfbc : f (b * c) = Y * X * Z * X⁻¹ := by
      have h1 := congrArg (fun u ↦ X⁻¹ * u * X⁻¹) hj
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h1
    have hfbc_ZY : f (b * c) = Z * Y := by
      refine (hf b c).resolve_left fun hYZ ↦ hXZ ?_
      have h1 := congrArg (fun u ↦ Y⁻¹ * u * X) (hfbc.symm.trans hYZ)
      simpa only [hY, hZ, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h1
    have hZYX : Z * Y * X = Y * X * Z := by
      have h1 := congrArg (· * X) (hfbc_ZY.symm.trans hfbc)
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h1
    have hxbc1 := hf x (b * c)
    rw [hX, hfbc_ZY] at hxbc1
    have hxbc2 := hf (x * b) c
    rw [mul_assoc x b c, hxb, hZ] at hxbc2
    rcases hxbc1 with h1 | h1 <;> rcases hxbc2 with h2 | h2
    · have hZY : Z * Y = Y * Z :=
        mul_left_cancel (a := X) (by simpa only [mul_assoc] using h1.symm.trans h2)
      rw [hZY] at hZYX
      exact hXZ (mul_left_cancel (a := Y) (by simpa only [mul_assoc] using hZYX)).symm
    · exact hXZ (mul_right_cancel (b := Y) (by simpa only [mul_assoc] using h1.symm.trans h2))
    · exact hXY (mul_right_cancel (b := Z)
        (by simpa only [mul_assoc] using (hZYX.symm.trans h1.symm).trans h2)).symm
    · exact hXY (mul_left_cancel (a := Z) (by simpa only [mul_assoc] using h1.symm.trans h2)).symm
  · have hfbc : f (b * c) = Z * X * Y * X⁻¹ := by
      have h1 := congrArg (fun u ↦ X⁻¹ * u * X⁻¹) hj
      simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using h1
    have hfbc_YZ : f (b * c) = Y * Z := by
      refine (hf b c).resolve_right fun hZY ↦ hXY ?_
      have h1 := congrArg (fun u ↦ Z⁻¹ * u * X) (hfbc.symm.trans hZY)
      simpa only [hY, hZ, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using h1
    have hYZX : Y * Z * X = Z * X * Y := by
      have h1 := congrArg (· * X) (hfbc_YZ.symm.trans hfbc)
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using h1
    have hbcx1 := hf (b * c) x
    rw [hfbc_YZ, hX] at hbcx1
    have hbcx2 := hf b (c * x)
    rw [← mul_assoc b c x, hY, hcx] at hbcx2
    rcases hbcx1 with h1 | h1 <;> rcases hbcx2 with h2 | h2
    · exact hXZ (mul_left_cancel (a := Y) (by simpa only [mul_assoc] using h1.symm.trans h2)).symm
    · exact hXZ (mul_right_cancel (b := Y)
        (by simpa only [mul_assoc] using (hYZX.symm.trans h1.symm).trans h2)).symm
    · exact hXY (mul_right_cancel (b := Z) (by simpa only [mul_assoc] using h1.symm.trans h2))
    · have hYZ : Y * Z = Z * Y :=
        mul_left_cancel (a := X) (by simpa only [mul_assoc] using h1.symm.trans h2)
      rw [hYZ] at hYZX
      exact hXY (mul_left_cancel (a := Z) (by simpa only [mul_assoc] using hYZX)).symm

/-- **W. R. Scott's theorem (1957)**: every half-homomorphism `f : G → H` between groups is either
a group homomorphism or a group anti-homomorphism. -/
theorem IsHalfHom.hom_or_antiHom {f : G → H} (hf : IsHalfHom f) :
    (∀ x y : G, f (x * y) = f x * f y) ∨ IsAntiHom f := by
  let G₁ : Subgroup G :=
    { carrier := {x : G | ∀ y : G, f (x * y) = f x * f y}
      one_mem' := fun y ↦ by simp only [one_mul, hf.map_one]
      mul_mem' := fun {a b} ha hb y ↦ by rw [mul_assoc, ha (b * y), hb y, ← mul_assoc, ← ha b]
      inv_mem' := fun {a} ha y ↦ by
        have h1 := ha (a⁻¹ * y)
        rw [mul_inv_cancel_left] at h1
        have h2 := congrArg (f a⁻¹ * ·) h1.symm
        simpa only [hf.map_inv, inv_mul_cancel_left] using h2 }
  let G₂ : Subgroup G :=
    { carrier := {x : G | ∀ y : G, f (x * y) = f y * f x}
      one_mem' := fun y ↦ by simp only [one_mul, mul_one, hf.map_one]
      mul_mem' := fun {a b} ha hb y ↦ by rw [mul_assoc, ha (b * y), hb y, mul_assoc, ← ha b]
      inv_mem' := fun {a} ha y ↦ by
        have h1 := ha (a⁻¹ * y)
        rw [mul_inv_cancel_left] at h1
        have h2 := congrArg (· * f a⁻¹) h1.symm
        simpa only [hf.map_inv, mul_inv_cancel_right] using h2 }
  rw [isAntiHom_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨a, y₁, ha⟩, ⟨b, y₂, hb⟩⟩ := hnot
  have ha_not : a ∉ G₁ := fun h ↦ ha (h y₁)
  have hb_not : b ∉ G₂ := fun h ↦ hb (h y₂)
  have ha_mem : a ∈ G₂ := (pointwise_hom_or_antiHom hf a).resolve_left ha_not
  have hb_mem : b ∈ G₁ := (pointwise_hom_or_antiHom hf b).resolve_right hb_not
  rcases pointwise_hom_or_antiHom hf (a * b) with hab | hab
  · have : a ∈ G₁ := by simpa only [mul_inv_cancel_right] using G₁.mul_mem hab (G₁.inv_mem hb_mem)
    exact ha_not this
  · have : b ∈ G₂ := by simpa only [inv_mul_cancel_left] using G₂.mul_mem (G₂.inv_mem ha_mem) hab
    exact hb_not this

/-- Bundled form of Scott's theorem: every half-homomorphism `f : G → H` between groups upgrades to
either a `MonoidHom` `G →* H` or a `MonoidHom` `G →* Hᵐᵒᵖ`. -/
noncomputable def IsHalfHom.toMonoidHomSum {f : G → H} (hf : IsHalfHom f) :
    (G →* H) ⊕ (G →* Hᵐᵒᵖ) := by
  classical
  exact if h : ∀ x y : G, f (x * y) = f x * f y then
    Sum.inl { toFun := f, map_one' := hf.map_one, map_mul' := h }
  else
    Sum.inr
      { toFun := fun x ↦ MulOpposite.op (f x)
        map_one' := by simp only [hf.map_one, MulOpposite.op_one]
        map_mul' := fun x y ↦ by
          simp only [← MulOpposite.op_mul, (hf.hom_or_antiHom.resolve_left h) x y] }

/-- Evaluation of `IsHalfHom.toMonoidHomSum` in the left (`G →* H`) branch. -/
theorem IsHalfHom.coe_inl_of_toMonoidHomSum {f : G → H} (hf : IsHalfHom f) {φ : G →* H}
    (h : hf.toMonoidHomSum = Sum.inl φ) (x : G) : φ x = f x := by
  unfold IsHalfHom.toMonoidHomSum at h; split_ifs at h with hmul; cases h; rfl

/-- Evaluation of `IsHalfHom.toMonoidHomSum` in the right (`G →* Hᵐᵒᵖ`) branch. -/
theorem IsHalfHom.unop_inr_of_toMonoidHomSum {f : G → H} (hf : IsHalfHom f) {ψ : G →* Hᵐᵒᵖ}
    (h : hf.toMonoidHomSum = Sum.inr ψ) (x : G) : (ψ x).unop = f x := by
  unfold IsHalfHom.toMonoidHomSum at h; split_ifs at h with hmul; cases h; rfl

namespace HalfMulEquiv
/-- Inverse half-isomorphism of a `HalfMulEquiv G H` between groups. -/
def symm (e : HalfMulEquiv G H) : HalfMulEquiv H G where
  toEquiv := e.toEquiv.symm
  map_mul_or := by exact symm_map_mul_or_of_sep e fun h ↦ e.isHalfHom.map_mul_ne_of_ne h

theorem symm_def (e : HalfMulEquiv G H) :
    e.symm = ⟨e.toEquiv.symm, e.symm.map_mul_or⟩ := rfl

@[simp, grind =] theorem symm_apply (e : HalfMulEquiv G H) (y : H) :
    e.symm y = e.toEquiv.symm y := rfl

theorem symm_apply_apply (e : HalfMulEquiv G H) (x : G) : e.symm (e x) = x :=
  e.left_inv x

theorem apply_symm_apply (e : HalfMulEquiv G H) (y : H) : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem symm_symm (e : HalfMulEquiv G H) : e.symm.symm = e := rfl

@[simp] theorem symm_refl : (refl G).symm = refl G := rfl

/-- Bundled Scott corollary for bijective half-isomorphisms between groups: every
`HalfMulEquiv G H` upgrades to either `G ≃* H` or `G ≃* Hᵐᵒᵖ`. -/
noncomputable def toMulEquivSum (e : HalfMulEquiv G H) : (G ≃* H) ⊕ (G ≃* Hᵐᵒᵖ) := by
  classical
  exact if h : ∀ x y : G, e (x * y) = e x * e y then
    Sum.inl { toEquiv := e.toEquiv, map_mul' := h }
  else
    Sum.inr
      { toEquiv := e.toEquiv.trans MulOpposite.opEquiv
        map_mul' := fun x y ↦ by
          change MulOpposite.op (e (x * y)) = MulOpposite.op (e x) * MulOpposite.op (e y)
          rw [← MulOpposite.op_mul, (e.isHalfHom.hom_or_antiHom.resolve_left h) x y] }

/-- Evaluation of `HalfMulEquiv.toMulEquivSum` in the left (`G ≃* H`) branch. -/
theorem coe_inl_of_toMulEquivSum (e : HalfMulEquiv G H) {φ : G ≃* H}
    (h : e.toMulEquivSum = Sum.inl φ) (x : G) : φ x = e x := by
  unfold toMulEquivSum at h; split_ifs at h with hmul; cases h; rfl

/-- Evaluation of `HalfMulEquiv.toMulEquivSum` in the right (`G ≃* Hᵐᵒᵖ`) branch. -/
theorem unop_inr_of_toMulEquivSum (e : HalfMulEquiv G H) {ψ : G ≃* Hᵐᵒᵖ}
    (h : e.toMulEquivSum = Sum.inr ψ) (x : G) : (ψ x).unop = e x := by
  unfold toMulEquivSum at h; split_ifs at h with hmul; cases h; rfl

/-- Every half-isomorphism `e : HalfMulEquiv G H` between groups yields an actual group isomorphism
`G ≃* H` (via `e` when `e` is a homomorphism, or `x ↦ (e x)⁻¹` when `e` is an
anti-homomorphism). -/
noncomputable def toGroupMulEquiv (e : HalfMulEquiv G H) : G ≃* H :=
  match e.toMulEquivSum with
  | Sum.inl φ => φ
  | Sum.inr ψ =>
    ψ.trans
      { toFun := fun y ↦ y.unop⁻¹
        invFun := fun z ↦ MulOpposite.op z⁻¹
        left_inv := fun y ↦ by simp only [inv_inv, MulOpposite.op_unop]
        right_inv := fun z ↦ by simp only [MulOpposite.unop_op, inv_inv]
        map_mul' := fun y₁ y₂ ↦ by simp only [MulOpposite.unop_mul, mul_inv_rev] }
end HalfMulEquiv
end ScottTheorem

section GroupInvWitness
variable {G : Type*} [Group G]
/-- Group inversion `x ↦ x⁻¹` is an anti-homomorphism on any group `G`. -/
theorem isAntiHom_inv : IsAntiHom (Inv.inv : G → G) := fun x y ↦ mul_inv_rev x y

/-- Group inversion `x ↦ x⁻¹` is a half-homomorphism on any group `G`. -/
theorem isHalfHom_inv : IsHalfHom (Inv.inv : G → G) := isAntiHom_inv.isHalfHom

variable (G) in
/-- Group inversion packaged as a bundled half-automorphism `HalfMulEquiv G G`. -/
def HalfMulEquiv.inv : HalfMulEquiv G G where
  toEquiv := Equiv.inv G
  map_mul_or x y := Or.inr (mul_inv_rev x y)

@[simp, grind =] theorem HalfMulEquiv.inv_apply (x : G) : HalfMulEquiv.inv G x = x⁻¹ := rfl
end GroupInvWitness

private lemma not_map_mul_inv_perm_fin3 :
    ¬ ∀ σ τ : Equiv.Perm (Fin 3), (σ * τ)⁻¹ = σ⁻¹ * τ⁻¹ := by
  intro h
  have heval := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) (h (Equiv.swap 0 1) (Equiv.swap 1 2))
  revert heval; decide

/-- Separating witness on `Equiv.Perm (Fin 3)`: group inversion is a half-isomorphism (via
`IsAntiHom`), yet it is not a group homomorphism. -/
theorem exists_isHalfIso_not_monoidHom_perm_fin3 :
    IsHalfIso (Inv.inv : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) ∧
      ¬ ∃ φ : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3),
          (φ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) = Inv.inv := by
  refine ⟨⟨(Equiv.inv (Equiv.Perm (Fin 3))).bijective, isHalfHom_inv⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  refine not_map_mul_inv_perm_fin3 fun σ τ ↦ ?_
  have hm := map_mul φ σ τ; rwa [hφ] at hm

/-! ### Moufang Loop Structure, Four Moufang Identities, Nuclei, and Exponent-Two Theorem -/

namespace Loop
section MoufangStructure
variable {L : Type*} [Loop L]

/-- Every right Bol loop has the right inverse property. -/
theorem IsRightBol.hasRightInverseProperty (h : IsRightBol L) : HasRightInverseProperty L :=
  hasRightInverseProperty_iff.mpr fun x y ↦ by
    have h1 := isRightBol_iff.mp h x (rightInv x) y
    rw [mul_rightInv, one_mul] at h1; exact Quasigroup.mul_right_cancel h1

/-- Every right Bol loop has two-sided inverses. -/
theorem IsRightBol.hasTwoSidedInverses (h : IsRightBol L) : HasTwoSidedInverses L :=
  h.hasRightInverseProperty.hasTwoSidedInverses

/-- In any right Bol loop, the right and middle nuclei coincide: `N_ρ(L) = N_μ(L)`. -/
theorem IsRightBol.rightNucleus_eq_midNucleus (h : IsRightBol L) :
    rightNucleus L = midNucleus L := by
  ext a; simp only [mem_rightNucleus_iff, mem_midNucleus_iff]; constructor
  · intro ha x y
    apply Quasigroup.mul_right_cancel (x := a)
    calc ((x * a) * y) * a = x * ((a * y) * a) := isRightBol_iff.mp h a y x
      _ = (x * (a * y)) * a := (ha x (a * y)).symm
  · intro ha x w
    let y := Quasigroup.ldiv a w
    have hy : a * y = w := Quasigroup.mul_ldiv_cancel a w
    calc (x * w) * a = (x * (a * y)) * a := by rw [hy]
      _ = ((x * a) * y) * a := by rw [← ha x y]
      _ = x * ((a * y) * a) := isRightBol_iff.mp h a y x
      _ = x * (w * a) := by rw [hy]

/-- A loop `L` is a Moufang loop if and only if it is both a left Bol loop and a right Bol loop. -/
theorem isMoufang_iff_leftBol_and_rightBol :
    IsMoufang L ↔ IsLeftBol L ∧ IsRightBol L := by
  refine ⟨fun h ↦ ⟨h.isLeftBol, h.isRightBol⟩, fun ⟨hL, hR⟩ ↦ isMoufang_iff.mpr ?_⟩
  have hflex : ∀ x y : L, (x * y) * x = x * (y * x) := fun x y ↦ by
    have h1 := isRightBol_iff.mp hR x y (leftInv x)
    rw [leftInv_mul, one_mul] at h1
    have h2 := hasLeftInverseProperty_iff.mp hL.hasLeftInverseProperty x (y * x)
    exact Quasigroup.mul_left_cancel (h1.symm.trans h2.symm)
  intro x y z
  rw [isLeftBol_iff.mp hL x y z, hflex x y]

/-- First (left outer) Moufang identity: `x * (y * (x * z)) = ((x * y) * x) * z`. -/
theorem IsMoufang.moufang_left_outer (h : IsMoufang L) (x y z : L) :
    x * (y * (x * z)) = ((x * y) * x) * z := isMoufang_iff.mp h x y z

/-- Second (right outer) Moufang identity: `((z * x) * y) * x = z * (x * (y * x))`. -/
theorem IsMoufang.moufang_right_outer (h : IsMoufang L) (x y z : L) :
    ((z * x) * y) * x = z * (x * (y * x)) :=
  (isRightBol_iff.mp h.isRightBol x y z).trans (congrArg (z * ·) (h.flexible x y))

/-- Third (right-associated middle) Moufang identity: `(x * y) * (z * x) = x * ((y * z) * x)`. -/
theorem IsMoufang.moufang_middle_right (h : IsMoufang L) (x y z : L) :
    (x * y) * (z * x) = x * ((y * z) * x) := by
  have hip := h.hasInverseProperty
  have hlip := hasLeftInverseProperty_iff.mp (hasInverseProperty_iff.mp hip).1
  have hrip := hasRightInverseProperty_iff.mp (hasInverseProperty_iff.mp hip).2
  have hbx : (y * leftInv x) * x = y := by
    have h1 := hrip (leftInv x) y; rwa [rightInv_leftInv] at h1
  have h1 := isLeftBol_iff.mp h.isLeftBol x (y * leftInv x) (z * x)
  rw [hbx] at h1
  have h2 := isRightBol_iff.mp h.isRightBol (leftInv x) (x * (z * x)) y
  have hzx : (z * x) * leftInv x = z := by rw [hip.leftInv_eq_rightInv x]; exact hrip x z
  rw [hlip x (z * x), hzx] at h2
  have h3 := hrip (leftInv x) ((y * leftInv x) * (x * (z * x)))
  rw [rightInv_leftInv, h2] at h3
  exact h1.symm.trans (congrArg (x * ·) h3.symm)

/-- Fourth (left-associated middle) Moufang identity: `(x * y) * (z * x) = (x * (y * z)) * x`. -/
theorem IsMoufang.moufang_middle_left (h : IsMoufang L) (x y z : L) :
    (x * y) * (z * x) = (x * (y * z)) * x :=
  (h.moufang_middle_right x y z).trans (h.flexible x (y * z)).symm

/-- Every Moufang loop is left alternative: `(x * x) * y = x * (x * y)`. -/
theorem IsMoufang.isLeftAlternative (h : IsMoufang L) : IsLeftAlternative L where
  left_alt x y := by simpa only [one_mul, mul_one] using (h.moufang_left_outer x 1 y).symm

/-- Every Moufang loop is right alternative: `(x * y) * y = x * (y * y)`. -/
theorem IsMoufang.isRightAlternative (h : IsMoufang L) : IsRightAlternative L where
  right_alt x y := by simpa only [one_mul, mul_one] using h.moufang_right_outer y 1 x

/-- Every Moufang loop is flexible (`IsFlexible L`). -/
theorem IsMoufang.toIsFlexible (h : IsMoufang L) : IsFlexible L := ⟨h.flexible⟩

/-- Every Moufang loop is alternative (`IsAlternative L`). -/
theorem IsMoufang.toIsAlternative (h : IsMoufang L) : IsAlternative L :=
  { h.isLeftAlternative, h.isRightAlternative with }

/-- In any Moufang loop, the middle nucleus coincides with the full nucleus:
`midNucleus L = nucleus L`. -/
theorem IsMoufang.midNucleus_eq_nucleus (h : IsMoufang L) : midNucleus L = nucleus L := by
  rw [← h.isLeftBol.midNucleus_inter_rightNucleus_eq_nucleus,
    h.isRightBol.rightNucleus_eq_midNucleus, Set.inter_self]

/-- In any Moufang loop, the left nucleus coincides with the full nucleus:
`leftNucleus L = nucleus L`. -/
theorem IsMoufang.leftNucleus_eq_nucleus (h : IsMoufang L) : leftNucleus L = nucleus L :=
  h.isLeftBol.leftNucleus_eq_midNucleus.trans h.midNucleus_eq_nucleus

/-- In any Moufang loop, the right nucleus coincides with the full nucleus:
`rightNucleus L = nucleus L`. -/
theorem IsMoufang.rightNucleus_eq_nucleus (h : IsMoufang L) : rightNucleus L = nucleus L :=
  h.isRightBol.rightNucleus_eq_midNucleus.trans h.midNucleus_eq_nucleus

end MoufangStructure

/-! ### Half-Homomorphisms and Half-Isomorphisms on Moufang Loops -/

section MoufangHalfHom

variable {L M : Type*} [Loop L] [Loop M]

private lemma moufang_comm_of_mul_leftInv_comm (hM : IsMoufang M) {X Y : M}
    (hc : X * leftInv Y = leftInv Y * X) : X * Y = Y * X := by
  have hip := hM.hasInverseProperty
  have hlip := hasLeftInverseProperty_iff.mp (hasInverseProperty_iff.mp hip).1
  have hrip := hasRightInverseProperty_iff.mp (hasInverseProperty_iff.mp hip).2
  have h1 : Y * (X * leftInv Y) = X := by
    rw [hc]
    have h0 := hlip (leftInv Y) X
    rwa [hip.leftInv_leftInv] at h0
  have h2 : (Y * (X * leftInv Y)) * Y = X * Y := congrArg (· * Y) h1
  rw [hM.flexible Y (X * leftInv Y)] at h2
  have hXY : (X * leftInv Y) * Y = X := by
    have h0 := hrip (leftInv Y) X
    rwa [rightInv_leftInv] at h0
  rw [hXY] at h2
  exact h2.symm

private lemma moufang_map_mul_ne_aux (hL : IsMoufang L) (hM : IsMoufang M) {f : L → M}
    (hf : IsHalfHom f) {a b : L} (hXY : f a * f b ≠ f b * f a)
    (hab : f (a * b) = f a * f b) (hba : f (b * a) = f a * f b) : False := by
  let X := f a
  let Y := f b
  have hX : f a = X := rfl
  have hY : f b = Y := rfl
  have hL2s := hL.hasInverseProperty.hasTwoSidedInverses
  have hM2s := hM.hasInverseProperty.hasTwoSidedInverses
  have hipL := hL.hasInverseProperty
  have hipM := hM.hasInverseProperty
  have hlipM := hasLeftInverseProperty_iff.mp (hasInverseProperty_iff.mp hipM).1
  have hripM := hasRightInverseProperty_iff.mp (hasInverseProperty_iff.mp hipM).2
  have ha2 : (a * b) * (leftInv b * a) = a * a := by
    rw [hL.moufang_middle_left, hL2s.mul_leftInv, mul_one]
  have hb2 : (b * a) * (leftInv a * b) = b * b := by
    rw [hL.moufang_middle_left, hL2s.mul_leftInv, mul_one]
  have hW_cases : f (leftInv b * a) = leftInv Y * X ∨ f (leftInv b * a) = X * leftInv Y := by
    simpa only [hf.map_leftInv hM2s, hX, hY] using hf (leftInv b) a
  have hW : f (leftInv b * a) = leftInv Y * X := by
    refine hW_cases.resolve_right fun hW' ↦ hXY ?_
    have hsq := hf (a * b) (leftInv b * a)
    rw [ha2, hf.map_sq, hab, hX, hY, hW'] at hsq
    rcases hsq with h1 | h1
    · let w := (X * leftInv Y) * leftInv X
      have hwX : w * X = X * leftInv Y := by
        have h0 := hripM (leftInv X) (X * leftInv Y)
        rwa [rightInv_leftInv] at h0
      rw [← hwX, hM.moufang_middle_right X Y w] at h1
      have hYwX : (Y * w) * X = 1 * X := by rw [one_mul]; exact Quasigroup.mul_left_cancel h1.symm
      have hYw : Y * w = Y * leftInv Y :=
        (Quasigroup.mul_right_cancel hYwX).trans (hM2s.mul_leftInv Y).symm
      have hw : w = leftInv Y := Quasigroup.mul_left_cancel hYw
      have hc : X * leftInv Y = leftInv Y * X := by rw [← hwX, hw]
      exact moufang_comm_of_mul_leftInv_comm hM hc
    · set Z := X * Y
      have hYeq : leftInv X * Z = Y := hlipM X Y
      have hYinv : leftInv Y = leftInv Z * X := by
        rw [← hYeq, hipM.leftInv_mul_rev, hipM.leftInv_leftInv]
      rw [hYinv] at h1
      have hbol := isLeftBol_iff.mp hM.isLeftBol X (leftInv Z) Z
      have hZX : leftInv Z * (X * Z) = X := Quasigroup.mul_left_cancel (hbol.trans h1.symm)
      have hXZ : X * Z = Z * X := by
        have h0 := congrArg (Z * ·) hZX
        have hlipZ := hlipM (leftInv Z) (X * Z)
        rw [hipM.leftInv_leftInv] at hlipZ
        rwa [hlipZ] at h0
      rw [hM.flexible X Y] at hXZ
      exact Quasigroup.mul_left_cancel hXZ
  have hV_cases : f (leftInv a * b) = leftInv X * Y ∨ f (leftInv a * b) = Y * leftInv X := by
    simpa only [hf.map_leftInv hM2s, hX, hY] using hf (leftInv a) b
  have hV : f (leftInv a * b) = Y * leftInv X := by
    refine hV_cases.resolve_left fun hV' ↦ hXY ?_
    have hsq := hf (b * a) (leftInv a * b)
    rw [hb2, hf.map_sq, hba, hX, hY, hV'] at hsq
    rcases hsq with h1 | h1
    · set Z := X * Y
      have hXeq : Z * leftInv Y = X := by
        have h0 := hripM Y X; rwa [← hM2s Y] at h0
      have hXinv : leftInv X = Y * leftInv Z := by
        rw [← hXeq, hipM.leftInv_mul_rev, hipM.leftInv_leftInv]
      rw [hXinv] at h1
      have hbol := isRightBol_iff.mp hM.isRightBol Y (leftInv Z) Z
      have hZY : (Z * Y) * leftInv Z = Y := Quasigroup.mul_right_cancel (hbol.trans h1.symm)
      have hYZ : Z * Y = Y * Z := by
        have h0 := congrArg (· * Z) hZY
        have hripZ := hripM (leftInv Z) (Z * Y)
        rw [rightInv_leftInv] at hripZ
        rwa [hripZ] at h0
      rw [← hM.flexible Y X] at hYZ
      exact Quasigroup.mul_right_cancel hYZ
    · let w := leftInv Y * (leftInv X * Y)
      have hYw : Y * w = leftInv X * Y := by
        have h0 := hlipM (leftInv Y) (leftInv X * Y)
        rwa [hipM.leftInv_leftInv] at h0
      rw [← hYw, hM.moufang_middle_left Y w X] at h1
      have hYwX : Y * (w * X) = Y * 1 := by rw [mul_one]; exact Quasigroup.mul_right_cancel h1.symm
      have hwX : w * X = leftInv X * X :=
        (Quasigroup.mul_left_cancel hYwX).trans (leftInv_mul X).symm
      have hw : w = leftInv X := Quasigroup.mul_right_cancel hwX
      rw [hw] at hYw
      exact (moufang_comm_of_mul_leftInv_comm hM hYw).symm
  have hinv : leftInv (leftInv b * a) = leftInv a * b := by
    rw [hipL.leftInv_mul_rev, hipL.leftInv_leftInv]
  have hVW : f (leftInv a * b) = leftInv (f (leftInv b * a)) := by
    rw [← hinv, hf.map_leftInv hM2s]
  rw [hV, hW, hipM.leftInv_mul_rev, hipM.leftInv_leftInv] at hVW
  exact hXY (moufang_comm_of_mul_leftInv_comm hM hVW).symm

/-- For any half-homomorphism `f : L → M` between Moufang loops, if `f a * f b ≠ f b * f a` then
`f (a * b) ≠ f (b * a)`. -/
theorem IsMoufang.map_mul_ne_of_ne (hL : IsMoufang L) (hM : IsMoufang M) {f : L → M}
    (hf : IsHalfHom f) {a b : L} (h : f a * f b ≠ f b * f a) : f (a * b) ≠ f (b * a) :=
  fun heq ↦ by
    rcases hf a b with hab | hab
    · exact moufang_map_mul_ne_aux hL hM hf h hab (heq.symm.trans hab)
    · exact moufang_map_mul_ne_aux hL hM hf h.symm (heq.symm.trans hab) hab

/-- Every half-homomorphism between Moufang loops preserves commuting pairs: `a * b = b * a`
implies `f a * f b = f b * f a`. -/
theorem IsMoufang.map_comm_of_comm (hL : IsMoufang L) (hM : IsMoufang M) {f : L → M}
    (hf : IsHalfHom f) {a b : L} (h : a * b = b * a) : f a * f b = f b * f a := by
  by_contra hne
  exact hL.map_mul_ne_of_ne hM hf hne (congrArg f h)

end MoufangHalfHom

/-! ### Chein's Exponent-Two Theorem for Moufang Loops -/

section ExponentTwo

variable {L : Type*} [Loop L]

/-- Chein's exponent-two commutativity theorem: every Moufang loop satisfying `x * x = 1` for all
`x` is commutative. -/
theorem IsMoufang.mul_comm_of_sq_eq_one (hM : IsMoufang L) (h2 : ∀ x : L, x * x = 1) (x y : L) :
    x * y = y * x := by
  have hinv : ∀ u : L, leftInv u = u := fun u ↦ leftInv_eq_iff.mpr (h2 u)
  have hrev := hM.hasInverseProperty.leftInv_mul_rev x y
  rwa [hinv, hinv, hinv] at hrev

/-- Every Moufang loop of exponent two satisfies `Loop.IsCommutative L`. -/
theorem IsMoufang.isCommutative_of_sq_eq_one (hM : IsMoufang L) (h2 : ∀ x : L, x * x = 1) :
    IsCommutative L :=
  isCommutative_iff.mpr (hM.mul_comm_of_sq_eq_one h2)

/-- Chein's exponent-two associativity theorem: every Moufang loop satisfying `x * x = 1` for all
`x` is associative. -/
theorem IsMoufang.mul_assoc_of_sq_eq_one (hM : IsMoufang L) (h2 : ∀ x : L, x * x = 1)
    (a b c : L) : (a * b) * c = a * (b * c) := by
  have hcomm := hM.mul_comm_of_sq_eq_one h2
  have hcancel : ∀ u w : L, u * (u * w) = w := fun u w ↦ by
    rw [← hM.isLeftAlternative.left_alt u w, h2 u, one_mul]
  have hswap : ∀ u v w : L, u * (v * w) = v * (u * w) := fun u v w ↦ by
    have hbol := isLeftBol_iff.mp hM.isLeftBol u v (u * w)
    rw [hcancel u w, hcomm v u, hcancel u v] at hbol
    exact hbol
  calc (a * b) * c = c * (a * b) := hcomm (a * b) c
    _ = a * (c * b) := hswap c a b
    _ = a * (b * c) := congrArg (a * ·) (hcomm c b)

/-- Chein's exponent-two theorem packaged as a `CommGroup L` structure sharing
`Loop.toMulOneClass`. -/
@[instance_reducible]
def IsMoufang.commGroupOfSqEqOne (hM : IsMoufang L) (h2 : ∀ x : L, x * x = 1) : CommGroup L where
  __ := groupOfMulAssoc (hM.mul_assoc_of_sq_eq_one h2)
  mul_comm := hM.mul_comm_of_sq_eq_one h2

end ExponentTwo

end Loop

namespace HalfMulEquiv
section MoufangSymm
variable {L M : Type*} [Loop L] [Loop M]

/-- The inverse of any half-isomorphism `e : HalfMulEquiv L M` between Moufang loops is again a
half-isomorphism `HalfMulEquiv M L`. -/
def symmOfIsMoufang (e : HalfMulEquiv L M) (hL : Loop.IsMoufang L) (hM : Loop.IsMoufang M) :
    HalfMulEquiv M L where
  toEquiv := e.toEquiv.symm
  map_mul_or := by exact symm_map_mul_or_of_sep e fun h ↦ hL.map_mul_ne_of_ne hM e.isHalfHom h

@[simp, grind =] theorem symmOfIsMoufang_apply (e : HalfMulEquiv L M) (hL : Loop.IsMoufang L)
    (hM : Loop.IsMoufang M) (y : M) : e.symmOfIsMoufang hL hM y = e.toEquiv.symm y := rfl

/-- A half-isomorphism between Moufang loops preserves commuting pairs bidirectionally. -/
theorem comm_iff_of_isMoufang (e : HalfMulEquiv L M) (hL : Loop.IsMoufang L)
    (hM : Loop.IsMoufang M) (x y : L) :
    e x * e y = e y * e x ↔ x * y = y * x :=
  ⟨e.isHalfHom.comm_of_injective e.injective, hL.map_comm_of_comm hM e.isHalfHom⟩

/-- Two half-isomorphic Moufang loops are either both commutative or both noncommutative. -/
theorem isCommutative_iff_of_isMoufang (e : HalfMulEquiv L M) (hL : Loop.IsMoufang L)
    (hM : Loop.IsMoufang M) :
    Loop.IsCommutative L ↔ Loop.IsCommutative M := by
  simp only [Loop.isCommutative_iff]
  refine ⟨fun h u v ↦ ?_, fun h x y ↦ (e.comm_iff_of_isMoufang hL hM x y).mp (h (e x) (e y))⟩
  obtain ⟨x, rfl⟩ := e.surjective u
  obtain ⟨y, rfl⟩ := e.surjective v
  exact (e.comm_iff_of_isMoufang hL hM x y).mpr (h x y)

end MoufangSymm
end HalfMulEquiv
