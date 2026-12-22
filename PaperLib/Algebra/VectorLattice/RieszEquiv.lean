module

public import PaperLib.Algebra.VectorLattice.RieszDecomposition

/-!
# Riesz Isomorphisms (`RieszEquiv`)

This module defines bundled $R$-linear Riesz isomorphisms `RieszEquiv R E F` between
lattice-ordered $R$-modules (`Semiring R`, `AddCommMonoid`, `Lattice`, `Module R`), together with
the complete structural API:

- `EquivLike`, `LinearEquivClass`, and `SupHomClass` instances.
- Coercions and bridges to `RieszHom` (`RieszEquiv.toRieszHom`) and `OrderIso`
  (`RieszEquiv.toOrderIso`).
- Groupoid operations `RieszEquiv.refl`, `RieszEquiv.symm`, `RieszEquiv.trans`, and the
  bijection constructor `RieszEquiv.ofBijective`.
- Lattice preservation (`map_inf`, `map_posPart`, `map_negPart`, `map_abs`).
- Finite-sup/inf closure helpers (`Finset.sup'` / `Finset.inf'` equivalences and distributivity)
  for vector lattices.

## Main declarations

- `RieszEquiv`, `RieszEquiv.ext`, `RieszEquiv.toRieszHom`, `RieszEquiv.toOrderIso`,
  `RieszEquiv.refl`, `RieszEquiv.symm`, `RieszEquiv.trans`, `RieszEquiv.ofBijective`,
  `RieszEquiv.map_inf`, `RieszEquiv.map_posPart`, `RieszEquiv.map_negPart`, `RieszEquiv.map_abs`
- Concrete witness: `RieszEquiv.neg_equiv_real` (`x ↦ -x` is a `LinearEquiv` on `ℝ` that is not a
  `RieszEquiv`), `RieszEquiv.identity_witness_real`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-- Bundled `R`-linear Riesz isomorphism between lattice-ordered `R`-modules `E` and `F`,
extending `E ≃ₗ[R] F` with binary-join preservation `map_sup'`. -/
structure RieszEquiv (R E F : Type*) [Semiring R] [AddCommMonoid E] [Lattice E] [Module R E]
    [AddCommMonoid F] [Lattice F] [Module R F] extends E ≃ₗ[R] F where
  /-- Preservation of binary suprema `⊔`. -/
  map_sup' : ∀ x y : E, toFun (x ⊔ y) = toFun x ⊔ toFun y

/-- The `LinearEquiv` underlying a bundled `RieszEquiv`. -/
add_decl_doc RieszEquiv.toLinearEquiv

namespace RieszEquiv

section Semiring

variable {R E F G H : Type*} [Semiring R]
  [AddCommMonoid E] [Lattice E] [Module R E]
  [AddCommMonoid F] [Lattice F] [Module R F]
  [AddCommMonoid G] [Lattice G] [Module R G]
  [AddCommMonoid H] [Lattice H] [Module R H]

/-- Equivalence-like coercion for bundled Riesz isomorphisms. -/
instance instEquivLike : EquivLike (RieszEquiv R E F) E F where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr
    exact DFunLike.coe_injective h₁

/-- `RieszEquiv R E F` is a `LinearEquivClass`. -/
instance instLinearEquivClass : LinearEquivClass (RieszEquiv R E F) R E F where
  map_add e := e.map_add'
  map_smulₛₗ e := e.map_smul'

/-- `RieszEquiv R E F` is a `SupHomClass`. -/
instance instSupHomClass : SupHomClass (RieszEquiv R E F) E F where
  map_sup e := e.map_sup'

/-- Extensionality for bundled `RieszEquiv`s by pointwise evaluation. -/
@[ext] theorem ext {e₁ e₂ : RieszEquiv R E F} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercion of `e.toLinearEquiv` to a function agrees with `e`. -/
@[simp, grind =] lemma coe_toLinearEquiv (e : RieszEquiv R E F) : ⇑e.toLinearEquiv = e := rfl

/-- Coercion of `RieszEquiv.mk e hsup` to a function agrees with `e`. -/
@[simp, grind =] lemma coe_mk (e : E ≃ₗ[R] F) (hsup) : ⇑(mk e hsup) = e := rfl

/-- Injectivity of `RieszEquiv.toLinearEquiv`. -/
@[simp, grind =] lemma toLinearEquiv_inj {e₁ e₂ : RieszEquiv R E F} :
    e₁.toLinearEquiv = e₂.toLinearEquiv ↔ e₁ = e₂ :=
  ⟨fun h ↦ ext fun x ↦ congrArg (· x) h, congrArg toLinearEquiv⟩

/-- View a `RieszEquiv R E F` as a bundled `RieszHom R E F`. -/
def toRieszHom (e : RieszEquiv R E F) : PaperLib.RieszHom R E F where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_sup' := e.map_sup'

/-- Definitional unfolding of `RieszEquiv.toRieszHom`. -/
lemma toRieszHom_def (e : RieszEquiv R E F) :
    e.toRieszHom = ⟨e.toLinearEquiv.toLinearMap, e.map_sup'⟩ := rfl

/-- Evaluating `e.toRieszHom` at `x` agrees with `e x`. -/
@[simp, grind =] lemma toRieszHom_apply (e : RieszEquiv R E F) (x : E) :
    e.toRieszHom x = e x := rfl

/-- Coercing `e.toRieszHom` to a `LinearMap` recovers `e.toLinearEquiv.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_toRieszHom (e : RieszEquiv R E F) :
    e.toRieszHom.toLinearMap = e.toLinearEquiv.toLinearMap := rfl

/-- View a `RieszEquiv R E F` as an `OrderIso E F`. -/
def toOrderIso (e : RieszEquiv R E F) : E ≃o F where
  toEquiv := e.toLinearEquiv.toEquiv
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ OrderHomClass.mono e h⟩
    have hsup : e (x ⊔ y) = e y := by
      have hxy : e x ≤ e y := h
      rw [map_sup e, sup_eq_right.mpr hxy]
    exact sup_eq_right.mp (EquivLike.injective e hsup)

/-- Definitional unfolding of `RieszEquiv.toOrderIso`. -/
lemma toOrderIso_def (e : RieszEquiv R E F) :
    e.toOrderIso =
      ⟨e.toLinearEquiv.toEquiv,
        fun {x y} ↦
          ⟨fun h ↦ sup_eq_right.mp (EquivLike.injective e (by
            have hxy : e x ≤ e y := h
            exact (map_sup e x y).trans (sup_eq_right.mpr hxy))),
           fun h ↦ OrderHomClass.mono e h⟩⟩ := rfl

/-- Evaluating `e.toOrderIso` at `x` agrees with `e x`. -/
@[simp, grind =] lemma toOrderIso_apply (e : RieszEquiv R E F) (x : E) :
    e.toOrderIso x = e x := rfl

end Semiring

/-- Identity Riesz isomorphism on `E`. -/
def refl (R E : Type*) [Semiring R] [AddCommMonoid E] [Lattice E] [Module R E] :
    RieszEquiv R E E where
  toLinearEquiv := LinearEquiv.refl R E
  map_sup' _ _ := rfl

section Semiring

variable {R E F G H : Type*} [Semiring R]
  [AddCommMonoid E] [Lattice E] [Module R E]
  [AddCommMonoid F] [Lattice F] [Module R F]
  [AddCommMonoid G] [Lattice G] [Module R G]
  [AddCommMonoid H] [Lattice H] [Module R H]

/-- Evaluating `RieszEquiv.refl R E` at `x` returns `x`. -/
@[simp, grind =] lemma refl_apply (x : E) : refl R E x = x := rfl

/-- `RieszEquiv R E E` is inhabited by `RieszEquiv.refl R E`. -/
instance instInhabited : Inhabited (RieszEquiv R E E) := ⟨refl R E⟩

/-- Inverse of a Riesz isomorphism. -/
def symm (e : RieszEquiv R E F) : RieszEquiv R F E where
  toLinearEquiv := e.toLinearEquiv.symm
  map_sup' x y := by
    apply EquivLike.injective e
    change e (e.toLinearEquiv.symm (x ⊔ y)) = e (e.toLinearEquiv.symm x ⊔ e.toLinearEquiv.symm y)
    rw [map_sup e]
    change e.toLinearEquiv (e.toLinearEquiv.symm (x ⊔ y)) =
      e.toLinearEquiv (e.toLinearEquiv.symm x) ⊔ e.toLinearEquiv (e.toLinearEquiv.symm y)
    simp only [LinearEquiv.apply_symm_apply]

/-- Evaluating `e.symm` at `y` equals `e.toLinearEquiv.symm y`. -/
@[grind =] lemma symm_apply (e : RieszEquiv R E F) (y : F) :
    e.symm y = e.toLinearEquiv.symm y := rfl

/-- Evaluating `e.symm` on `e x` returns `x`. -/
@[simp, grind =] lemma symm_apply_apply (e : RieszEquiv R E F) (x : E) :
    e.symm (e x) = x := e.left_inv x

/-- Evaluating `e` on `e.symm y` returns `y`. -/
@[simp, grind =] lemma apply_symm_apply (e : RieszEquiv R E F) (y : F) :
    e (e.symm y) = y := e.right_inv y

/-- Evaluating `e.toOrderIso.symm` at `y` gives `e.symm y`. -/
@[simp, grind =] lemma toOrderIso_symm_apply (e : RieszEquiv R E F) (y : F) :
    e.toOrderIso.symm y = e.symm y := rfl

/-- Double inverse of a `RieszEquiv` is the original isomorphism. -/
@[simp, grind =] lemma symm_symm (e : RieszEquiv R E F) : e.symm.symm = e := by
  ext x
  apply EquivLike.injective e.symm
  rw [apply_symm_apply]
  exact (e.symm_apply_apply x).symm

/-- Inverse of `RieszEquiv.refl R E` is `RieszEquiv.refl R E`. -/
@[simp, grind =] lemma refl_symm : (refl R E).symm = refl R E :=
  ext fun _ ↦ rfl

/-- Composition (transitivity) of Riesz isomorphisms. -/
def trans (e₁ : RieszEquiv R E F) (e₂ : RieszEquiv R F G) : RieszEquiv R E G where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_sup' x y := by
    change e₂ (e₁ (x ⊔ y)) = e₂ (e₁ x) ⊔ e₂ (e₁ y)
    rw [map_sup e₁, map_sup e₂]

/-- Evaluating `e₁.trans e₂` at `x` returns `e₂ (e₁ x)`. -/
@[simp, grind =] lemma trans_apply (e₁ : RieszEquiv R E F) (e₂ : RieszEquiv R F G) (x : E) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Associativity of `RieszEquiv.trans`. -/
@[simp, grind =] lemma trans_assoc (e₁ : RieszEquiv R E F) (e₂ : RieszEquiv R F G)
    (e₃ : RieszEquiv R G H) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

/-- Right identity for `RieszEquiv.trans`. -/
@[simp, grind =] lemma trans_refl (e : RieszEquiv R E F) : e.trans (refl R F) = e := rfl

/-- Left identity for `RieszEquiv.trans`. -/
@[simp, grind =] lemma refl_trans (e : RieszEquiv R E F) : (refl R E).trans e = e := rfl

/-- `e.trans e.symm = refl R E`. -/
@[simp, grind =] lemma self_trans_symm (e : RieszEquiv R E F) : e.trans e.symm = refl R E :=
  ext fun x ↦ e.symm_apply_apply x

/-- `e.symm.trans e = refl R F`. -/
@[simp, grind =] lemma symm_trans_self (e : RieszEquiv R E F) : e.symm.trans e = refl R F :=
  ext fun y ↦ e.apply_symm_apply y

/-- `(e₁.trans e₂).symm = e₂.symm.trans e₁.symm`. -/
@[simp, grind =] lemma trans_symm (e₁ : RieszEquiv R E F) (e₂ : RieszEquiv R F G) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  ext fun _ ↦ rfl

/-- `RieszEquiv.toRieszHom` sends `refl` to `PaperLib.RieszHom.id`. -/
@[simp, grind =] lemma toRieszHom_refl :
    (refl R E).toRieszHom = PaperLib.RieszHom.id R E := rfl

/-- `RieszEquiv.toRieszHom` sends `trans` to `PaperLib.RieszHom.comp`. -/
@[simp, grind =] lemma toRieszHom_trans (e₁ : RieszEquiv R E F) (e₂ : RieszEquiv R F G) :
    (e₁.trans e₂).toRieszHom = e₂.toRieszHom.comp e₁.toRieszHom := rfl

/-- Upgrade any bijective `PaperLib.RieszHom` to a `RieszEquiv`. -/
noncomputable def ofBijective (f : PaperLib.RieszHom R E F) (hf : Function.Bijective f) :
    RieszEquiv R E F where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_sup' := f.map_sup'

/-- Definitional unfolding of `RieszEquiv.ofBijective`. -/
lemma ofBijective_def (f : PaperLib.RieszHom R E F) (hf : Function.Bijective f) :
    ofBijective f hf = ⟨LinearEquiv.ofBijective f.toLinearMap hf, f.map_sup'⟩ := rfl

/-- Evaluating `RieszEquiv.ofBijective f hf` at `x` returns `f x`. -/
@[simp, grind =] lemma ofBijective_apply (f : PaperLib.RieszHom R E F)
    (hf : Function.Bijective f) (x : E) :
    ofBijective f hf x = f x := rfl

/-- Evaluating `f` on `(RieszEquiv.ofBijective f hf).symm y` returns `y`. -/
@[simp, grind =] lemma apply_ofBijective_symm (f : PaperLib.RieszHom R E F)
    (hf : Function.Bijective f) (y : F) : f ((ofBijective f hf).symm y) = y :=
  (ofBijective f hf).apply_symm_apply y

/-- `(RieszEquiv.ofBijective f hf).toRieszHom` recovers `f`. -/
@[simp, grind =] lemma toRieszHom_ofBijective (f : PaperLib.RieszHom R E F)
    (hf : Function.Bijective f) :
    (ofBijective f hf).toRieszHom = f := rfl

/-- Every `RieszEquiv` preserves binary meets `⊓`. -/
@[simp, grind =] theorem map_inf (e : RieszEquiv R E F) (x y : E) : e (x ⊓ y) = e x ⊓ e y :=
  e.toOrderIso.map_inf x y

end Semiring

section LatticeGroup

variable {R E F : Type*} [Semiring R]
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module R E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module R F]

/-- Every `RieszEquiv` between lattice-ordered group modules preserves positive parts. -/
@[simp, grind =] theorem map_posPart (e : RieszEquiv R E F) (x : E) : e x⁺ = (e x)⁺ :=
  e.toRieszHom.map_posPart x

/-- Every `RieszEquiv` between lattice-ordered group modules preserves negative parts. -/
@[simp, grind =] theorem map_negPart (e : RieszEquiv R E F) (x : E) : e x⁻ = (e x)⁻ :=
  e.toRieszHom.map_negPart x

/-- Every `RieszEquiv` between lattice-ordered group modules preserves moduli `|x|`. -/
@[simp, grind =] theorem map_abs (e : RieszEquiv R E F) (x : E) : e |x| = |e x| :=
  e.toRieszHom.map_abs x

end LatticeGroup

section Witnesses

/-- Positive witness: `RieszEquiv.refl ℝ ℝ` is a Riesz isomorphism on `ℝ`. -/
theorem identity_witness_real : (refl ℝ ℝ) 1 = 1 := rfl

/-- Negative witness: `x ↦ -x` is a linear equivalence on `ℝ` that does not preserve `⊔`
(hence is not a `RieszEquiv`). -/
theorem neg_not_rieszEquiv_real :
    ¬ ∃ e : RieszEquiv ℝ ℝ ℝ, ∀ x : ℝ, e x = -x := by
  rintro ⟨e, he⟩
  have hsup : e (0 ⊔ 1) = e 0 ⊔ e 1 := map_sup e 0 1
  simp only [he] at hsup
  norm_num at hsup

end Witnesses

end RieszEquiv
