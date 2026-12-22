module

public import PaperLib.Order.Ortholattice.Hom
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Indexed Direct Products and Filter Reduced Products of Ortholattices

This module constructs indexed direct products and filter reduced products (including cofinite
reduced products and ultraproducts) of ortholattices and orthomodular lattices:

1. **Indexed direct products (`Pi.instOrtholattice`, `Pi.instComplOrthomodularLattice`)**:
   Coordinatewise ortholattice and orthomodular structures on `∀ i, M i` extending Mathlib's
   `Pi.instLattice`, `Pi.instBoundedOrder`, and `Pi.instCompl`, together with Sasaki evaluation
   (`Pi.sasakiProj_apply`, `Pi.sasakiHook_apply`, `Pi.sasakiWord_apply`), compatibility
   (`Pi.commutes_iff`), projections `Ortholattice.Pi.evalHom`, and pairing `Ortholattice.Pi.hom`.
2. **Filter reduced products (`Ortholattice.FilterProduct`)**: Wrapped quotient
   `Ortholattice.FilterProduct F M` over `Filter.Product F M` carrying constructive `Ortholattice`
   structure without orphan instances on `Filter.Product`, quotient homomorphism `mk`,
   induction/descent principles, eventual characterizations, orthomodularity transfer
   (`orthomodular_of_eventually`, `instComplOrthomodularLattice`), nontriviality criteria,
   refinement morphisms (`mapFilter`), and principal collapse (`pureIso`).
3. **Cofinite, ultrafilter, and separation witnesses**: Specializations to `Filter.cofinite`,
   `natCofiniteIsoAtTop`, nonprincipal ultrafilters (`ultrafilterMap`,
   `ultrafilter_bool_eq_bot_or_top`), and separation witnesses for principal collapse, eventual
   orthomodularity on Hilbert subspaces vs. `BenzeneO6`, and cofinite vs. Boolean ultraproducts.

## Main declarations

- `Pi.instOrtholattice`, `Pi.instComplOrthomodularLattice`, `Pi.sasakiProj_apply`,
  `Pi.sasakiHook_apply`, `Pi.sasakiWord_apply`, `Pi.commutes_iff`, `Ortholattice.Pi.evalHom`,
  `Ortholattice.Pi.hom`: indexed direct products, Sasaki evaluation, and universal pairing.
- `Ortholattice.FilterProduct`, `Ortholattice.FilterProduct.equivFilterProduct`,
  `Ortholattice.FilterProduct.instOrtholattice`, `Ortholattice.FilterProduct.mk`,
  `Ortholattice.FilterProduct.ind`, `Ortholattice.FilterProduct.mk_le_mk_iff`: wrapped filter
  reduced product ortholattices and quotient API.
- `Ortholattice.FilterProduct.orthomodular_of_eventually`,
  `Ortholattice.FilterProduct.complOrthomodularLatticeOfEventually`,
  `Ortholattice.FilterProduct.instComplOrthomodularLattice`,
  `Ortholattice.FilterProduct.bot_eq_top_iff`, `Ortholattice.FilterProduct.nontrivial_iff`,
  `Ortholattice.FilterProduct.nontrivial_of_neBot`, `Ortholattice.FilterProduct.mapFilter`,
  `Ortholattice.FilterProduct.pureIso`: orthomodularity transfer, nontriviality, refinement, and
  principal collapse.
- `Ortholattice.FilterProduct.natCofiniteIsoAtTop`, `Ortholattice.FilterProduct.ultrafilterMap`,
  `Ortholattice.FilterProduct.ultrafilter_bool_eq_bot_or_top`,
  `Ortholattice.FilterProduct.exists_cofinite_nontrivial_pure_subsingleton`,
  `Ortholattice.FilterProduct.exists_cofinite_orthomodular_not_distrib_pure_not_orthomodular`,
  `Ortholattice.FilterProduct.exists_cofinite_not_bot_not_top_ultrafilterMap_bool`:
  cofinite/ultrafilter specializations and separation witnesses.

## References

* Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $σ$-Complete
  Embedding*, arXiv:2610.14859 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Indexed direct products of ortholattices and orthomodular lattices -/

namespace Pi

section Ortholattice

variable {ι : Type*} {M : ι → Type*}

/-- Coordinatewise ortholattice structure on `∀ i, M i`, extending Mathlib's `Pi.instLattice`,
`Pi.instBoundedOrder`, and `Pi.instCompl`. -/
instance instOrtholattice [∀ i, Ortholattice (M i)] : Ortholattice (∀ i, M i) where
  compl_compl x := funext fun i ↦ Ortholattice.compl_compl (x i)
  compl_anti h i := Ortholattice.compl_anti (h i)
  inf_compl_eq_bot x := funext fun i ↦ Ortholattice.inf_compl_eq_bot (x i)
  sup_compl_eq_top x := funext fun i ↦ Ortholattice.sup_compl_eq_top (x i)

/-- Coordinatewise orthomodular lattice structure on `∀ i, M i`. -/
instance instComplOrthomodularLattice [∀ i, ComplOrthomodularLattice (M i)] :
    ComplOrthomodularLattice (∀ i, M i) where
  orthomodular h := funext fun i ↦ ComplOrthomodularLattice.orthomodular (h i)

variable [∀ i, Ortholattice (M i)]

/-- Coordinatewise evaluation of `Ortholattice.sasakiProj` on an indexed product. -/
@[simp, grind =]
theorem sasakiProj_apply (a x : ∀ i, M i) (i : ι) :
    Ortholattice.sasakiProj a x i = Ortholattice.sasakiProj (a i) (x i) :=
  rfl

/-- Coordinatewise evaluation of `Ortholattice.sasakiHook` on an indexed product. -/
@[simp, grind =]
theorem sasakiHook_apply (a b : ∀ i, M i) (i : ι) :
    Ortholattice.sasakiHook a b i = Ortholattice.sasakiHook (a i) (b i) :=
  rfl

/-- Coordinatewise evaluation of `Ortholattice.sasakiWord` on an indexed product. -/
@[simp, grind =]
theorem sasakiWord_apply (w : List (∀ i, M i)) (x : ∀ i, M i) (i : ι) :
    Ortholattice.sasakiWord w x i = Ortholattice.sasakiWord (w.map (· i)) (x i) := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

/-- Compatibility `Ortholattice.Commutes` in an indexed product holds coordinatewise. -/
theorem commutes_iff {x y : ∀ i, M i} :
    Ortholattice.Commutes x y ↔ ∀ i, Ortholattice.Commutes (x i) (y i) := by
  rw [Ortholattice.commutes_iff, funext_iff]
  simp only [Ortholattice.commutes_iff, Pi.sup_apply, Pi.inf_apply, Pi.compl_apply]

end Ortholattice

end Pi

namespace Ortholattice

namespace Pi

section Universal

variable {ι L : Type*} (M : ι → Type*) [∀ i, Ortholattice (M i)]

/-- Coordinate projection `x ↦ x i` as an ortholattice homomorphism `(∀ j, M j) → M i`. -/
def evalHom (i : ι) : Hom (∀ j, M j) (M i) where
  toFun x := x i
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl

/-- Definitional equality unfolding `Ortholattice.Pi.evalHom`. -/
theorem evalHom_def (i : ι) : (evalHom M i : (∀ j, M j) → M i) = fun x ↦ x i :=
  rfl

/-- Pointwise evaluation of `Ortholattice.Pi.evalHom`. -/
@[simp, grind =]
theorem evalHom_apply (i : ι) (x : ∀ j, M j) : evalHom M i x = x i :=
  rfl

/-- Every coordinate projection `Ortholattice.Pi.evalHom M i` is surjective. -/
theorem evalHom_surjective (i : ι) : Function.Surjective (evalHom M i) := by
  classical
  intro y
  exact ⟨fun j ↦ if h : j = i then h ▸ y else ⊥, by simp⟩

variable {M}

/-- Universal pairing `(∀ i, Hom L (M i)) → Hom L (∀ i, M i)` into an indexed product. -/
def hom [Ortholattice L] (f : ∀ i, Hom L (M i)) : Hom L (∀ i, M i) where
  toFun x i := f i x
  map_sup' x y := funext fun i ↦ map_sup (f i) x y
  map_inf' x y := funext fun i ↦ map_inf (f i) x y
  map_top' := funext fun i ↦ map_top (f i)
  map_bot' := funext fun i ↦ map_bot (f i)
  map_compl' x := funext fun i ↦ HomClass.map_compl (f i) x

/-- Definitional equality unfolding `Ortholattice.Pi.hom`. -/
theorem hom_def [Ortholattice L] (f : ∀ i, Hom L (M i)) :
    (hom f : L → ∀ i, M i) = fun x i ↦ f i x :=
  rfl

/-- Pointwise evaluation of `Ortholattice.Pi.hom`. -/
@[simp, grind =]
theorem hom_apply [Ortholattice L] (f : ∀ i, Hom L (M i)) (x : L) (i : ι) :
    hom f x i = f i x :=
  rfl

/-- Composing `Ortholattice.Pi.hom f` with `evalHom M i` recovers `f i`. -/
@[simp]
theorem evalHom_comp_hom [Ortholattice L] (f : ∀ i, Hom L (M i)) (i : ι) :
    (evalHom M i).comp (hom f) = f i := by
  ext x; rfl

/-- Uniqueness in the universal property of the indexed product of ortholattices. -/
theorem hom_unique [Ortholattice L] (f : ∀ i, Hom L (M i)) (g : Hom L (∀ i, M i))
    (hg : ∀ i, (evalHom M i).comp g = f i) : g = hom f := by
  ext x i; exact DFunLike.congr_fun (hg i) x

/-- Pairing the coordinate projections `evalHom M` yields `Hom.id (∀ i, M i)`. -/
@[simp]
theorem hom_evalHom : hom (evalHom M) = Hom.id (∀ i, M i) := by
  ext x i; rfl

end Universal

end Pi

/-! ### Filter reduced products of ortholattices -/

/-- Filter reduced product of `M : ι → Type*` along `F : Filter ι`, defined as a wrapped
quotient of `∀ i, M i` modulo eventual agreement along `F` (`∀ᶠ i in F, x i = y i`). -/
def FilterProduct {ι : Type*} (F : Filter ι) (M : ι → Type*) : Type _ :=
  Filter.Product F M

namespace FilterProduct

section QuotientStructure

variable {ι : Type*} {F : Filter ι} {M : ι → Type*}

/-- Definitional equality identifying `FilterProduct F M` with `Filter.Product F M`. -/
theorem filterProduct_def (F : Filter ι) (M : ι → Type*) :
    FilterProduct F M = Filter.Product F M :=
  rfl

/-- Canonical equivalence between `FilterProduct F M` and Mathlib's `Filter.Product F M`. -/
def equivFilterProduct (F : Filter ι) (M : ι → Type*) :
    FilterProduct F M ≃ Filter.Product F M :=
  Equiv.refl _

/-- Reduced product order `≤` on `FilterProduct F M`, given by `∀ᶠ i in F, x i ≤ y i`. -/
instance (priority := 900) instLE [∀ i, LE (M i)] : LE (FilterProduct F M) where
  le := Quotient.lift₂ (fun x y : ∀ i, M i ↦ ∀ᶠ i in F, x i ≤ y i) fun _ _ _ _ hx hy ↦
    propext
      ⟨fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; exact hxi ▸ hyi ▸ hi,
       fun h ↦ by filter_upwards [hx, hy, h] with i hxi hyi hi; exact hxi.symm ▸ hyi.symm ▸ hi⟩

/-- Strict order `<` on `FilterProduct F M`, defined as `a ≤ b ∧ ¬ b ≤ a`. -/
instance (priority := 900) instLT [∀ i, LE (M i)] : LT (FilterProduct F M) where
  lt a b := a ≤ b ∧ ¬ b ≤ a

/-- Coordinatewise join `⊔` on `FilterProduct F M`. -/
instance (priority := 900) instMax [∀ i, Max (M i)] : Max (FilterProduct F M) where
  max := Quotient.map₂ (fun x y i ↦ x i ⊔ y i) fun _ _ hx _ _ hy ↦ by
    filter_upwards [hx, hy] with i hxi hyi; rw [hxi, hyi]

/-- Coordinatewise meet `⊓` on `FilterProduct F M`. -/
instance (priority := 900) instMin [∀ i, Min (M i)] : Min (FilterProduct F M) where
  min := Quotient.map₂ (fun x y i ↦ x i ⊓ y i) fun _ _ hx _ _ hy ↦ by
    filter_upwards [hx, hy] with i hxi hyi; rw [hxi, hyi]

/-- Bottom element `⊥` of `FilterProduct F M`, represented by `fun _ ↦ ⊥`. -/
instance (priority := 900) instBot [∀ i, Bot (M i)] : Bot (FilterProduct F M) where
  bot := Quotient.mk (Filter.productSetoid F M) fun _ ↦ ⊥

/-- Top element `⊤` of `FilterProduct F M`, represented by `fun _ ↦ ⊤`. -/
instance (priority := 900) instTop [∀ i, Top (M i)] : Top (FilterProduct F M) where
  top := Quotient.mk (Filter.productSetoid F M) fun _ ↦ ⊤

/-- Coordinatewise orthocomplementation `ᶜ` on `FilterProduct F M`. -/
instance (priority := 900) instCompl [∀ i, Compl (M i)] : Compl (FilterProduct F M) where
  compl := Quotient.map (fun x i ↦ (x i)ᶜ) fun _ _ hx ↦ by
    filter_upwards [hx] with i hxi; rw [hxi]

/-- Inhabited instance for `FilterProduct F M` when every factor is an ortholattice. -/
instance instInhabited [∀ i, Ortholattice (M i)] : Inhabited (FilterProduct F M) :=
  ⟨⊥⟩

/-- Constructive `Ortholattice` instance on `FilterProduct F M` for any filter `F`. -/
instance instOrtholattice [∀ i, Ortholattice (M i)] : Ortholattice (FilterProduct F M) where
  sup := max
  inf := min
  le_refl a := Quotient.inductionOn a fun x ↦ Filter.Eventually.of_forall fun i ↦ le_refl (x i)
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ hxy hyz ↦ by
    filter_upwards [hxy, hyz] with i h1 h2; exact h1.trans h2
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ hxy hyx ↦ Quotient.sound <| by
    filter_upwards [hxy, hyx] with i h1 h2; exact le_antisymm h1 h2
  le_sup_left a b := Quotient.inductionOn₂ a b fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    le_sup_left
  le_sup_right a b := Quotient.inductionOn₂ a b fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    le_sup_right
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ hac hbc ↦ by
    filter_upwards [hac, hbc] with i h1 h2; exact sup_le h1 h2
  inf_le_left a b := Quotient.inductionOn₂ a b fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    inf_le_left
  inf_le_right a b := Quotient.inductionOn₂ a b fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    inf_le_right
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ hab hac ↦ by
    filter_upwards [hab, hac] with i h1 h2; exact le_inf h1 h2
  le_top a := Quotient.inductionOn a fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_top
  bot_le a := Quotient.inductionOn a fun _ ↦ Filter.Eventually.of_forall fun _ ↦ bot_le
  compl_compl a := Quotient.inductionOn a fun x ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ Ortholattice.compl_compl (x i)
  compl_anti {a b} := Quotient.inductionOn₂ a b fun _ _ h ↦ by
    filter_upwards [h] with i hi; exact Ortholattice.compl_anti hi
  inf_compl_eq_bot a := Quotient.inductionOn a fun x ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ Ortholattice.inf_compl_eq_bot (x i)
  sup_compl_eq_top a := Quotient.inductionOn a fun x ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ Ortholattice.sup_compl_eq_top (x i)

end QuotientStructure

section QuotientAPI

variable {ι : Type*} {F : Filter ι} {M : ι → Type*} [∀ i, Ortholattice (M i)]

/-- Canonical surjective ortholattice homomorphism `(∀ i, M i) → FilterProduct F M`. -/
def mk (F : Filter ι) (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    Hom (∀ i, M i) (FilterProduct F M) where
  toFun := Quotient.mk (Filter.productSetoid F M)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl

/-- Definitional equality unfolding `FilterProduct.mk`. -/
theorem mk_def (F : Filter ι) (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    (mk F M : (∀ i, M i) → FilterProduct F M) = Quotient.mk (Filter.productSetoid F M) :=
  rfl

/-- Normalize `equivFilterProduct.symm` representatives into `FilterProduct.mk F M x`. -/
@[simp, grind =]
theorem mk_apply (x : ∀ i, M i) :
    (equivFilterProduct F M).symm (x : Filter.Product F M) = mk F M x :=
  rfl

/-- Normalize raw quotient representatives into `FilterProduct.mk F M x`. -/
@[simp]
theorem quot_mk_eq_mk (x : ∀ i, M i) :
    (Quotient.mk (Filter.productSetoid F M) x : FilterProduct F M) = mk F M x :=
  rfl

/-- Evaluation of `FilterProduct.equivFilterProduct` on `FilterProduct.mk F M x`. -/
@[simp, grind =]
theorem equivFilterProduct_mk (x : ∀ i, M i) :
    equivFilterProduct F M (mk F M x) = (x : Filter.Product F M) :=
  rfl

/-- The canonical quotient homomorphism `FilterProduct.mk F M` is surjective. -/
theorem mk_surjective : Function.Surjective (mk F M) :=
  Quotient.mk_surjective

/-- Unary induction principle on `FilterProduct F M` along `FilterProduct.mk`. -/
@[elab_as_elim]
theorem ind {motive : FilterProduct F M → Prop}
    (h : ∀ x : ∀ i, M i, motive (mk F M x)) (a : FilterProduct F M) : motive a :=
  Quotient.ind h a

/-- Binary induction principle on `FilterProduct F M` along `FilterProduct.mk`. -/
@[elab_as_elim]
theorem ind₂ {motive : FilterProduct F M → FilterProduct F M → Prop}
    (h : ∀ x y : ∀ i, M i, motive (mk F M x) (mk F M y))
    (a b : FilterProduct F M) : motive a b :=
  Quotient.inductionOn₂ a b h

/-- Ternary induction principle on `FilterProduct F M` along `FilterProduct.mk`. -/
@[elab_as_elim]
theorem ind₃ {motive : FilterProduct F M → FilterProduct F M → FilterProduct F M → Prop}
    (h : ∀ x y z : ∀ i, M i, motive (mk F M x) (mk F M y) (mk F M z))
    (a b c : FilterProduct F M) : motive a b c :=
  Quotient.inductionOn₃ a b c h

/-- Unary descent from `∀ i, M i` to `FilterProduct F M`. -/
def liftOn {α : Sort*} (a : FilterProduct F M) (f : (∀ i, M i) → α)
    (hf : ∀ x y : ∀ i, M i, (∀ᶠ i in F, x i = y i) → f x = f y) : α :=
  Quotient.liftOn a f hf

/-- Evaluation of `FilterProduct.liftOn` on `FilterProduct.mk F M x`. -/
@[simp, grind =]
theorem liftOn_mk {α : Sort*} (x : ∀ i, M i) (f : (∀ i, M i) → α)
    (hf : ∀ x y : ∀ i, M i, (∀ᶠ i in F, x i = y i) → f x = f y) :
    liftOn (mk F M x) f hf = f x :=
  rfl

/-- Binary descent from `(∀ i, M i) × (∀ i, M i)` to `FilterProduct F M`. -/
def liftOn₂ {α : Sort*} (a b : FilterProduct F M) (f : (∀ i, M i) → (∀ i, M i) → α)
    (hf : ∀ x₁ y₁ x₂ y₂ : ∀ i, M i,
      (∀ᶠ i in F, x₁ i = x₂ i) → (∀ᶠ i in F, y₁ i = y₂ i) → f x₁ y₁ = f x₂ y₂) : α :=
  Quotient.liftOn₂ a b f hf

/-- Evaluation of `FilterProduct.liftOn₂` on `FilterProduct.mk`. -/
@[simp, grind =]
theorem liftOn₂_mk {α : Sort*} (x y : ∀ i, M i) (f : (∀ i, M i) → (∀ i, M i) → α)
    (hf : ∀ x₁ y₁ x₂ y₂ : ∀ i, M i,
      (∀ᶠ i in F, x₁ i = x₂ i) → (∀ᶠ i in F, y₁ i = y₂ i) → f x₁ y₁ = f x₂ y₂) :
    liftOn₂ (mk F M x) (mk F M y) f hf = f x y :=
  rfl

/-- Equality criterion: `mk F M x = mk F M y` iff `∀ᶠ i in F, x i = y i`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {x y : ∀ i, M i} :
    mk F M x = mk F M y ↔ ∀ᶠ i in F, x i = y i :=
  Quotient.eq

/-- Order criterion: `mk F M x ≤ mk F M y` iff `∀ᶠ i in F, x i ≤ y i`. -/
@[simp, grind =]
theorem mk_le_mk_iff {x y : ∀ i, M i} :
    mk F M x ≤ mk F M y ↔ ∀ᶠ i in F, x i ≤ y i :=
  Iff.rfl

/-- Orthogonality criterion: `mk F M x ≤ (mk F M y)ᶜ` iff `∀ᶠ i in F, x i ≤ (y i)ᶜ`. -/
@[simp, grind =]
theorem mk_le_compl_mk_iff {x y : ∀ i, M i} :
    mk F M x ≤ (mk F M y)ᶜ ↔ ∀ᶠ i in F, x i ≤ (y i)ᶜ := by
  rw [← HomClass.map_compl, mk_le_mk_iff]; rfl

/-- Bottom-element criterion: `mk F M x = ⊥` iff `∀ᶠ i in F, x i = ⊥`. -/
@[simp, grind =]
theorem mk_eq_bot_iff {x : ∀ i, M i} :
    mk F M x = ⊥ ↔ ∀ᶠ i in F, x i = ⊥ := by
  rw [← map_bot (mk F M), mk_eq_mk_iff]; simp only [Pi.bot_apply]

/-- Top-element criterion: `mk F M x = ⊤` iff `∀ᶠ i in F, x i = ⊤`. -/
@[simp, grind =]
theorem mk_eq_top_iff {x : ∀ i, M i} :
    mk F M x = ⊤ ↔ ∀ᶠ i in F, x i = ⊤ := by
  rw [← map_top (mk F M), mk_eq_mk_iff]; simp only [Pi.top_apply]

/-- Nonzero criterion: `mk F M x ≠ ⊥` iff `∃ᶠ i in F, x i ≠ ⊥`. -/
theorem mk_ne_bot_iff {x : ∀ i, M i} :
    mk F M x ≠ ⊥ ↔ ∃ᶠ i in F, x i ≠ ⊥ := by
  rw [ne_eq, mk_eq_bot_iff, Filter.Frequently]; simp only [not_not]

/-- If `x i ≠ ⊥` frequently along `F`, then `mk F M x ≠ ⊥` in `FilterProduct F M`. -/
theorem mk_ne_bot_of_frequently {x : ∀ i, M i} (h : ∃ᶠ i in F, x i ≠ ⊥) :
    mk F M x ≠ ⊥ :=
  mk_ne_bot_iff.mpr h

/-- Coordinatewise formula for the Sasaki projection in `FilterProduct F M`. -/
theorem mk_sasakiProj (a x : ∀ i, M i) :
    sasakiProj (mk F M a) (mk F M x) = mk F M (fun i ↦ sasakiProj (a i) (x i)) := by
  rw [← map_sasakiProj]; congr 1

/-- Coordinatewise formula for the Sasaki hook in `FilterProduct F M`. -/
theorem mk_sasakiHook (a b : ∀ i, M i) :
    sasakiHook (mk F M a) (mk F M b) = mk F M (fun i ↦ sasakiHook (a i) (b i)) := by
  rw [← map_sasakiHook]; congr 1

/-- Coordinatewise formula for an iterated Sasaki word in `FilterProduct F M`. -/
theorem mk_sasakiWord (w : List (∀ i, M i)) (x : ∀ i, M i) :
    sasakiWord (w.map (mk F M)) (mk F M x) =
      mk F M (fun i ↦ sasakiWord (w.map (· i)) (x i)) := by
  rw [← map_sasakiWord]; congr 1; funext i; exact Pi.sasakiWord_apply w x i

/-- Compatibility `Commutes` of quotient classes holds `F`-eventually. -/
theorem mk_commutes_iff {x y : ∀ i, M i} :
    Commutes (mk F M x) (mk F M y) ↔ ∀ᶠ i in F, Commutes (x i) (y i) := by
  rw [commutes_iff, ← HomClass.map_compl, ← map_inf, ← map_inf, ← map_sup, mk_eq_mk_iff]
  simp only [commutes_iff, Pi.sup_apply, Pi.inf_apply, Pi.compl_apply]

end QuotientAPI

section OrthomodularTransfer

variable {ι : Type*} {F : Filter ι} {M : ι → Type*}

/-- Husimi's orthomodular law transfers from `F`-almost all factors to `FilterProduct F M`. -/
theorem orthomodular_of_eventually [∀ i, Ortholattice (M i)]
    (h : ∀ᶠ i in F, ∀ x y : M i, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) :
    ∀ x y : FilterProduct F M, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  intro a b hab
  induction a using ind with | _ x =>
  induction b using ind with | _ y =>
  rw [mk_le_mk_iff] at hab
  rw [← HomClass.map_compl, ← map_inf, ← map_sup, mk_eq_mk_iff]
  filter_upwards [h, hab] with i hi hxy
  exact hi (x i) (y i) hxy

/-- Construct `ComplOrthomodularLattice (FilterProduct F M)` from `F`-almost all factors. -/
@[instance_reducible]
def complOrthomodularLatticeOfEventually [∀ i, Ortholattice (M i)]
    (h : ∀ᶠ i in F, ∀ x y : M i, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) :
    ComplOrthomodularLattice (FilterProduct F M) where
  orthomodular hxy := orthomodular_of_eventually h _ _ hxy

/-- Every filter reduced product of orthomodular lattices is an orthomodular lattice. -/
instance instComplOrthomodularLattice [∀ i, ComplOrthomodularLattice (M i)] :
    ComplOrthomodularLattice (FilterProduct F M) :=
  complOrthomodularLatticeOfEventually <|
    Filter.Eventually.of_forall fun _ _ _ h ↦ ComplOrthomodularLattice.orthomodular h

end OrthomodularTransfer

section NontrivialityAndFunctoriality

variable {ι : Type*} {F G H : Filter ι} {M : ι → Type*} [∀ i, Ortholattice (M i)]

/-- In `FilterProduct F M`, `⊥ = ⊤` iff `F`-almost all factors are subsingletons. -/
theorem bot_eq_top_iff :
    (⊥ : FilterProduct F M) = ⊤ ↔ ∀ᶠ i in F, Subsingleton (M i) := by
  change mk F M ⊥ = ⊤ ↔ ∀ᶠ i in F, Subsingleton (M i)
  rw [mk_eq_top_iff]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ ↦ subsingleton_iff_bot_eq_top)

/-- `FilterProduct F M` is a subsingleton iff `F`-almost all factors are subsingletons. -/
theorem subsingleton_iff :
    Subsingleton (FilterProduct F M) ↔ ∀ᶠ i in F, Subsingleton (M i) :=
  subsingleton_iff_bot_eq_top.symm.trans bot_eq_top_iff

/-- `FilterProduct F M` is nontrivial iff `Nontrivial (M i)` holds `F`-frequently. -/
theorem nontrivial_iff :
    Nontrivial (FilterProduct F M) ↔ ∃ᶠ i in F, Nontrivial (M i) := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, Filter.Frequently]
  simp only [not_iff_not]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun _ ↦ not_nontrivial_iff_subsingleton.symm)

/-- If `F` is proper (`NeBot`) and `Nontrivial (M i)` holds `F`-eventually, then
`FilterProduct F M` is nontrivial. -/
theorem nontrivial_of_neBot [F.NeBot] (h : ∀ᶠ i in F, Nontrivial (M i)) :
    Nontrivial (FilterProduct F M) :=
  nontrivial_iff.mpr h.frequently

/-- Canonical surjective ortholattice homomorphism `FilterProduct F M → FilterProduct G M`
induced by filter refinement `G ≤ F`. -/
def mapFilter (h : G ≤ F) (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    Hom (FilterProduct F M) (FilterProduct G M) where
  toFun a := a.liftOn (mk G M) fun _ _ hxy ↦ mk_eq_mk_iff.mpr (h hxy)
  map_sup' a b := by induction a using ind; induction b using ind; rfl
  map_inf' a b := by induction a using ind; induction b using ind; rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' a := by induction a using ind; rfl

/-- Definitional equality unfolding `FilterProduct.mapFilter`. -/
theorem mapFilter_def (h : G ≤ F) (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    (mapFilter h M : FilterProduct F M → FilterProduct G M) =
      fun a ↦ a.liftOn (mk G M) fun _ _ hxy ↦ mk_eq_mk_iff.mpr (h hxy) :=
  rfl

/-- Evaluation of `FilterProduct.mapFilter` on quotient classes `mk F M x`. -/
@[simp, grind =]
theorem mapFilter_apply_mk (h : G ≤ F) (x : ∀ i, M i) :
    mapFilter h M (mk F M x) = mk G M x :=
  rfl

/-- Composing `mapFilter h M` with `mk F M` recovers `mk G M`. -/
@[simp]
theorem mapFilter_comp_mk (h : G ≤ F) :
    (mapFilter h M).comp (mk F M) = mk G M := by
  ext x; rfl

/-- Every filter-refinement morphism `FilterProduct.mapFilter h M` is surjective. -/
theorem mapFilter_surjective (h : G ≤ F) : Function.Surjective (mapFilter h M) := fun b ↦ by
  induction b using ind with | _ x => exact ⟨mk F M x, rfl⟩

/-- `mapFilter` along `le_rfl` is the identity morphism on `FilterProduct F M`. -/
@[simp]
theorem mapFilter_refl (F : Filter ι) :
    mapFilter (le_rfl : F ≤ F) M = Hom.id (FilterProduct F M) := by
  ext a; induction a using ind; rfl

/-- `mapFilter` respects transitivity of filter refinement. -/
theorem mapFilter_trans (hGF : G ≤ F) (hHG : H ≤ G) :
    (mapFilter hHG M).comp (mapFilter hGF M) = mapFilter (hHG.trans hGF) M := by
  ext a; induction a using ind; rfl

/-- Principal point-filter collapse: `FilterProduct (pure i₀) M` is canonically isomorphic as an
ortholattice to the factor `M i₀`. -/
noncomputable def pureIso (i₀ : ι) (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    Iso (FilterProduct (pure i₀) M) (M i₀) :=
  let f : Hom (FilterProduct (pure i₀) M) (M i₀) :=
    { toFun := fun a ↦ a.liftOn (fun x ↦ x i₀) fun _ _ hxy ↦ Filter.eventually_pure.mp hxy
      map_sup' := fun a b ↦ by induction a using ind; induction b using ind; rfl
      map_inf' := fun a b ↦ by induction a using ind; induction b using ind; rfl
      map_top' := rfl
      map_bot' := rfl
      map_compl' := fun a ↦ by induction a using ind; rfl }
  Iso.ofBijective (f := f) (by
    classical
    constructor
    · intro a b hab
      induction a using ind with | _ x =>
      induction b using ind with | _ y =>
      rw [mk_eq_mk_iff, Filter.eventually_pure]
      exact hab
    · intro u
      refine ⟨mk (pure i₀) M (fun i ↦ if h : i = i₀ then h ▸ u else ⊥), ?_⟩
      change (if h : i₀ = i₀ then h ▸ u else ⊥) = u
      simp)

/-- Evaluation of `FilterProduct.pureIso i₀ M` on `mk (pure i₀) M x` recovers `x i₀`. -/
@[simp, grind =]
theorem pureIso_apply_mk (i₀ : ι) (x : ∀ i, M i) :
    pureIso i₀ M (mk (pure i₀) M x) = x i₀ :=
  rfl

/-- The inverse of `FilterProduct.pureIso i₀ M` sends `x i₀` to `mk (pure i₀) M x`. -/
theorem pureIso_symm_apply_eval (i₀ : ι) (x : ∀ i, M i) :
    (pureIso i₀ M).symm (x i₀) = mk (pure i₀) M x :=
  (pureIso i₀ M).symm_apply_apply (mk (pure i₀) M x)

/-- Composing `(pureIso i₀ M).toHom` with `mk (pure i₀) M` equals `Ortholattice.Pi.evalHom`. -/
@[simp]
theorem pureIso_toHom_comp_mk (i₀ : ι) :
    (pureIso i₀ M).toHom.comp (mk (pure i₀) M) = Ortholattice.Pi.evalHom M i₀ := by
  ext x; rfl

end NontrivialityAndFunctoriality

section CofiniteAndUltrafilter

variable {ι : Type*} {M : ι → Type*} [∀ i, Ortholattice (M i)]

/-- In the cofinite reduced product, `mk x = mk y` iff `{i | x i ≠ y i}` is finite. -/
theorem mk_eq_mk_cofinite_iff {x y : ∀ i, M i} :
    mk Filter.cofinite M x = mk Filter.cofinite M y ↔ {i | x i ≠ y i}.Finite :=
  mk_eq_mk_iff.trans Filter.eventually_cofinite

/-- In the cofinite reduced product, `mk x ≤ mk y` iff `{i | ¬ x i ≤ y i}` is finite. -/
theorem mk_le_mk_cofinite_iff {x y : ∀ i, M i} :
    mk Filter.cofinite M x ≤ mk Filter.cofinite M y ↔ {i | ¬ x i ≤ y i}.Finite :=
  mk_le_mk_iff.trans Filter.eventually_cofinite

/-- In the cofinite reduced product, `mk x = ⊥` iff `{i | x i ≠ ⊥}` is finite. -/
theorem mk_eq_bot_cofinite_iff {x : ∀ i, M i} :
    mk Filter.cofinite M x = ⊥ ↔ {i | x i ≠ ⊥}.Finite :=
  mk_eq_bot_iff.trans Filter.eventually_cofinite

/-- In the cofinite reduced product, `mk x = ⊤` iff `{i | x i ≠ ⊤}` is finite. -/
theorem mk_eq_top_cofinite_iff {x : ∀ i, M i} :
    mk Filter.cofinite M x = ⊤ ↔ {i | x i ≠ ⊤}.Finite :=
  mk_eq_top_iff.trans Filter.eventually_cofinite

/-- `FilterProduct Filter.cofinite M` is nontrivial iff infinitely many factors are nontrivial. -/
theorem nontrivial_cofinite_iff :
    Nontrivial (FilterProduct Filter.cofinite M) ↔ {i | Nontrivial (M i)}.Infinite :=
  nontrivial_iff.trans Filter.frequently_cofinite_iff_infinite

/-- If all but finitely many factors `M i` satisfy Husimi's orthomodular law, then so does
`FilterProduct Filter.cofinite M`. -/
theorem orthomodular_of_cofinite
    (h : {i | ¬ ∀ x y : M i, x ≤ y → y = x ⊔ (y ⊓ xᶜ)}.Finite) :
    ∀ x y : FilterProduct Filter.cofinite M, x ≤ y → y = x ⊔ (y ⊓ xᶜ) :=
  orthomodular_of_eventually (Filter.eventually_cofinite.mpr h)

/-- Canonical ortholattice isomorphism between `FilterProduct Filter.cofinite M` and
`FilterProduct Filter.atTop M` over `ℕ`, induced by `Nat.cofinite_eq_atTop`. -/
def natCofiniteIsoAtTop (M : ℕ → Type*) [∀ n, Ortholattice (M n)] :
    Iso (FilterProduct Filter.cofinite M) (FilterProduct Filter.atTop M) where
  toFun := mapFilter Nat.cofinite_eq_atTop.ge M
  invFun := mapFilter Nat.cofinite_eq_atTop.le M
  left_inv a := by induction a using ind; rfl
  right_inv a := by induction a using ind; rfl
  map_rel_iff' {a b} := by
    induction a using ind with | _ x =>
    induction b using ind with | _ y =>
    simp [Nat.cofinite_eq_atTop]
  map_compl' a := HomClass.map_compl (mapFilter Nat.cofinite_eq_atTop.ge M) a

/-- Evaluation of `natCofiniteIsoAtTop M` on cofinite quotient classes. -/
@[simp, grind =]
theorem natCofiniteIsoAtTop_apply_mk (M : ℕ → Type*) [∀ n, Ortholattice (M n)]
    (x : ∀ n, M n) :
    natCofiniteIsoAtTop M (mk Filter.cofinite M x) = mk Filter.atTop M x :=
  rfl

/-- Evaluation of `(natCofiniteIsoAtTop M).symm` on `atTop` quotient classes. -/
@[simp, grind =]
theorem natCofiniteIsoAtTop_symm_apply_mk (M : ℕ → Type*) [∀ n, Ortholattice (M n)]
    (x : ∀ n, M n) :
    (natCofiniteIsoAtTop M).symm (mk Filter.atTop M x) = mk Filter.cofinite M x :=
  rfl

/-- Canonical surjective ortholattice homomorphism from the cofinite reduced product to the
ultraproduct along a nonprincipal ultrafilter `(U : Filter ι) ≤ Filter.cofinite`. -/
def ultrafilterMap {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ Filter.cofinite)
    (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    Hom (FilterProduct Filter.cofinite M) (FilterProduct (U : Filter ι) M) :=
  mapFilter hU M

/-- Definitional equality unfolding `FilterProduct.ultrafilterMap`. -/
theorem ultrafilterMap_def {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ Filter.cofinite)
    (M : ι → Type*) [∀ i, Ortholattice (M i)] :
    ultrafilterMap hU M = mapFilter hU M :=
  rfl

/-- Evaluation of `FilterProduct.ultrafilterMap` on cofinite quotient classes. -/
@[simp, grind =]
theorem ultrafilterMap_apply_mk {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ Filter.cofinite)
    (x : ∀ i, M i) :
    ultrafilterMap hU M (mk Filter.cofinite M x) = mk (U : Filter ι) M x :=
  rfl

/-- Composing `ultrafilterMap hU M` with `mk Filter.cofinite M` gives `mk (U : Filter ι) M`. -/
@[simp]
theorem ultrafilterMap_comp_mk {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ Filter.cofinite) :
    (ultrafilterMap hU M).comp (mk Filter.cofinite M) = mk (U : Filter ι) M :=
  mapFilter_comp_mk hU

/-- Every nonprincipal ultrafilter specialization `ultrafilterMap hU M` is surjective. -/
theorem ultrafilterMap_surjective {U : Ultrafilter ι} (hU : (U : Filter ι) ≤ Filter.cofinite) :
    Function.Surjective (ultrafilterMap hU M) :=
  mapFilter_surjective hU

/-- An ultraproduct along `U` is nontrivial if `U`-almost all factors are nontrivial. -/
theorem nontrivial_ultrafilter_of_eventually (U : Ultrafilter ι)
    (h : ∀ᶠ i in (U : Filter ι), Nontrivial (M i)) :
    Nontrivial (FilterProduct (U : Filter ι) M) :=
  nontrivial_of_neBot h

/-- Every element of an ultraproduct of copies of `Bool` equals either `⊥` or `⊤`. -/
theorem ultrafilter_bool_eq_bot_or_top (U : Ultrafilter ι)
    (a : FilterProduct (U : Filter ι) (fun _ ↦ Bool)) :
    a = ⊥ ∨ a = ⊤ := by
  induction a using ind with | _ x =>
  have hdisj : {i | x i = false} ∪ {i | x i = true} = Set.univ := by
    ext i; cases x i <;> simp
  have huniv : {i | x i = false} ∪ {i | x i = true} ∈ U := hdisj ▸ Filter.univ_mem
  rcases U.union_mem_iff.mp huniv with hf | ht
  · exact .inl (mk_eq_bot_iff.mpr hf)
  · exact .inr (mk_eq_top_iff.mpr ht)

end CofiniteAndUltrafilter

section SeparationWitnesses

/-- If `M i₀` is a subsingleton while `M i` is nontrivial for infinitely many indices `i`, then
`FilterProduct (pure i₀) M` is a subsingleton while `FilterProduct Filter.cofinite M` is
nontrivial. -/
theorem subsingleton_pure_and_nontrivial_cofinite {ι : Type*} (i₀ : ι) (M : ι → Type*)
    [∀ i, Ortholattice (M i)] (h0 : Subsingleton (M i₀))
    (hinf : {i | Nontrivial (M i)}.Infinite) :
    Subsingleton (FilterProduct (pure i₀) M) ∧ Nontrivial (FilterProduct Filter.cofinite M) :=
  ⟨(pureIso i₀ M).toEquiv.subsingleton, nontrivial_cofinite_iff.mpr hinf⟩

private def degZero : ℕ → Type
  | 0 => PUnit
  | _ + 1 => Bool

private instance instComplOrthomodularLatticeDegZero (n : ℕ) :
    ComplOrthomodularLattice (degZero n) :=
  match n with
  | 0 => (inferInstance : ComplOrthomodularLattice PUnit)
  | _ + 1 => (inferInstance : ComplOrthomodularLattice Bool)

/-- Separation witness between cofinite nontriviality and principal collapse: taking `PUnit` at
`0` and `Bool` on `n + 1` makes `FilterProduct (pure 0) M` a subsingleton, `FilterProduct
Filter.cofinite M` nontrivial, and the two non-isomorphic. -/
theorem exists_cofinite_nontrivial_pure_subsingleton :
    ∃ (M : ℕ → Type) (_ : ∀ n, ComplOrthomodularLattice (M n)),
      Subsingleton (FilterProduct (pure 0) M) ∧
        Nontrivial (FilterProduct Filter.cofinite M) ∧
        IsEmpty (Iso (FilterProduct Filter.cofinite M) (FilterProduct (pure 0) M)) := by
  have : Subsingleton (degZero 0) := (inferInstance : Subsingleton PUnit)
  have hsub : Subsingleton (FilterProduct (pure 0) degZero) :=
    (pureIso (0 : ℕ) degZero).toEquiv.subsingleton
  have hinf : {n : ℕ | Nontrivial (degZero n)}.Infinite :=
    Set.infinite_of_injective_forall_mem Nat.succ_injective
      fun _ ↦ (inferInstance : Nontrivial Bool)
  have hnt : Nontrivial (FilterProduct Filter.cofinite degZero) :=
    nontrivial_cofinite_iff.mpr hinf
  refine ⟨degZero, instComplOrthomodularLatticeDegZero, hsub, hnt, ⟨fun e ↦ ?_⟩⟩
  have : Subsingleton (FilterProduct (pure 0) degZero) := hsub
  have : Nontrivial (FilterProduct Filter.cofinite degZero) := hnt
  exact (bot_ne_top (α := FilterProduct Filter.cofinite degZero))
    (e.injective (Subsingleton.elim _ _))

private def benzeneHilbertAtZero : ℕ → Type
  | 0 => BenzeneO6
  | _ + 1 => ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))

private noncomputable instance instOrtholatticeBenzeneHilbertAtZero (n : ℕ) :
    Ortholattice (benzeneHilbertAtZero n) :=
  match n with
  | 0 => (inferInstance : Ortholattice BenzeneO6)
  | _ + 1 => (inferInstance : Ortholattice (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))))

/-- Separation witness for eventual orthomodularity: placing `BenzeneO6` at `0` and
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` at `n + 1` makes `FilterProduct (pure 0) M`
non-orthomodular while `FilterProduct Filter.cofinite M` is a nontrivial, non-distributive
orthomodular lattice. -/
theorem exists_cofinite_orthomodular_not_distrib_pure_not_orthomodular :
    ∃ (M : ℕ → Type) (_ : ∀ n, Ortholattice (M n)),
      (¬ ∀ x y : FilterProduct (pure 0) M, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ∧
      (∃ _ : ComplOrthomodularLattice (FilterProduct Filter.cofinite M),
        Nontrivial (FilterProduct Filter.cofinite M) ∧
        ∃ X Y Z : FilterProduct Filter.cofinite M, X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z)) := by
  refine ⟨benzeneHilbertAtZero, instOrtholatticeBenzeneHilbertAtZero, ?_, ?_⟩
  · intro hom
    apply not_orthomodular_benzeneO6
    intro u v huv
    let e := pureIso (0 : ℕ) benzeneHilbertAtZero
    let u' : benzeneHilbertAtZero 0 := u
    let v' : benzeneHilbertAtZero 0 := v
    have heq := congrArg e (hom (e.symm u') (e.symm v') (OrderHomClass.mono e.symm huv))
    rw [map_sup, map_inf, HomClass.map_compl, e.apply_symm_apply, e.apply_symm_apply] at heq
    exact heq
  · obtain ⟨X₀, Y₀, Z₀, hnd⟩ := ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2
    have hfin : {n : ℕ | ¬ ∀ x y : benzeneHilbertAtZero n, x ≤ y → y = x ⊔ (y ⊓ xᶜ)}.Finite := by
      refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
      rcases n with _ | k
      · exact Set.mem_singleton 0
      · exact False.elim <| hn fun _ _ hxy ↦ ComplOrthomodularLattice.orthomodular
          (L := ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) hxy
    have hnt : Nontrivial (FilterProduct Filter.cofinite benzeneHilbertAtZero) :=
      nontrivial_cofinite_iff.mpr <| Set.infinite_of_injective_forall_mem Nat.succ_injective
        fun _ ↦ ⟨⟨X₀ ⊓ (Y₀ ⊔ Z₀), (X₀ ⊓ Y₀) ⊔ (X₀ ⊓ Z₀), hnd⟩⟩
    let liftSeq (C : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) :
        ∀ n, benzeneHilbertAtZero n
      | 0 => BenzeneO6.bot
      | _ + 1 => C
    refine ⟨complOrthomodularLatticeOfEventually (Filter.eventually_cofinite.mpr hfin),
      hnt, mk Filter.cofinite _ (liftSeq X₀), mk Filter.cofinite _ (liftSeq Y₀),
      mk Filter.cofinite _ (liftSeq Z₀), ?_⟩
    intro hdist
    rw [← map_inf, ← map_sup, ← map_inf, ← map_inf, ← map_sup, mk_eq_mk_cofinite_iff] at hdist
    exact (Set.infinite_of_injective_forall_mem Nat.succ_injective fun _ ↦ hnd) hdist

/-- Separation witness between the cofinite reduced product and every nonprincipal ultraproduct
over `ℕ` with `Bool` fibers: the alternating even-odd class is strictly between `⊥` and `⊤`
cofinitely yet collapses to `⊥` or `⊤` under every `ultrafilterMap hU`. -/
theorem exists_cofinite_not_bot_not_top_ultrafilterMap_bool :
    ∃ a : FilterProduct Filter.cofinite (fun _ : ℕ ↦ Bool),
      a ≠ ⊥ ∧ a ≠ ⊤ ∧
      ∀ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite),
        (ultrafilterMap hU (fun _ : ℕ ↦ Bool) a = ⊥ ∨
          ultrafilterMap hU (fun _ : ℕ ↦ Bool) a = ⊤) ∧
        ¬ Function.Injective (ultrafilterMap hU (fun _ : ℕ ↦ Bool)) := by
  classical
  let x : ℕ → Bool := fun n ↦ decide (Even n)
  have heven_inf : {n : ℕ | x n ≠ false}.Infinite :=
    Set.infinite_of_injective_forall_mem (fun a b (h : 2 * a = 2 * b) ↦ by omega)
      fun k ↦ by simp [x]
  have hodd_inf : {n : ℕ | x n ≠ true}.Infinite :=
    Set.infinite_of_injective_forall_mem (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
      fun k ↦ by simp [x]
  refine ⟨mk Filter.cofinite _ x, mk_eq_bot_cofinite_iff.not.mpr heven_inf,
    mk_eq_top_cofinite_iff.not.mpr hodd_inf, fun U hU ↦ ?_⟩
  have hbot_or_top :=
    ultrafilter_bool_eq_bot_or_top U (ultrafilterMap hU _ (mk Filter.cofinite _ x))
  refine ⟨hbot_or_top, fun hinj ↦ ?_⟩
  rcases hbot_or_top with hbot | htop
  · exact heven_inf <| mk_eq_bot_cofinite_iff.mp <| hinj (by rw [map_bot]; exact hbot)
  · exact hodd_inf <| mk_eq_top_cofinite_iff.mp <| hinj (by rw [map_top]; exact htop)

end SeparationWitnesses

end FilterProduct

end Ortholattice
